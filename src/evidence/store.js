'use strict';

const zlib = require('zlib');
const {MongoClient, GridFSBucket} = require('mongodb');

/**
 * Two collections, and the run records:
 *
 *   proofs    one document per Lean input (_id is the input hash): every theorem and its result
 *   evidence  per commit, one document for each checked element (which proof applies to it) and one, checkId '*',
 *             that sums the commit up
 *   records   (GridFS bucket) one run record per Lean input, under its input hash: the Lean project as it ran, the
 *             claimed theorems and the script that rechecks them (docs/rechecking.md), as gzipped JSON {path: text}
 *
 * The run records are here, with the proofs, and not in WebGME's blob storage: the store holds everything a result
 * needs, and gives a record only to users who may read a project that has the result.
 *
 * An edit that does not change the Lean input adds an evidence document that points to a proof
 * that is already there.
 */
async function openStore(uri, options) {
    if (uri === 'memory') {
        return memoryStore();
    }
    const client = new MongoClient(uri, options);
    await client.connect();
    const db = client.db();
    const proofs = db.collection('proofs');
    const evidence = db.collection('evidence');
    await evidence.createIndex({projectId: 1, commitHash: 1});
    await evidence.createIndex({inputHash: 1});
    const records = new GridFSBucket(db, {bucketName: 'records'});

    const evidenceId = (projectId, commitHash, checkId) => [projectId, commitHash, checkId].join('|');

    return {
        close: () => client.close(),
        // Only for tests, on a database of their own.
        dropForTests: () => db.dropDatabase(),
        proof: inputHash => proofs.findOne({_id: inputHash}),
        // The first result for an input is kept.
        saveProof: proof => proofs.updateOne({_id: proof._id}, {$setOnInsert: proof}, {upsert: true}),
        // The first record for an input is kept, like its proof.
        saveRecord: async (inputHash, files) => {
            if (await records.find({filename: inputHash}).limit(1).hasNext()) {
                return;
            }
            await new Promise((resolve, reject) => {
                records.openUploadStream(inputHash).on('finish', resolve).on('error', reject).end(packRecord(files));
            });
        },
        record: async inputHash => {
            if (!await records.find({filename: inputHash}).limit(1).hasNext()) {
                return null;
            }
            const chunks = [];
            for await (const chunk of records.openDownloadStreamByName(inputHash)) {
                chunks.push(chunk);
            }
            return unpackRecord(Buffer.concat(chunks));
        },
        commitsWithProof: inputHash => evidence.find({inputHash: inputHash}).sort({queuedAt: 1}).toArray(),
        evidence: projectId => evidence.find({projectId: projectId}).toArray(),
        ofCommit: (projectId, commitHash) => evidence.find({projectId: projectId, commitHash: commitHash}).toArray(),
        one: (projectId, commitHash, checkId) =>
            evidence.findOne({_id: evidenceId(projectId, commitHash, checkId)}),
        unfinished: () => evidence.find({status: {$in: ['queued', 'checking']}}).sort({queuedAt: 1}).toArray(),
        setEvidence: (projectId, commitHash, checkId, fields) => evidence.updateOne(
            {_id: evidenceId(projectId, commitHash, checkId)},
            {$set: Object.assign({projectId, commitHash, checkId}, fields)},
            {upsert: true}
        )
    };
}

// A run record as stored: gzipped JSON of {path: text}.
const packRecord = files => zlib.gzipSync(JSON.stringify(files));
const unpackRecord = buffer => JSON.parse(zlib.gunzipSync(buffer).toString('utf8'));

/** The same interface, kept in memory: for trying the store out and for tests. Nothing survives a restart. */
function memoryStore() {
    const proofs = new Map(), rows = new Map(), records = new Map();
    const evidenceId = (projectId, commitHash, checkId) => [projectId, commitHash, checkId].join('|');
    const all = () => [...rows.values()];
    return {
        memory: true,
        close: async () => {},
        proof: async inputHash => proofs.get(inputHash) || null,
        saveProof: async proof => {
            if (!proofs.has(proof._id)) {
                proofs.set(proof._id, proof);
            }
        },
        saveRecord: async (inputHash, files) => {
            if (!records.has(inputHash)) {
                records.set(inputHash, packRecord(files));
            }
        },
        record: async inputHash => (records.has(inputHash) ? unpackRecord(records.get(inputHash)) : null),
        commitsWithProof: async inputHash => all().filter(row => row.inputHash === inputHash)
            .sort((a, b) => a.queuedAt - b.queuedAt),
        evidence: async projectId => all().filter(row => row.projectId === projectId),
        ofCommit: async (projectId, commitHash) =>
            all().filter(row => row.projectId === projectId && row.commitHash === commitHash),
        one: async (projectId, commitHash, checkId) => rows.get(evidenceId(projectId, commitHash, checkId)) || null,
        unfinished: async () => all().filter(row => row.status === 'queued' || row.status === 'checking')
            .sort((a, b) => a.queuedAt - b.queuedAt),
        setEvidence: async (projectId, commitHash, checkId, fields) => {
            const id = evidenceId(projectId, commitHash, checkId);
            rows.set(id, Object.assign(rows.get(id) || {projectId, commitHash, checkId}, fields));
        }
    };
}

module.exports = {openStore: openStore, memoryStore: memoryStore};
