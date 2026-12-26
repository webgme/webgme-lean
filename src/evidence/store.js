'use strict';

const {MongoClient} = require('mongodb');

/**
 * Two collections:
 *
 *   proofs    one document per Lean input (_id is the input hash): every theorem and its result
 *   evidence  per commit, one document for each checked element (which proof applies to it) and one, checkId '*',
 *             that sums the commit up
 *
 * An edit that does not change the Lean input adds an evidence document that points to a proof
 * that is already there.
 */
async function openStore(uri, options) {
    const client = new MongoClient(uri, options);
    await client.connect();
    const db = client.db();
    const proofs = db.collection('proofs');
    const evidence = db.collection('evidence');
    await evidence.createIndex({projectId: 1, commitHash: 1});
    await evidence.createIndex({inputHash: 1});

    const evidenceId = (projectId, commitHash, checkId) => [projectId, commitHash, checkId].join('|');

    return {
        close: () => client.close(),
        proof: inputHash => proofs.findOne({_id: inputHash}),
        // The first result for an input is kept.
        saveProof: proof => proofs.updateOne({_id: proof._id}, {$setOnInsert: proof}, {upsert: true}),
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

module.exports = {openStore: openStore};
