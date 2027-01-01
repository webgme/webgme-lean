/*eslint-env node, mocha*/
/**
 * The store keeps each proof's run record itself, once per Lean input: in memory, or in MongoDB (GridFS). MONGO_URL
 * names a MongoDB server for the second (CI starts one); without it that part is skipped.
 */
var assert = require('assert'),
    {openStore} = require('../../src/evidence/store'),
    {zip} = require('../../src/evidence/zip'),
    zlib = require('zlib');

var RECORD = {'evidence.json': '{"status":"passed"}', 'recheck/recheck.sh': '#!/bin/bash\nlake build\n', 'é.lean': 'theorem'};

function recordTests(open) {
    it('keeps the first run record of an input and gives it back whole', async function () {
        var store = await open();
        try {
            assert.strictEqual(await store.record('in-1'), null);
            await store.saveRecord('in-1', RECORD);
            await store.saveRecord('in-1', {'evidence.json': 'a later run'});
            assert.deepStrictEqual(await store.record('in-1'), RECORD);
            assert.strictEqual(await store.record('in-2'), null);
        } finally {
            await store.close();
        }
    });
}

describe('evidence store', function () {
    describe('in memory', function () {
        recordTests(function () { return openStore('memory'); });
    });

    (process.env.MONGO_URL ? describe : describe.skip)('in MongoDB', function () {
        // MONGO_URL names the server only, as for the router's test.
        var uri = String(process.env.MONGO_URL).replace(/\/$/, '') + '/webgme_lean_store_test';
        before(async function () {
            var store = await openStore(uri);
            await store.dropForTests();
            await store.close();
        });
        recordTests(function () { return openStore(uri); });
    });

    it('zips a run record so that it unpacks with its paths, text and a runnable script', function () {
        var archive = zip(RECORD), offset = 0, found = {};
        while (archive.readUInt32LE(offset) === 0x04034b50) {
            var size = archive.readUInt32LE(offset + 18), nameLength = archive.readUInt16LE(offset + 26);
            var name = archive.toString('utf8', offset + 30, offset + 30 + nameLength);
            var start = offset + 30 + nameLength;
            found[name] = zlib.inflateRawSync(archive.subarray(start, start + size)).toString('utf8');
            offset = start + size;
        }
        assert.deepStrictEqual(found, RECORD);
        // The central directory gives recheck.sh the mode rwxr-xr-x.
        var central = archive.indexOf(Buffer.from('recheck/recheck.sh'), offset) - 46;
        assert.strictEqual(archive.readUInt32LE(central + 38) >>> 16, 0o100755);
    });
});
