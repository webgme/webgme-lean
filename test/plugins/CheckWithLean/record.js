/*eslint-env node*/
/**
 * What a check gives back, read as the ConstraintManager and the evidence store read it: the results per rule from the
 * results message (option resultsMessage), and the run record ({path: text}) from the folder it was left in on the
 * server (option recordFolder). Nothing of it is in WebGME's blob storage.
 */
'use strict';

var leanRun = require('../../../src/common/leanRun');
var verdicts = require('../../../src/common/verdicts');

var RECORD_MESSAGE = /^Run record for the evidence store: (\S+)$/;

function results(result) {
    return verdicts.readResultsMessage(result && result.messages).results;
}

function record(result) {
    var named = (result && result.messages || []).map(function (message) {
        return RECORD_MESSAGE.exec(message.message);
    }).filter(Boolean)[0];
    if (!named) {
        throw new Error('The check left no run record: ' + JSON.stringify(result && (result.error || result.messages)));
    }
    return leanRun.takeRecord(leanRun.leanDirectory(), named[1]);
}

module.exports = {results: results, record: record};
