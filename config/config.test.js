/*jshint node: true*/

var config = require('./config.default');

config.server.port = 9001;

// LEAN_TEST_SANDBOX=1: every Lean command of the tests runs in the sandbox (bwrap), to see that verdicts stay the same.
if (process.env.LEAN_TEST_SANDBOX) {
    config.plugin.CheckWithLean = {sandbox: true};
}

module.exports = config;
