# Installing webgme-lean in a WebGME app

webgme-lean is one npm package that is added to an existing WebGME server. Nothing is written per modeling language: the
Lean side is generated from the metamodel of whatever project is open.

**Not on npm yet.** Until then, run `npm pack` here and install the `webgme-lean-0.1.0.tgz` it makes.

## What is in the package

| Part | What it does | Needed? |
| --- | --- | --- |
| `src/plugins/CheckWithLean` | Generates Lean from the metamodel, model and rules, runs Lean, reports the result | Yes |
| `src/visualizers` (`LeanEditor`) | The *ConstraintManager* tab, where rules are written and checked | For users in the browser |
| `src/routers/leanllm` | Drafts rules from plain English with a language model, and the bot's endpoint | Optional, off until configured |
| `src/routers/evidence`, `src/evidence` | Checks every commit and stores the results | Optional, off until configured |
| `lean/` | The Lean library that generated files build on | Yes |

The package holds nothing else: no example language or models, no documentation, no demo server. Those are in the
repository ([github.com/webgme/webgme-lean](https://github.com/webgme/webgme-lean)).

## What the server needs

- Node 22.12 or later, and WebGME 2.50 or later. WebGME is a peer dependency, so the app keeps its own version.
- [elan](https://github.com/leanprover/elan), with `lake` on the server's `PATH`. The first check downloads the Lean
  version named in `lean/lean-toolchain` if it is missing, and compiles the library.
- Write access to `node_modules/webgme-lean/lean` for the user that runs the server. Generated files go there.
- Memory for large models: 12 GB for a safety argument of 9,500 elements, about 1 GB for one of 700.

Users need nothing but the browser.

## Limits and the sandbox

Every check runs Lean on the server. Four settings, in WebGME's configuration, bound what one check may take and what
Lean may touch; a fifth says whether checks write to WebGME's blob storage:

```js
config.plugin.CheckWithLean = {
    memoryMB: 16384,    // memory per Lean command (Lean's -M); 0: no limit
    threads: 0,         // threads per Lean command (Lean's -j); 0: as many as Lean wants
    maxParallel: 2,     // Lean commands at a time on this server, over all checks and users; 0: no limit
    sandbox: false,     // true: each Lean command runs in bwrap (Linux only)
    keepRunRecords: false  // true: each check also saves its run record in WebGME's blob storage
};
```

These are the defaults. A server without the block gets them.

- **`memoryMB`.** Lean stops a proof that needs more with *excessive memory consumption*, and the rule has no verdict:
  neither *Holds* nor *Broken*. Raise it for large models (see the memory needed above). Lean counts its own memory
  only, and a little loosely, so the operating system's limit of the server (for example systemd's `MemoryMax`)
  stays the hard cap.
  What Lean could not decide under the limit is not kept for later checks: after raising it, the next check decides.
- **`threads`.** With `maxParallel`, this bounds the processor time Lean takes: at most `maxParallel` × `threads`
  threads at a time.
- **`maxParallel`.** A check waits for a free place, across WebGME's worker processes, and gives up after an hour.
- **Time.** Each Lean command has a time limit of its own (2 to 15 minutes, by kind); at the limit its processes are
  stopped and the rule has no verdict. It is not a setting.
- **`sandbox`.** Lean can run programs while it reads a file. Generated files carry rules and model data as data, not as
  Lean code, but a mistake there, or a theory file from the app, would run with the server's rights. With `sandbox:
  true`, each Lean command of a check runs in [bubblewrap](https://github.com/containers/bubblewrap) (`apt install
  bubblewrap`), with:
  - no network;
  - an empty environment: no keys or settings of the server;
  - no files but the system's programs, the Lean version, the Lean project (read only) and the check's own folder.

  A check whose sandbox cannot start reports an error and no verdict. Drafting rules from English is not sandboxed; it
  uses the same memory, thread and place limits.
- **`keepRunRecords`.** Off, a check writes nothing to WebGME's blob storage: the ConstraintManager gets its results in
  the plugin's answer, and the evidence store keeps each run record in its own database
  ([evidence-store.md](evidence-store.md#what-is-stored)). On, each check also saves its run record (`lean-check.zip`),
  and the error log of a failed one (`lean-error-log.zip`), as artifacts of the plugin run, to download from the
  ConstraintManager or the results dialog. WebGME never removes blobs, so these stay until someone clears its blob
  storage.

What webgme-lean leaves to the operating system: a hard cap on memory, and on the number of processes. Lean's own limit
counts its memory loosely, and inside the sandbox Lean could still start programs. Run the server as a service with
both caps, for example with systemd:

```ini
[Service]
MemoryMax=24G
TasksMax=512
```

What a check leaves behind:
- Each check's folder (`lean/Generated/runs/`) is removed when the check ends. A folder left by a server that stopped
  mid-check is removed a day later.
- The compiled types and rules kept for reuse (`lean/Generated/cache/`) are limited to the most recently used ones.
- A check's run record is written nowhere unless asked for. The evidence store keeps one per Lean input, in its own
  database, for as long as it keeps the proof. With `keepRunRecords`, every check also saves one in WebGME's blob
  storage, which WebGME does not clean up.
- When Lean did not finish, the check's folder, with what Lean was given and the log of each command, stays for a day,
  and the check's warning names it.

## A studio made with webgme-cli

```bash
npm install webgme-lean
webgme import plugin CheckWithLean webgme-lean --skip-install
webgme import viz LeanEditor webgme-lean --skip-install
webgme import router leanllm webgme-lean --skip-install     # optional
```

This writes `config/config.webgme.js`. Three lines go into `config/config.default.js` by hand:

```js
config.plugin.allowServerExecution = true;      // Lean runs on the server
config.plugin.displayAll = true;                // or add CheckWithLean to validPlugins of the project
config.requirejsPaths.vs = './node_modules/monaco-editor/min/vs';
```

## A plain WebGME server

After `npm install webgme-lean`, all of it goes into the server's own configuration:

```js
var path = require('path'),
    config = require('webgme/config/config.default'),
    lean = path.dirname(require.resolve('webgme-lean/package.json')),
    here = './node_modules/webgme-lean/src';

config.plugin.allowServerExecution = true;
config.plugin.displayAll = true;
config.plugin.basePaths.push(path.join(lean, 'src/plugins'));
config.requirejsPaths['webgme-lean'] = here + '/common';

config.visualization.visualizerDescriptors.push(path.join(lean, 'src/visualizers/Visualizers.json'));
config.requirejsPaths['panels/LeanEditor'] = here + '/visualizers/panels/LeanEditor';
config.requirejsPaths['widgets/LeanEditor'] = here + '/visualizers/widgets/LeanEditor';
config.requirejsPaths.vs = './node_modules/monaco-editor/min/vs';

// Optional: drafting rules from plain English.
config.rest.components.leanllm = {src: path.join(lean, 'src/routers/leanllm/leanllm.js'), mount: 'leanllm', options: {}};
```

Restart the server. In a project, choose a model and the *ConstraintManager* tab, write a rule, and check it. If a node has a
`validVisualizers` list, the tab shows only if `LeanEditor` is on it.

## Optional parts

- **Language model:** any OpenAI-compatible server, set with `LLM_BASE_URL`, `LLM_MODEL` and `LLM_API_KEY`. Checking does not use it. See [drafting.md](drafting.md).
- **Evidence for each commit:** one more router in the configuration, with the projects to follow. It keeps its results
  on WebGME's MongoDB server, and works with login on or off. See [evidence-store.md](evidence-store.md).
- **Theories for `always` rules:** put them in the app's `theories/` folder. Their Lean code runs with the server's rights, so
  only an administrator should add them. See [always.md](always.md).

## What is tested

`npm run test:install` installs the package into new folders, sets it up with the code on this page and checks the SignalFlow
sample: a plain server with the oldest supported WebGME, the same with login turned on, and a webgme-cli 2.8.5 studio with the newest.
It runs on every push, see [releasing.md](releasing.md). Checks started together run side by side and all come out right.

Not tried: the evidence store from an installed package, Docker, Windows.
