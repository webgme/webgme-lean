# Add webgme-lean to your design studio

This tutorial starts from an ordinary WebGME studio, made with webgme-cli, and adds webgme-lean to it. Then it checks
rules on two mission charts of an underwater vehicle, finds two mistakes in one of them, and fixes them.

The mission charts, and the file that says what a run of a statechart is, come from
[webgme-lean-scriptorium](https://github.com/webgme/webgme-lean-scriptorium).

## 1. What you need

- **Node** 22.12 or later.
- **elan**, which installs Lean: see [lean-lang.org/install](https://lean-lang.org/install/). Open a new terminal
  afterwards, so that `lake` is found.
- **MongoDB**, where a webgme-cli studio keeps its projects, at `127.0.0.1:27017`. With Docker:

    ```bash
    docker run -d --name mongo -p 27017:27017 mongo:7
    ```

- **webgme-cli**:

    ```bash
    npm install -g webgme-cli
    ```

## 2. A studio without webgme-lean

```bash
webgme init mystudio
cd mystudio
npm install
npm start
```

**You should see** WebGME at [http://localhost:8888](http://localhost:8888). Stop the server with Ctrl+C.

## 3. Add webgme-lean

```bash
npm install webgme-lean
webgme import plugin CheckWithLean webgme-lean --skip-install
webgme import viz LeanEditor webgme-lean --skip-install
```

This adds the *CheckWithLean* plugin and the *ConstraintManager* tab to `config/config.webgme.js`. Three lines go into
`config/config.default.js` by hand, above `validateConfig(config);`:

```js
config.plugin.allowServerExecution = true;      // Lean runs on the server
config.plugin.displayAll = true;                // or add CheckWithLean to validPlugins of the project
config.requirejsPaths.vs = './node_modules/monaco-editor/min/vs';
```

Settings such as memory and time limits are in [Installing](packaging.md).

## 4. What a run of a statechart is

Rules with `always`, `never` and `eventually` are about the runs of a model. What a run is depends on the language, so it
is said once, in a theory file in the studio's `theories/` folder:

```bash
mkdir -p theories/StateChart
curl -L -o theories/StateChart/StatechartRuns.json \
  https://raw.githubusercontent.com/webgme/webgme-lean-scriptorium/main/theories/StateChart/StatechartRuns.json
```

It says that a run starts in the InitState and moves along transitions, and that `active` is the state a run is in.
The folder name, `StateChart`, is the kind of the projects it is for. How to write one for your own language:
[Rules about behavior](always.md#runs).

## 5. The example project

```bash
curl -L -O https://raw.githubusercontent.com/webgme/webgme-lean-scriptorium/main/exemplars/StateChartMissions/StateChartMissions.webgmex
npm start
```

In WebGME, open the projects dialog and press **Create new...**. Name the project `Missions`, choose **Import**, give it
`StateChartMissions.webgmex`, and press **Create**.

The project has the StateChart language, two mission charts, *Mission* and *Mission, two mistakes*, and three rules:

```
constraintset Mission for StateChart
// The runs of a statechart are declared once for the language, in theories/StateChart/StatechartRuns.json: a run
// starts in the InitState and moves along transitions, and `active` is the state it is in.
uses StatechartRuns

// No run gets stuck: wherever a run is, a transition leads on, or the mission is over.
constraint NoRunStuck [error]
always (exists t in Transition: t->src == active) or (exists e in EndState: e == active)

// No run ends with the vehicle lost.
constraint NeverLost [error]
never active.name == "Lost"

// Every run comes to the vehicle being recovered.
constraint AlwaysRecovered [error]
eventually active.name == "Recovered"
```

## 6. Check the mission

Open **Mission** and choose **ConstraintManager** on the left. The rules above are there, with the scope
**StateChart**. Press the play button at the right end of the toolbar, choose **Mission**, and press **Run Lean**. The
first check downloads Lean, which takes a few minutes.

**You should see** all three rules *Holds*. Each verdict is a theorem that Lean proved for this chart.

## 7. Find the mistakes

Open **Mission, two mistakes** and check it the same way.

**You should see:**

| Rule | Result | Where |
| --- | --- | --- |
| NoRunStuck | Broken at 1 element | Holding |
| NeverLost | Broken at 1 element | Lost |
| AlwaysRecovered | Broken at 2 elements | Lost, Holding |

Two things are wrong: a run that loses the link goes to *Holding* and stays there, and a leak while diving ends the
mission in *Lost*.

## 8. Fix them

1. Draw a transition from **Holding** to **Surfacing** and set its `event` to `linkBack`. Check again: *NoRunStuck*
   holds now, and the other two are broken at *Lost* only.
2. Move the end of the transition **Diving leak** from **Lost** to **Surfacing**, so that a leak makes the vehicle
   surface. Check again: all three rules hold.

## 9. A rule of your own

Add a rule below the others, and check the chart again:

```
// Every transition says what makes it fire.
constraint EveryTransitionHasAnEvent [warning]
forall t in Transition: t.event != ""
```

**You should see** it hold. If the transition you drew in step 8 has no event, it is broken there.

The rules are stored in the project, so they are versioned with the model.

## What was proved, and what you trust

Lean proved each verdict for the chart as WebGME stored it. For these rules it also proved that the Lean it checked says
what the rule text says. You trust Lean's kernel, the definitions in webgme-lean's Lean library, the theory file of step 4, and
that the model given to Lean is the one WebGME stored. The whole list is in
[Lean encoding](lean-encoding.md#is-the-generated-lean-what-the-rule-says).

## Where to go next

- [Writing rules](constraint-tutorial.md): every form of rule, on WebGME's SignalFlow sample.
- [Rules about behavior](always.md): `always`, `never` and `eventually`, and theories for your own language.
- [Rules from libraries](libraries.md): rules that every project using a library gets.
- [Evidence for each commit](evidence-store.md): check every commit on the server and keep the results.
- [Rechecking a result](rechecking.md): recheck a stored result with Lean alone.
