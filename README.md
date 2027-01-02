# webgme-lean

<!-- site:start -->
**Write rules about the models of any WebGME language, and let [Lean 4](https://lean-lang.org/) prove whether they hold.**

A WebGME metamodel says which elements a model may contain and how they connect. Many rules do not fit in it: *every input gets a
signal*, *every safety claim ends in evidence*, *no two requirements share an id*. With webgme-lean you write such rules in the words
of your own language. Everything for Lean is generated from the metamodel, so there is nothing to program per language, and no need to
know Lean.

![Two rules checked on a radio receiver: one is broken at a named input, the other holds](docs/images/check-with-lean.png)

## How it works

```mermaid
flowchart TB
  subgraph project["WebGME project"]
    meta["Metamodel"]
    model["Model"]
    rules["Rules"]
  end
  text["A sentence in plain English"] -. "language model, optional" .-> rules

  generate["CheckWithLean plugin: generates Lean code"]
  lean{{"Lean 4 checks the proofs"}}

  meta & model & rules --> generate
  theory["Equations of the language, optional"] -.-> generate
  generate --> lean
  lean --> results["Result per rule: holds, or broken and where<br/>Metamodel: which elements break it"]
  lean --> record["Run record: all Lean files"]
  evidence[("Evidence for each commit, optional")]
  record -.-> evidence
```

1. **You write rules** in the *ConstraintManager* tab. It knows the names in your metamodel and completes them.
2. **The CheckWithLean plugin generates Lean code** from the metamodel, the rules and the model. Only what changed is compiled again
   ([incremental checking](docs/incremental-checking.md)).
3. **Lean checks the project, then the rules.** First it proves that the project is in shape: no two elements share a
   GUID, and containers and bases never loop ([project structure](docs/lean-encoding.md#project-structure)). It decides what
   the metamodel requires of each element, as WebGME's own META check does
   ([the META check](docs/lean-encoding.md#what-the-meta-rules-mean)). Then the rules: one that holds is proved. For a broken
   one, the elements at fault are named, and that is proved too.
4. **Lean checks the step into Lean as well.** It reads each rule from the text you wrote and proves that the generated code
   says what the rule means ([details](docs/lean-encoding.md#is-the-generated-lean-what-the-rule-says)).
5. **For rules of four common shapes** there is a second theorem, about every model of the language: what the rule amounts to
   ([details](docs/lean-encoding.md#for-every-model)).

Lean knows an element by its GUID, which stays with it through moves, renames and commits. Results name it by its place in
the project, such as `Primitive / Input` in the picture.

| Result | Meaning |
| --- | --- |
| Holds | Lean proved the rule for this model |
| Broken at *n* elements | The rule is false for this model, at these elements |
| Not a valid rule | The rule cannot be put into Lean; the message says why |
| No verdict | Lean did not settle it, for example because it ran out of time |
| Always holds, Not shown | For [rules about behavior](docs/always.md) |
| Rules of the metamodel: all hold, or *k* of *n* broken | What the metamodel requires of the *n* elements checked; the broken ones are listed in WebGME's words |

**What you have to trust:** Lean's kernel; the definitions, written once in Lean, of what a rule and a metamodel mean
(`lean/WebGMELean`); and that the model given to Lean is the one WebGME stored. That last step is tested, not proved, and an
option reads the model a second time with code that does not use WebGME's core. For the forms of rules that the translation
check covers, the parser and the generator need not be trusted.
[What is still trusted](docs/lean-encoding.md#is-the-generated-lean-what-the-rule-says) has the whole list. Every run record
has the Lean files and a script, so anyone can [recheck it with Lean alone](docs/rechecking.md).

<!-- site:end -->

### Optional parts

| Part | What it adds |
| --- | --- |
| [Drafting](docs/drafting.md) | A language model writes a first version of a rule from plain English. Lean compiles every draft |
| [Evidence for each commit](docs/evidence-store.md) | A router in the WebGME server checks every commit and keeps the results |
| [Rechecking without WebGME](docs/rechecking.md) | Every run record carries its Lean project and a script, so anyone can recheck its claims with Lean alone |
| [Rules from libraries](docs/libraries.md) | A library keeps its rules on its root; a project that imports it checks them too, with the same proofs, and adds only the rules that link its languages |
| [Rules about behavior](docs/always.md) | `always`, `never`, `eventually` over the runs of a language: a start and a step for a statechart, or equations that an expert writes once (`always abs(c.v) <= 5`) |

## Try it

You need Node 22.12 or later and [elan](https://lean-lang.org/install/), which installs Lean. Open a new terminal after installing
elan, so that `lake` is found.

```bash
git clone https://github.com/webgme/webgme-lean.git
cd webgme-lean
npm install
npm start
```

1. Open http://localhost:8888 and create a project from the seed **SignalFlowSystem**, a radio receiver that comes with WebGME.
2. Open **FM Receiver** and choose **ConstraintManager** on the left.
3. Choose the scope **Compound** in the toolbar, and add these rules below the first line:

   ```
   constraint InputsFed [error]
   // Every input gets a signal.
   forall i in descendants(Input): exists f in descendants(Flow): f->dst == i

   constraint OutputsArrive [error]
   // Every output leads to an input.
   forall o in descendants(Output): supported(o, Flow, Input)
   ```

4. Press the play button at the right end of the toolbar, choose **FM Receiver**, and press **Run Lean**.

The result is the picture above. The first check also downloads Lean, which takes a few minutes. Projects are kept in memory and are
gone when the server stops.

**To add it to your own WebGME server or studio**, follow the [tutorial](docs/tutorial.md), or see [Installing](docs/packaging.md).

## Writing rules

```
constraintset Signals for Compound

constraint InputsFed [error]
forall i in descendants(Input): exists f in descendants(Flow): f->dst == i
```

`for Compound` is the scope: the rules are about one `Compound` and what is in it. A new set says
`ROOT`; choose a concept in its place, because Lean checks an element of a concept.

| Form | Meaning |
| --- | --- |
| `forall x in T where c: r`, `exists x in T: r`, `one x in T: r` | For every, at least one, exactly one |
| `T`, `descendants(T)`, `descendants(T, x)` | The elements of concept `T` directly in the scope, at any depth, or below `x` |
| `x.attr`, `x->pointer`, `x[set]` | Attribute, pointer target, members of a set |
| `x.children`, `x.parent`, `x.siblings` | Containment |
| `all(x in C, r)`, `any(x in C, r)` | For every, at least one, over any collection: a set, children, siblings, `pointingTo(...)`, `csvToStrings(...)` |
| `csvToStrings(x.a)`, `isInt(x.a)`, `stringToInt(x.a)` | The names in a comma-separated text; whether a text is a whole number, and which |
| `pointingTo(x, T, "p")` | The elements of concept `T` whose pointer `p` leads to `x` |
| `and`, `or`, `not`, `implies`, `==`, `!=`, `<`, `<=`, `>`, `>=` | The usual operators |
| `count(...)`, `isEmpty(...)`, `unique(T, attr)` | Number of elements, none, no value twice |
| `supported(x, Connection, End)` | Every chain of connections from `x` leads to an `End`, without circles |
| `connectedStd(a, b, C, directed \| undirected)` | A connection `C` runs from `a` to `b`, or between them |
| `reachableStd(a, b, C, directed \| undirected)` | A chain of connections `C` leads from `a` to `b`, read from `src` to `dst` or either way |
| `reachableBy(a, b, "p")` | Following pointer `p` leads from `a` to `b` |
| `define name(x) = ...` | A part of a rule with a name, used like a function |
| `always P`, `never P`, `eventually P` | Over the runs that a theory declares for the language ([always.md](docs/always.md#runs)) |
| `uses Theory`, then `f(x)` | Functions written in Lean by the server's administrator ([always.md](docs/always.md#functions-for-rules)) |

Names with spaces or dots, and names that several concepts share, are written in `«…»`, such as `c.«Status Summary»`
([naming](docs/naming.md)). The [tutorial](docs/constraint-tutorial.md) explains each form with rules you can try.

`reachableVia` and `connected` of earlier versions are replaced by `reachableStd` and `connectedStd`, which say whether a connection is
read in one direction or in both.

The rules are stored in the project, as the registry item `constraints` of its root, so they are versioned with the model.

## Where things are

| Path | What |
| --- | --- |
| `src/plugins/CheckWithLean` | The check, from model to result |
| `src/plugins/ValidateConstraints` | Checks only that the rules are well formed |
| `src/plugins/GenerateConstraintLanguage` | Writes the concepts of a metamodel to a JSON file |
| `src/visualizers/panels`, `src/visualizers/widgets` | The ConstraintManager tab |
| `src/common` | Reading the metamodel and the model, parsing rules, generating Lean, running Lean, the words for results |
| `src/routers/leanllm`, `src/nl`, `src/mcp` | Drafting rules with a language model |
| `src/evidence`, `src/routers/evidence` | Evidence for each commit |
| `lean/WebGMELean` | The Lean library that generated files use: what a rule, a metamodel and a project in shape mean, and theorems proved once, for every model |
| `theories` | Runs and functions for languages that come with webgme-lean (`StateChart`) |
| `scripts` | For maintainers: the release check, the README's picture, the committed bundles |
| `research` | Plans and spikes; not part of the npm package |
| `examples/statechart` | Rules for the `StateChart` seed with a sample model, and small Lean examples |

## Documentation

Also as a site: [webgme-lean.readthedocs.io](https://webgme-lean.readthedocs.io).

| For | Read |
| --- | --- |
| Writing rules | [Tutorial](docs/constraint-tutorial.md), [naming](docs/naming.md), [rules about behavior](docs/always.md), [drafting](docs/drafting.md) |
| Running a server | [Tutorial: add webgme-lean to your studio](docs/tutorial.md), [installing](docs/packaging.md), [evidence for each commit](docs/evidence-store.md), [changelog](CHANGELOG.md) |
| Understanding the proofs | [Lean encoding](docs/lean-encoding.md), [rechecking a result](docs/rechecking.md), [checking the examples](docs/checking-examples.md), [incremental checking](docs/incremental-checking.md) |
| Working on webgme-lean | [Releasing](docs/releasing.md), [an idea for checking model changes faster](docs/datalog-incrementality.md) |

Examples and rule templates: [webgme-lean-scriptorium](https://github.com/webgme/webgme-lean-scriptorium).

## Development

```bash
npm test                 # needs Lean
npm run test:install     # installs the package into new servers and checks a sample there
```

Every push runs both on GitHub. Issues and pull requests are welcome. A change that users can notice adds its line to the
[changelog](CHANGELOG.md); version numbers and the steps of a release are in [Releasing](docs/releasing.md).

## License

MIT, see [LICENSE](LICENSE). Parts of other projects in the package are listed in
[THIRD-PARTY-NOTICES.txt](THIRD-PARTY-NOTICES.txt).
