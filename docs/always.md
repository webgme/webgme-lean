# Rules about behavior: `always`, `never`, `eventually`

A rule can say what must be true while the modeled system runs. Nothing is simulated: Lean proves it for every run.

## Runs

`always`, `never` and `eventually` are words for every language. What they range over is the language's **runs**, which a theory
declares once for the language (its project kind). A run is a sequence of states in time, and every language gives the same three
things:

| Part | Statechart | Modelica | Other examples |
| --- | --- | --- | --- |
| state: what holds at one moment | the active state | the values of the quantities | Petri net: tokens per place; BIP: the state of every component |
| start | the InitState | the start values | the initial marking |
| step | a transition fires | the equations (derivatives) | a transition fires; an interaction runs |

The words mean the same in every language:

| Word | Meaning |
| --- | --- |
| `always P` | P holds in every state of every run |
| `never P` | `always not P` |
| `eventually P` | every run comes to a state with P |

What differs between languages is the proof:

| Runs | Declared by | Rules | Results |
| --- | --- | --- | --- |
| **discrete**, finitely many states | `runs` in the theory's JSON: a start and a step concept. No Lean | `always P`, `never P`, `eventually P`, where P talks about the state a run is in | Holds, or Broken at the states named |
| **continuous** | `quantities`, and the equations and laws in Lean, written by an expert (below) | `forall x in C: always abs(x.q) <= limit`, or `never abs(x.q) > limit` | Always holds, or Not shown |
| **none** | | any | Not shown: "This language defines no runs" |

A language without runs still accepts the words: its rules are not shown, never proved by default. `eventually` over continuous runs is
not shown either: a law says what is kept at every moment, not what is reached.

### Discrete runs

`theories/StateChart/StatechartRuns.json` comes with webgme-lean and is the runs of the StateChart seed:

```json
{
  "about": "Runs of a statechart: a run starts in an InitState and moves along transitions. ...",
  "scope": "StateChart",
  "runs": {
    "time": "steps",
    "start": "InitState",
    "step": "Transition",
    "state": {"name": "active", "of": "State"},
    "progress": "events",
    "loops": "kept",
    "forced": {"attribute": "event", "is": ""}
  }
}
```

The step concept has `src` and `dst` pointers. `state` names the variable that rules use for the state a run is in. A set says
`uses StatechartRuns`, and then:

```
constraint NoRunStuck [warning]
always (exists t in Transition: t->src == active) or (exists e in EndState: e == active)

constraint ErrorNeverReached [error]
never active.name == "Error"

constraint RunsEnd [warning]
eventually (exists e in EndState: e == active)
```

| Rule | In Lean |
| --- | --- |
| `always P` | `Runs.Always`: in every run, every state that is an `active` meets P |
| `never P` | `always not P` |
| `eventually P` | `Runs.Eventually`: every run comes to an `active` that meets P. The theorem `R_means` says what that amounts to with the settings, for every model |

A run is defined once, in `lean/WebGMELean/Runs.lean`, as a sequence of states: it starts at a start, each next state is a step
away, it stops only where the settings let it, and it may go on forever. `Always` and `Eventually` range over all such runs. For
each setting the file proves, for every graph of steps, a description that Lean can compute (`always_iff`, `eventually_iff`,
`eventually_fair_iff`, ...), and that the procedure computing it is right (`alwaysB_iff`, `eventuallyB_iff`). So a verdict is a
fact about the runs, not about the procedure.

A broken `always` or `never` names the states that a run reaches and that break the rule. A broken `eventually` names where runs
escape: a state where a run stops, or the states of a circle that avoids P (with loops fair: a part of the chart that P cannot be
reached from). When neither names anything, as with a bound on steps, it names the starts it fails from.

#### Which runs count

Two settings of `runs` say which runs count. They change only `eventually`, and with loops dropped `always`; the default is
the reading above.

| `progress` | A run may stop | `eventually P` then says |
| --- | --- | --- |
| `"events"` (default) | only where no step leads out: some event always comes | under normal behavior, P is reached |
| `"forced"` | anywhere, unless a forced step leads out | P is reached even if no input ever arrives |
| `{"steps": N}` | after N steps, or earlier where no step leads out | P is reached within N steps |

| `loops` | Runs that go on forever |
| --- | --- |
| `"kept"` (default) | all count: a circle that avoids P breaks `eventually P` |
| `"fair"` | count if, passing a state again and again, they take each step out of it again and again. A circle with a way out no longer breaks `eventually`; one without does |
| `"dropped"` | do not count |

`forced` says which steps are forced, by an attribute and its value: for a statechart, a transition without an event. It is
needed with `progress: "forced"`.

With loops dropped, a start from which every run goes on forever leaves nothing to check, and the rule would hold for no reason.
The rule is then not shown, with "no runs are left", never Holds.

**Guards and events are not read.** Every transition may fire. A rule that holds then holds for the real chart too, since its runs are
among these. A broken rule means "reached, unless a guard prevents it".

The translation check covers these rules, with every setting: Lean proves that the generated proposition says what the rule
means in `lean/WebGMELean/Rules.lean`, and the verdict is derived again from the model as WebGME reports it
([lean-encoding.md](lean-encoding.md#is-the-generated-lean-what-the-rule-says)).

### Continuous runs

```
constraintset Behavior for Model
uses PassiveCircuits

constraint VoltageStaysAtFive [error]
forall c in Capacitor: always abs(c.v) <= 5
```

`c.v` is not an attribute. It is a quantity that changes over time, the voltage across the capacitor. What it does is said by a
*theory*, named with `uses`.

| Who | Writes | How often |
| --- | --- | --- |
| an expert of the domain | the theory: the equations, and a law that Lean proves from them | once for a language |
| anyone | rules with `always` | for any model |

The theory reads the generated model: its parts, connections and values. What it can read is checked for each model: for the
scope and each concept in the theory's `reads`, the elements are the same nodes as WebGME holds, with the same attributes,
pointers and parent (`X_reads`, proved as `X_reads_raw`; the outcome under `meaning` is `inputs proved`). The equations
themselves stay trusted.

## The form of a rule about quantities

    forall x in Concept [where condition]: always abs(x.quantity) <= limit
    forall x in Concept [where condition]: never abs(x.quantity) > limit

The limit is a number or a number attribute of `x`. `Concept` covers elements at any depth below the scope. Other forms are refused
with a message, which also lists the quantities that the theory knows. A set can mix such rules with ordinary ones.

## What a check says about quantities

| Label | What happened |
| --- | --- |
| Always holds | Lean proved that every behavior which satisfies the equations keeps the limit at every moment |
| Not shown | the law does not settle this model; the record says why and, when the limit is the reason, at which elements |

"Not shown" is not "broken": the limit may still be kept, for a reason that the theory does not know. Two things can cause it:

- A **condition** of the theory is not met, such as "no resistance is negative". The theory then says nothing about the model.
- The limit is **lower than the law can promise**, such as 4 V for a capacitor that starts at 5 V.

A theory with quantities says `"runs": {"time": "continuous"}`, for the reader; the quantities are what the check reads.

## A theory

Two files in the folder `theories` of the app, or in the folder named by `WEBGME_LEAN_THEORIES`; a theory with only discrete runs is
the JSON file alone. Theories that come with webgme-lean (`theories/`, such as the runs of the StateChart seed) are found last. The smallest one is
`test/common/theories/Leaks`: tanks that only leak, so that the water never rises.

The folder can have one folder per kind of project, named after WebGME's project kind (usually the seed the project was made from), such
as `theories/ModelicaLean/PassiveCircuits.json`. A theory there is found first for projects of that kind, so theories of different
languages can share a name. A theory directly in `theories/` is for every kind.

`Leaks.json` says what the rule writer sees and which names the Lean file uses:

| Entry | Meaning |
| --- | --- |
| `scope`, `reads` | the concept a model is an instance of, and the concepts the theory looks at |
| `names` | short names that rules may use for long concept names (optional) |
| `conditions` | what a model must satisfy: name in Lean, and the words shown when it does not |
| `quantities` | `name` of `of`, the theorem `law`, and `enough`, the test of the limit |

`Leaks.lean` is inserted after the types of the language. It has

1. the **conditions**, each a `Prop` about the model that Lean can decide;
2. **`Behavior checked`**, a structure with the equations: `K` the numbers, `T` the moments, `flow` what a derivative is, and one
   field per law, such as `der(h) = -leak * h`;
3. the **laws**, theorems for every model: a behavior, the conditions in the order of the JSON file, an element, a limit that is enough
   ⟹ `b.flow.Within (quantity at t) limit`.

For one model, Lean then only has to decide the conditions and compare the limit. The law is proved once.

### Why no library of mathematics is needed

`WebGMELean/Always.lean` asks for a few laws of numbers (`Numbers`) and of derivatives (`Flow`): constants, sums and products, that a quantity
has one derivative, and that a quantity whose derivative is never positive does not rise. Theories are proved from these alone, so a check loads nothing large.
`lean/mathlib/Reals.lean` proves once, with Mathlib, that the real numbers and the usual derivative have these laws;
`lean/mathlib/check.sh <folder>` repeats it.

### What holds in every domain

`WebGMELean/Network.lean` is about connectors of any kind that have a potential (voltage, position, temperature) and a flow (current, force,
heat). From the two equations of a connection alone, equal potentials and flows that add up to zero, it proves that all flows balance over
the whole model and that the wiring neither creates nor loses power. A theory uses it with its own connectors. `settle` carries numbers
along the wires: from where some parts start, it computes where everything joined to them starts.
`group` finds the parts that can exchange energy with a given one, so that a limit does not count what the others hold.

## Functions for rules

A theory can also give rules functions written in Lean, with or without laws. `test/common/theories/NetHelpers` gives two:

```json
{
  "about": "Functions for rules about nets, written in Lean.",
  "functions": {
    "named": {"args": ["State"], "returns": "Prop"},
    "fedAtMost": {"args": ["model", "State", "Nat"], "returns": "Prop", "descendants": ["Flow"]}
  }
}
```

```lean
namespace NetHelpers

def named (s : State) : Prop := s.name ≠ ""
instance (s : State) : Decidable (named s) := by unfold named; infer_instance

def fedAtMost (checked : Net) [_Descendants Net Flow] (s : State) (n : Nat) : Prop :=
  ((_Descendants.descendants checked : List Flow).filter fun f => f._pointers.lookup "dst" == some s._id).length ≤ n
instance (checked : Net) [_Descendants Net Flow] (s : State) (n : Nat) : Decidable (fedAtMost checked s n) := by
  unfold fedAtMost; infer_instance

end NetHelpers
```

A rule then says `uses NetHelpers` and calls `named(s)` or `fedAtMost(s, 1)`.

| Entry | Meaning |
| --- | --- |
| `args` | one per argument: a concept (an element of it, or of a kind of it), `Nat`, `Int`, `String`, `Bool`, `Float`, `List <Concept>`, or `model` for the checked element, which the rule does not write |
| `returns` | `Prop` (the default), `Bool`, a value type that rules can compare, or `List <value type>` or `List <Concept>`, which `all` and `any` range over: `all(x in f(...), ...)` |
| `descendants` | concepts the function reads with `_Descendants`, so that the check provides them |
| `lean` | the name in the Lean file, when it differs |
| `scope` | optional here: a theory with only functions may be used with any scope |

A function that returns `Prop` needs a `Decidable` instance, as above: Lean settles the rule by deciding it. A rule that calls a
function of a theory is checked like any other, but its translation is `not covered` (lean-encoding.md): the meaning of rules in
`Rules.lean` cannot state what a server's own Lean does. The functions on text the language has, `csvToStrings`, `isInt` and
`stringToInt`, are covered. The check refuses a call with
the wrong number of arguments or an element of the wrong concept, before Lean runs.

### What a proof may rest on

After each rule, the check asks Lean what its proof rests on (`#print axioms`). A proof that rests on anything beyond Lean's own axioms
(`propext`, `Classical.choice`, `Quot.sound`) gets no verdict, and the record names what it rests on. That stops a function whose
`Decidable` instance says "yes" with `sorry`, or with an `axiom` of its own, from making a rule hold: see
`test/common/theories/Trusting`. The same is checked for the proofs that a broken rule is broken.

Lean still adds a theorem whose statement it could not read, and `#print axioms` then names no axiom at all. So a theorem counts
as accepted only if Lean reported no error between the answer for the theorem before it and its own: Lean reports in the order
of the file. This holds wherever the check reads Lean's answers about axioms (translation check, verdicts from the meaning,
project structure).

This check is about soundness, not safety: Lean runs the code of a theory while it reads it. That is why only the server's administrator
adds theories.

## What has to be trusted

- **`Behavior`**: that the equations are those of the parts. Lean cannot know this; read it beside the library that defines the parts.
- **The conditions are complete**: a feature of the language that the equations leave out must be excluded by a condition.
- That a behavior **exists**. A model whose equations contradict each other has none, and then every `always` rule holds for it.
- **Smoothness**, where a theory asks for it: the mechanics theory of nfm2027-bluerov assumes that every connector has a speed.
- The equations are about exact numbers. A simulator takes steps and rounds, so its plot can pass a limit by its own error.

Numbers in the model and in a rule are both read as the computer stores them, then treated as exact fractions.

A theory is code on the server. A project can name one, but never bring one, because Lean code can do anything that the server can.
