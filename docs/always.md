# Rules about behavior: `always`

A rule can say what must be true at every moment while the modeled system runs, and Lean proves it from the equations of the parts.
Nothing is simulated.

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

## The form of a rule

    forall x in Concept [where condition]: always abs(x.quantity) <= limit

The limit is a number or a number attribute of `x`. `Concept` covers elements at any depth below the scope. Other forms are refused
with a message, which also lists the quantities that the theory knows. A set can mix such rules with ordinary ones.

## What a check says

| Label | What happened |
| --- | --- |
| Always holds | Lean proved that every behavior which satisfies the equations keeps the limit at every moment |
| Not shown | the law does not settle this model; the record says why and, when the limit is the reason, at which elements |

"Not shown" is not "broken": the limit may still be kept, for a reason that the theory does not know. Two things can cause it:

- A **condition** of the theory is not met, such as "no resistance is negative". The theory then says nothing about the model.
- The limit is **lower than the law can promise**, such as 4 V for a capacitor that starts at 5 V.

## A theory

Two files in the folder `theories` of the app, or in the folder named by `WEBGME_LEAN_THEORIES`. The smallest one is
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
| `returns` | `Prop` (the default), `Bool`, or a value type that rules can compare |
| `descendants` | concepts the function reads with `_Descendants`, so that the check provides them |
| `lean` | the name in the Lean file, when it differs |
| `scope` | optional here: a theory with only functions may be used with any scope |

A function that returns `Prop` needs a `Decidable` instance, as above: Lean settles the rule by deciding it. The check refuses a call with
the wrong number of arguments or an element of the wrong concept, before Lean runs.

### What a proof may rest on

After each rule, the check asks Lean what its proof rests on (`#print axioms`). A proof that rests on anything beyond Lean's own axioms
(`propext`, `Classical.choice`, `Quot.sound`) gets no verdict, and the record names what it rests on. That stops a function whose
`Decidable` instance says "yes" with `sorry`, or with an `axiom` of its own, from making a rule hold: see
`test/common/theories/Trusting`. The same is checked for the proofs that a broken rule is broken.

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
