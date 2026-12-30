# Names: from WebGME to the constraint dialect and Lean

WebGME names are free text. A concept may be called `State Machine`, an attribute `Status Summary`,
and two concepts may share a name when they come from different libraries, or even within one
library. Lean identifiers are stricter. This page fixes one mapping, used everywhere a name is
written: the generated Lean types, the instance data, constraint theorems, the constraint
dialect and the editor. It is implemented once, in `src/generator/lean-names.ts`, and reaches the
JavaScript modules through the `leanFix` bundle (`npm run bundle`).

The mapping is a pure function of the META. The same META gives the same text, whatever order
WebGME lists the nodes in.

## 1. Concept keys

Every META node gets a **key**, a string that names it in constraints and in Lean:

| Situation | Key | Example |
|-----------|-----|---------|
| No other META node has the name | the name | `Hazard` |
| Several META nodes share the name | the WebGME fully qualified name (library namespaces, then the name, joined by `.`) | `ALC_EP_Meta.SEAM.Context`, `ALC_EP_Meta.Context` |
| Several also share the fully qualified name | that name, `#`, and the first 8 hex digits of the GUID (all 32 if 8 do not separate them) | `ALC_EP_Meta.Campaign#480cd197` |

Only the nodes that share a name are qualified, and all of them are. A host node's fully qualified
name is its plain name, so the host `FCO` stays `FCO` while library copies become
`ALC_EP_Meta.FCO` and so on. GUIDs survive library updates, so the third form is as stable as the
library.

A key changes only when its name stops being unique: when a library that brings a node of the same
name is added, both nodes are qualified. Generation stops with an error if two keys still coincide
(possible only when a name itself contains a library's dotted prefix).

## 2. Lean identifiers

A key, an attribute, pointer or set name, and a constraint name are each written as **one** Lean
name component:

- **Plain** when the text is already a Lean identifier: it starts with an ASCII letter or `_`,
  continues with letters, digits, `_` or `'`, and is not a Lean keyword (`end`, `Type`, `at`, …;
  the full list is `LEAN_RESERVED`).
- **Quoted** otherwise, with Lean's `«…»`, which keeps every character: `«Status Summary»`,
  `«ALC_EP_Meta.SEAM.Context»`, `«end»`. Dots inside `«…»` do not open namespaces.

Quoting never merges names: `Status Summary`, `Status_Summary` and `Status.Summary` stay three
identifiers, and each spells its name exactly. Lean treats `«Hazard»` and `Hazard` as the same
identifier, so quoting a plain name is harmless.

A name that contains `«`, `»` or a control character cannot be written in Lean; generation stops
and names it. Names that start with `_` are reserved for generated declarations (`_NodeId`,
`_Type`, the `_id`/`_type`/`_containment`/`_parent` fields, rule definitions), so a concept or
member name may not start with `_`.

## 3. Derived names

Generated declarations combine several WebGME names. The raw names are joined first and the result
is quoted once, so the combination is still one component:

| Declaration | Built from | Example |
|-------------|------------|---------|
| `_Type` constructor | `c` + key | `cHazard`, `«cALC_EP_Meta.SEAM.Context»` |
| Parent projection (Lean's own) | `to` + base key | `«toALC_EP_Meta.FCO»` |
| Choice of pointer or set targets | `_` + keys + `Ref` | `«_AssumptionInContextRefALC_EP_Meta.SEAM.ContextJustificationRef»` |
| META check of an element | `_meta_` + instance | `_meta_n_a` |
| Contained-children reader | `as` + key | `«asALC_EP_Meta.Context»` |
| Constraint theorem | constraint name + `_holds` | `ContextsHaveStatus_holds` |

When Lean reports an error, the checker reads these names back without the quotes. Failures
therefore name rules and concepts as they appear in WebGME.

## 4. Writing names in the dialect

The constraint dialect accepts the same two forms, plain and `«…»`, so a key looks the same in
both languages:

```
constraintset Safety for «Assurance Case»
constraint ContextsHaveStatus [error]
forall c in «ALC_EP_Meta.SEAM.Context»: c.«Status Summary» != ""
```

Completion offers keys and member names already quoted where needed. A bare name that several
concepts share (`Context`) is reported with the keys to choose from.

## Examples (ALC BlueROV)

The BlueROV project has 497 META nodes and 456 distinct names. The keys separate all of them:

| META name | Keys |
|-----------|------|
| `Hazard` | `Hazard` |
| `Context` | `ALC_EP_Meta.Context`, `ALC_EP_Meta.SEAM.Context` |
| `Component` | `ALC_EP_Meta.ROSMOD.Component`, `ALC_EP_Meta.SpaceEx.Component` |
| `Campaign` | `ALC_EP_Meta.Campaign#480cd197`, `ALC_EP_Meta.Campaign#6da74923` |
| `FCO` | `FCO`, `ALC_EP_Meta.FCO`, `ALC_EP_Meta.SEAM.FCO`, … (9 in all) |

Attributes such as `Status Summary`, `Result Quality (Percentage)` and `Deployed( InLibrary )`
become `«Status Summary»`, `«Result Quality (Percentage)»` and `«Deployed( InLibrary )»`.
