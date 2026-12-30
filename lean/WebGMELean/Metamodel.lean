import WebGMELean.Regex

/-!
# What the META requires of a model

WebGME checks a node against its META with `checkNode` (webgme-engine `src/common/core/users/metarules.js`). This file
says the same in Lean: `violations` lists, for one node, what `checkNode` would report, and the plugin proves for every
node of a checked model which list it is (`Generated/Meta.lean`). The META verdicts of a check are these theorems.

What a concept requires is taken as WebGME's core reports it (`getJsonMeta` of the concept): the targets of its
children, pointers and sets, each with its bounds, the rule's own `max` (a relation whose `max` is 1 is a pointer, any
other a set, as `checkNode` decides), its attributes with their descriptors, and its aspects. WebGME works these out
from the concept's own rules, its bases and its mixins; that reading is trusted, like the node data. What is worked out
here: which concepts a node is (its concept, through bases and mixins, as `isTypeOf`), and everything `checkNode` does
with the rules:

* **Pointers.** Each pointer the node has (but `base`) must be a pointer of its concept; its target, if any, must be of
  one of the pointer's targets; per target, the count must be within its bounds.
* **Sets.** Each set the node has must be a set of its concept, an aspect, or one of the node's crosscuts; its members
  must be of the set's targets, within the bounds per target.
* **Children.** Each child must be of one of the targets, within the bounds per target. The bounds on all children
  together are not checked, as `checkNode` does not check them; neither are those on all members of a set.
* **Attributes.** Each attribute the node has must be an attribute of its concept. A read-only one must not have a
  value of the node's own (unless the node is in the META). Its value must be valid: in the enum when there is one;
  else by type: a boolean, a string (matching the regular expression when there is one, anywhere in it, as
  JavaScript's `test`), an asset (a string), an integer (`parseInt` and `parseFloat` give the same number, within
  `min` and `max`), a float (`parseFloat` gives a number, within `min` and `max`).

A bound of -1 means none, as WebGME writes it (WebGME also turns 0 into -1).

Numbers are read as JavaScript's `parseInt` and `parseFloat` read text, from the text JavaScript writes for a value
(`String(v)`), and compared as exact decimals. JavaScript compares doubles: the two differ only for text with more
digits than a double holds.

Regular expressions are read and matched by `WebGMELean.Regex` for the part of JavaScript's syntax it covers; a value
under a regular expression outside it is reported as `regexpNotCovered`, not as valid or invalid.

The root and library roots are not checked, as in `checkNode`.

Only Lean's core library is used.
-/


namespace WebGMELean.Metamodel

/-- A value as WebGME stores it. `text` is what JavaScript's `String(v)` writes for it. -/
inductive JsVal where
  | str (s : String)
  | num (text : String)
  | bool (b : Bool)
  | other (text : String)
  deriving DecidableEq, Repr

def JsVal.text : JsVal → String
  | .str s => s
  | .num t => t
  | .bool b => if b then "true" else "false"
  | .other t => t

/-! ## Numbers as JavaScript reads them -/

/-- An exact decimal: `m * 10 ^ e`. -/
structure Dec where
  m : Int
  e : Int
  deriving DecidableEq, Repr

/-- A number `parseFloat` can give: a decimal or an infinity. -/
inductive Num where
  | fin (d : Dec)
  | posInf
  | negInf
  deriving DecidableEq, Repr

/-- `a ≤ b`, exactly. -/
def Dec.le (a b : Dec) : Bool :=
  let k := min a.e b.e
  decide (a.m * (10 : Int) ^ (a.e - k).toNat ≤ b.m * (10 : Int) ^ (b.e - k).toNat)

def Dec.eq (a b : Dec) : Bool := a.le b && b.le a

def Num.le : Num → Num → Bool
  | .negInf, _ => true
  | _, .posInf => true
  | .posInf, _ => false
  | _, .negInf => false
  | .fin a, .fin b => a.le b

/-- JavaScript's white space and line terminators, which `parseInt` and `parseFloat` skip at the start. -/
def isJsSpace (c : Char) : Bool :=
  [9, 10, 11, 12, 13, 32, 160, 5760, 8232, 8233, 8239, 8287, 12288, 65279].contains c.toNat ||
    (8192 ≤ c.toNat && c.toNat ≤ 8202)

def digitOf (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat) else none

def hexOf (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- The longest prefix of digits (by `dig`), as their values, and the rest. -/
def takeDigits (dig : Char → Option Nat) : List Char → List Nat × List Char
  | [] => ([], [])
  | c :: cs => match dig c with
    | some d => let (ds, rest) := takeDigits dig cs; (d :: ds, rest)
    | none => ([], c :: cs)

def valueOf (base : Nat) (ds : List Nat) : Nat := ds.foldl (fun acc d => acc * base + d) 0

/-- A sign at the start: -1 or 1, and the rest. -/
def takeSign : List Char → Int × List Char
  | '-' :: cs => (-1, cs)
  | '+' :: cs => (1, cs)
  | cs => (1, cs)

/-- JavaScript's `parseInt(s)` (no radix): `none` for `NaN`. -/
def parseIntJS (s : String) : Option Int :=
  let (sign, cs) := takeSign (s.toList.dropWhile isJsSpace)
  match cs with
  | '0' :: x :: rest =>
    if x == 'x' || x == 'X' then
      match takeDigits hexOf rest with
      | ([], _) => none
      | (ds, _) => some (sign * valueOf 16 ds)
    else match takeDigits digitOf cs with
      | ([], _) => none
      | (ds, _) => some (sign * valueOf 10 ds)
  | _ => match takeDigits digitOf cs with
    | ([], _) => none
    | (ds, _) => some (sign * valueOf 10 ds)

/-- The exponent part `e12`, `E-3`, if a whole one is there. -/
def takeExponent : List Char → Int
  | c :: cs =>
    if c == 'e' || c == 'E' then
      let (sign, rest) := takeSign cs
      match takeDigits digitOf rest with
      | ([], _) => 0
      | (ds, _) => sign * valueOf 10 ds
    else 0
  | [] => 0

/-- JavaScript's `parseFloat(s)`: `none` for `NaN`. A decimal too large for a double is an infinity, one too small
is 0, as JavaScript rounds them. -/
def parseFloatJS (s : String) : Option Num :=
  let (sign, cs) := takeSign (s.toList.dropWhile isJsSpace)
  if cs.take 8 == "Infinity".toList then some (if sign < 0 then .negInf else .posInf)
  else
    let (whole, afterWhole) := takeDigits digitOf cs
    let (frac, afterFrac) := match afterWhole with
      | '.' :: rest => takeDigits digitOf rest
      | rest => ([], rest)
    if whole.isEmpty && frac.isEmpty then none
    else
      let m := valueOf 10 (whole ++ frac)
      let e := takeExponent afterFrac - frac.length
      -- The place of the first digit: past 309 a double is infinite, below -324 it is 0.
      let place := e + (toString m).length
      if m == 0 || place < -324 then some (.fin ⟨0, 0⟩)
      else if place > 309 then some (if sign < 0 then .negInf else .posInf)
      else some (.fin ⟨sign * m, e⟩)

/-! ## The META -/

/-- One target of a rule: its concept (`none` when WebGME names a node that is not in the META), and its bounds as
WebGME gives them (`minItems`, `maxItems`; -1 for none). -/
structure Item where
  target : Option Nat
  min : Int
  max : Int
  deriving DecidableEq, Repr

/-- A pointer or set of a concept: its targets, and the rule's own `max` (`none` when it has none). -/
structure Rel where
  items : List Item
  max : Option Int
  deriving DecidableEq, Repr

/-- An attribute's descriptor. `min`, `max` are numbers as JavaScript writes them. -/
structure AttrMeta where
  type : String
  enum : Option (List JsVal)
  min : Option String
  max : Option String
  regexp : Option String
  readonly : Bool
  deriving DecidableEq, Repr

/-- What WebGME's core reports for one concept, and its base and mixins. A base that is not in the META is a concept
here too, with no rules. -/
structure Decl where
  name : String
  base : Option Nat
  mixins : List Nat
  children : List Item
  rels : List (String × Rel)
  attrs : List (String × AttrMeta)
  aspects : List String
  deriving Repr

/-- A node of the checked part, as WebGME reports it. A pointer with no target is `none`. -/
structure MNode where
  concept : Nat
  /-- The root or a library root: not checked. -/
  skip : Bool
  isMeta : Bool
  kids : List Nat
  ptrs : List (String × Option Nat)
  sets : List (String × List Nat)
  attrs : List (String × JsVal)
  /-- The attributes with a value of the node's own. -/
  own : List String
  /-- The crosscuts of the node (registry `CrossCuts`), which may be sets of it. -/
  crossCuts : List String
  deriving Repr

/-- A META: the concepts, and how many steps are enough to walk from one to all it is (at least the number of base
and mixin entries plus one; too few is reported as `tooDeep`). -/
structure Meta where
  decl : Nat → Option Decl
  fuel : Nat

/-- Where a node was found wrong. -/
inductive Place where
  | pointer (name : String)
  | set (name : String)
  | children
  deriving DecidableEq, Repr

inductive Violation where
  /-- A node of a concept the META does not have. -/
  | unknownConcept
  /-- Bases and mixins that `fuel` steps do not get through. -/
  | tooDeep
  /-- A pointer that is not a pointer of the concept. -/
  | illegalPointer (name : String)
  /-- A set that is not a set, an aspect or a crosscut of the node. -/
  | illegalSet (name : String)
  /-- A target, member or child of no concept the rule allows. -/
  | illegalNode (place : Place) (node : Nat)
  /-- A target, member or child whose concept is not known (it is outside what was read). -/
  | unknownNode (place : Place) (node : Nat)
  /-- Fewer nodes of the `item`-th target than its lower bound (`want`); `found` were found. -/
  | fewer (place : Place) (item : Nat) (want : Int) (found : Nat)
  /-- More nodes of the `item`-th target than its upper bound. -/
  | more (place : Place) (item : Nat) (want : Int) (found : Nat)
  | illegalAttribute (name : String)
  /-- A read-only attribute with a value of the node's own. -/
  | readOnly (name : String)
  | invalidValue (name : String)
  /-- A string under a regular expression that `WebGMELean.Regex` does not cover. -/
  | regexpNotCovered (name : String)
  deriving DecidableEq, Repr

/-- The concepts `c` is, each once: depth first, the concept, its base, then its mixins (`isTypeOf`). `none` if
`fuel` steps do not get through. -/
def walk (decl : Nat → Option Decl) : Nat → List Nat → List Nat → Option (List Nat)
  | _, [], found => some found
  | 0, _ :: _, _ => none
  | fuel + 1, c :: stack, found =>
    if found.contains c then walk decl fuel stack found
    else match decl c with
      | none => walk decl fuel stack (c :: found)
      | some d => walk decl fuel (d.base.toList ++ d.mixins ++ stack) (c :: found)

def isA (M : Meta) (t want : Nat) : Option Bool :=
  (walk M.decl M.fuel [t] []).map (·.contains want)

/-- Checks nodes `ks` against the targets `items`, as `checkNodeTypesAndCardinality`. `typeOf` gives the concept of a
node. -/
def checkItems (M : Meta) (typeOf : Nat → Option Nat) (place : Place) (ks : List Nat) (items : List Item) :
    List Violation :=
  let fits (k : Nat) (i : Item) : Option Bool := match typeOf k, i.target with
    | some t, some c => isA M t c
    | some _, none => some false
    | none, _ => none
  let kinds := ks.map fun k =>
    match typeOf k with
    | none => some (Violation.unknownNode place k)
    | some _ =>
      if items.any (fun i => fits k i == some true) then none
      else if items.any (fun i => fits k i == none) then some .tooDeep
      else some (.illegalNode place k)
  let counts := (items.zip (List.range items.length)).filterMap fun (i, n) =>
    let found := ks.countP fun k => fits k i == some true
    if i.min > -1 && i.min > found then some (Violation.fewer place n i.min found)
    else if i.max > -1 && i.max < found then some (.more place n i.max found)
    else none
  kinds.filterMap id ++ counts

/-- Whether `v` is a valid value under descriptor `a` (`isValidAttributeValueOf`); `none` for a regular expression
that `WebGMELean.Regex` does not cover. -/
def validValue (a : AttrMeta) (v : JsVal) : Option Bool :=
  let within (n : Num) : Bool :=
    (match a.min.bind parseFloatJS with
      | some lo => lo.le n
      | none => true) &&
    (match a.max.bind parseFloatJS with
      | some hi => n.le hi
      | none => true)
  match a.enum with
  | some vals => some (vals.contains v)
  | none =>
    if a.type == "boolean" then some (match v with | .bool _ => true | _ => false)
    else if a.type == "string" then
      match v with
      | .str s => match a.regexp with
        | some r => Regex.test r s
        | none => some true
      | _ => some false
    else if a.type == "asset" then some (match v with | .str _ => true | _ => false)
    else if a.type == "integer" then
      some (match parseIntJS v.text, parseFloatJS v.text with
        | some i, some (.fin d) => d.eq ⟨i, 0⟩ && within (.fin ⟨i, 0⟩)
        | _, _ => false)
    else if a.type == "float" then
      some (match parseFloatJS v.text with
        | some n => within n
        | none => false)
    else some false

def checkAttribute (d : Decl) (n : MNode) (name : String) (v : JsVal) : List Violation :=
  match d.attrs.lookup name with
  | none => [.illegalAttribute name]
  | some a =>
    if a.readonly && !n.isMeta then
      if n.own.contains name then [.readOnly name] else []
    else match validValue a v with
      | some true => []
      | some false => [.invalidValue name]
      | none => [.regexpNotCovered name]

/-- What `checkNode` reports for node `k`, in order: pointers, sets, children, attributes, each by name. `info` has the
nodes of the checked part, `typeOf` the concept of every node they lead to. -/
def violations (M : Meta) (info : Nat → Option MNode) (typeOf : Nat → Option Nat) (k : Nat) : List Violation :=
  match info k with
  | none => [.unknownConcept]
  | some n =>
    if n.skip then []
    else match M.decl n.concept with
      | none => [.unknownConcept]
      | some d =>
        let rel (name : String) : Option Rel := d.rels.lookup name
        let ptrs := n.ptrs.flatMap fun (name, target) =>
          match rel name with
          | some r => if r.max == some 1 then checkItems M typeOf (.pointer name) target.toList r.items
            else [.illegalPointer name]
          | none => [.illegalPointer name]
        let sets := n.sets.flatMap fun (name, members) =>
          match rel name with
          | some r =>
            if r.max != some 1 then checkItems M typeOf (.set name) members r.items
            else if d.aspects.contains name || n.crossCuts.contains name then [] else [.illegalSet name]
          | none => if d.aspects.contains name || n.crossCuts.contains name then [] else [.illegalSet name]
        ptrs ++ sets ++ checkItems M typeOf .children n.kids d.children ++
          n.attrs.flatMap fun (name, v) => checkAttribute d n name v

end WebGMELean.Metamodel
