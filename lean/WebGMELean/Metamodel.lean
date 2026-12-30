import WebGMELean.RulesFacts

/-!
# What the META requires of a model

The META of a WebGME project says, for each concept, which children its nodes may contain and how many, where its
pointers may point, and how many members its sets hold. This file says what that means for one node of a model:
`nodeOk` is a yes or no that the kernel computes. The META rules of a language's generated Lean (`_X_child_type`,
`_X_C_child_cardinality`, `_X_child_cardinality`, `_X_p_target`, `_X_s_member_cardinality`,
`_X_s_C_member_cardinality`) are checked against it, node by node: for every node of a checked model, CheckWithLean
proves that `nodeOk` gives the verdict the generated rules gave (docs/lean-encoding.md, "What the META rules mean"). So
the generator's META rules need not be trusted; this definition is what is trusted.

A concept is a number. `Decl` is what the language definition gives for one concept: its base and mixins, and the
children, pointers and sets listed for it. What a concept has from its bases and mixins is worked out here:

* **Children.** The concept, then its bases and mixins, breadth first, base before mixins: the first entry for a child
  concept is the one that counts. So are the first bounds on all children, the lower and the upper one separately.
* **Pointers and sets.** Along the bases only, from the topmost: the first entry for a name is the one that counts. A
  subtype that lists an inherited pointer again keeps the ancestor's entry, as the generated structure does (one field
  per name). WebGME joins the subtype's targets to the inherited ones instead; no seed language has a difference that a
  rule reads (docs/lean-encoding.md).

Sets are checked by the number of members, in all and per concept, not by the concepts their members may have.

A node of the model is a `RawNode` (`RulesFacts`): its concept is the first name of its chain, and `conceptOf` gives
that concept's number, which must carry the same name. A node the table does not have is outside the checked part: as
a child it is not allowed, as a target it is not known and passes, as a set member it is not counted for any concept.

Only Lean's core library is used.
-/

namespace WebGMELean.Metamodel

open WebGMELean.Rules

/-- How many: at least `min`, and at most `max` when there is one. -/
structure Bounds where
  min : Nat
  max : Option Nat
  deriving DecidableEq, Repr

def Bounds.allows (b : Bounds) (k : Nat) : Bool :=
  Nat.ble b.min k && match b.max with
    | some m => Nat.ble k m
    | none => true

/-- What the language definition lists for one concept. Concepts are numbers. -/
structure Decl where
  name : String
  base : Option Nat
  mixins : List Nat
  /-- Child concepts with their bounds. -/
  children : List (Nat × Bounds)
  /-- Bounds on all children together, either side may be missing. -/
  childMin : Option Nat
  childMax : Option Nat
  /-- Pointers by WebGME's name, with the concepts they may lead to (none listed: any). -/
  pointers : List (String × List Nat)
  /-- Sets by WebGME's name: bounds on all members, and per member concept. -/
  sets : List (String × Bounds × List (Nat × Bounds))
  deriving Repr

/-- A META: the declaration of each concept, and how many steps are enough to walk from a concept to all it is
(any number at least the count of concepts and mixin entries; too few makes every check fail). -/
structure Meta where
  decl : Nat → Option Decl
  fuel : Nat

/-- The concepts that `c` is, nearest first, each once: breadth first through bases, and with `mixins` also mixins.
`none` if `fuel` steps do not finish. -/
def walk (decl : Nat → Option Decl) (mixins : Bool) : Nat → List Nat → List Nat → Option (List Nat)
  | _, [], found => some found
  | 0, _ :: _, _ => none
  | fuel + 1, c :: queue, found =>
    if found.contains c then walk decl mixins fuel queue found
    else match decl c with
      | none => walk decl mixins fuel queue found
      | some d => walk decl mixins fuel (queue ++ d.base.toList ++ (if mixins then d.mixins else [])) (found ++ [c])

def related (M : Meta) (mixins : Bool) (c : Nat) : Option (List Nat) := walk M.decl mixins M.fuel [c] []

/-- `t` is `want`, or has it among its bases or mixins. -/
def isA (M : Meta) (t want : Nat) : Bool :=
  match related M true t with
  | some cs => cs.contains want
  | none => false

/-- The first entry for each key. -/
def firstOf {α β : Type} (key : α → β) [BEq β] : List β → List α → List α
  | _, [] => []
  | seen, x :: xs => if seen.contains (key x) then firstOf key seen xs else x :: firstOf key (key x :: seen) xs

def declsOf (M : Meta) (cs : List Nat) : List Decl := cs.filterMap M.decl

/-- The children a concept's nodes may hold, with bounds: the nearest entry per child concept. -/
def children (M : Meta) (c : Nat) : Option (List (Nat × Bounds)) :=
  (related M true c).map fun cs => firstOf (·.1) [] ((declsOf M cs).flatMap (·.children))

/-- The bounds on all children: the nearest lower and the nearest upper bound. -/
def childBounds (M : Meta) (c : Nat) : Option Bounds :=
  (related M true c).map fun cs =>
    let ds := declsOf M cs
    ⟨((ds.filterMap (·.childMin)).head?).getD 0, (ds.filterMap (·.childMax)).head?⟩

/-- A concept's pointers: per name, the entry of the topmost base that lists it. -/
def pointers (M : Meta) (c : Nat) : Option (List (String × List Nat)) :=
  (related M false c).map fun cs => firstOf (·.1) [] ((declsOf M cs.reverse).flatMap (·.pointers))

/-- A concept's sets: per name, the entry of the topmost base that lists it. -/
def sets (M : Meta) (c : Nat) : Option (List (String × Bounds × List (Nat × Bounds))) :=
  (related M false c).map fun cs => firstOf (·.1) [] ((declsOf M cs.reverse).flatMap (·.sets))

section
variable (M : Meta) (find : Nat → Option RawNode) (conceptOf : Nat → Option Nat)

/-- The concept of node `k`: `conceptOf k`, when the table has the node and the concept has the name of the node's
concept there. -/
def typeOf (k : Nat) : Option Nat :=
  match find k, conceptOf k with
  | some r, some c => match M.decl c with
    | some d => if r.chain.head? == some d.name then some c else none
    | none => none
  | _, _ => none

/-- How many of `ks` are nodes of concept `want` (or of one that is it). -/
def countOf (ks : List Nat) (want : Nat) : Nat :=
  ks.countP fun k => match typeOf M find conceptOf k with
    | some t => isA M t want
    | none => false

/-- What the META requires of node `n`: its concept is known; each child is in the table and of a concept that may be
contained; the children of each concept, and all children, are within their bounds; each pointer whose concept lists
targets, if it leads to a node of the table, leads to one of those; each set holds members within its bounds, in all
and per concept. -/
def nodeOk (n : Nat) : Bool :=
  match find n, typeOf M find conceptOf n with
  | some r, some c =>
    match children M c, childBounds M c, pointers M c, sets M c with
    | some ch, some total, some ps, some ss =>
      r.kids.all (fun k => match typeOf M find conceptOf k with
        | some t => ch.any fun e => isA M t e.1
        | none => false) &&
      ch.all (fun e => e.2.allows (countOf M find conceptOf r.kids e.1)) &&
      total.allows r.kids.length &&
      ps.all (fun e => e.2.isEmpty || match r.ptrs.lookup e.1 with
        | some (.node t) => match typeOf M find conceptOf t with
          | some ty => e.2.any (isA M ty)
          | none => (find t).isNone
        | _ => true) &&
      ss.all (fun e =>
        let ms := (r.sets.lookup e.1).getD []
        e.2.1.allows ms.length && e.2.2.all fun m => m.2.allows (countOf M find conceptOf ms m.1))
    | _, _, _, _ => false
  | _, _ => false

end

end WebGMELean.Metamodel
