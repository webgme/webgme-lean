import WebGMELean.Argument

/-!
# What a rule means

The rule language as data (`Term`, `Coll`, `Rule`), a raw model that answers questions in WebGME's own
terms (`Model`, `Meta`), and what it means for a rule to hold in it (`Holds`). This is the reference the
generated Lean is compared with (research/translation-check/plan.md, Task 1): a rule's generated
proposition must agree with `Holds` for its `Rule` (Task 2), and the generated model with the raw one
(Task 3).

First wave of forms: `forall`, `exists`, `where`, `and`, `or`, `not`, `implies`, `==`, `!=`, attributes,
pointers, `null`, `isSet`, `T`, `descendants(T)` and `supported`.

How values are read, as docs/lean-encoding.md documents them:

* An element is a node of the checked part of the project. Node ids are the numbers the generated model
  gives WebGME paths (a path's characters are the bytes of the number).
* `T` and `descendants(T)` hold the nodes whose concept is `T` or has `T` among its bases (not mixins).
* An unset attribute reads as the default of its type: `""`, `0`, `false`.
* A pointer has three states: a target, null (set, no target) and unset. `x->p == null` is true for
  null and unset alike: neither has a target. `isSet(x->p)` is true for a target and for null.
* Reading through a pointer (`x->p.a`, or comparing `x->p` with an element) sees the target only when it
  is in the checked part and of a type the META allows for `p`; otherwise there is no value, so `==` with
  a value is false and `!=` is true.
* Numbers are compared as WebGME's floating-point numbers are: an integer attribute as an integer, a
  float attribute as a `Float`, and an integer with a float by the integer's `Float` value.
* `supported(x, C, T)`: the links are the `C` elements below the scope whose `src` and `dst` both lead to
  elements of the checked part, the evidence is the `T` elements below the scope, and `x` is supported in
  the sense of `Argument.Supported`. With `R->p`, each `R` element below the scope also leads to the
  target of its pointer `p`, when that target is in the checked part.

Only Lean's core library is used.
-/

namespace WebGMELean.Rules

/-! ## The raw model -/

/-- A question about a node of the project. -/
inductive Query
  /-- The node's concept, then its bases in order. Empty for a node outside the checked part. -/
  | chain (n : Nat)
  /-- The node's children. -/
  | kids (n : Nat)
  /-- An attribute, by WebGME's name. `name` is an attribute too. -/
  | attr (n : Nat) (a : String)
  /-- A pointer, by WebGME's name. -/
  | ptr (n : Nat) (p : String)
  deriving DecidableEq, Repr

/-- An answer, or the value of a term. -/
inductive Val
  /-- An attribute or pointer that is not set. -/
  | unset
  /-- A pointer set to null, or a term with no value. -/
  | null
  | bool (b : Bool)
  | int (i : Int)
  | num (x : Float)
  | str (s : String)
  | node (n : Nat)
  | nodes (l : List Nat)
  | strs (l : List String)
  deriving Repr

/-- A model answers every question. Any other model, so any edit, is another such function. -/
abbrev Model := Query → Val

/-- What the metamodel says, by WebGME's names of concepts, attributes and pointers. -/
structure Meta where
  /-- `isA c t`: concept `c` is `t` or has it among its bases or mixins, as META rules read it. -/
  isA : String → String → Bool
  /-- The concepts a pointer of a concept may lead to. Empty: any. -/
  targets : String → String → List String
  /-- The value an unset attribute of a concept reads as. -/
  default : String → String → Val

namespace Val

def list : Val → List Nat
  | .nodes l => l
  | _ => []

def names : Val → List String
  | .strs l => l
  | _ => []

/-- Equality of values, as `==` reads it. -/
def same : Val → Val → Bool
  | .unset, .unset | .null, .null => true
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .num a, .num b => a == b
  | .int a, .num b => Float.ofInt a == b
  | .num a, .int b => a == Float.ofInt b
  | .str a, .str b => a == b
  | .node a, .node b => a == b
  | .nodes a, .nodes b => a == b
  | .strs a, .strs b => a == b
  | _, _ => false

end Val

variable (M : Meta) (m : Model)

/-- The node's concept, then its bases. -/
def chain (n : Nat) : List String := (m (.chain n)).names

/-- The node's concept. -/
def concept (n : Nat) : String := (chain m n).headD ""

/-- The node is in the checked part. -/
def inModel (n : Nat) : Bool := !(chain m n).isEmpty

/-- The node is an element of concept `t`: its concept or one of its bases. -/
def instOf (t : String) (n : Nat) : Bool := (chain m n).contains t

/-- The nodes below `n`, down to `depth` levels. -/
def below : Nat → Nat → List Nat
  | 0, _ => []
  | depth + 1, n =>
    let kids := (m (.kids n)).list
    kids ++ kids.flatMap (below depth)

/-- An attribute's value; unset reads as the default. -/
def attrOf (n : Nat) (a : String) : Val :=
  match m (.attr n a) with
  | .unset | .null => M.default (concept m n) a
  | v => v

/-- A pointer target that may be read: in the checked part and of a type the META allows. -/
def target (n : Nat) (p : String) : Val :=
  match m (.ptr n p) with
  | .node t =>
    let allowed := M.targets (concept m n) p
    if inModel m t && (allowed.isEmpty || allowed.any (M.isA (concept m t))) then .node t else .null
  | _ => .null

/-! ## The language -/

/-- Variables are numbered from the innermost quantifier out (de Bruijn); the scope is the last. -/
inductive Term
  | var (i : Nat)
  | lit (v : Val)
  | attr (t : Term) (a : String)
  | ptr (t : Term) (p : String)

inductive Coll
  /-- `T`, when `t` is the scope: the children of `t` that are elements of `T`. -/
  | children (concept : String) (t : Term)
  /-- `descendants(T)`, or `descendants(T, t)`. -/
  | descendants (concept : String) (t : Term)

inductive Rule
  | lit (b : Bool)
  /-- `s == t`; `s != t` is `not (eq s t)`. -/
  | eq (s t : Term)
  /-- `t->p == null`: the pointer has no target, being null or unset. Through a second pointer the
  generated Lean asks the `Option` instead, which is `eq (ptr (ptr t p) q) (lit .null)` here. -/
  | noTarget (t : Term) (p : String)
  /-- `isSet(t->p)`: set, to a target or to null. -/
  | isSet (t : Term) (p : String)
  | not (r : Rule)
  | and (r s : Rule)
  | or (r s : Rule)
  | implies (r s : Rule)
  /-- `forall x in c where w: b`. Without `where`, `w` is `lit true`. -/
  | all (c : Coll) (w b : Rule)
  /-- `exists x in c where w: b`. -/
  | any (c : Coll) (w b : Rule)
  /-- `supported(t, link, leaf)` over the elements below `scope`; with `some (R, p)`,
  `supported(t, link, leaf, R->p)`, where an `R` element stands for the target of its pointer `p`. -/
  | supported (t scope : Term) (link leaf : String) (ref : Option (String × String))

def evalT (env : List Nat) : Term → Val
  | .var i => match env[i]? with
    | some n => .node n
    | none => .null
  | .lit v => v
  | .attr t a => match evalT env t with
    | .node n => attrOf M m n a
    | _ => .null
  | .ptr t p => match evalT env t with
    | .node n => target M m n p
    | _ => .null

def evalC (depth : Nat) (env : List Nat) : Coll → List Nat
  | .children c t => match evalT M m env t with
    | .node n => (m (.kids n)).list.filter (instOf m c)
    | _ => []
  | .descendants c t => match evalT M m env t with
    | .node n => (below m depth n).filter (instOf m c)
    | _ => []

/-- The pointer is null or unset. -/
def noTarget (env : List Nat) (t : Term) (p : String) : Bool :=
  match evalT M m env t with
  | .node n => match m (.ptr n p) with
    | .node _ => false
    | _ => true
  | _ => true

/-- The pointer is set: to a target or to null. -/
def isSet (env : List Nat) (t : Term) (p : String) : Bool :=
  match evalT M m env t with
  | .node n => match m (.ptr n p) with
    | .node _ | .null => true
    | _ => false
  | _ => false

/-- An arrow from `s` to `t`, when both are nodes of the checked part. -/
def edge : Val → Val → Option (Nat × Nat)
  | .node s, .node t => if inModel m s && inModel m t then some (s, t) else none
  | _, _ => none

/-- One arrow per link, from its `src` to its `dst`. -/
def arrow (l : Nat) : Option (Nat × Nat) := edge m (m (.ptr l "src")) (m (.ptr l "dst"))

/-- The argument that `supported` reads: links of `link` and evidence of `leaf`, below `scope`, and
with a reference concept `R` and pointer `p`, an arrow from each `R` element to its target. -/
def argument (depth : Nat) (env : List Nat) (scope : Term) (link leaf : String)
    (ref : Option (String × String)) : Argument where
  arrows := (evalC M m depth env (.descendants link scope)).filterMap (arrow m) ++
    match ref with
    | some (r, p) => (evalC M m depth env (.descendants r scope)).filterMap fun n => edge m (.node n) (m (.ptr n p))
    | none => []
  evidence := evalC M m depth env (.descendants leaf scope)

/-- `x` is supported in `a`, when `x` is an element. -/
def SupportedAt (a : Argument) : Val → Prop
  | .node x => a.Supported x
  | _ => False

instance (a : Argument) : (v : Val) → Decidable (SupportedAt a v)
  | .node x => inferInstanceAs (Decidable (a.Supported x))
  | .unset | .null | .bool _ | .int _ | .num _ | .str _ | .nodes _ | .strs _ => isFalse id

/-- **What a rule means.** `depth` is how many levels `descendants` goes down; the environment holds the
values of the variables, innermost first, with the scope last. -/
def Holds (depth : Nat) : List Nat → Rule → Prop
  | _, .lit b => b = true
  | env, .eq s t => (evalT M m env s).same (evalT M m env t) = true
  | env, .noTarget t p => noTarget M m env t p = true
  | env, .isSet t p => isSet M m env t p = true
  | env, .not r => ¬ Holds depth env r
  | env, .and r s => Holds depth env r ∧ Holds depth env s
  | env, .or r s => Holds depth env r ∨ Holds depth env s
  | env, .implies r s => Holds depth env r → Holds depth env s
  | env, .all c w b => ∀ n ∈ evalC M m depth env c, Holds depth (n :: env) w → Holds depth (n :: env) b
  | env, .any c w b => ∃ n ∈ evalC M m depth env c, Holds depth (n :: env) w ∧ Holds depth (n :: env) b
  | env, .supported t s l e r => SupportedAt (argument M m depth env s l e r) (evalT M m env t)

/-- Whether a rule holds can be computed, so `decide` settles it for a given model. -/
def decHolds (depth : Nat) : (env : List Nat) → (r : Rule) → Decidable (Holds M m depth env r)
  | _, .lit b => inferInstanceAs (Decidable (b = true))
  | env, .eq s t => inferInstanceAs (Decidable ((evalT M m env s).same (evalT M m env t) = true))
  | env, .noTarget t p => inferInstanceAs (Decidable (noTarget M m env t p = true))
  | env, .isSet t p => inferInstanceAs (Decidable (isSet M m env t p = true))
  | env, .not r =>
    have := decHolds depth env r
    inferInstanceAs (Decidable (¬ Holds M m depth env r))
  | env, .and r s =>
    have := decHolds depth env r
    have := decHolds depth env s
    inferInstanceAs (Decidable (Holds M m depth env r ∧ Holds M m depth env s))
  | env, .or r s =>
    have := decHolds depth env r
    have := decHolds depth env s
    inferInstanceAs (Decidable (Holds M m depth env r ∨ Holds M m depth env s))
  | env, .implies r s =>
    have := decHolds depth env r
    have := decHolds depth env s
    inferInstanceAs (Decidable (Holds M m depth env r → Holds M m depth env s))
  | env, .all c w b =>
    have := fun n => decHolds depth (n :: env) w
    have := fun n => decHolds depth (n :: env) b
    inferInstanceAs (Decidable (∀ n ∈ evalC M m depth env c,
      Holds M m depth (n :: env) w → Holds M m depth (n :: env) b))
  | env, .any c w b =>
    have := fun n => decHolds depth (n :: env) w
    have := fun n => decHolds depth (n :: env) b
    inferInstanceAs (Decidable (∃ n ∈ evalC M m depth env c,
      Holds M m depth (n :: env) w ∧ Holds M m depth (n :: env) b))
  | env, .supported t s l e r =>
    inferInstanceAs (Decidable (SupportedAt (argument M m depth env s l e r) (evalT M m env t)))

instance (depth : Nat) (env : List Nat) (r : Rule) : Decidable (Holds M m depth env r) :=
  decHolds M m depth env r

/-! ## `where` is a filter

`forall x in c where w: b` holds exactly when `b` holds for the elements of `c` that meet `w`, and
`exists` likewise. The generated Lean filters the collection first; these say that is the same. -/

theorem all_where {depth env c w b} :
    Holds M m depth env (.all c w b) ↔
      ∀ n ∈ (evalC M m depth env c).filter (fun n => decide (Holds M m depth (n :: env) w)),
        Holds M m depth (n :: env) b := by
  simp [Holds]

theorem any_where {depth env c w b} :
    Holds M m depth env (.any c w b) ↔
      ∃ n ∈ (evalC M m depth env c).filter (fun n => decide (Holds M m depth (n :: env) w)),
        Holds M m depth (n :: env) b := by
  simp [Holds, and_assoc]

end WebGMELean.Rules

