import WebGMELean.Argument
import WebGMELean.Runs
import WebGMELean.Text

/-!
# What a rule means

The rule language as data (`Term`, `Coll`, `Rule`), a raw model that answers questions in WebGME's own
terms (`Model`, `Meta`), and what it means for a rule to hold in it (`Holds`). This is the reference the
generated Lean is compared with (research/translation-check/plan.md, Task 1): a rule's generated
proposition must agree with `Holds` for its `Rule` (Task 2), and the generated model with the raw one
(Task 3).

Forms: `forall`, `exists`, `one`, `where`, `and`, `or`, `not`, `implies`, `==`, `!=`, `<`, `<=`, attributes,
pointers, `.parent`, `null`, `isSet`, `in` a set, `in` children or siblings, `T`, `descendants(T)`, `all`/`any` over
children, siblings or `csvToStrings(...)`, `isInt`, `stringToInt`, `unique`, `supported`, and `always`, `never` and
`eventually` over the runs a theory declares.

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
* `supported(x, C, T)`: the links are the `C` elements below the scope whose `src` leads to an element of
  the checked part; a link whose `dst` is null, unset or outside leads nowhere, and what it starts from is
  not supported. The evidence is the `T` elements below the scope. With `R->p`, each `R` element below
  the scope also leads to the target of its pointer `p`, or nowhere. See `Links.Supported`.
* `unique(c, a)`: no two distinct elements of `c` have the same value of `a`.
* A variable holds a value: an element (`.node n`), or a text when it ranges over `csvToStrings(...)` (`.str s`).
* `x.parent` is the element of the checked part that lists `x` among its children; the checked part itself has none.
  `x.children` are all its children, of any concept; `x.siblings` the other children of its parent.
* `csvToStrings`, `isInt` and `stringToInt` are the functions of `Text.lean`, which the generated Lean calls too.
* `<` and `<=` order numbers as `==` compares them (`Val.lt`, `Val.le`); anything else is not less.
* `one x in c where w: b`: exactly one element of `c` meets `w` and `b`.
* `x in y[S]`: `x` is among the members of set `S` of `y`, as WebGME lists them.
* `always P`, `never P`, `eventually P` over discrete runs (`RunsDecl`): the starts are the start elements below
  the scope, a step is a step element below the scope whose `src` and `dst` both lead to elements of the checked
  part, and it is forced when the theory's attribute reads as the theory's value. `P` is asked of the states
  that are elements of the state concept below the scope: `always P` holds when every such state a run reaches
  meets `P`, `eventually P` when every run comes to such a state that meets it. Which runs count is in
  `Runs.lean`. `never P` is `always (not P)`.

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
  /-- The members of a set, by WebGME's name. -/
  | set (n : Nat) (s : String)
  /-- The node's parent: the node of the checked part that holds it among its children; `.null` for the checked part
  itself and for a node outside it. -/
  | parent (n : Nat)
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
  deriving DecidableEq, Repr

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

/-- Order of numbers, as `<` reads it: integers as integers, decimals as `Float`s, an integer with a decimal by the
integer's `Float` value. Anything else is not less. -/
def lt : Val → Val → Bool
  | .int a, .int b => decide (a < b)
  | .num a, .num b => decide (a < b)
  | .int a, .num b => decide (Float.ofInt a < b)
  | .num a, .int b => decide (a < Float.ofInt b)
  | _, _ => false

/-- `<=`, read the same way. -/
def le : Val → Val → Bool
  | .int a, .int b => decide (a ≤ b)
  | .num a, .num b => decide (a ≤ b)
  | .int a, .num b => decide (Float.ofInt a ≤ b)
  | .num a, .int b => decide (a ≤ Float.ofInt b)
  | _, _ => false

end Val

/-! ## Support between nodes

`supported` reads the model as links "x is supported by y". A link's end may lead nowhere: its pointer
is null or unset, or its target lies outside the checked part. Such a link supports nothing, so what it
starts from is not supported (docs/lean-encoding.md, "Support"). `Argument` from the library numbers
its items instead; `supported_renumber` says that numbering the nodes one to one, with a number no node
has for "nowhere", keeps what is supported. -/

/-- Links between nodes; `none` is an end that leads nowhere. -/
structure Links where
  arrows : List (Nat × Option Nat)
  evidence : List Nat

namespace Links

variable (a : Links)

/-- x is evidence, or something is given in its support. -/
def Developed (x : Nat) : Prop := x ∈ a.evidence ∨ ∃ y, (x, y) ∈ a.arrows

/-- x is developed, no link from it leads nowhere, and everything given in its support is supported. -/
inductive Supported : Nat → Prop where
  | intro {x : Nat} : a.Developed x → (x, none) ∉ a.arrows → (∀ z, (x, some z) ∈ a.arrows → Supported z) →
      Supported x

/-- Every node the links mention. -/
def nodes : List Nat := a.evidence ++ a.arrows.flatMap fun e => e.1 :: e.2.toList

/-- A link between numbers: `f` of its ends, `k` for an end that leads nowhere. -/
def step (f : Nat → Nat) (k : Nat) (e : Nat × Option Nat) : Nat × Nat := (f e.1, (e.2.map f).getD k)

/-- The same links between the numbers `f x`, with `k` for an end that leads nowhere. -/
def renumber (f : Nat → Nat) (k : Nat) : Argument where
  arrows := a.arrows.map (step f k)
  evidence := a.evidence.map f

theorem source_mem {x : Nat} {y : Option Nat} (h : (x, y) ∈ a.arrows) : x ∈ a.nodes := by
  simp only [nodes, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨(x, y), h, List.mem_cons_self⟩

theorem end_mem {x z : Nat} (h : (x, some z) ∈ a.arrows) : z ∈ a.nodes := by
  simp only [nodes, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨(x, some z), h, by simp⟩

theorem evidence_mem {x : Nat} (h : x ∈ a.evidence) : x ∈ a.nodes := by
  simp only [nodes, List.mem_append]
  exact Or.inl h

/-- **Renumbering keeps support**, when the numbers of the nodes that matter (`ok`) are distinct and none
is `k`. -/
theorem supported_renumber (f : Nat → Nat) (k : Nat) (ok : Nat → Prop)
    (sub : ∀ n ∈ a.nodes, ok n) (inj : ∀ x y, ok x → ok y → f x = f y → x = y)
    (fresh : ∀ x, ok x → f x ≠ k) {x : Nat} (hx : ok x) :
    a.Supported x ↔ (a.renumber f k).Supported (f x) := by
  have nowhere : ¬ (a.renumber f k).Supported k := by
    intro h
    cases h with
    | intro dev _ =>
      rcases dev with e | ⟨w, e⟩
      · simp only [renumber, step, List.mem_map] at e
        obtain ⟨n, hn, fn⟩ := e
        exact fresh n (sub n (a.evidence_mem hn)) fn
      · simp only [renumber, step, List.mem_map] at e
        obtain ⟨⟨s, t⟩, hs, fs⟩ := e
        simp only [Prod.mk.injEq] at fs
        exact fresh s (sub s (a.source_mem hs)) fs.1
  constructor
  · intro h
    induction h with
    | @intro x dev none_not _ ih =>
      refine Argument.Supported.intro ?_ ?_
      · rcases dev with e | ⟨y, e⟩
        · exact Or.inl (List.mem_map_of_mem e)
        · exact Or.inr ⟨(y.map f).getD k, List.mem_map_of_mem (f := step f k) e⟩
      · intro w hw
        simp only [renumber, step, List.mem_map] at hw
        obtain ⟨⟨s, t⟩, hs, fs⟩ := hw
        simp only [Prod.mk.injEq] at fs
        have okx : ok x := by
          rcases dev with e | ⟨y, e⟩
          · exact sub x (a.evidence_mem e)
          · exact sub x (a.source_mem e)
        have sx : s = x := inj s x (sub s (a.source_mem hs)) okx fs.1
        subst sx
        cases t with
        | none => exact absurd hs none_not
        | some z =>
          simp only [Option.map_some, Option.getD_some] at fs
          rw [← fs.2]
          exact ih z hs (sub z (a.end_mem hs))
  · intro h
    suffices key : ∀ u, (a.renumber f k).Supported u → ∀ x, ok x → f x = u → a.Supported x from
      key _ h x hx rfl
    intro u hu
    induction hu with
    | @intro u dev below ih =>
      intro x okx fx
      subst fx
      refine Supported.intro ?_ ?_ ?_
      · rcases dev with e | ⟨w, e⟩
        · simp only [renumber, step, List.mem_map] at e
          obtain ⟨n, hn, fn⟩ := e
          rw [inj n x (sub n (a.evidence_mem hn)) okx fn] at hn
          exact Or.inl hn
        · simp only [renumber, step, List.mem_map] at e
          obtain ⟨⟨s, t⟩, hs, fs⟩ := e
          simp only [Prod.mk.injEq] at fs
          rw [inj s x (sub s (a.source_mem hs)) okx fs.1] at hs
          exact Or.inr ⟨t, hs⟩
      · intro hn
        have := below k (List.mem_map_of_mem (f := step f k) hn)
        exact nowhere this
      · intro z hz
        exact ih (f z) (List.mem_map_of_mem (f := step f k) hz) z
          (sub z (a.end_mem hz)) rfl

/-- A bound on a list of numbers. -/
def bound : List Nat → Nat
  | [] => 0
  | n :: rest => max n (bound rest)

theorem le_bound {n : Nat} : ∀ {l : List Nat}, n ∈ l → n ≤ bound l
  | _ :: _, .head _ => Nat.le_max_left _ _
  | _ :: _, .tail _ h => Nat.le_trans (le_bound h) (Nat.le_max_right _ _)

/-- Support between nodes can be computed: number every node by itself, and "nowhere" by a number above
them all. -/
instance (x : Nat) : Decidable (a.Supported x) :=
  let top := bound (x :: a.nodes)
  decidable_of_iff ((a.renumber id (top + 1)).Supported x)
    (a.supported_renumber id (top + 1) (fun n => n ≤ top)
      (fun _ h => le_bound (List.mem_cons_of_mem _ h)) (fun _ _ _ _ e => e)
      (fun _ h e => by simp only [id] at e; omega) (le_bound List.mem_cons_self)).symm

end Links

variable (M : Meta) (m : Model)

/-- The node's concept, then its bases. -/
def chain (n : Nat) : List String := (m (.chain n)).names

/-- The node's concept. -/
def concept (n : Nat) : String := (chain m n).headD ""

/-- The node is in the checked part. -/
def inModel (n : Nat) : Bool := !(chain m n).isEmpty

/-- The node is an element of concept `t`: its concept or one of its bases. -/
def instOf (t : String) (n : Nat) : Bool := (chain m n).contains t

/-- The nodes below `n`, down to `depth` levels, each parent before its children (the order does not change what a
rule means; it is the generated model's order, so the two can be compared as lists). -/
def below : Nat → Nat → List Nat
  | 0, _ => []
  | depth + 1, n => (m (.kids n)).list.flatMap fun k => k :: below depth k

/-- The members of set `s` of node `n`. -/
def members (n : Nat) (s : String) : List Nat := (m (.set n s)).list

/-- The node's parent, as a value: `.node p`, or `.null` when it has none in the checked part. -/
def parentVal (n : Nat) : Val :=
  match m (.parent n) with
  | .node p => .node p
  | _ => .null

/-- The other children of the node's parent; none for a node without a parent in the checked part. -/
def siblingsOf (n : Nat) : List Nat :=
  match m (.parent n) with
  | .node p => (m (.kids p)).list.filter (· != n)
  | _ => []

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

/-- The runs that a language's theory declares (docs/always.md). -/
structure RunsDecl where
  /-- The concept of the elements a run starts at. -/
  start : String
  /-- The concept of a step, with pointers `src` and `dst`. -/
  step : String
  /-- The concept of the states a rule asks about. -/
  state : String
  /-- A step is forced when this attribute reads as this value. -/
  forced : Option (String × Val)
  progress : Runs.Progress
  loops : Runs.Loops
  deriving DecidableEq

/-- Variables are numbered from the innermost quantifier out (de Bruijn); the scope is the last. A variable holds an
element (`.node n`) or, over a list of texts, a text (`.str s`). -/
inductive Term
  | var (i : Nat)
  | lit (v : Val)
  | attr (t : Term) (a : String)
  | ptr (t : Term) (p : String)
  /-- `t.parent`. -/
  | parent (t : Term)
  /-- `isInt(t)`: the text is a whole number (`Text.isInt`). -/
  | isInt (t : Term)
  /-- `stringToInt(t)`: the whole number the text is, 0 when it is none (`Text.stringToInt`). -/
  | toInt (t : Term)
  deriving DecidableEq

inductive Coll
  /-- `T`, when `t` is the scope: the children of `t` that are elements of `T`. -/
  | children (concept : String) (t : Term)
  /-- `descendants(T)`, or `descendants(T, t)`. -/
  | descendants (concept : String) (t : Term)
  /-- `t.children`: all children of `t`, of any concept. -/
  | kids (t : Term)
  /-- `t.siblings`: the other children of `t`'s parent. -/
  | siblings (t : Term)
  deriving DecidableEq

/-- A list of texts that a rule ranges over with `all` and `any`. -/
inductive Texts
  /-- `csvToStrings(t)` (`Text.csvToStrings`). -/
  | csv (t : Term)
  deriving DecidableEq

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
  /-- `one x in c where w: b`: exactly one element of `c` meets `w` and `b`. -/
  | one (c : Coll) (w b : Rule)
  /-- `t in s[set]`: `t` is a member of set `set` of `s`. -/
  | inSet (t s : Term) (set : String)
  /-- `s < t`; `s > t` is `lt t s`. -/
  | lt (s t : Term)
  /-- `s <= t`; `s >= t` is `le t s`. -/
  | le (s t : Term)
  /-- `t in c`, for `c` the children or siblings of an element. -/
  | inColl (t : Term) (c : Coll)
  /-- `all(x in c, b)` over a list of texts; `b` reads the text as variable 0. -/
  | allText (c : Texts) (b : Rule)
  /-- `any(x in c, b)` over a list of texts. -/
  | anyText (c : Texts) (b : Rule)
  /-- `supported(t, link, leaf)` over the elements below `scope`; with `some (R, p)`,
  `supported(t, link, leaf, R->p)`, where an `R` element stands for the target of its pointer `p`. -/
  | supported (t scope : Term) (link leaf : String) (ref : Option (String × String))
  /-- `unique(c, a)`: no two distinct elements of `c` have the same value of attribute `a`. -/
  | unique (c : Coll) (a : String)
  /-- `always b` over the runs `d` of the elements below `scope`; `b` reads the state as variable 0. -/
  | always (d : RunsDecl) (scope : Term) (b : Rule)
  /-- `eventually b` over the runs `d` of the elements below `scope`; `b` reads the state as variable 0. -/
  | eventually (d : RunsDecl) (scope : Term) (b : Rule)
  deriving DecidableEq

def evalT (env : List Val) : Term → Val
  | .var i => env[i]?.getD .null
  | .lit v => v
  | .attr t a => match evalT env t with
    | .node n => attrOf M m n a
    | _ => .null
  | .ptr t p => match evalT env t with
    | .node n => target M m n p
    | _ => .null
  | .parent t => match evalT env t with
    | .node n => parentVal m n
    | _ => .null
  | .isInt t => match evalT env t with
    | .str s => .bool (Text.isInt s)
    | _ => .bool false
  | .toInt t => match evalT env t with
    | .str s => .int (Text.stringToInt s)
    | _ => .int 0

def evalC (depth : Nat) (env : List Val) : Coll → List Nat
  | .children c t => match evalT M m env t with
    | .node n => (m (.kids n)).list.filter (instOf m c)
    | _ => []
  | .descendants c t => match evalT M m env t with
    | .node n => (below m depth n).filter (instOf m c)
    | _ => []
  | .kids t => match evalT M m env t with
    | .node n => (m (.kids n)).list
    | _ => []
  | .siblings t => match evalT M m env t with
    | .node n => siblingsOf m n
    | _ => []

def evalS (env : List Val) : Texts → List String
  | .csv t => match evalT M m env t with
    | .str s => Text.csvToStrings s
    | _ => []

/-- `t` is one of the nodes of `c`. -/
def inColl (depth : Nat) (env : List Val) (t : Term) (c : Coll) : Bool :=
  match evalT M m env t with
  | .node x => (evalC M m depth env c).contains x
  | _ => false

/-- The pointer of node `n` has a target, in the checked part or not. -/
def hasTarget (n : Nat) (p : String) : Bool :=
  match m (.ptr n p) with
  | .node _ => true
  | _ => false

/-- The pointer of node `n` is set: to a target or to null. -/
def setPtr (n : Nat) (p : String) : Bool :=
  match m (.ptr n p) with
  | .node _ | .null => true
  | _ => false

/-- The pointer is null or unset. -/
def noTarget (env : List Val) (t : Term) (p : String) : Bool :=
  match evalT M m env t with
  | .node n => !hasTarget m n p
  | _ => true

/-- The pointer is set: to a target or to null. -/
def isSet (env : List Val) (t : Term) (p : String) : Bool :=
  match evalT M m env t with
  | .node n => setPtr m n p
  | _ => false

/-- `t` is a member of set `set` of `s`. -/
def inSet (env : List Val) (t s : Term) (set : String) : Bool :=
  match evalT M m env t, evalT M m env s with
  | .node x, .node n => (members m n set).contains x
  | _, _ => false

/-- Where a pointer leads, as the end of a link: a node of the checked part, or nowhere. -/
def endOf : Val → Option Nat
  | .node t => if inModel m t then some t else none
  | _ => none

/-- A link from its `src` to its `dst`; none when it starts nowhere in the checked part. -/
def linkArrow (l : Nat) : Option (Nat × Option Nat) :=
  (endOf m (m (.ptr l "src"))).map fun s => (s, endOf m (m (.ptr l "dst")))

/-- The links that `supported` reads: one per `link` element below `scope`, evidence the `leaf` elements
below it, and with a reference concept `R` and pointer `p`, one from each `R` element to its target. -/
def argument (depth : Nat) (env : List Val) (scope : Term) (link leaf : String)
    (ref : Option (String × String)) : Links where
  arrows := (evalC M m depth env (.descendants link scope)).filterMap (linkArrow m) ++
    match ref with
    | some (r, p) => (evalC M m depth env (.descendants r scope)).map fun n => (n, endOf m (m (.ptr n p)))
    | none => []
  evidence := evalC M m depth env (.descendants leaf scope)

/-- A step from its `src` to its `dst`; none when either leads nowhere in the checked part. -/
def runArrow (l : Nat) : Option (Nat × Nat) :=
  match endOf m (m (.ptr l "src")), endOf m (m (.ptr l "dst")) with
  | some s, some t => some (s, t)
  | _, _ => none

/-- The step `l` is forced. -/
def isForced (d : RunsDecl) (l : Nat) : Bool :=
  match d.forced with
  | some (a, v) => (attrOf M m l a).same v
  | none => false

/-- The steps of the runs `d` below `scope`. -/
def runGraph (depth : Nat) (env : List Val) (d : RunsDecl) (scope : Term) : Runs.Graph where
  steps := (evalC M m depth env (.descendants d.step scope)).filterMap (runArrow m)
  forced := ((evalC M m depth env (.descendants d.step scope)).filter (isForced M m d)).filterMap (runArrow m)

/-- Where the runs `d` below `scope` start. -/
def runStarts (depth : Nat) (env : List Val) (d : RunsDecl) (scope : Term) : List Nat :=
  evalC M m depth env (.descendants d.start scope)

/-- The states a rule about the runs `d` below `scope` asks about. -/
def runStates (depth : Nat) (env : List Val) (d : RunsDecl) (scope : Term) : List Nat :=
  evalC M m depth env (.descendants d.state scope)

/-- `x` is supported in `a`, when `x` is an element. -/
def SupportedAt (a : Links) : Val → Prop
  | .node x => a.Supported x
  | _ => False

instance (a : Links) : (v : Val) → Decidable (SupportedAt a v)
  | .node x => inferInstanceAs (Decidable (a.Supported x))
  | .unset | .null | .bool _ | .int _ | .num _ | .str _ | .nodes _ | .strs _ => isFalse id

/-- No two distinct elements of a list have the same value. -/
def Distinct (l : List Nat) (value : Nat → Val) : Prop :=
  ∀ x ∈ l, ∀ y ∈ l, x ≠ y → (value x).same (value y) = false

instance (l : List Nat) (value : Nat → Val) : Decidable (Distinct l value) :=
  inferInstanceAs (Decidable (∀ x ∈ l, ∀ y ∈ l, x ≠ y → (value x).same (value y) = false))

/-- **What a rule means.** `depth` is how many levels `descendants` goes down; the environment holds the
values of the variables, innermost first, with the scope last. -/
def Holds (depth : Nat) : List Val → Rule → Prop
  | _, .lit b => b = true
  | env, .eq s t => (evalT M m env s).same (evalT M m env t) = true
  | env, .noTarget t p => noTarget M m env t p = true
  | env, .isSet t p => isSet M m env t p = true
  | env, .not r => ¬ Holds depth env r
  | env, .and r s => Holds depth env r ∧ Holds depth env s
  | env, .or r s => Holds depth env r ∨ Holds depth env s
  | env, .implies r s => Holds depth env r → Holds depth env s
  | env, .all c w b => ∀ n ∈ evalC M m depth env c, Holds depth (.node n :: env) w → Holds depth (.node n :: env) b
  | env, .any c w b => ∃ n ∈ evalC M m depth env c, Holds depth (.node n :: env) w ∧ Holds depth (.node n :: env) b
  | env, .one c w b => ∃ n ∈ evalC M m depth env c, (Holds depth (.node n :: env) w ∧ Holds depth (.node n :: env) b) ∧
      ∀ k ∈ evalC M m depth env c, Holds depth (.node k :: env) w → Holds depth (.node k :: env) b → k = n
  | env, .inSet t s set => inSet M m env t s set = true
  | env, .lt s t => (evalT M m env s).lt (evalT M m env t) = true
  | env, .le s t => (evalT M m env s).le (evalT M m env t) = true
  | env, .inColl t c => inColl M m depth env t c = true
  | env, .allText c b => ∀ s ∈ evalS M m env c, Holds depth (.str s :: env) b
  | env, .anyText c b => ∃ s ∈ evalS M m env c, Holds depth (.str s :: env) b
  | env, .supported t s l e r => SupportedAt (argument M m depth env s l e r) (evalT M m env t)
  | env, .unique c a => Distinct (evalC M m depth env c) (fun n => attrOf M m n a)
  | env, .always d s b => Runs.Always (runGraph M m depth env d s) (runStarts M m depth env d s) d.progress d.loops
      fun k => k ∈ runStates M m depth env d s → Holds depth (.node k :: env) b
  | env, .eventually d s b => Runs.Eventually (runGraph M m depth env d s) (runStarts M m depth env d s) d.progress d.loops
      fun k => k ∈ runStates M m depth env d s ∧ Holds depth (.node k :: env) b

/-- Whether a rule holds can be computed, so `decide` settles it for a given model. -/
def decHolds (depth : Nat) : (env : List Val) → (r : Rule) → Decidable (Holds M m depth env r)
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
    have := fun (n : Nat) => decHolds depth (.node n :: env) w
    have := fun (n : Nat) => decHolds depth (.node n :: env) b
    inferInstanceAs (Decidable (∀ n ∈ evalC M m depth env c,
      Holds M m depth (.node n :: env) w → Holds M m depth (.node n :: env) b))
  | env, .any c w b =>
    have := fun (n : Nat) => decHolds depth (.node n :: env) w
    have := fun (n : Nat) => decHolds depth (.node n :: env) b
    inferInstanceAs (Decidable (∃ n ∈ evalC M m depth env c,
      Holds M m depth (.node n :: env) w ∧ Holds M m depth (.node n :: env) b))
  | env, .one c w b =>
    have := fun (n : Nat) => decHolds depth (.node n :: env) w
    have := fun (n : Nat) => decHolds depth (.node n :: env) b
    inferInstanceAs (Decidable (∃ n ∈ evalC M m depth env c,
      (Holds M m depth (.node n :: env) w ∧ Holds M m depth (.node n :: env) b) ∧
      ∀ k ∈ evalC M m depth env c, Holds M m depth (.node k :: env) w → Holds M m depth (.node k :: env) b → k = n))
  | env, .inSet t s set => inferInstanceAs (Decidable (inSet M m env t s set = true))
  | env, .lt s t => inferInstanceAs (Decidable ((evalT M m env s).lt (evalT M m env t) = true))
  | env, .le s t => inferInstanceAs (Decidable ((evalT M m env s).le (evalT M m env t) = true))
  | env, .inColl t c => inferInstanceAs (Decidable (inColl M m depth env t c = true))
  | env, .allText c b =>
    have := fun s => decHolds depth (.str s :: env) b
    inferInstanceAs (Decidable (∀ s ∈ evalS M m env c, Holds M m depth (.str s :: env) b))
  | env, .anyText c b =>
    have := fun s => decHolds depth (.str s :: env) b
    inferInstanceAs (Decidable (∃ s ∈ evalS M m env c, Holds M m depth (.str s :: env) b))
  | env, .supported t s l e r =>
    inferInstanceAs (Decidable (SupportedAt (argument M m depth env s l e r) (evalT M m env t)))
  | env, .unique c a => inferInstanceAs (Decidable (Distinct (evalC M m depth env c) (fun n => attrOf M m n a)))
  | env, .always d s b =>
    have := fun (k : Nat) => decHolds depth (.node k :: env) b
    Runs.decAlways _ _ _ _ (fun k => k ∈ runStates M m depth env d s → Holds M m depth (.node k :: env) b)
  | env, .eventually d s b =>
    have := fun (k : Nat) => decHolds depth (.node k :: env) b
    Runs.decEventually _ _ _ _ (fun k => k ∈ runStates M m depth env d s ∧ Holds M m depth (.node k :: env) b)

instance (depth : Nat) (env : List Val) (r : Rule) : Decidable (Holds M m depth env r) :=
  decHolds M m depth env r

/-! ## `where` is a filter

`forall x in c where w: b` holds exactly when `b` holds for the elements of `c` that meet `w`, and
`exists` likewise. The generated Lean filters the collection first; these say that is the same. -/

theorem all_where {depth env c w b} :
    Holds M m depth env (.all c w b) ↔
      ∀ n ∈ (evalC M m depth env c).filter (fun n => decide (Holds M m depth (.node n :: env) w)),
        Holds M m depth (.node n :: env) b := by
  simp [Holds]

theorem any_where {depth env c w b} :
    Holds M m depth env (.any c w b) ↔
      ∃ n ∈ (evalC M m depth env c).filter (fun n => decide (Holds M m depth (.node n :: env) w)),
        Holds M m depth (.node n :: env) b := by
  simp [Holds, and_assoc]

end WebGMELean.Rules

