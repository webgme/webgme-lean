import WebGMELean.Rules
import WebGMELean.Coverage

/-!
# A generated rule says what the rule means

The generator writes each rule twice: as the proposition that is checked (`X`), and as data (`X_rule`).
`X_agrees` proves, for every model, that the two agree, given facts that relate the generated model to
the raw one (`X_faithful`). This file holds one lemma per construct of the rule language; the generator
writes the proof of `X_agrees` in the shape of the rule, from these lemmas
(research/translation-check/plan.md, Task 2).

The facts in `X_faithful` are not trusted: they are hypotheses, which a later step proves for one model
by computation (Task 3). What `X_agrees` then gives is a statement about the raw model alone.

Only Lean's core library is used.
-/

namespace WebGMELean.Rules

/-! ## Lists that hold the same nodes -/

/-- Two lists hold the same nodes, maybe in another order. -/
def SameNodes (a b : List Nat) : Bool := a.all (fun n => b.contains n) && b.all (fun n => a.contains n)

theorem SameNodes.mem {a b : List Nat} (h : SameNodes a b = true) {n : Nat} : n ∈ a ↔ n ∈ b := by
  simp only [SameNodes, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  exact ⟨fun hn => h.1 n hn, fun hn => h.2 n hn⟩

/-- The `c` children of node `n`. -/
def childrenOf (m : Model) (c : String) (n : Nat) : List Nat := (m (.kids n)).list.filter (instOf m c)

/-- The `c` elements below node `n`, down to `depth` levels. -/
def descendantsOf (m : Model) (depth : Nat) (c : String) (n : Nat) : List Nat := (below m depth n).filter (instOf m c)

/-- A value that may be missing: `none` has no value. -/
def Val.opt : Option Val → Val
  | none => .null
  | some v => v

variable {M : Meta} {m : Model} {d : Nat}

theorem same_children {env : List Val} {i n : Nat} {c : String} {l : List Nat} (hi : env[i]? = some (.node n))
    (h : SameNodes (childrenOf m c n) l = true) : SameNodes (evalC M m d env (.children c (.var i))) l = true := by
  simpa [evalC, evalT, hi, childrenOf] using h

theorem same_descendants {env : List Val} {i n : Nat} {c : String} {l : List Nat} (hi : env[i]? = some (.node n))
    (h : SameNodes (descendantsOf m d c n) l = true) :
    SameNodes (evalC M m d env (.descendants c (.var i))) l = true := by
  simpa [evalC, evalT, hi, descendantsOf] using h

/-- All children of node `n`. -/
def kidsOf (m : Model) (n : Nat) : List Nat := (m (.kids n)).list

theorem same_kids {env : List Val} {i n : Nat} {l : List Nat} (hi : env[i]? = some (.node n))
    (h : SameNodes (kidsOf m n) l = true) : SameNodes (evalC M m d env (.kids (.var i))) l = true := by
  simpa [evalC, evalT, hi, kidsOf] using h

theorem same_siblings {env : List Val} {i n : Nat} {l : List Nat} (hi : env[i]? = some (.node n))
    (h : SameNodes (siblingsOf m n) l = true) : SameNodes (evalC M m d env (.siblings (.var i))) l = true := by
  simpa [evalC, evalT, hi] using h

/-! ## Connectives -/

theorem ag_true {env : List Val} : True ↔ Holds M m d env (.lit true) := by simp [Holds]

theorem ag_false {env : List Val} : False ↔ Holds M m d env (.lit false) := by simp [Holds]

theorem ag_not {env : List Val} {r : Rule} {P : Prop} (h : P ↔ Holds M m d env r) :
    ¬P ↔ Holds M m d env (.not r) := by
  simp only [Holds]; exact not_congr h

theorem ag_and {env : List Val} {r s : Rule} {P Q : Prop} (h : P ↔ Holds M m d env r) (k : Q ↔ Holds M m d env s) :
    (P ∧ Q) ↔ Holds M m d env (.and r s) := by
  simp only [Holds]; exact and_congr h k

theorem ag_or {env : List Val} {r s : Rule} {P Q : Prop} (h : P ↔ Holds M m d env r) (k : Q ↔ Holds M m d env s) :
    (P ∨ Q) ↔ Holds M m d env (.or r s) := by
  simp only [Holds]; exact or_congr h k

theorem ag_imp {env : List Val} {r s : Rule} {P Q : Prop} (h : P ↔ Holds M m d env r) (k : Q ↔ Holds M m d env s) :
    (P → Q) ↔ Holds M m d env (.implies r s) := by
  simp only [Holds]; exact imp_congr h k

/-! ## Quantifiers

The generated Lean ranges over typed elements; the rule, over node ids. `key` gives an element's id, and the
two collections must hold the same nodes. -/

theorem ag_all {α : Type} (key : α → Nat) {L : List α} {env : List Val} {c : Coll} {b : Rule} {Q : α → Prop}
    (hc : SameNodes (evalC M m d env c) (L.map key) = true)
    (hb : ∀ x ∈ L, Q x ↔ Holds M m d (.node (key x) :: env) b) :
    (∀ x ∈ L, Q x) ↔ Holds M m d env (.all c (.lit true) b) := by
  simp only [Holds]
  constructor
  · intro h n hn _
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((SameNodes.mem hc).mp hn)
    exact (hb x hx).mp (h x hx)
  · intro h x hx
    exact (hb x hx).mpr (h (key x) ((SameNodes.mem hc).mpr (List.mem_map_of_mem hx)) trivial)

theorem ag_all_where {α : Type} (key : α → Nat) {L : List α} {env : List Val} {c : Coll} {w b : Rule}
    {P Q : α → Prop}
    (hc : SameNodes (evalC M m d env c) (L.map key) = true)
    (hw : ∀ x ∈ L, P x ↔ Holds M m d (.node (key x) :: env) w)
    (hb : ∀ x ∈ L, Q x ↔ Holds M m d (.node (key x) :: env) b) :
    (∀ x ∈ L, P x → Q x) ↔ Holds M m d env (.all c w b) := by
  simp only [Holds]
  constructor
  · intro h n hn hwn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((SameNodes.mem hc).mp hn)
    exact (hb x hx).mp (h x hx ((hw x hx).mpr hwn))
  · intro h x hx hp
    exact (hb x hx).mpr (h (key x) ((SameNodes.mem hc).mpr (List.mem_map_of_mem hx)) ((hw x hx).mp hp))

theorem ag_any {α : Type} (key : α → Nat) {L : List α} {env : List Val} {c : Coll} {b : Rule} {Q : α → Prop}
    (hc : SameNodes (evalC M m d env c) (L.map key) = true)
    (hb : ∀ x ∈ L, Q x ↔ Holds M m d (.node (key x) :: env) b) :
    (∃ x ∈ L, Q x) ↔ Holds M m d env (.any c (.lit true) b) := by
  simp only [Holds]
  constructor
  · intro ⟨x, hx, q⟩
    exact ⟨key x, (SameNodes.mem hc).mpr (List.mem_map_of_mem hx), trivial, (hb x hx).mp q⟩
  · intro ⟨n, hn, _, hbn⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((SameNodes.mem hc).mp hn)
    exact ⟨x, hx, (hb x hx).mpr hbn⟩

theorem ag_any_where {α : Type} (key : α → Nat) {L : List α} {env : List Val} {c : Coll} {w b : Rule}
    {P Q : α → Prop}
    (hc : SameNodes (evalC M m d env c) (L.map key) = true)
    (hw : ∀ x ∈ L, P x ↔ Holds M m d (.node (key x) :: env) w)
    (hb : ∀ x ∈ L, Q x ↔ Holds M m d (.node (key x) :: env) b) :
    (∃ x ∈ L, P x ∧ Q x) ↔ Holds M m d env (.any c w b) := by
  simp only [Holds]
  constructor
  · intro ⟨x, hx, p, q⟩
    exact ⟨key x, (SameNodes.mem hc).mpr (List.mem_map_of_mem hx), (hw x hx).mp p, (hb x hx).mp q⟩
  · intro ⟨n, hn, hwn, hbn⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((SameNodes.mem hc).mp hn)
    exact ⟨x, hx, (hw x hx).mpr hwn, (hb x hx).mpr hbn⟩

/-- Elements with different ids, when the ids are listed without repetitions. -/
theorem inj_of_nodup_map {α : Type} (key : α → Nat) :
    ∀ {L : List α}, (L.map key).Nodup → ∀ {x}, x ∈ L → ∀ {y}, y ∈ L → key x = key y → x = y
  | [], _, _, hx, _, _, _ => by cases hx
  | a :: L, h, x, hx, y, hy, e => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd e.symm (h.1 y hy')
    · exact absurd e (h.1 x hx')
    · exact inj_of_nodup_map key h.2 hx' hy' e

/-- `one x in c where w: b`, generated as `ExactlyOne L R`, where `R x` says what `w` and `b` say. The generated list
must hold the same nodes as the collection, each once. -/
theorem ag_one {α : Type} (key : α → Nat) {L : List α} {env : List Val} {c : Coll} {w b : Rule} {R : α → Prop}
    [DecidablePred R]
    (hc : SameNodes (evalC M m d env c) (L.map key) = true) (hnd : (L.map key).Nodup)
    (hr : ∀ x ∈ L, R x ↔ (Holds M m d (.node (key x) :: env) w ∧ Holds M m d (.node (key x) :: env) b)) :
    WebGMELean.ExactlyOne L R ↔ Holds M m d env (.one c w b) := by
  rw [WebGMELean.exactlyOne_iff (List.Pairwise.of_map key (fun _ _ h e => h (congrArg key e)) hnd)]
  have inj := @inj_of_nodup_map α key L hnd
  simp only [Holds]
  constructor
  · intro ⟨⟨x, hx, rx⟩, uniq⟩
    refine ⟨key x, (SameNodes.mem hc).mpr (List.mem_map_of_mem hx), (hr x hx).mp rx, fun k hk wk bk => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ((SameNodes.mem hc).mp hk)
    rw [uniq y hy x hx ((hr y hy).mpr ⟨wk, bk⟩) rx]
  · intro ⟨n, hn, ⟨wn, bn⟩, all⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((SameNodes.mem hc).mp hn)
    refine ⟨⟨x, hx, (hr x hx).mpr ⟨wn, bn⟩⟩, fun p hp q hq rp rq => ?_⟩
    have ep := all (key p) ((SameNodes.mem hc).mpr (List.mem_map_of_mem hp)) ((hr p hp).mp rp).1 ((hr p hp).mp rp).2
    have eq := all (key q) ((SameNodes.mem hc).mpr (List.mem_map_of_mem hq)) ((hr q hq).mp rq).1 ((hr q hq).mp rq).2
    exact inj hp hq (ep.trans eq.symm)

/-- The body of `one` without `where`: the condition is `true`. -/
theorem one_body {env : List Val} {b : Rule} {Q : Prop} (h : Q ↔ Holds M m d env b) :
    Q ↔ (Holds M m d env (.lit true) ∧ Holds M m d env b) := by
  simp only [Holds, true_and]; exact h

/-! ## Values

`evalT` gives a term's value; the generated Lean, a typed value. An encoding `enc` relates the two. -/

theorem ev_var {env : List Val} {i : Nat} {v : Val} (h : env[i]? = some v) : evalT M m env (.var i) = v := by
  simp [evalT, h]

theorem ev_lit {env : List Val} {v : Val} : evalT M m env (.lit v) = v := rfl

theorem ev_attr {env : List Val} {t : Term} {a : String} {n : Nat} {v : Val} (ht : evalT M m env t = .node n)
    (ha : attrOf M m n a = v) : evalT M m env (.attr t a) = v := by
  simp [evalT, ht, ha]

theorem ev_ptr {env : List Val} {t : Term} {p : String} {n : Nat} {v : Val} (ht : evalT M m env t = .node n)
    (hp : target M m n p = v) : evalT M m env (.ptr t p) = v := by
  simp [evalT, ht, hp]

theorem ev_parent {env : List Val} {t : Term} {n : Nat} {v : Val} (ht : evalT M m env t = .node n)
    (hp : parentVal m n = v) : evalT M m env (.parent t) = v := by
  simp [evalT, ht, hp]

theorem ev_isInt {env : List Val} {t : Term} {s : String} (ht : evalT M m env t = .str s) :
    evalT M m env (.isInt t) = .bool (Text.isInt s) := by
  simp [evalT, ht]

theorem ev_toInt {env : List Val} {t : Term} {s : String} (ht : evalT M m env t = .str s) :
    evalT M m env (.toInt t) = .int (Text.stringToInt s) := by
  simp [evalT, ht]

/-- An attribute read through a pointer: no value when there is no target. -/
theorem ev_attr_opt {α β : Type} (key : α → Nat) (g : α → β) (enc : β → Val) {o : Option α} {env : List Val}
    {t : Term} {a : String} (ht : evalT M m env t = Val.opt (o.map fun y => .node (key y)))
    (ha : ∀ y ∈ o, attrOf M m (key y) a = enc (g y)) :
    evalT M m env (.attr t a) = Val.opt ((o.map g).map enc) := by
  cases o with
  | none => simp only [Option.map_none, Val.opt] at ht ⊢; simp [evalT, ht]
  | some y => simp only [Option.map_some, Val.opt] at ht ⊢; simp [evalT, ht, ha y rfl]

/-- A pointer read through a pointer. -/
theorem ev_ptr_opt {α β : Type} (key : α → Nat) (key' : β → Nat) (g : α → Option β) {o : Option α}
    {env : List Val} {t : Term} {p : String} (ht : evalT M m env t = Val.opt (o.map fun y => .node (key y)))
    (hp : ∀ y ∈ o, target M m (key y) p = Val.opt ((g y).map fun z => .node (key' z))) :
    evalT M m env (.ptr t p) = Val.opt ((o.bind g).map fun z => .node (key' z)) := by
  cases o with
  | none => simp only [Option.map_none, Val.opt] at ht ⊢; simp [evalT, ht]
  | some y => simp only [Option.map_some, Val.opt] at ht; simp [evalT, ht, hp y rfl]

/-! ## Comparisons -/

/-- `=` on a type agrees with `Val.same` under its encoding. -/
def EqLaw {α : Type} (enc : α → Val) : Prop := ∀ a b : α, (a = b) ↔ (enc a).same (enc b) = true

/-- `==` on a type agrees with `Val.same` under its encoding. -/
def BEqLaw {α : Type} [BEq α] (enc : α → Val) : Prop := ∀ a b : α, (a == b) = (enc a).same (enc b)

theorem eq_str : EqLaw Val.str := fun a b => by simp [Val.same]
theorem eq_int : EqLaw Val.int := fun a b => by simp [Val.same]
theorem eq_bool : EqLaw Val.bool := fun a b => by cases a <;> cases b <;> simp [Val.same]
theorem beq_str : BEqLaw Val.str := fun _ _ => rfl
theorem beq_int : BEqLaw Val.int := fun _ _ => rfl
theorem beq_bool : BEqLaw Val.bool := fun _ _ => rfl
theorem beq_num : BEqLaw Val.num := fun _ _ => rfl

/-- Elements compare by their ids. -/
theorem beq_node {α : Type} [BEq α] (key : α → Nat) (h : ∀ a b : α, (a == b) = (key a == key b)) :
    BEqLaw (fun x : α => Val.node (key x)) := h

/-- Values that may be missing compare as `Option`s do: two missing values are equal. -/
theorem beq_opt {α : Type} [BEq α] (enc : α → Val) (law : BEqLaw enc) (some_ : ∀ a, (enc a).same .null = false)
    (some' : ∀ a, Val.null.same (enc a) = false) : BEqLaw (fun o : Option α => Val.opt (o.map enc)) := by
  intro o p
  cases o with
  | none => cases p with
    | none => rfl
    | some b => show (none == some b) = Val.null.same (enc b); rw [some' b]; rfl
  | some a => cases p with
    | none => show (some a == none) = (enc a).same .null; rw [some_ a]; rfl
    | some b => show (some a == some b) = (enc a).same (enc b); rw [← law a b]; rfl

theorem ag_eq {α : Type} (enc : α → Val) (law : EqLaw enc) {a b : α} {env : List Val} {s t : Term}
    (hs : evalT M m env s = enc a) (ht : evalT M m env t = enc b) : (a = b) ↔ Holds M m d env (.eq s t) := by
  simp only [Holds, hs, ht]; exact law a b

theorem ag_ne {α : Type} (enc : α → Val) (law : EqLaw enc) {a b : α} {env : List Val} {s t : Term}
    (hs : evalT M m env s = enc a) (ht : evalT M m env t = enc b) :
    (a ≠ b) ↔ Holds M m d env (.not (.eq s t)) :=
  ag_not (ag_eq enc law hs ht)

theorem ag_beq {α : Type} [BEq α] (enc : α → Val) (law : BEqLaw enc) {a b : α} {env : List Val} {s t : Term}
    (hs : evalT M m env s = enc a) (ht : evalT M m env t = enc b) :
    ((a == b) = true) ↔ Holds M m d env (.eq s t) := by
  simp only [Holds, hs, ht, law a b]

theorem ag_bne {α : Type} [BEq α] (enc : α → Val) (law : BEqLaw enc) {a b : α} {env : List Val} {s t : Term}
    (hs : evalT M m env s = enc a) (ht : evalT M m env t = enc b) :
    ((a != b) = true) ↔ Holds M m d env (.not (.eq s t)) := by
  simp only [Holds, hs, ht, bne, law a b, Bool.not_eq_true']
  cases (enc a).same (enc b) <;> simp

/-- A pointer compared with an element by ids, as `(x.p.map fun e => e._id) = some y._id`. -/
theorem ag_eq_ids {α ι : Type} (k : ι → Nat) (hk : ∀ a b : ι, a = b ↔ k a = k b) (idOf : α → ι)
    {o : Option α} {i : ι} {env : List Val} {s t : Term}
    (hs : evalT M m env s = Val.opt (o.map fun y => .node (k (idOf y)))) (ht : evalT M m env t = .node (k i)) :
    (o.map idOf = some i) ↔ Holds M m d env (.eq s t) := by
  simp only [Holds, hs, ht]
  cases o <;> simp [Val.opt, Val.same, hk]

theorem ag_ne_ids {α ι : Type} (k : ι → Nat) (hk : ∀ a b : ι, a = b ↔ k a = k b) (idOf : α → ι)
    {o : Option α} {i : ι} {env : List Val} {s t : Term}
    (hs : evalT M m env s = Val.opt (o.map fun y => .node (k (idOf y)))) (ht : evalT M m env t = .node (k i)) :
    (o.map idOf ≠ some i) ↔ Holds M m d env (.not (.eq s t)) :=
  ag_not (ag_eq_ids k hk idOf hs ht)

/-- The same, with the element first: `some y._id = (x.p.map fun e => e._id)` is not written, but `y == x->p` is. -/
theorem ag_eq_ids' {α ι : Type} (k : ι → Nat) (hk : ∀ a b : ι, a = b ↔ k a = k b) (idOf : α → ι)
    {o : Option α} {i : ι} {env : List Val} {s t : Term}
    (hs : evalT M m env s = Val.opt (o.map fun y => .node (k (idOf y)))) (ht : evalT M m env t = .node (k i)) :
    (o.map idOf = some i) ↔ Holds M m d env (.eq t s) := by
  simp only [Holds, hs, ht]
  cases o <;> simp [Val.opt, Val.same, hk] <;> exact ⟨Eq.symm, Eq.symm⟩

theorem ag_ne_ids' {α ι : Type} (k : ι → Nat) (hk : ∀ a b : ι, a = b ↔ k a = k b) (idOf : α → ι)
    {o : Option α} {i : ι} {env : List Val} {s t : Term}
    (hs : evalT M m env s = Val.opt (o.map fun y => .node (k (idOf y)))) (ht : evalT M m env t = .node (k i)) :
    (o.map idOf ≠ some i) ↔ Holds M m d env (.not (.eq t s)) :=
  ag_not (ag_eq_ids' k hk idOf hs ht)

/-- A pointer that holds ids, compared with an element: `x.p = some y._id`. -/
theorem ag_eq_idv {ι : Type} (k : ι → Nat) (hk : ∀ a b : ι, a = b ↔ k a = k b) {o : Option ι} {i : ι}
    {env : List Val} {s t : Term}
    (hs : evalT M m env s = Val.opt (o.map fun j => .node (k j))) (ht : evalT M m env t = .node (k i)) :
    (o = some i) ↔ Holds M m d env (.eq s t) := by
  simp only [Holds, hs, ht]
  cases o <;> simp [Val.opt, Val.same, hk]

theorem ag_eq_idv' {ι : Type} (k : ι → Nat) (hk : ∀ a b : ι, a = b ↔ k a = k b) {o : Option ι} {i : ι}
    {env : List Val} {s t : Term}
    (hs : evalT M m env s = Val.opt (o.map fun j => .node (k j))) (ht : evalT M m env t = .node (k i)) :
    (o = some i) ↔ Holds M m d env (.eq t s) := by
  simp only [Holds, hs, ht]
  cases o <;> simp [Val.opt, Val.same, hk] <;> exact ⟨Eq.symm, Eq.symm⟩

theorem ag_ne_idv {ι : Type} (k : ι → Nat) (hk : ∀ a b : ι, a = b ↔ k a = k b) {o : Option ι} {i : ι}
    {env : List Val} {s t : Term}
    (hs : evalT M m env s = Val.opt (o.map fun j => .node (k j))) (ht : evalT M m env t = .node (k i)) :
    (o ≠ some i) ↔ Holds M m d env (.not (.eq s t)) :=
  ag_not (ag_eq_idv k hk hs ht)

theorem ag_ne_idv' {ι : Type} (k : ι → Nat) (hk : ∀ a b : ι, a = b ↔ k a = k b) {o : Option ι} {i : ι}
    {env : List Val} {s t : Term}
    (hs : evalT M m env s = Val.opt (o.map fun j => .node (k j))) (ht : evalT M m env t = .node (k i)) :
    (o ≠ some i) ↔ Holds M m d env (.not (.eq t s)) :=
  ag_not (ag_eq_idv' k hk hs ht)

/-! ## Order

`<` and `<=` on integers, as the generated Lean states them on `Int`. -/

theorem ag_lt {a b : Int} {env : List Val} {s t : Term} (hs : evalT M m env s = .int a) (ht : evalT M m env t = .int b) :
    (a < b) ↔ Holds M m d env (.lt s t) := by
  simp [Holds, hs, ht, Val.lt]

theorem ag_le {a b : Int} {env : List Val} {s t : Term} (hs : evalT M m env s = .int a) (ht : evalT M m env t = .int b) :
    (a ≤ b) ↔ Holds M m d env (.le s t) := by
  simp [Holds, hs, ht, Val.le]

/-- `s > t` is `t < s`. -/
theorem ag_gt {a b : Int} {env : List Val} {s t : Term} (hs : evalT M m env s = .int a) (ht : evalT M m env t = .int b) :
    (a > b) ↔ Holds M m d env (.lt t s) :=
  ag_lt ht hs

theorem ag_ge {a b : Int} {env : List Val} {s t : Term} (hs : evalT M m env s = .int a) (ht : evalT M m env t = .int b) :
    (a ≥ b) ↔ Holds M m d env (.le t s) :=
  ag_le ht hs

/-- A Boolean attribute on its own: `x.flag`. -/
theorem ag_flag {b : Bool} {env : List Val} {s : Term} (hs : evalT M m env s = .bool b) :
    (b = true) ↔ Holds M m d env (.eq s (.lit (.bool true))) := by
  simp only [Holds, hs, ev_lit]; cases b <;> rfl

/-! ## Membership in a set

The generated Lean asks whether a list holds an element: by `∈`, or by `contains` with an `==` that compares ids.
`k` gives an element's id; the list must hold the same nodes as the set's members. -/

theorem ag_mem {α : Type} (k : α → Nat) (hk : ∀ a b : α, a = b ↔ k a = k b) {L : List α} {y : α} {env : List Val}
    {t s : Term} {set : String} {n : Nat}
    (ht : evalT M m env t = .node (k y)) (hs : evalT M m env s = .node n)
    (hm : SameNodes (members m n set) (L.map k) = true) : (y ∈ L) ↔ Holds M m d env (.inSet t s set) := by
  simp only [Holds, inSet, ht, hs, List.contains_iff_mem, SameNodes.mem hm, List.mem_map]
  constructor
  · intro hy; exact ⟨y, hy, rfl⟩
  · intro ⟨z, hz, e⟩; rwa [(hk z y).mpr e] at hz

theorem ag_memb {α : Type} [BEq α] (k : α → Nat) (hk : ∀ a b : α, (a == b) = (k a == k b)) {L : List α} {y : α}
    {env : List Val} {t s : Term} {set : String} {n : Nat}
    (ht : evalT M m env t = .node (k y)) (hs : evalT M m env s = .node n)
    (hm : SameNodes (members m n set) (L.map k) = true) :
    (L.contains y = true) ↔ Holds M m d env (.inSet t s set) := by
  simp only [Holds, inSet, ht, hs, List.contains_iff_mem, SameNodes.mem hm, List.mem_map,
    List.contains_iff_exists_mem_beq, hk, beq_iff_eq]
  constructor
  · intro ⟨z, hz, e⟩; exact ⟨z, hz, e.symm⟩
  · intro ⟨z, hz, e⟩; exact ⟨z, hz, e.symm⟩

/-- `x in y.children` or `x in y.siblings`, by ids: the list asked must hold the same nodes as the collection. -/
theorem ag_memColl {ι : Type} (k : ι → Nat) (hk : ∀ a b : ι, a = b ↔ k a = k b) {L : List ι} {i : ι} {env : List Val}
    {t : Term} {c : Coll} (ht : evalT M m env t = .node (k i)) (hc : SameNodes (evalC M m d env c) (L.map k) = true) :
    (i ∈ L) ↔ Holds M m d env (.inColl t c) := by
  simp only [Holds, inColl, ht, List.contains_iff_mem, SameNodes.mem hc, List.mem_map]
  constructor
  · intro hi; exact ⟨i, hi, rfl⟩
  · intro ⟨z, hz, e⟩; rwa [(hk z i).mpr e] at hz

theorem ag_memCollb {ι : Type} [BEq ι] (k : ι → Nat) (hk : ∀ a b : ι, (a == b) = (k a == k b)) {L : List ι} {i : ι}
    {env : List Val} {t : Term} {c : Coll} (ht : evalT M m env t = .node (k i))
    (hc : SameNodes (evalC M m d env c) (L.map k) = true) :
    (L.contains i = true) ↔ Holds M m d env (.inColl t c) := by
  simp only [Holds, inColl, ht, List.contains_iff_mem, SameNodes.mem hc, List.mem_map,
    List.contains_iff_exists_mem_beq, hk, beq_iff_eq]
  constructor
  · intro ⟨z, hz, e⟩; exact ⟨z, hz, e.symm⟩
  · intro ⟨z, hz, e⟩; exact ⟨z, hz, e.symm⟩

/-! ## Lists of texts

`all(x in csvToStrings(t), b)`: the generated Lean ranges over the very list `Text.csvToStrings` gives. -/

theorem ag_allText {a : String} {env : List Val} {t : Term} {b : Rule} {Q : String → Prop}
    (ht : evalT M m env t = .str a) (hb : ∀ x ∈ Text.csvToStrings a, Q x ↔ Holds M m d (.str x :: env) b) :
    (∀ x ∈ Text.csvToStrings a, Q x) ↔ Holds M m d env (.allText (.csv t) b) := by
  simp only [Holds, evalS, ht]
  exact ⟨fun h x hx => (hb x hx).mp (h x hx), fun h x hx => (hb x hx).mpr (h x hx)⟩

theorem ag_anyText {a : String} {env : List Val} {t : Term} {b : Rule} {Q : String → Prop}
    (ht : evalT M m env t = .str a) (hb : ∀ x ∈ Text.csvToStrings a, Q x ↔ Holds M m d (.str x :: env) b) :
    (∃ x ∈ Text.csvToStrings a, Q x) ↔ Holds M m d env (.anyText (.csv t) b) := by
  simp only [Holds, evalS, ht]
  exact ⟨fun ⟨x, hx, q⟩ => ⟨x, hx, (hb x hx).mp q⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, (hb x hx).mpr h⟩⟩

/-! ## Pointers: null, unset, set -/

theorem ag_has {env : List Val} {i n : Nat} {p : String} {b : Bool} (hi : env[i]? = some (.node n))
    (hf : hasTarget m n p = b) : (b = true) ↔ Holds M m d env (.not (.noTarget (.var i) p)) := by
  simp [Holds, noTarget, evalT, hi, hf]

theorem ag_none {env : List Val} {i n : Nat} {p : String} {b : Bool} (hi : env[i]? = some (.node n))
    (hf : hasTarget m n p = b) : ((!b) = true) ↔ Holds M m d env (.noTarget (.var i) p) := by
  simp [Holds, noTarget, evalT, hi, hf]

theorem ag_isSet {env : List Val} {i n : Nat} {p : String} {b : Bool} (hi : env[i]? = some (.node n))
    (hf : setPtr m n p = b) : (b = true) ↔ Holds M m d env (.isSet (.var i) p) := by
  simp [Holds, isSet, evalT, hi, hf]

/-- A value read through a pointer is there: `x->p->q != null`, as `(...).isSome`. -/
theorem ag_some {α : Type} (enc : α → Val) (some_ : ∀ a, (enc a).same .null = false) {o : Option α}
    {env : List Val} {s : Term} (hs : evalT M m env s = Val.opt (o.map enc)) :
    (o.isSome = true) ↔ Holds M m d env (.not (.eq s (.lit .null))) := by
  simp only [Holds, hs, ev_lit]
  cases o with
  | none => simp [Val.opt, Val.same]
  | some a => simp [Val.opt, some_]

theorem ag_isNone {α : Type} (enc : α → Val) (some_ : ∀ a, (enc a).same .null = false) {o : Option α}
    {env : List Val} {s : Term} (hs : evalT M m env s = Val.opt (o.map enc)) :
    ((!o.isSome) = true) ↔ Holds M m d env (.eq s (.lit .null)) := by
  simp only [Holds, hs, ev_lit]
  cases o with
  | none => simp [Val.opt, Val.same]
  | some a => simp [Val.opt, some_]

/-! ## Boolean forms

Parts the generator writes as a `Bool`, inside `(...) = true`. -/

theorem bg_not {env : List Val} {r : Rule} {b : Bool} (h : (b = true) ↔ Holds M m d env r) :
    ((!b) = true) ↔ Holds M m d env (.not r) := by
  simp only [Holds, ← h]; cases b <;> simp

theorem bg_and {env : List Val} {r s : Rule} {a b : Bool} (h : (a = true) ↔ Holds M m d env r)
    (k : (b = true) ↔ Holds M m d env s) : ((a && b) = true) ↔ Holds M m d env (.and r s) := by
  simp only [Holds, ← h, ← k, Bool.and_eq_true]

theorem bg_or {env : List Val} {r s : Rule} {a b : Bool} (h : (a = true) ↔ Holds M m d env r)
    (k : (b = true) ↔ Holds M m d env s) : ((a || b) = true) ↔ Holds M m d env (.or r s) := by
  simp only [Holds, ← h, ← k, Bool.or_eq_true]

theorem bg_imp {env : List Val} {r s : Rule} {a b : Bool} (h : (a = true) ↔ Holds M m d env r)
    (k : (b = true) ↔ Holds M m d env s) : ((!a || b) = true) ↔ Holds M m d env (.implies r s) := by
  simp only [Holds, ← h, ← k]; cases a <;> cases b <;> simp

theorem bg_decide {env : List Val} {r : Rule} {P : Prop} [Decidable P] (h : P ↔ Holds M m d env r) :
    (decide P = true) ↔ Holds M m d env r := by
  simp only [decide_eq_true_eq]; exact h

/-! ## unique -/

theorem nodup_map_iff {α β : Type} (key : α → Nat) (g : α → β) :
    ∀ {L : List α}, (L.map key).Nodup →
      ((L.map g).Nodup ↔ ∀ x ∈ L, ∀ y ∈ L, key x ≠ key y → g x ≠ g y)
  | [], _ => by simp
  | a :: L, hk => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hk ⊢
    have ih := nodup_map_iff key g hk.2
    constructor
    · intro ⟨ha, hL⟩ x hx y hy hxy
      simp only [List.mem_cons] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · exact fun e => ha y hy e.symm
      · exact fun e => ha x hx e
      · exact ih.mp hL x hx y hy hxy
    · intro h
      refine ⟨fun y hy e => ?_, ih.mpr fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩
      exact h a List.mem_cons_self y (List.mem_cons_of_mem _ hy) (fun k => hk.1 y hy k.symm) e.symm

theorem ag_unique {α β : Type} (key : α → Nat) (g : α → β) (enc : β → Val) (law : EqLaw enc) {L : List α}
    {env : List Val} {c : Coll} {a : String}
    (hc : SameNodes (evalC M m d env c) (L.map key) = true) (hnd : (L.map key).Nodup)
    (ha : ∀ x ∈ L, attrOf M m (key x) a = enc (g x)) :
    (L.map g).Nodup ↔ Holds M m d env (.unique c a) := by
  rw [nodup_map_iff key g hnd]
  simp only [Holds, Distinct]
  constructor
  · intro h n hn k hk hnk
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((SameNodes.mem hc).mp hn)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ((SameNodes.mem hc).mp hk)
    rw [ha x hx, ha y hy]
    have := mt (law (g x) (g y)).mpr (h x hx y hy hnk)
    simpa using this
  · intro h x hx y hy hxy e
    have := h (key x) ((SameNodes.mem hc).mpr (List.mem_map_of_mem hx))
      (key y) ((SameNodes.mem hc).mpr (List.mem_map_of_mem hy)) hxy
    rw [ha x hx, ha y hy, (law (g x) (g y)).mp e] at this
    exact Bool.noConfusion this

/-! ## supported

The generated argument numbers the nodes (`num`), with `k` for a number no node has. Given that it has the
same arrows and evidence as the links of the rule, renumbered, and that `inv` takes each number back to its
node, support is the same (`Links.supported_renumber`). -/

/-- The number of node `n`, or `k` when it has none. -/
def numOr (num : Nat → Option Nat) (k : Nat) (n : Nat) : Nat := (num n).getD k

/-- Node `n` has a number, `inv` takes it back to `n`, and it is not `k`. -/
def Numbered (num : Nat → Option Nat) (k : Nat) (inv : Nat → Nat) (n : Nat) : Bool :=
  match num n with
  | some i => inv i == n && i != k
  | none => false

theorem supported_congr (A B : Argument) (ha : ∀ e, e ∈ A.arrows ↔ e ∈ B.arrows)
    (he : ∀ n, n ∈ A.evidence ↔ n ∈ B.evidence) {x : Nat} : A.Supported x → B.Supported x := by
  intro h
  induction h with
  | intro dev _ ih =>
    refine Argument.Supported.intro ?_ fun y hy => ih y ((ha _).mpr hy)
    rcases dev with e | ⟨y, e⟩
    · exact Or.inl ((he _).mp e)
    · exact Or.inr ⟨y, (ha _).mp e⟩

theorem ag_supported (A : Argument) (num : Nat → Option Nat) (k : Nat) (inv : Nat → Nat) {env : List Val}
    {t s : Term} {l e : String} {r : Option (String × String)} {x : Nat} (L : Links)
    (hL : argument M m d env s l e r = L) (ht : evalT M m env t = .node x)
    (harr : ∀ a, a ∈ A.arrows ↔ a ∈ (L.renumber (numOr num k) k).arrows)
    (hev : ∀ n, n ∈ A.evidence ↔ n ∈ (L.renumber (numOr num k) k).evidence)
    (hok : ∀ n ∈ L.nodes, Numbered num k inv n = true) (hx : Numbered num k inv x = true) :
    A.Supported (numOr num k x) ↔ Holds M m d env (.supported t s l e r) := by
  simp only [Holds, ht, hL, SupportedAt]
  have good : ∀ n, Numbered num k inv n = true → inv (numOr num k n) = n ∧ numOr num k n ≠ k := by
    intro n h
    simp only [Numbered, numOr] at h ⊢
    split at h
    · next i hi => simp only [hi, Option.getD_some]; simp at h; exact ⟨h.1, h.2⟩
    · exact absurd h (by simp)
  let ok := fun n => Numbered num k inv n = true
  rw [L.supported_renumber (numOr num k) k ok hok
    (fun a b ha hb e => by rw [← (good a ha).1, ← (good b hb).1, e]) (fun a ha => (good a ha).2) hx]
  exact ⟨supported_congr _ _ harr hev, supported_congr _ _ (fun a => (harr a).symm) (fun n => (hev n).symm)⟩

/-- The arrows agree, from facts about each link and reference. -/
theorem arrows_same {α β : Type} (key1 : α → Nat) (key2 : β → Nat) {T1 : List α} {T2 : List β}
    (g1 : α → Option (Nat × Nat)) (g2 : β → Option (Nat × Nat)) {R1 R2 : List Nat}
    (h1 : Nat → Option (Nat × Option Nat)) (h2 : Nat → Nat × Option Nat) (ρ : Nat × Option Nat → Nat × Nat)
    (s1 : SameNodes R1 (T1.map key1) = true) (s2 : SameNodes R2 (T2.map key2) = true)
    (e1 : ∀ c ∈ T1, g1 c = (h1 (key1 c)).map ρ) (e2 : ∀ c ∈ T2, g2 c = some (ρ (h2 (key2 c)))) :
    ∀ a, a ∈ T1.filterMap g1 ++ T2.filterMap g2 ↔ a ∈ (R1.filterMap h1 ++ R2.map h2).map ρ := by
  intro a
  simp only [List.mem_append, List.mem_filterMap, List.map_append, List.mem_map]
  apply or_congr
  · constructor
    · intro ⟨c, hc, gc⟩
      rw [e1 c hc] at gc
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp gc
      exact ⟨b, ⟨key1 c, (SameNodes.mem s1).mpr (List.mem_map_of_mem hc), hb⟩, rfl⟩
    · intro ⟨b, ⟨n, hn, hb⟩, hρ⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ((SameNodes.mem s1).mp hn)
      exact ⟨c, hc, by rw [e1 c hc, hb]; simp [hρ]⟩
  · constructor
    · intro ⟨c, hc, gc⟩
      rw [e2 c hc] at gc
      exact ⟨h2 (key2 c), ⟨key2 c, (SameNodes.mem s2).mpr (List.mem_map_of_mem hc), rfl⟩, Option.some.inj gc⟩
    · intro ⟨b, ⟨n, hn, hb⟩, hρ⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ((SameNodes.mem s2).mp hn)
      exact ⟨c, hc, by rw [e2 c hc, hb, hρ]⟩

/-- The arrows agree when there is no reference. -/
theorem arrows_same' {α : Type} (key1 : α → Nat) {T1 : List α} (g1 : α → Option (Nat × Nat)) {R1 : List Nat}
    (h1 : Nat → Option (Nat × Option Nat)) (ρ : Nat × Option Nat → Nat × Nat)
    (s1 : SameNodes R1 (T1.map key1) = true) (e1 : ∀ c ∈ T1, g1 c = (h1 (key1 c)).map ρ) :
    ∀ a, a ∈ T1.filterMap g1 ↔ a ∈ (R1.filterMap h1 ++ []).map ρ := by
  intro a
  have := arrows_same key1 (fun n : Nat => n) g1 (fun _ => none) h1 (fun n => (n, none)) ρ (R2 := [])
    (T2 := []) s1 (by rfl) e1 (fun c hc => by cases hc)
  simpa using this a

/-- The evidence agrees, from facts about each item. -/
theorem evidence_same {α : Type} (key : α → Nat) {T : List α} (g : α → Option Nat) {R : List Nat}
    (f : Nat → Nat) (s : SameNodes R (T.map key) = true) (e : ∀ c ∈ T, g c = some (f (key c))) :
    ∀ n, n ∈ T.filterMap g ↔ n ∈ R.map f := by
  intro n
  simp only [List.mem_filterMap, List.mem_map]
  constructor
  · intro ⟨c, hc, gc⟩
    rw [e c hc] at gc
    exact ⟨key c, (SameNodes.mem s).mpr (List.mem_map_of_mem hc), Option.some.inj gc⟩
  · intro ⟨b, hb, hf⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ((SameNodes.mem s).mp hb)
    exact ⟨c, hc, by rw [e c hc, hf]⟩

/-! ## Runs

The generated Lean states `always` and `eventually` with `Runs.Always` and `Runs.Eventually` over the nodes' keys.
The steps, forced steps, starts and states must be the same as the raw model's; only which there are matters. -/

theorem filterMap_same {α β : Type} (key : α → Nat) {L : List α} {R : List Nat} (f : α → Option β) (g : Nat → Option β)
    (hc : SameNodes R (L.map key) = true) (h : ∀ x ∈ L, f x = g (key x)) :
    ∀ e, e ∈ L.filterMap f ↔ e ∈ R.filterMap g := by
  intro e
  simp only [List.mem_filterMap]
  constructor
  · intro ⟨x, hx, fx⟩
    exact ⟨key x, (SameNodes.mem hc).mpr (List.mem_map_of_mem hx), (h x hx) ▸ fx⟩
  · intro ⟨n, hn, gn⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((SameNodes.mem hc).mp hn)
    exact ⟨x, hx, (h x hx).trans gn⟩

theorem filter_filterMap_same {α β : Type} (key : α → Nat) {L : List α} {R : List Nat} (pf : α → Bool) (pr : Nat → Bool)
    (f : α → Option β) (g : Nat → Option β) (hc : SameNodes R (L.map key) = true) (hp : ∀ x ∈ L, pf x = pr (key x))
    (h : ∀ x ∈ L, f x = g (key x)) :
    ∀ e, e ∈ (L.filter pf).filterMap f ↔ e ∈ (R.filter pr).filterMap g := by
  intro e
  simp only [List.mem_filterMap, List.mem_filter]
  constructor
  · intro ⟨x, ⟨hx, px⟩, fx⟩
    exact ⟨key x, ⟨(SameNodes.mem hc).mpr (List.mem_map_of_mem hx), (hp x hx) ▸ px⟩, (h x hx) ▸ fx⟩
  · intro ⟨n, ⟨hn, pn⟩, gn⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((SameNodes.mem hc).mp hn)
    exact ⟨x, ⟨hx, (hp x hx).trans pn⟩, (h x hx).trans gn⟩

theorem states_all {α : Type} (key : α → Nat) {L : List α} {R : List Nat} (hc : SameNodes R (L.map key) = true)
    {Q : α → Prop} {H : Nat → Prop} (hb : ∀ x ∈ L, Q x ↔ H (key x)) (k : Nat) :
    (∀ x ∈ L, key x = k → Q x) ↔ (k ∈ R → H k) := by
  constructor
  · intro h hk
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((SameNodes.mem hc).mp hk)
    exact (hb x hx).mp (h x hx rfl)
  · intro h x hx e
    subst e
    exact (hb x hx).mpr (h ((SameNodes.mem hc).mpr (List.mem_map_of_mem hx)))

theorem states_any {α : Type} (key : α → Nat) {L : List α} {R : List Nat} (hc : SameNodes R (L.map key) = true)
    {Q : α → Prop} {H : Nat → Prop} (hb : ∀ x ∈ L, Q x ↔ H (key x)) (k : Nat) :
    (∃ x ∈ L, key x = k ∧ Q x) ↔ (k ∈ R ∧ H k) := by
  constructor
  · intro ⟨x, hx, e, q⟩
    subst e
    exact ⟨(SameNodes.mem hc).mpr (List.mem_map_of_mem hx), (hb x hx).mp q⟩
  · intro ⟨hk, h⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((SameNodes.mem hc).mp hk)
    exact ⟨x, hx, rfl, (hb x hx).mpr h⟩

theorem ag_always (dcl : RunsDecl) {α : Type} (key : α → Nat) {L : List α} {G : Runs.Graph} {S : List Nat} {env : List Val}
    {s : Term} {b : Rule} {Q : α → Prop}
    (hs : ∀ e, e ∈ G.steps ↔ e ∈ (runGraph M m d env dcl s).steps)
    (hf : ∀ e, e ∈ G.forced ↔ e ∈ (runGraph M m d env dcl s).forced)
    (hS : SameNodes (runStarts M m d env dcl s) S = true)
    (hc : SameNodes (runStates M m d env dcl s) (L.map key) = true)
    (hb : ∀ x ∈ L, Q x ↔ Holds M m d (.node (key x) :: env) b) :
    Runs.Always G S dcl.progress dcl.loops (fun k => ∀ x ∈ L, key x = k → Q x) ↔ Holds M m d env (.always dcl s b) := by
  simp only [Holds]
  exact Runs.always_congr hs hf (fun x => (SameNodes.mem hS).symm) (states_all key hc hb)

theorem ag_eventually (dcl : RunsDecl) {α : Type} (key : α → Nat) {L : List α} {G : Runs.Graph} {S : List Nat} {env : List Val}
    {s : Term} {b : Rule} {Q : α → Prop}
    (hs : ∀ e, e ∈ G.steps ↔ e ∈ (runGraph M m d env dcl s).steps)
    (hf : ∀ e, e ∈ G.forced ↔ e ∈ (runGraph M m d env dcl s).forced)
    (hS : SameNodes (runStarts M m d env dcl s) S = true)
    (hc : SameNodes (runStates M m d env dcl s) (L.map key) = true)
    (hb : ∀ x ∈ L, Q x ↔ Holds M m d (.node (key x) :: env) b) :
    Runs.Eventually G S dcl.progress dcl.loops (fun k => ∃ x ∈ L, key x = k ∧ Q x) ↔
      Holds M m d env (.eventually dcl s b) := by
  simp only [Holds]
  exact Runs.eventually_congr hs hf (fun x => (SameNodes.mem hS).symm) (states_any key hc hb)

end WebGMELean.Rules
