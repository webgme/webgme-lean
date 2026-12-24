/-!
# The structure of a WebGME project, checked before any rule

Every rule takes for granted that WebGME's core keeps a project in shape: each node has its own GUID, a container and
a base, and following containers and bases never leads back to where it started. This file says what those claims
are, about a table of the nodes that a check relies on, and gives a procedure for each that settles it. The procedure
is proved right once, here, so a check of a project is a computation and nothing else.

A node is known by its GUID, a 128-bit number. The table gives for each node its container and its base, by GUID, and
its kind: the root of the project, the FCO, the root of a library, or any other node. Nothing here depends on a
modeling language.

* `Unique`: no two nodes share a GUID.
* `NoLoops`: following containers and bases from a node never returns to it.
* `Containers`: only the root has no container, there is one root, and every container is in the table.
* `Bases`: only the root, the FCO and the roots of libraries have no base, there is one FCO, and every base is in the
  table.

There are no imports: only Lean's core library is used.
-/

namespace WebGMELean.Structure

inductive Kind where
  | root
  | fco
  | libraryRoot
  | node
  deriving DecidableEq, Repr

structure Entry where
  /-- The node's GUID as a number. -/
  key : Nat
  parent : Option Nat
  base : Option Nat
  kind : Kind
  /-- A number larger than the rank of the container and of the base. Not a claim: `NoLoops` holds because these
  numbers exist, whatever they are. -/
  rank : Nat
  deriving DecidableEq, Repr

/-- The nodes as a search tree by GUID: each key is larger than those to its left and smaller than those to its right.
The table is the tree: `toList` gives its nodes. That it is a search tree is checked (`within`), not assumed. -/
inductive Table where
  | nil
  | node (e : Entry) (left right : Table)

namespace Table

def toList : Table → List Entry
  | nil => []
  | node e l r => l.toList ++ e :: r.toList

/-- The node with GUID k. `Nat.blt` is computed by the kernel at once. -/
def find (k : Nat) : Table → Option Entry
  | nil => none
  | node e l r => bif k.blt e.key then l.find k else bif e.key.blt k then r.find k else some e

theorem find_spec {k : Nat} {e : Entry} : ∀ {t : Table}, t.find k = some e → e ∈ t.toList ∧ e.key = k
  | nil, h => by simp [find] at h
  | node f l r, h => by
    simp only [find] at h
    cases hl : k.blt f.key with
    | true =>
      rw [hl] at h
      have ⟨mem, key⟩ := find_spec h
      exact ⟨List.mem_append_left _ mem, key⟩
    | false =>
      rw [hl] at h
      cases hr : f.key.blt k with
      | true =>
        rw [hr] at h
        have ⟨mem, key⟩ := find_spec h
        exact ⟨List.mem_append_right _ (List.mem_cons_of_mem _ mem), key⟩
      | false =>
        rw [hr] at h
        simp only [Bool.cond_false, Option.some.injEq] at h
        cases h
        have a : ¬ k < e.key := fun lt => by rw [show k.blt e.key = true from Nat.blt_eq.mpr lt] at hl; cases hl
        have b : ¬ e.key < k := fun lt => by rw [show e.key.blt k = true from Nat.blt_eq.mpr lt] at hr; cases hr
        exact ⟨List.mem_append_right _ (List.mem_cons_self ..), by omega⟩

theorem find_mem {k : Nat} {e : Entry} {t : Table} (h : t.find k = some e) : e ∈ t.toList := (find_spec h).1

/-- p holds for every node. -/
def all (p : Entry → Bool) : Table → Bool
  | nil => true
  | node e l r => p e && l.all p && r.all p

theorem all_mem {p : Entry → Bool} : ∀ {t : Table}, t.all p = true → ∀ e ∈ t.toList, p e = true
  | nil, _, _, mem => by simp [toList] at mem
  | node f l r, h, e, mem => by
    simp only [all, Bool.and_eq_true] at h
    simp only [toList, List.mem_append, List.mem_cons] at mem
    rcases mem with inl | rfl | inr
    · exact all_mem h.1.2 e inl
    · exact h.1.1
    · exact all_mem h.2 e inr

/-- How many nodes p holds for. -/
def count (p : Entry → Bool) : Table → Nat
  | nil => 0
  | node e l r => (bif p e then 1 else 0) + l.count p + r.count p

theorem count_eq {p : Entry → Bool} : ∀ {t : Table}, t.count p = (t.toList.filter p).length
  | nil => rfl
  | node e l r => by
    simp only [count, toList, List.filter_append, List.length_append, count_eq]
    cases hp : p e <;> simp [hp] <;> omega

/-- A search tree whose keys lie strictly between lo and hi, where none is no bound. -/
def within (lo hi : Option Nat) : Table → Bool
  | nil => true
  | node e l r => (lo.all fun a => a.blt e.key) && (hi.all fun b => e.key.blt b) &&
      l.within lo (some e.key) && r.within (some e.key) hi

theorem within_bounds : ∀ {lo hi : Option Nat} {t : Table}, t.within lo hi = true → ∀ e ∈ t.toList,
    (∀ a, lo = some a → a < e.key) ∧ (∀ b, hi = some b → e.key < b)
  | _, _, nil, _, _, mem => by simp [toList] at mem
  | lo, hi, node f l r, h, e, mem => by
    simp only [within, Bool.and_eq_true] at h
    obtain ⟨⟨⟨low, high⟩, wl⟩, wr⟩ := h
    have fl : ∀ a, lo = some a → a < f.key := fun a ha => by subst ha; simpa [Nat.blt_eq] using low
    have fh : ∀ b, hi = some b → f.key < b := fun b hb => by subst hb; simpa [Nat.blt_eq] using high
    simp only [toList, List.mem_append, List.mem_cons] at mem
    rcases mem with inl | rfl | inr
    · have ⟨a, b⟩ := within_bounds wl e inl
      exact ⟨a, fun c hc => Nat.lt_trans (b f.key rfl) (fh c hc)⟩
    · exact ⟨fl, fh⟩
    · have ⟨a, b⟩ := within_bounds wr e inr
      exact ⟨fun c hc => Nat.lt_trans (fl c hc) (a f.key rfl), b⟩

/-- In a search tree, no two nodes share a key. -/
theorem within_nodup : ∀ {lo hi : Option Nat} {t : Table}, t.within lo hi = true → (t.toList.map Entry.key).Nodup
  | _, _, nil, _ => List.nodup_nil
  | lo, hi, node f l r, h => by
    have whole := h
    simp only [within, Bool.and_eq_true] at h
    obtain ⟨⟨_, wl⟩, wr⟩ := h
    have nl := within_nodup wl
    have nr := within_nodup wr
    simp only [toList, List.map_append, List.map_cons]
    refine List.nodup_append.mpr ⟨nl, List.nodup_cons.mpr ⟨?_, nr⟩, ?_⟩
    · intro mem
      obtain ⟨e, emem, ekey⟩ := List.mem_map.mp mem
      exact Nat.lt_irrefl f.key (ekey ▸ (within_bounds wr e emem).1 f.key rfl)
    · intro a amem b bmem same
      obtain ⟨e, emem, rfl⟩ := List.mem_map.mp amem
      have below := (within_bounds wl e emem).2 f.key rfl
      rcases List.mem_cons.mp bmem with eq | more
      · exact Nat.lt_irrefl _ (eq ▸ same ▸ below)
      · obtain ⟨g, gmem, rfl⟩ := List.mem_map.mp more
        exact Nat.lt_irrefl _ (same ▸ Nat.lt_trans below ((within_bounds wr g gmem).1 f.key rfl))

/-- In a search tree, every node is found under its own key. -/
theorem within_find : ∀ {lo hi : Option Nat} {t : Table}, t.within lo hi = true → ∀ e ∈ t.toList, t.find e.key = some e
  | _, _, nil, _, _, mem => by simp [toList] at mem
  | lo, hi, node f l r, h, e, mem => by
    simp only [within, Bool.and_eq_true] at h
    obtain ⟨⟨_, wl⟩, wr⟩ := h
    simp only [toList, List.mem_append, List.mem_cons] at mem
    rcases mem with inl | rfl | inr
    · have lt := (within_bounds wl e inl).2 f.key rfl
      have : e.key.blt f.key = true := by simpa [Nat.blt_eq] using lt
      simp only [find, this, Bool.cond_true]
      exact within_find wl e inl
    · have self : e.key.blt e.key = false := Bool.eq_false_iff.mpr (by simp [Nat.blt_eq])
      simp only [find, self, Bool.cond_false]
    · have lt := (within_bounds wr e inr).1 f.key rfl
      have a : e.key.blt f.key = false := Bool.eq_false_iff.mpr (by simp [Nat.blt_eq]; omega)
      have b : f.key.blt e.key = true := by simpa [Nat.blt_eq] using lt
      simp only [find, a, b, Bool.cond_false, Bool.cond_true]
      exact within_find wr e inr

end Table

variable (t : Table)

/-! ## What is claimed -/

/-- No two nodes share a GUID. -/
def Unique : Prop := (t.toList.map Entry.key).Nodup

/-- One step from x to its container or its base. -/
def Up (x y : Nat) : Prop := ∃ e ∈ t.toList, e.key = x ∧ (e.parent = some y ∨ e.base = some y)

/-- A chain of one or more steps to containers and bases. -/
inductive Above : Nat → Nat → Prop where
  | step {x y : Nat} : Up t x y → Above x y
  | onward {x y z : Nat} : Up t x y → Above y z → Above x z

/-- Following containers and bases from a node never returns to it. -/
def NoLoops : Prop := ∀ x, ¬ Above t x x

/-- Only the root has no container, there is one root, and every container is in the table. -/
def Containers : Prop :=
  (∀ e ∈ t.toList, (e.parent = none ↔ e.kind = .root) ∧ ∀ p, e.parent = some p → ∃ f ∈ t.toList, f.key = p) ∧
    (t.toList.filter fun e => e.kind == .root).length = 1

/-- Only the root, the FCO and the roots of libraries have no base, there is one FCO, and every base is in the table. -/
def Bases : Prop :=
  (∀ e ∈ t.toList, (e.base = none ↔ e.kind ≠ .node) ∧ ∀ b, e.base = some b → ∃ f ∈ t.toList, f.key = b) ∧
    (t.toList.filter fun e => e.kind == .fco).length = 1

/-! ## The procedures, and why they are right -/

theorem unique_of (h : t.within none none = true) : Unique t := Table.within_nodup h

theorem not_nodup_of_count : ∀ {l : List Nat} {k : Nat}, 2 ≤ l.count k → ¬ l.Nodup
  | [], _, h, _ => by simp at h
  | a :: rest, k, h, nodup => by
    have ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    rw [List.count_cons] at h
    by_cases same : a = k
    · subst same
      have : 1 ≤ rest.count a := by
        have := h; simp only [beq_self_eq_true, ite_true] at this; omega
      exact fresh (List.count_pos_iff.mp this)
    · have : (a == k) = false := by simpa using same
      rw [this] at h
      exact not_nodup_of_count (by simpa using h) tail

/-- Two nodes with the GUID k. -/
theorem not_unique (k : Nat) (twice : 2 ≤ (t.toList.map Entry.key).count k) : ¬ Unique t :=
  not_nodup_of_count twice

/-- The container or base, if any, has a smaller rank than e. One that is not in the table counts as rank 0: it cannot
be on a loop, and `Containers` and `Bases` say that it is missing. -/
def below (e : Entry) : Option Nat → Bool
  | none => true
  | some y => match t.find y with
    | some f => f.rank.blt e.rank
    | none => (0 : Nat).blt e.rank

/-- A search tree in which every container and base has a smaller rank than its node. -/
def noLoopsB : Bool := t.within none none && t.all fun e => below t e e.parent && below t e e.base

/-- The rank of the node with GUID k. -/
def rankOf (k : Nat) : Nat := ((t.find k).map Entry.rank).getD 0

theorem below_lt {e : Entry} {y : Nat} (h : below t e (some y) = true) : rankOf t y < e.rank := by
  simp only [below] at h
  split at h
  · rename_i f found
    simp only [Nat.blt_eq] at h
    simp [rankOf, found, h]
  · rename_i found
    simp only [Nat.blt_eq] at h
    simp [rankOf, found, h]

theorem up_lt (h : noLoopsB t = true) {x y : Nat} (up : Up t x y) : rankOf t y < rankOf t x := by
  simp only [noLoopsB, Bool.and_eq_true] at h
  obtain ⟨e, mem, key, link⟩ := up
  have each := Table.all_mem h.2 e mem
  simp only [Bool.and_eq_true] at each
  have rx : rankOf t x = e.rank := by simp [rankOf, ← key, Table.within_find h.1 e mem]
  rw [rx]
  rcases link with p | b
  · exact below_lt t (p ▸ each.1)
  · exact below_lt t (b ▸ each.2)

theorem above_lt (h : noLoopsB t = true) {x z : Nat} (path : Above t x z) : rankOf t z < rankOf t x := by
  induction path with
  | step up => exact up_lt t h up
  | onward up _ known => exact Nat.lt_trans known (up_lt t h up)

/-- **Ranks rule out loops.** If every container and base has a smaller rank, no chain returns to its start. -/
theorem noLoops_of (h : noLoopsB t = true) : NoLoops t :=
  fun _ path => Nat.lt_irrefl _ (above_lt t h path)

/-- Each GUID in the list is one step up from the one before. -/
def chain : List Nat → Bool
  | x :: y :: rest => (match t.find x with
      | some e => e.key == x && (e.parent == some y || e.base == some y)
      | none => false) && chain (y :: rest)
  | _ => true

theorem up_of_find {x y : Nat}
    (h : (match t.find x with
      | some e => e.key == x && (e.parent == some y || e.base == some y)
      | none => false) = true) : Up t x y := by
  split at h
  · rename_i e found
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    exact ⟨e, Table.find_mem found, h.1, h.2⟩
  · cases h

theorem above_of_chain : ∀ {x y : Nat} {rest : List Nat}, chain t (x :: y :: rest) = true →
    Above t x ((y :: rest).getLast (List.cons_ne_nil _ _))
  | _, _, [], h => by
    simp only [chain, Bool.and_eq_true] at h
    exact .step (up_of_find t h.1)
  | x, y, z :: rest, h => by
    simp only [chain, Bool.and_eq_true] at h
    have further := above_of_chain (x := y) (y := z) (rest := rest) (by simpa [chain] using h.2)
    simpa [List.getLast_cons] using Above.onward (up_of_find t h.1) further

/-- **A loop, named.** Following the listed GUIDs, each a container or base of the one before, leads back to x. -/
theorem loop (x : Nat) (y : Nat) (rest : List Nat) (h : chain t (x :: y :: rest) = true)
    (back : (y :: rest).getLast (List.cons_ne_nil _ _) = x) : ¬ NoLoops t :=
  fun none => none x (by have path := above_of_chain t h; rwa [back] at path)

/-- The container of e is right. -/
def containerOk (e : Entry) : Bool :=
  match e.parent with
  | none => e.kind == .root
  | some p => e.kind != .root && (t.find p).isSome

/-- The base of e is right. -/
def baseOk (e : Entry) : Bool :=
  match e.base with
  | none => e.kind != .node
  | some b => e.kind == .node && (t.find b).isSome

def containersB : Bool := t.all (containerOk t) && t.count (fun e => e.kind == .root) == 1

def basesB : Bool := t.all (baseOk t) && t.count (fun e => e.kind == .fco) == 1

theorem found_mem {k : Nat} (h : (t.find k).isSome = true) : ∃ f ∈ t.toList, f.key = k := by
  cases found : t.find k with
  | none => simp [found] at h
  | some f => exact ⟨f, (Table.find_spec found).1, (Table.find_spec found).2⟩

theorem containers_of (h : containersB t = true) : Containers t := by
  simp only [containersB, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨fun e mem => ?_, Table.count_eq ▸ h.2⟩
  have ok := Table.all_mem h.1 e mem
  simp only [containerOk] at ok
  split at ok
  · rename_i none
    simp only [beq_iff_eq] at ok
    exact ⟨by simp [none, ok], fun p hp => by simp [none] at hp⟩
  · rename_i p some
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at ok
    exact ⟨by simp [some, ok.1], fun q hq => by rw [some] at hq; cases hq; exact found_mem t ok.2⟩

theorem bases_of (h : basesB t = true) : Bases t := by
  simp only [basesB, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨fun e mem => ?_, Table.count_eq ▸ h.2⟩
  have ok := Table.all_mem h.1 e mem
  simp only [baseOk] at ok
  split at ok
  · rename_i none
    simp only [bne_iff_ne, ne_eq] at ok
    exact ⟨by simp [none, ok], fun b hb => by simp [none] at hb⟩
  · rename_i b some
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    exact ⟨by simp [some, ok.1], fun c hc => by rw [some] at hc; cases hc; exact found_mem t ok.2⟩

/-! ## All four in one pass

For a project in shape, one pass over the table: each container and base is looked up once. -/

/-- The container and base of e: right for its kind, in the table, and of smaller rank. -/
def entryOk (e : Entry) : Bool :=
  (match e.parent with
    | none => e.kind == .root
    | some p => e.kind != .root && match t.find p with
      | some f => f.rank.blt e.rank
      | none => false) &&
  (match e.base with
    | none => e.kind != .node
    | some b => e.kind == .node && match t.find b with
      | some f => f.rank.blt e.rank
      | none => false)

def healthy : Bool :=
  t.within none none && t.all (entryOk t) && t.count (fun e => e.kind == .root) == 1 &&
    t.count (fun e => e.kind == .fco) == 1

theorem entryOk_parts {e : Entry} (h : entryOk t e = true) :
    (below t e e.parent && below t e e.base) = true ∧ containerOk t e = true ∧ baseOk t e = true := by
  simp only [entryOk, Bool.and_eq_true] at h
  obtain ⟨hp, hb⟩ := h
  have parts : ∀ (o : Option Nat) (k : Kind) (noneOk : Bool),
      (match o with
        | none => noneOk
        | some y => (decide (e.kind = k) = true → False) = (decide (e.kind = k) = true → False) && match t.find y with
          | some f => f.rank.blt e.rank
          | none => false) = (match o with | none => noneOk | some y => true && true) → True := fun _ _ _ _ => trivial
  clear parts
  refine ⟨?_, ?_, ?_⟩
  · simp only [Bool.and_eq_true]
    constructor
    · cases hpar : e.parent with
      | none => simp [below]
      | some p =>
        rw [hpar] at hp
        simp only [Bool.and_eq_true] at hp
        simp only [below]
        split at hp <;> simp_all
    · cases hbase : e.base with
      | none => simp [below]
      | some b =>
        rw [hbase] at hb
        simp only [Bool.and_eq_true] at hb
        simp only [below]
        split at hb <;> simp_all
  · simp only [containerOk]
    cases hpar : e.parent with
    | none => rw [hpar] at hp; simpa using hp
    | some p =>
      rw [hpar] at hp
      simp only [Bool.and_eq_true] at hp ⊢
      refine ⟨hp.1, ?_⟩
      have := hp.2
      split at this <;> simp_all
  · simp only [baseOk]
    cases hbase : e.base with
    | none => rw [hbase] at hb; simpa using hb
    | some b =>
      rw [hbase] at hb
      simp only [Bool.and_eq_true] at hb ⊢
      refine ⟨hb.1, ?_⟩
      have := hb.2
      split at this <;> simp_all

theorem all_imp {p q : Entry → Bool} (imp : ∀ e, p e = true → q e = true) : ∀ {u : Table}, u.all p = true → u.all q = true
  | .nil, _ => rfl
  | .node e l r, h => by
    simp only [Table.all, Bool.and_eq_true] at h ⊢
    exact ⟨⟨imp e h.1.1, all_imp imp h.1.2⟩, all_imp imp h.2⟩

/-- **A project in shape.** One pass gives all four claims. -/
theorem healthy_ok (h : healthy t = true) : Unique t ∧ NoLoops t ∧ Containers t ∧ Bases t := by
  simp only [healthy, Bool.and_eq_true] at h
  obtain ⟨⟨⟨tree, each⟩, roots⟩, fcos⟩ := h
  refine ⟨unique_of t tree, noLoops_of t ?_, containers_of t ?_, bases_of t ?_⟩
  · simp only [noLoopsB, tree, Bool.true_and]
    exact all_imp (fun e ok => (entryOk_parts t ok).1) each
  · simp only [containersB, roots, Bool.and_true]
    exact all_imp (fun e ok => (entryOk_parts t ok).2.1) each
  · simp only [basesB, fcos, Bool.and_true]
    exact all_imp (fun e ok => (entryOk_parts t ok).2.2) each

/-! ## A broken claim, named

Each of these takes one node, or one GUID, that breaks a claim, and gives the claim's negation. -/

theorem not_containers_kind (e : Entry) (mem : e ∈ t.toList) (h : ¬ (e.parent = none ↔ e.kind = .root)) :
    ¬ Containers t :=
  fun c => h (c.1 e mem).1

theorem not_containers_missing (e : Entry) (p : Nat) (mem : e ∈ t.toList) (hp : e.parent = some p)
    (none : ∀ f ∈ t.toList, f.key ≠ p) : ¬ Containers t :=
  fun c => let ⟨f, fm, fk⟩ := (c.1 e mem).2 p hp; none f fm fk

theorem not_containers_roots (h : (t.toList.filter fun e => e.kind == .root).length ≠ 1) : ¬ Containers t :=
  fun c => h c.2

theorem not_bases_kind (e : Entry) (mem : e ∈ t.toList) (h : ¬ (e.base = none ↔ e.kind ≠ .node)) : ¬ Bases t :=
  fun c => h (c.1 e mem).1

theorem not_bases_missing (e : Entry) (b : Nat) (mem : e ∈ t.toList) (hb : e.base = some b)
    (none : ∀ f ∈ t.toList, f.key ≠ b) : ¬ Bases t :=
  fun c => let ⟨f, fm, fk⟩ := (c.1 e mem).2 b hb; none f fm fk

theorem not_bases_fcos (h : (t.toList.filter fun e => e.kind == .fco).length ≠ 1) : ¬ Bases t :=
  fun c => h c.2

end WebGMELean.Structure
