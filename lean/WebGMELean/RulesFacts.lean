import WebGMELean.RulesAgree

/-!
# The facts about one model

Task 3 of research/translation-check/plan.md. A rule's `X_agrees` (generated, from `RulesAgree`) holds for every
model with the facts of `X_faithful`. Here is what proving those facts for one model needs:

* `RawNode` and `table`: the model as WebGME reports it, a plain table of nodes by id, with concepts, attributes and
  pointers under WebGME's own names. `metaOf` builds the `Meta` from tables in the same way.
* Checks that the kernel can run fast on thousands of nodes, each with a proof that it is sound: `sameCheck` for
  `SameNodes` (compare as lists, else sort both and compare: n log n instead of n²), `nodupCheck` for `Nodup`, and `Val.ident` for
  equality of values (`Val` has no decidable equality, since `Float` has none). A check that says `false` proves
  nothing; it never gives a wrong fact. A decimal value is never found equal, so a fact about one stays unproved.

Only Lean's core library is used.
-/

namespace WebGMELean.Rules

/-! ## The raw model as a table -/

/-- One node as WebGME reports it: its concept then its bases, its children, and its attributes and pointers by
WebGME's names, its sets with their members, and its parent when that is in the checked part. A pointer set to null is
`.null`; a missing name is unset. -/
structure RawNode where
  chain : List String
  kids : List Nat
  attrs : List (String × Val)
  ptrs : List (String × Val)
  sets : List (String × List Nat)
  parent : Option Nat

/-- The model a table of nodes gives. A node the table does not have is outside the checked part. -/
def table (find : Nat → Option RawNode) : Model
  | .chain n => .strs (((find n).map RawNode.chain).getD [])
  | .kids n => .nodes (((find n).map RawNode.kids).getD [])
  | .attr n a => ((find n).bind fun r => r.attrs.lookup a).getD .unset
  | .ptr n p => ((find n).bind fun r => r.ptrs.lookup p).getD .unset
  | .set n s => .nodes (((find n).bind fun r => r.sets.lookup s).getD [])
  | .parent n => (((find n).bind RawNode.parent).map Val.node).getD .null

/-- The metamodel from tables: for each concept, the concepts it is (bases and mixins), and per pointer its targets
and per attribute its default. -/
def metaOf (isA : List (String × List String)) (targets : List (String × List (String × List String)))
    (defaults : List (String × List (String × Val))) : Meta where
  isA c t := c == t || ((isA.lookup c).getD []).contains t
  targets c p := (((targets.lookup c).getD []).lookup p).getD []
  default c a := (((defaults.lookup c).getD []).lookup a).getD (.str "")

/-! ## Same members

Both sides usually list nodes in the same order (`below` walks the tree as the generated model does), so a plain
comparison settles most facts in linear time. Otherwise both lists are sorted and compared. Sorting here only has to
keep the members: if it does not sort, the check fails, which is safe. -/

def mergeAux (x : Nat) (xs : List Nat) (m : List Nat → List Nat) : List Nat → List Nat
  | [] => x :: xs
  | y :: ys => if x ≤ y then x :: m (y :: ys) else y :: mergeAux x xs m ys

def merge : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => mergeAux x xs (merge xs) ys

theorem mergeAux_perm (x : Nat) (xs : List Nat) (m : List Nat → List Nat) (hm : ∀ l, (m l).Perm (xs ++ l)) :
    ∀ ys : List Nat, (mergeAux x xs m ys).Perm (x :: xs ++ ys)
  | [] => by simp [mergeAux]
  | y :: ys => by
    unfold mergeAux
    split
    · exact (hm (y :: ys)).cons x
    · exact ((mergeAux_perm x xs m hm ys).cons y).trans List.perm_middle.symm

theorem merge_perm : ∀ xs ys : List Nat, (merge xs ys).Perm (xs ++ ys)
  | [], ys => by simp [merge]
  | x :: xs, ys => mergeAux_perm x xs (merge xs) (merge_perm xs) ys

/-- Every other element: the first, third, ... go left. -/
def split : List Nat → List Nat × List Nat
  | [] => ([], [])
  | x :: xs => match split xs with
    | (a, b) => (x :: b, a)

theorem split_perm : ∀ l : List Nat, ((split l).1 ++ (split l).2).Perm l
  | [] => List.Perm.refl _
  | x :: xs => by
    have ih := split_perm xs
    unfold split
    split
    rename_i a b h
    rw [h] at ih
    simp only [List.cons_append]
    exact (List.perm_append_comm.trans ih).cons x

/-- Merge sort, at most `fuel` levels deep. -/
def msort : Nat → List Nat → List Nat
  | 0, l => l
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | f + 1, x :: y :: r => match split (x :: y :: r) with
    | (a, b) => merge (msort f a) (msort f b)

theorem msort_perm : ∀ (f : Nat) (l : List Nat), (msort f l).Perm l
  | 0, l => List.Perm.refl _
  | _ + 1, [] => List.Perm.refl _
  | _ + 1, [_] => List.Perm.refl _
  | f + 1, x :: y :: r => by
    have hs := split_perm (x :: y :: r)
    unfold msort
    split
    rename_i a b h
    rw [h] at hs
    exact (merge_perm _ _).trans (((msort_perm f a).append (msort_perm f b)).trans hs)

/-- Drops an element equal to the next one. -/
def dedup : List Nat → List Nat
  | [] => []
  | x :: r => match dedup r with
    | [] => [x]
    | y :: s => if x = y then y :: s else x :: y :: s

theorem mem_dedup : ∀ (l : List Nat) (k : Nat), k ∈ dedup l ↔ k ∈ l
  | [], _ => Iff.rfl
  | x :: r, k => by
    have ih := mem_dedup r k
    unfold dedup
    split
    · rename_i h
      rw [h] at ih
      simp at ih
      simp [ih]
    · rename_i y s h
      rw [h] at ih
      split
      · rename_i hxy
        subst hxy
        rw [List.mem_cons (l := r), ← ih, List.mem_cons]
        exact or_self_left.symm
      · rw [List.mem_cons, ih, List.mem_cons]

/-- The members, sorted, each once. 64 levels sort any list that fits in memory. -/
def canon (l : List Nat) : List Nat := dedup (msort 64 l)

theorem mem_canon (l : List Nat) (k : Nat) : k ∈ canon l ↔ k ∈ l := by
  unfold canon
  rw [mem_dedup]
  exact (msort_perm _ l).mem_iff

def sameCheck (a b : List Nat) : Bool := a == b || canon a == canon b

theorem same_of_check {a b : List Nat} (h : sameCheck a b = true) : SameNodes a b = true := by
  have mem : ∀ k, k ∈ a ↔ k ∈ b := by
    simp only [sameCheck, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with e | e
    · intro k; rw [e]
    · intro k; rw [← mem_canon a k, e, mem_canon]
  simp only [SameNodes, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  exact ⟨fun n hn => (mem n).1 hn, fun n hn => (mem n).2 hn⟩

/-! ## No element twice, by sorting -/

/-- Each element smaller than the next, starting with `x`. -/
def strictFrom : Nat → List Nat → Bool
  | _, [] => true
  | x, y :: r => decide (x < y) && strictFrom y r

theorem strictFrom_lt : ∀ {x : Nat} {r : List Nat}, strictFrom x r = true → ∀ z ∈ r, x < z
  | _, [], _, _, hz => by simp at hz
  | x, y :: r, h, z, hz => by
    simp only [strictFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact Nat.lt_trans h.1 (strictFrom_lt h.2 z hz)

theorem strictFrom_nodup : ∀ {x : Nat} {r : List Nat}, strictFrom x r = true → (x :: r).Nodup
  | x, [], _ => List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | x, y :: r, h => by
    have h' := h
    simp only [strictFrom, Bool.and_eq_true] at h'
    exact List.nodup_cons.mpr ⟨fun hx => Nat.lt_irrefl x (strictFrom_lt h x hx), strictFrom_nodup h'.2⟩

def strict : List Nat → Bool
  | [] => true
  | x :: r => strictFrom x r

theorem strict_nodup : ∀ {l : List Nat}, strict l = true → l.Nodup
  | [], _ => List.nodup_nil
  | _ :: _, h => strictFrom_nodup h

def nodupCheck (l : List Nat) : Bool := strict (msort 64 l)

theorem nodup_of_check {l : List Nat} (h : nodupCheck l = true) : l.Nodup :=
  (msort_perm _ l).nodup_iff.mp (strict_nodup h)

/-! ## Equal values -/

/-- Equality of values that the kernel can decide. Decimals are never found equal. -/
def Val.ident : Val → Val → Bool
  | .unset, .unset | .null, .null => true
  | .bool a, .bool b => decide (a = b)
  | .int a, .int b => decide (a = b)
  | .num a, .num b => decide (a = b)
  | .str a, .str b => decide (a = b)
  | .node a, .node b => decide (a = b)
  | .nodes a, .nodes b => decide (a = b)
  | .strs a, .strs b => decide (a = b)
  | _, _ => false

theorem Val.ident_sound : ∀ {a b : Val}, a.ident b = true → a = b := by
  intro a b h
  cases a <;> cases b <;> simp_all [Val.ident]

end WebGMELean.Rules
