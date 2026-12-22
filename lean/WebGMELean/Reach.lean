/-!
# Reaching one item from another, proved once for every model

A graph is a list of arrows between numbered items. This file says what it means that a chain of arrows
leads from one item to another, gives a procedure that settles it, and proves the procedure right in both
directions (`reaches_iff`). A rule that uses the procedure therefore states a fact about the model's chains,
not about the procedure.

The rules `reachableStd` and `reachableBy` use it: a connection or a pointer is an arrow. For a connection
read in both directions, the graph also holds every arrow turned around (`both`).

There are no imports: only Lean's core library is used.
-/

namespace WebGMELean

structure Graph where
  /-- `(x, y)`: an arrow from x to y. -/
  arrows : List (Nat × Nat)
  deriving DecidableEq

namespace Graph

variable (g : Graph)

/-! ## The meaning -/

/-- A chain of one or more arrows leads from x to y. -/
inductive Path : Nat → Nat → Prop where
  | direct {x y : Nat} : (x, y) ∈ g.arrows → Path x y
  | onward {x y z : Nat} : (x, y) ∈ g.arrows → Path y z → Path x z

/-- The same graph with every arrow also turned around: connections read in either direction. -/
def both : Graph := ⟨g.arrows ++ g.arrows.map fun arrow => (arrow.2, arrow.1)⟩

/-! ## The procedure -/

/-- Where one arrow leads from x. -/
def start (x : Nat) : List Nat :=
  (g.arrows.filter fun arrow => arrow.1 == x).map fun arrow => arrow.2

/-- Where one arrow leads from the items found so far, and that is not found yet. -/
def next (found : List Nat) : List Nat :=
  (g.arrows.filter fun arrow => found.contains arrow.1 && !found.contains arrow.2).map fun arrow => arrow.2

/-- Adds what `next` finds, until it finds nothing or the rounds run out. -/
def grow : Nat → List Nat → List Nat
  | 0, found => found
  | rounds + 1, found => if g.next found = [] then found else grow rounds (found ++ g.next found)

/-- Does a chain of arrows lead from x to y? Enough rounds for any graph: see `reaches_iff`. -/
def reaches (x y : Nat) : Bool :=
  (g.grow (g.arrows.length + 1) (g.start x)).contains y

/-! ## The procedure agrees with the meaning -/

theorem contains_iff {items : List Nat} {x : Nat} : items.contains x = true ↔ x ∈ items := by
  simp

theorem Path.last {x y z : Nat} (path : g.Path x y) (arrow : (y, z) ∈ g.arrows) : g.Path x z := by
  induction path with
  | direct first => exact Path.onward first (Path.direct arrow)
  | onward first _ known => exact Path.onward first (known arrow)

theorem mem_start {x y : Nat} : y ∈ g.start x ↔ (x, y) ∈ g.arrows := by
  constructor
  · intro found
    have ⟨arrow, kept, ends⟩ := List.mem_map.mp found
    have ⟨inside, starts⟩ := List.mem_filter.mp kept
    have same : arrow.1 = x := by simpa using starts
    rw [← ends, ← same]
    exact inside
  · intro arrow
    exact List.mem_map.mpr ⟨(x, y), List.mem_filter.mpr ⟨arrow, by simp⟩, rfl⟩

theorem mem_next {found : List Nat} {y : Nat} :
    y ∈ g.next found ↔ ∃ x, (x, y) ∈ g.arrows ∧ x ∈ found ∧ y ∉ found := by
  constructor
  · intro new
    have ⟨arrow, kept, ends⟩ := List.mem_map.mp new
    have ⟨inside, test⟩ := List.mem_filter.mp kept
    simp only [Bool.and_eq_true, Bool.not_eq_true', contains_iff] at test
    refine ⟨arrow.1, ?_, test.1, ?_⟩
    · rw [← ends]; exact inside
    · rw [← ends]; intro inFound; simp [inFound] at test
  · intro ⟨x, arrow, inFound, notFound⟩
    refine List.mem_map.mpr ⟨(x, y), List.mem_filter.mpr ⟨arrow, ?_⟩, rfl⟩
    simp [inFound, notFound]

/-- What `grow` adds is reached from x, if all it started with was. -/
theorem grow_sound {x : Nat} : ∀ (rounds : Nat) (found : List Nat), (∀ z ∈ found, g.Path x z) →
    ∀ z ∈ g.grow rounds found, g.Path x z := by
  intro rounds
  induction rounds with
  | zero => intro found all z inside; exact all z inside
  | succ rounds known =>
    intro found all
    simp only [grow]
    split
    · exact all
    · apply known
      intro z inside
      cases List.mem_append.mp inside with
      | inl old => exact all z old
      | inr new =>
        have ⟨w, arrow, wFound, _⟩ := (g.mem_next).mp new
        exact (all w wFound).last g arrow

theorem subset_grow : ∀ (rounds : Nat) (found : List Nat), ∀ z ∈ found, z ∈ g.grow rounds found := by
  intro rounds
  induction rounds with
  | zero => intro found z inside; exact inside
  | succ rounds known =>
    intro found z inside
    simp only [grow]
    split
    · exact inside
    · exact known _ z (List.mem_append_left _ inside)

/-- No arrow leads out of the items. -/
def Closed (found : List Nat) : Prop := ∀ x y, (x, y) ∈ g.arrows → x ∈ found → y ∈ found

theorem closed_of_next {found : List Nat} (none : g.next found = []) : g.Closed found := by
  intro x y arrow inFound
  apply Classical.byContradiction
  intro notFound
  have new : y ∈ g.next found := (g.mem_next).mpr ⟨x, arrow, inFound, notFound⟩
  rw [none] at new
  cases new

/-- The arrows whose end is not found yet. -/
def missing (found : List Nat) : Nat := (g.arrows.filter fun arrow => !found.contains arrow.2).length

theorem filter_length_le {α : Type} {p q : α → Bool} (items : List α) (implies : ∀ y, p y = true → q y = true) :
    (items.filter p).length ≤ (items.filter q).length := by
  induction items with
  | nil => exact Nat.le_refl _
  | cons first rest known =>
    cases hp : p first with
    | true => simp [List.filter, hp, implies first hp]; exact known
    | false =>
      cases hq : q first with
      | true => simp [List.filter, hp, hq]; exact Nat.le_succ_of_le known
      | false => simp [List.filter, hp, hq]; exact known

theorem filter_length_lt {α : Type} {p q : α → Bool} (items : List α) (implies : ∀ y, p y = true → q y = true)
    {w : α} (w_in : w ∈ items) (not_p : p w = false) (is_q : q w = true) :
    (items.filter p).length < (items.filter q).length := by
  induction items with
  | nil => cases w_in
  | cons first rest known =>
    cases List.mem_cons.mp w_in with
    | inl is_first =>
      rw [is_first] at not_p is_q
      simp [List.filter, not_p, is_q]
      exact Nat.lt_succ_of_le (filter_length_le rest implies)
    | inr in_rest =>
      have rest_lt := known in_rest
      cases hp : p first with
      | true => simp [List.filter, hp, implies first hp]; exact rest_lt
      | false =>
        cases hq : q first with
        | true => simp [List.filter, hp, hq]; exact Nat.lt_succ_of_lt rest_lt
        | false => simp [List.filter, hp, hq]; exact rest_lt

/-- A round that finds something leaves fewer arrows whose end is not found. -/
theorem missing_shrinks {found : List Nat} (some : g.next found ≠ []) :
    g.missing (found ++ g.next found) < g.missing found := by
  have ⟨y, new⟩ := List.exists_mem_of_ne_nil _ some
  have ⟨x, arrow, _, notFound⟩ := (g.mem_next).mp new
  apply filter_length_lt g.arrows (w := (x, y))
  · intro arrow' later
    simp only [Bool.not_eq_true', List.contains_append, Bool.or_eq_false_iff] at later ⊢
    exact later.1
  · exact arrow
  · simp [new]
  · simp [notFound]

theorem grow_closed : ∀ (rounds : Nat) (found : List Nat), g.missing found < rounds →
    g.Closed (g.grow rounds found) := by
  intro rounds
  induction rounds with
  | zero => intro found few; exact absurd few (Nat.not_lt_zero _)
  | succ rounds known =>
    intro found few
    simp only [grow]
    split
    · next none => exact g.closed_of_next none
    · next some =>
      apply known
      have := g.missing_shrinks some
      omega

theorem path_stays {found : List Nat} (closed : g.Closed found) {y z : Nat} (inFound : y ∈ found)
    (path : g.Path y z) : z ∈ found := by
  induction path with
  | direct arrow => exact closed _ _ arrow inFound
  | onward arrow _ known => exact known (closed _ _ arrow inFound)

/-- **The procedure is right.** It says yes exactly when a chain of arrows leads from x to y. -/
theorem reaches_iff {x y : Nat} : g.reaches x y = true ↔ g.Path x y := by
  unfold reaches
  rw [contains_iff]
  constructor
  · intro inside
    exact g.grow_sound _ _ (fun z first => Path.direct ((g.mem_start).mp first)) y inside
  · intro path
    have few : g.missing (g.start x) < g.arrows.length + 1 :=
      Nat.lt_succ_of_le (List.length_filter_le _ _)
    have closed := g.grow_closed _ _ few
    cases path with
    | direct arrow => exact g.subset_grow _ _ y ((g.mem_start).mpr arrow)
    | onward arrow rest =>
      exact g.path_stays closed (g.subset_grow _ _ _ ((g.mem_start).mpr arrow)) rest

instance (x y : Nat) : Decidable (g.Path x y) := decidable_of_iff _ (g.reaches_iff)

end Graph

end WebGMELean
