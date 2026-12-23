/-!
# Support in an argument, proved once for every model

An argument is a set of numbered items and arrows "x is supported by y". Some items are evidence.
This file says what it means for an item to be supported, gives a procedure that settles it, and
proves what holds for every argument:

* `supported_iff_bit`: the procedure is right, in both directions. A check that fails is therefore
  also a fact about the model, not a limit of the procedure.
* `supported_iff`: an item is supported exactly when nothing at or below it is left undeveloped and no
  chain of arrows at or below it runs in a circle.
* `mem_faults` and `faults_complete`: the list of places where support breaks off is exact, and every unsupported item
  rests on one of them.
* `lost_iff`: when evidence is no longer accepted, the claims that lose support are exactly those that rest on it.

There are no imports: only Lean's core library is used.
-/

namespace WebGMELean

structure Argument where
  /-- `(x, y)`: x is supported by y. -/
  arrows : List (Nat × Nat)
  evidence : List Nat
  deriving DecidableEq

namespace Argument

variable (a : Argument)

/-! ## The meaning -/

/-- x is evidence, or something is given in its support. -/
def Developed (x : Nat) : Prop :=
  x ∈ a.evidence ∨ ∃ y, (x, y) ∈ a.arrows

/-- x is developed, and everything given in its support is supported too. Because the definition is
inductive, support has to end somewhere: an item cannot be supported by way of itself. -/
inductive Supported : Nat → Prop where
  | intro {x : Nat} : a.Developed x → (∀ y, (x, y) ∈ a.arrows → Supported y) → Supported x

/-- A chain of one or more arrows leads from x to y. -/
inductive Reaches : Nat → Nat → Prop where
  | direct {x y : Nat} : (x, y) ∈ a.arrows → Reaches x y
  | onward {x y z : Nat} : (x, y) ∈ a.arrows → Reaches y z → Reaches x z

/-! ## The procedure -/

/-- What is given in support of x. -/
def below (x : Nat) : List Nat :=
  (a.arrows.filter fun arrow => arrow.1 == x).map fun arrow => arrow.2

/-- Can the support of x be followed to its end in fewer than `steps` arrows? -/
def within : Nat → Nat → Bool
  | 0, _ => false
  | steps + 1, x =>
    (a.evidence.contains x || !(a.below x).isEmpty) && (a.below x).all (within steps)

/-- Enough steps for any item: see `within_iff_supported`. -/
def enough : Nat := a.arrows.length + 2

/-! ## The procedure agrees with the meaning -/

variable {a}

theorem contains_iff {items : List Nat} {x : Nat} : items.contains x = true ↔ x ∈ items := by
  simp

theorem mem_below {x y : Nat} : y ∈ a.below x ↔ (x, y) ∈ a.arrows := by
  simp only [below, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · intro ⟨⟨from_, to_⟩, ⟨is_arrow, starts_at_x⟩, ends_at_y⟩
    simp only at starts_at_x ends_at_y
    rw [← starts_at_x, ← ends_at_y]
    exact is_arrow
  · intro is_arrow
    exact ⟨(x, y), ⟨is_arrow, rfl⟩, rfl⟩

/-- One round of the procedure, in words. -/
theorem within_succ {n x : Nat} :
    a.within (n + 1) x = true ↔ a.Developed x ∧ ∀ y, (x, y) ∈ a.arrows → a.within n y = true := by
  have developed : (a.evidence.contains x || !(a.below x).isEmpty) = true ↔ a.Developed x := by
    simp only [Developed, Bool.or_eq_true, contains_iff, ← mem_below]
    cases a.below x with
    | nil => simp
    | cons first rest =>
      constructor
      · intro _; exact Or.inr ⟨first, List.mem_cons_self⟩
      · intro _; exact Or.inr rfl
  simp only [within, Bool.and_eq_true, developed, List.all_eq_true, mem_below]

theorem supported_of_within : ∀ {n x : Nat}, a.within n x = true → a.Supported x := by
  intro n
  induction n with
  | zero => intro x yes; simp [within] at yes
  | succ n known =>
    intro x yes
    have ⟨developed, all_below⟩ := within_succ.mp yes
    exact .intro developed fun y arrow => known (all_below y arrow)

theorem within_more {n x : Nat} : a.within n x = true → a.within (n + 1) x = true := by
  induction n generalizing x with
  | zero => intro yes; simp [within] at yes
  | succ n known =>
    intro yes
    have ⟨developed, all_below⟩ := within_succ.mp yes
    exact within_succ.mpr ⟨developed, fun y arrow => known (all_below y arrow)⟩

theorem within_mono {n m x : Nat} (le : n ≤ m) (yes : a.within n x = true) : a.within m x = true := by
  induction le with
  | refl => exact yes
  | step _ known => exact within_more known

/-- One number of steps that is enough for every item of a list. -/
theorem common_steps (items : List Nat) :
    (∀ y ∈ items, ∃ n, a.within n y = true) → ∃ n, ∀ y ∈ items, a.within n y = true := by
  induction items with
  | nil => intro _; exact ⟨0, fun y in_nil => by cases in_nil⟩
  | cons first rest known =>
    intro each
    have ⟨n, first_ok⟩ := each first List.mem_cons_self
    have ⟨m, rest_ok⟩ := known fun y in_rest => each y (List.mem_cons_of_mem first in_rest)
    refine ⟨max n m, fun y y_in => ?_⟩
    cases List.mem_cons.mp y_in with
    | inl is_first => rw [is_first]; exact within_mono (Nat.le_max_left n m) first_ok
    | inr in_rest => exact within_mono (Nat.le_max_right n m) (rest_ok y in_rest)

theorem within_of_supported {x : Nat} (supported : a.Supported x) : ∃ n, a.within n x = true := by
  induction supported with
  | intro developed _ known =>
    have ⟨n, all_below⟩ := common_steps (a.below _) fun y y_below => known y (mem_below.mp y_below)
    exact ⟨n + 1, within_succ.mpr ⟨developed, fun y arrow => all_below y (mem_below.mpr arrow)⟩⟩

/-! ### `enough` steps are enough

Each round either settles another item or changes nothing, and once a round changes nothing, no later
round does. There are no more items to settle than there are arrows. -/

/-- The items arrows lead to. -/
def targets (a : Argument) : List Nat := a.arrows.map fun arrow => arrow.2

theorem mem_targets {x y : Nat} (arrow : (x, y) ∈ a.arrows) : y ∈ a.targets :=
  List.mem_map.mpr ⟨(x, y), arrow, rfl⟩

theorem filter_length_le {p q : Nat → Bool} (items : List Nat) (implies : ∀ y, p y = true → q y = true) :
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

theorem filter_length_lt {p q : Nat → Bool} (items : List Nat) (implies : ∀ y, p y = true → q y = true)
    {w : Nat} (w_in : w ∈ items) (not_p : p w = false) (is_q : q w = true) :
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

/-- Round n + 1 settles nothing that round n had not settled. -/
def Settled (a : Argument) (n : Nat) : Prop :=
  ∀ y ∈ a.targets, a.within (n + 1) y = true → a.within n y = true

theorem settled_stays {n : Nat} (settled : a.Settled n) : ∀ m, n ≤ m → a.Settled m := by
  intro m le
  induction le with
  | refl => exact settled
  | step _ known =>
    intro y _ yes
    have ⟨developed, all_below⟩ := within_succ.mp yes
    exact within_succ.mpr ⟨developed, fun z arrow => known z (mem_targets arrow) (all_below z arrow)⟩

theorem settles_or_grows (n : Nat) :
    (∃ k, k < n ∧ a.Settled k) ∨ n ≤ (a.targets.filter (a.within n)).length := by
  induction n with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ n known =>
    cases known with
    | inl earlier =>
      have ⟨k, lt, settled⟩ := earlier
      exact Or.inl ⟨k, Nat.lt_succ_of_lt lt, settled⟩
    | inr grown =>
      cases Classical.em (a.Settled n) with
      | inl settled => exact Or.inl ⟨n, Nat.lt_succ_self n, settled⟩
      | inr not_settled =>
        have ⟨w, w_new⟩ := Classical.not_forall.mp not_settled
        have ⟨w_in, w_changes⟩ := Classical.not_imp.mp w_new
        have ⟨now, not_before⟩ := Classical.not_imp.mp w_changes
        have more := filter_length_lt (p := a.within n) (q := a.within (n + 1)) a.targets
          (fun _ yes => within_more yes) w_in (Bool.eq_false_iff.mpr not_before) now
        exact Or.inr (Nat.lt_of_le_of_lt grown more)

theorem settled_in_time : a.Settled (a.arrows.length + 1) := by
  cases settles_or_grows (a := a) (a.arrows.length + 1) with
  | inl early =>
    have ⟨k, lt, settled⟩ := early
    exact settled_stays settled _ (Nat.le_of_lt lt)
  | inr grown =>
    have at_most := List.length_filter_le (a.within (a.arrows.length + 1)) a.targets
    simp only [targets, List.length_map] at grown at_most
    omega

theorem target_in_time {n y : Nat} (target : y ∈ a.targets) (yes : a.within n y = true) :
    a.within (a.arrows.length + 1) y = true := by
  have down : ∀ extra, a.within (a.arrows.length + 1 + extra) y = true →
      a.within (a.arrows.length + 1) y = true := by
    intro extra
    induction extra with
    | zero => exact id
    | succ extra known =>
      intro later
      exact known (settled_stays settled_in_time _ (Nat.le_add_right _ extra) y target later)
  exact down n (within_mono (Nat.le_add_left _ _) yes)

/-- **The procedure is right.** It says yes exactly for the supported items. -/
theorem within_iff_supported {x : Nat} : a.within a.enough x = true ↔ a.Supported x := by
  constructor
  · exact supported_of_within
  · intro supported
    cases supported with
    | intro developed all_below =>
      refine within_succ.mpr ⟨developed, fun y arrow => ?_⟩
      have ⟨_, yes⟩ := within_of_supported (all_below y arrow)
      exact target_in_time (mem_targets arrow) yes

/-! ## The same, for all items at once

`within` starts over for every item, which is too slow for thousands of them. Here the supported items are one number with a
bit for each, and it grows in rounds: an item joins when everything below it has joined. The kernel works on such
numbers directly, so a round costs one pass over the arrows. -/

section AllAtOnce
variable (a : Argument)

/-- The set of the numbers f gives, one bit each, for up to 2 ^ depth items; and the items left over.
Halving keeps the nesting shallow. -/
def gather {α : Type} (f : α → Nat) : Nat → List α → Nat × List α
  | 0, [] => (0, [])
  | 0, x :: rest => (f x, rest)
  | depth + 1, items =>
    match gather f depth items with
    | (left, rest) => match gather f depth rest with
      | (right, rest') => (left ||| right, rest')

def bits {α : Type} (f : α → Nat) (items : List α) : Nat := (gather f (items.length.log2 + 1) items).1

theorem gather_spec {α : Type} (f : α → Nat) (i : Nat) : ∀ (depth : Nat) (items : List α),
    ((gather f depth items).1.testBit i = true ↔ ∃ x ∈ items.take (2 ^ depth), (f x).testBit i = true) ∧
    (gather f depth items).2 = items.drop (2 ^ depth)
  | 0, [] => by simp [gather]
  | 0, x :: rest => by simp [gather]
  | depth + 1, items => by
    have one := gather_spec f i depth items
    have two := gather_spec f i depth (gather f depth items).2
    simp only [gather]
    constructor
    · rw [Nat.testBit_or, Bool.or_eq_true, one.1, two.1, one.2, Nat.pow_succ, Nat.mul_two, List.take_add]
      simp only [List.mem_append, or_and_right, exists_or]
    · rw [two.2, one.2, List.drop_drop, Nat.pow_succ, Nat.mul_two]

theorem bits_spec {α : Type} (f : α → Nat) (items : List α) (i : Nat) :
    (bits f items).testBit i = true ↔ ∃ x ∈ items, (f x).testBit i = true := by
  have h := (gather_spec f i (items.length.log2 + 1) items).1
  rwa [List.take_of_length_le (Nat.le_of_lt Nat.lt_log2_self)] at h

/-- The developed items. -/
def developed : Nat := bits (fun x => 1 <<< x) a.evidence ||| bits (fun arrow => 1 <<< arrow.1) a.arrows

/-- The items with something below them that is not in the set. -/
def openItems (set : Nat) : Nat := bits (fun arrow => bif set.testBit arrow.2 then 0 else 1 <<< arrow.1) a.arrows

/-- One round: the developed items with everything below them in the set. -/
def round (dev set : Nat) : Nat := dev ^^^ (dev &&& a.openItems set)

theorem bit_iff {x i : Nat} : (1 <<< x).testBit i = true ↔ x = i := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; simp

theorem developed_spec {x : Nat} : a.developed.testBit x = true ↔ a.Developed x := by
  simp only [developed, Nat.testBit_or, Bool.or_eq_true, bits_spec, bit_iff, Developed]
  constructor
  · rintro (⟨y, h, rfl⟩ | ⟨⟨y, z⟩, h, rfl⟩)
    · exact .inl h
    · exact .inr ⟨z, h⟩
  · rintro (h | ⟨z, h⟩)
    · exact .inl ⟨x, h, rfl⟩
    · exact .inr ⟨(x, z), h, rfl⟩

theorem openItemsspec {set x : Nat} : (a.openItems set).testBit x = true ↔ ∃ y, (x, y) ∈ a.arrows ∧ set.testBit y = false := by
  simp only [openItems, bits_spec]
  constructor
  · rintro ⟨⟨z, y⟩, h, hb⟩
    cases hy : set.testBit y with
    | true => simp [hy] at hb
    | false => simp only [hy, Bool.cond_false, bit_iff] at hb; subst hb; exact ⟨y, h, hy⟩
  · rintro ⟨y, h, hy⟩
    exact ⟨(x, y), h, by simp [hy]⟩

theorem round_spec {set x : Nat} : (a.round a.developed set).testBit x = true ↔
    a.Developed x ∧ ∀ y, (x, y) ∈ a.arrows → set.testBit y = true := by
  rw [← developed_spec]
  have o := a.openItemsspec (set := set) (x := x)
  simp only [round, Nat.testBit_xor, Nat.testBit_and]
  cases hd : a.developed.testBit x <;> cases ho : (a.openItems set).testBit x <;> simp only [ho] at o ⊢ <;> simp at o ⊢
  · intro y h
    have := o y h; simpa using this
  · obtain ⟨y, h, hy⟩ := o
    exact ⟨y, h, by simp [hy]⟩

/-- Rounds until nothing changes. -/
def rounds (dev : Nat) : Nat → Nat → Nat
  | 0, set => set
  | fuel + 1, set => bif Nat.beq (a.round dev set) set then set else rounds dev fuel (a.round dev set)

theorem rounds_sound : ∀ (fuel set : Nat), (∀ x, set.testBit x = true → a.Supported x) →
    ∀ x, (a.rounds a.developed fuel set).testBit x = true → a.Supported x
  | 0, _, h => h
  | fuel + 1, set, h => by
    unfold rounds
    cases Nat.beq (a.round a.developed set) set with
    | true => exact h
    | false => exact rounds_sound fuel _ fun x hx =>
        let ⟨dev, all⟩ := a.round_spec.mp hx; .intro dev fun y hy => h y (all y hy)

def supportedSet : Nat := a.rounds a.developed (a.arrows.length + 2) 0

theorem mem_of_closed {set : Nat} (closed : a.round a.developed set = set) {x : Nat} (h : a.Supported x) :
    set.testBit x = true := by
  induction h with
  | intro dev _ ih => rw [← closed]; exact a.round_spec.mpr ⟨dev, ih⟩

/-- The set is closed after enough rounds; checked, not proved. -/
def settled : Bool := Nat.beq (a.round a.developed a.supportedSet) a.supportedSet

theorem supported_iff_bit (h : a.settled = true) {x : Nat} : a.supportedSet.testBit x = true ↔ a.Supported x :=
  ⟨a.rounds_sound _ _ (by simp) x, a.mem_of_closed (Nat.eq_of_beq_eq_true h)⟩

instance (x : Nat) : Decidable (a.Supported x) :=
  if h : a.settled = true then decidable_of_iff _ (a.supported_iff_bit h)
  else decidable_of_iff _ within_iff_supported

end AllAtOnce

/-! ## What support amounts to -/

theorem Reaches.trans {x y z : Nat} (first : a.Reaches x y) (second : a.Reaches y z) : a.Reaches x z := by
  induction first with
  | direct arrow => exact .onward arrow second
  | onward arrow _ known => exact .onward arrow (known second)

theorem Supported.developed {x : Nat} : a.Supported x → a.Developed x
  | .intro developed _ => developed

theorem Supported.down {x y : Nat} (supported : a.Supported x) (path : a.Reaches x y) : a.Supported y := by
  induction path with
  | direct arrow => cases supported with | intro _ all_below => exact all_below _ arrow
  | onward arrow _ known => cases supported with | intro _ all_below => exact known (all_below _ arrow)

/-- **No circular claims.** -/
theorem Supported.not_circular {x : Nat} (supported : a.Supported x) : ¬ a.Reaches x x := by
  induction supported with
  | intro _ _ known =>
    intro circle
    cases circle with
    | direct arrow => exact known _ arrow (.direct arrow)
    | onward arrow back => exact known _ arrow (back.trans (.direct arrow))

/-- **Support ends in evidence.** -/
theorem Supported.reaches_evidence {x : Nat} (supported : a.Supported x) :
    ∃ e ∈ a.evidence, e = x ∨ a.Reaches x e := by
  induction supported with
  | intro developed _ known =>
    cases developed with
    | inl is_evidence => exact ⟨_, is_evidence, Or.inl rfl⟩
    | inr has_support =>
      have ⟨y, arrow⟩ := has_support
      have ⟨e, is_evidence, at_or_below⟩ := known y arrow
      refine ⟨e, is_evidence, Or.inr ?_⟩
      cases at_or_below with
      | inl is_y => rw [is_y]; exact .direct arrow
      | inr path => exact .onward arrow path

/-- Walk down from x, remembering the items passed. Without a circle, no item is passed twice, so the
walk ends. -/
theorem supported_of_walk (left : Nat) : ∀ (passed : List Nat) (x : Nat),
    (a.targets.filter fun y => !passed.contains y).length ≤ left →
    (∀ p ∈ passed, p = x ∨ a.Reaches p x) →
    a.Developed x → (∀ y, a.Reaches x y → a.Developed y) →
    ¬ a.Reaches x x → (∀ y, a.Reaches x y → ¬ a.Reaches y y) → a.Supported x := by
  induction left with
  | zero =>
    intro passed x none_left all_lead developed _ no_circle _
    refine .intro developed fun y arrow => ?_
    have y_passed : y ∈ passed := by
      cases h : passed.contains y with
      | true => exact contains_iff.mp h
      | false =>
        have : y ∈ a.targets.filter fun y => !passed.contains y :=
          List.mem_filter.mpr ⟨mem_targets arrow, by show (!passed.contains y) = true; rw [h]; rfl⟩
        have := List.length_pos_of_mem this
        omega
    cases all_lead y y_passed with
    | inl is_x => rw [is_x] at arrow; exact absurd (.direct arrow) no_circle
    | inr back => exact absurd (.onward arrow back) no_circle
  | succ left known =>
    intro passed x few_left all_lead developed developed_below no_circle no_circle_below
    refine .intro developed fun y arrow => ?_
    have y_new : passed.contains y = false := by
      cases h : passed.contains y with
      | false => rfl
      | true =>
        cases all_lead y (contains_iff.mp h) with
        | inl is_x => rw [is_x] at arrow; exact absurd (.direct arrow) no_circle
        | inr back => exact absurd (.onward arrow back) no_circle
    have fewer := filter_length_lt (p := fun z => !(y :: passed).contains z)
      (q := fun z => !passed.contains z) a.targets
      (fun z yes => by
        simp only [List.contains_cons, Bool.not_eq_true', Bool.or_eq_false_iff] at yes ⊢
        exact yes.2)
      (mem_targets arrow) (by simp) (by show (!passed.contains y) = true; rw [y_new]; rfl)
    refine known (y :: passed) y (by omega) (fun p p_in => ?_) (developed_below y (.direct arrow))
      (fun z path => developed_below z (.onward arrow path)) (no_circle_below y (.direct arrow))
      (fun z path => no_circle_below z (.onward arrow path))
    cases List.mem_cons.mp p_in with
    | inl is_y => exact Or.inl is_y
    | inr in_passed =>
      cases all_lead p in_passed with
      | inl is_x => rw [is_x]; exact Or.inr (.direct arrow)
      | inr path => exact Or.inr (path.trans (.direct arrow))

/-- **M1.** An item is supported exactly when nothing at or below it is undeveloped and there is no
circle at or below it. The right-hand side is what a reviewer looks for by hand. -/
theorem supported_iff {x : Nat} :
    a.Supported x ↔
      (a.Developed x ∧ ∀ y, a.Reaches x y → a.Developed y) ∧
      (¬ a.Reaches x x ∧ ∀ y, a.Reaches x y → ¬ a.Reaches y y) := by
  constructor
  · intro supported
    exact ⟨⟨supported.developed, fun _ path => (supported.down path).developed⟩,
      ⟨supported.not_circular, fun _ path => (supported.down path).not_circular⟩⟩
  · intro ⟨⟨developed, developed_below⟩, ⟨no_circle, no_circle_below⟩⟩
    exact supported_of_walk _ [x] x (Nat.le_refl _) (fun p p_in => Or.inl (List.mem_singleton.mp p_in))
      developed developed_below no_circle no_circle_below

/-! ## Where the trouble is

One undeveloped claim leaves every claim above it unsupported, so a list of all unsupported claims hides the cause.
`faults` lists the places where support breaks off. `mem_faults` and `faults_complete` say that the list is exact, and
that every unsupported item rests on something in it. -/

/-- The set, and everything one arrow away from it. -/
def step (set : Nat) : Nat := set ||| bits (fun arrow => bif set.testBit arrow.1 then 1 <<< arrow.2 else 0) a.arrows

/-- The set, and everything that arrows lead to from it. -/
def spread : Nat → Nat → Nat
  | 0, set => set
  | fuel + 1, set =>
    let next := a.step set
    if next = set then set else spread fuel next

/-- The unsupported items at or below `items` that are the cause: nothing below them is unsupported
except `missing` (the end of an arrow that leads nowhere), or they lie on a circle. Items are numbered below `missing`. -/
def faults (missing : Nat) (items : List Nat) : List Nat :=
  let supported := a.supportedSet
  let seen := a.spread a.arrows.length (bits (fun x => 1 <<< x) items)
  ((List.range missing).filter fun x => seen.testBit x && !supported.testBit x).filter fun x =>
    ((a.below x).all fun y => y == missing || supported.testBit y) ||
      (a.spread a.arrows.length (bits (fun y => 1 <<< y) (a.below x))).testBit x

/-- x is where support breaks off: x is not supported, although everything below it is, or an arrow from x
leads nowhere (to `missing`), or x lies on a circle. -/
def BreaksAt (missing x : Nat) : Prop :=
  ¬ a.Supported x ∧ ((∀ y, (x, y) ∈ a.arrows → y = missing ∨ a.Supported y) ∨ a.Reaches x x)

/-- **Nothing unsupported is left unexplained.** At or below every unsupported item is a place where support breaks off. -/
theorem breaks_below {missing : Nat} (ends : ∀ y, (missing, y) ∉ a.arrows) {x : Nat} (real : x ≠ missing)
    (not_supported : ¬ a.Supported x) : ∃ c, c ≠ missing ∧ a.BreaksAt missing c ∧ (x = c ∨ a.Reaches x c) := by
  refine Classical.byContradiction fun none => not_supported ?_
  have clear : ∀ c, c ≠ missing → (x = c ∨ a.Reaches x c) → ¬ a.BreaksAt missing c :=
    fun c real at_or_below breaks => none ⟨c, real, breaks, at_or_below⟩
  -- The same argument, with `missing` taken as evidence.
  let b : Argument := { a with evidence := missing :: a.evidence }
  have same : ∀ {u v}, b.Reaches u v → a.Reaches u v := by
    intro u v path
    induction path with
    | direct arrow => exact .direct arrow
    | onward arrow _ known => exact .onward arrow known
  have developed : ∀ c, (x = c ∨ a.Reaches x c) → b.Developed c := by
    intro c at_or_below
    by_cases is : c = missing
    · exact .inl (by simp [b, is])
    · refine Classical.byContradiction fun no => clear c is at_or_below ⟨fun s => no ?_, .inl fun y arrow => ?_⟩
      · exact s.developed.imp (fun h => List.mem_cons_of_mem _ h) id
      · exact absurd (.inr ⟨y, arrow⟩) no
  have no_circle : ∀ c, (x = c ∨ a.Reaches x c) → ¬ b.Reaches c c := by
    intro c at_or_below circle
    by_cases is : c = missing
    · subst is; cases circle with
      | direct arrow => exact ends _ arrow
      | onward arrow _ => exact ends _ arrow
    · exact clear c is at_or_below ⟨fun s => s.not_circular (same circle), .inr (same circle)⟩
  have closed : b.Supported x := b.supported_iff.mpr
    ⟨⟨developed x (.inl rfl), fun y path => developed y (.inr (same path))⟩,
      ⟨no_circle x (.inl rfl), fun y path => no_circle y (.inr (same path))⟩⟩
  clear developed no_circle none not_supported
  induction closed with
  | @intro x _ _ known =>
    refine Classical.byContradiction fun no => clear x real (.inl rfl) ⟨no, .inl fun y arrow => ?_⟩
    by_cases is : y = missing
    · exact .inl is
    · exact .inr (known y arrow is fun c real at_or_below => clear c real (.inr (match at_or_below with
        | .inl eq => eq ▸ .direct arrow
        | .inr path => .onward arrow path)))

theorem step_spec {set y : Nat} : (a.step set).testBit y = true ↔
    set.testBit y = true ∨ ∃ x, (x, y) ∈ a.arrows ∧ set.testBit x = true := by
  simp only [step, Nat.testBit_or, Bool.or_eq_true, bits_spec]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨⟨x, z⟩, arrow, h⟩
    cases hx : set.testBit x with
    | false => simp [hx] at h
    | true => simp only [hx, Bool.cond_true, bit_iff] at h; subst h; exact ⟨x, arrow, hx⟩
  · rintro ⟨x, arrow, hx⟩
    exact ⟨(x, y), arrow, by simp [hx]⟩

theorem spread_succ (fuel set : Nat) :
    a.spread (fuel + 1) set = if a.step set = set then set else a.spread fuel (a.step set) := rfl

theorem spread_sound (P : Nat → Prop) (down : ∀ x y, (x, y) ∈ a.arrows → P x → P y) :
    ∀ (fuel set : Nat), (∀ x, set.testBit x = true → P x) → ∀ x, (a.spread fuel set).testBit x = true → P x
  | 0, _, h => h
  | fuel + 1, set, h => by
    rw [spread_succ]; split
    · exact h
    · exact spread_sound P down fuel _ fun y hy => (a.step_spec.mp hy).elim (h y) fun ⟨x, arrow, hx⟩ => down x y arrow (h x hx)

theorem spread_more : ∀ (fuel set : Nat) {x : Nat}, set.testBit x = true → (a.spread fuel set).testBit x = true
  | 0, _, _, h => h
  | fuel + 1, set, x, h => by
    rw [spread_succ]; split
    · exact h
    · exact spread_more fuel _ (a.step_spec.mpr (.inl h))

/-- Each round that changes the set adds the end of an arrow, so there are at most as many rounds as arrows. -/
theorem spread_closed : ∀ (fuel set : Nat), (a.targets.filter fun y => !set.testBit y).length ≤ fuel →
    ∀ x y, (x, y) ∈ a.arrows → (a.spread fuel set).testBit x = true → (a.spread fuel set).testBit y = true
  | 0, set, few, x, y, arrow, _ => by
    have none := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp few)
    have := List.filter_eq_nil_iff.mp none y (mem_targets arrow)
    simpa [spread] using this
  | fuel + 1, set, few, x, y, arrow, hx => by
    rw [spread_succ] at hx ⊢
    split at hx
    · rename_i same; rw [ite_eq_left same]; rw [← same]; exact a.step_spec.mpr (.inr ⟨x, arrow, hx⟩)
    · rename_i differs; rw [ite_eq_right differs]
      refine spread_closed fuel _ ?_ x y arrow hx
      have ⟨z, hz⟩ : ∃ z, (a.step set).testBit z ≠ set.testBit z :=
        Classical.byContradiction fun no => differs (Nat.eq_of_testBit_eq fun z =>
          Classical.byContradiction fun h => no ⟨z, h⟩)
      have old : set.testBit z = false := by
        cases h : set.testBit z with
        | false => rfl
        | true => rw [h, a.step_spec.mpr (.inl h)] at hz; exact absurd rfl hz
      have new : (a.step set).testBit z = true := by
        cases h : (a.step set).testBit z with
        | true => rfl
        | false => rw [old, h] at hz; exact absurd rfl hz
      have target : z ∈ a.targets := (a.step_spec.mp new).elim (fun h => by rw [old] at h; cases h)
        fun ⟨_, arrow, _⟩ => mem_targets arrow
      have := filter_length_lt (p := fun y => !(a.step set).testBit y) (q := fun y => !set.testBit y) a.targets
        (fun y h => by
          cases hy : set.testBit y with
          | false => rfl
          | true => simp [a.step_spec.mpr (.inl hy)] at h) target (by simp [new]) (by simp [old])
      omega

/-- `spread` finds exactly what is at or below the items. -/
theorem spread_iff {items : List Nat} {y : Nat} :
    (a.spread a.arrows.length (bits (fun x => 1 <<< x) items)).testBit y = true ↔
      ∃ x ∈ items, x = y ∨ a.Reaches x y := by
  constructor
  · refine a.spread_sound (fun y => ∃ x ∈ items, x = y ∨ a.Reaches x y) ?_ _ _ ?_ y
    · rintro u v arrow ⟨x, hx, rfl | path⟩
      · exact ⟨x, hx, .inr (.direct arrow)⟩
      · exact ⟨x, hx, .inr (path.trans (.direct arrow))⟩
    · intro z hz
      obtain ⟨x, hx, h⟩ := bits_spec _ _ _ |>.mp hz
      exact ⟨x, hx, .inl (bit_iff.mp h)⟩
  · rintro ⟨x, hx, h⟩
    have start : (a.spread a.arrows.length (bits (fun x => 1 <<< x) items)).testBit x = true :=
      a.spread_more _ _ ((bits_spec _ _ _).mpr ⟨x, hx, bit_iff.mpr rfl⟩)
    have closed := a.spread_closed a.arrows.length (bits (fun x => 1 <<< x) items)
      (Nat.le_trans (List.length_filter_le _ _) (by simp [targets]))
    rcases h with rfl | path
    · exact start
    · clear hx
      induction path with
      | direct arrow => exact closed _ _ arrow start
      | onward arrow _ known => exact known (closed _ _ arrow start)

/-- **The list is exact.** `faults` gives the places at or below the items where support breaks off, all of them and no others. -/
theorem mem_faults (settled : a.settled = true) {missing : Nat} {items : List Nat} {c : Nat} :
    c ∈ a.faults missing items ↔
      c < missing ∧ (∃ x ∈ items, x = c ∨ a.Reaches x c) ∧ a.BreaksAt missing c := by
  have bit : ∀ y, a.supportedSet.testBit y = true ↔ a.Supported y := fun _ => a.supported_iff_bit settled
  have circle : (a.spread a.arrows.length (bits (fun y => 1 <<< y) (a.below c))).testBit c = true ↔ a.Reaches c c := by
    rw [spread_iff]
    constructor
    · rintro ⟨y, hy, rfl | path⟩
      · exact .direct (mem_below.mp hy)
      · exact .onward (mem_below.mp hy) path
    · intro path
      cases path with
      | direct arrow => exact ⟨c, mem_below.mpr arrow, .inl rfl⟩
      | onward arrow rest => exact ⟨_, mem_below.mpr arrow, .inr rest⟩
  have not_bit : (!a.supportedSet.testBit c) = true ↔ ¬ a.Supported c := by rw [← bit]; simp
  simp only [faults, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, spread_iff, circle, not_bit,
    List.all_eq_true, beq_iff_eq, bit, mem_below, BreaksAt, and_assoc]

/-- Every arrow starts at an item below `missing`, and so are the items asked about. -/
def numbered (missing : Nat) (items : List Nat) : Bool :=
  a.arrows.all (fun arrow => Nat.blt arrow.1 missing && Nat.ble arrow.2 missing) && items.all fun x => Nat.blt x missing

/-- **The list is complete.** Every unsupported item is in the list, or rests on something in it. -/
theorem faults_complete (settled : a.settled = true) {missing : Nat} {items : List Nat}
    (numbered : a.numbered missing items = true) {x : Nat} (asked : x ∈ items) :
    a.Supported x ∨ ∃ c ∈ a.faults missing items, x = c ∨ a.Reaches x c := by
  simp only [Argument.numbered, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, Nat.ble_eq] at numbered
  refine Classical.byContradiction fun no => ?_
  have ⟨no_support, unnamed⟩ := not_or.mp no
  have x_lt := numbered.2 x asked
  have ⟨c, real, breaks, at_or_below⟩ := a.breaks_below (missing := missing)
    (fun y arrow => Nat.lt_irrefl _ (numbered.1 _ arrow).1) (Nat.ne_of_lt x_lt) no_support
  have upto : ∀ {u v}, a.Reaches u v → v ≤ missing := by
    intro u v path
    induction path with
    | direct arrow => exact (numbered.1 _ arrow).2
    | onward _ _ known => exact known
  have c_lt : c < missing := at_or_below.elim (fun eq => eq ▸ x_lt)
    fun path => Nat.lt_of_le_of_ne (upto path) real
  exact unnamed ⟨c, (a.mem_faults settled).mpr ⟨c_lt, ⟨x, asked, at_or_below⟩, breaks⟩, at_or_below⟩

/-! ### The same for one model, at a cost the kernel can bear

`faults` looks for a circle from every unsupported item, which is too slow inside a proof. `confirms` takes the list as given.
It checks each named place, and then goes up from all of them at once to see that this covers whatever lacks support. -/

def flip : Argument := { a with arrows := a.arrows.map fun arrow => (arrow.2, arrow.1) }

theorem flip_reaches {x y : Nat} (path : a.flip.Reaches x y) : a.Reaches y x := by
  have turn : ∀ {u v}, (u, v) ∈ a.flip.arrows → (v, u) ∈ a.arrows := by
    intro u v h
    obtain ⟨⟨_, _⟩, arrow, eq⟩ := List.mem_map.mp h
    cases eq; exact arrow
  induction path with
  | direct arrow => exact .direct (turn arrow)
  | onward arrow _ known => exact known.trans (.direct (turn arrow))

/-- Everything below c. -/
def under (c : Nat) : Nat := a.spread a.arrows.length (bits (fun y => 1 <<< y) (a.below c))

theorem under_iff {c y : Nat} : (a.under c).testBit y = true ↔ a.Reaches c y := by
  rw [under, spread_iff]
  constructor
  · rintro ⟨z, hz, rfl | path⟩
    · exact .direct (mem_below.mp hz)
    · exact .onward (mem_below.mp hz) path
  · intro path
    cases path with
    | direct arrow => exact ⟨y, mem_below.mpr arrow, .inl rfl⟩
    | onward arrow rest => exact ⟨_, mem_below.mpr arrow, .inr rest⟩

/-- Items on a circle. What is both below and above c shares a circle with it, so each circle is walked once. -/
def circles : List Nat → Nat → Nat
  | [], found => found
  | c :: rest, found => circles rest (bif found.testBit c then found else found ||| (a.under c &&& a.flip.under c))

theorem circles_sound : ∀ (items : List Nat) (found : Nat), (∀ x, found.testBit x = true → a.Reaches x x) →
    ∀ x, (a.circles items found).testBit x = true → a.Reaches x x
  | [], _, h => h
  | c :: rest, found, h => circles_sound rest _ fun x hx => by
    cases hc : found.testBit c with
    | true => simp only [hc, Bool.cond_true] at hx; exact h x hx
    | false =>
      simp only [hc, Bool.cond_false, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at hx
      exact hx.elim (h x) fun ⟨down, up⟩ => (a.flip_reaches (a.flip.under_iff.mp up)).trans (a.under_iff.mp down)

def confirms (missing : Nat) (items named : List Nat) : Bool :=
  let supported := a.supportedSet
  -- One pass over the arrows for all named items together.
  let blocked := a.openItems (supported ||| 1 <<< missing)
  let circling := a.circles (named.filter blocked.testBit) 0
  let covered := supported ||| a.flip.spread a.arrows.length (bits (fun c => 1 <<< c) named)
  a.settled && (named.all fun c => !supported.testBit c && (!blocked.testBit c || circling.testBit c)) && items.all covered.testBit

/-- **The list for one model.** Support breaks off at every named item, and every unsupported item rests on one of them. -/
theorem breaks_exactly_at {missing : Nat} {items named : List Nat} (checked : a.confirms missing items named = true) :
    (∀ c ∈ named, a.BreaksAt missing c) ∧
      ∀ x ∈ items, a.Supported x ∨ ∃ c ∈ named, x = c ∨ a.Reaches x c := by
  simp only [confirms, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Nat.testBit_or] at checked
  obtain ⟨⟨settled, places⟩, covered⟩ := checked
  have bit : ∀ y, a.supportedSet.testBit y = true ↔ a.Supported y := fun _ => a.supported_iff_bit settled
  refine ⟨fun c named => ⟨fun s => ?_, ?_⟩, fun x asked => (covered x asked).imp (bit x).mp fun h => ?_⟩
  · have := (places c named).1; rw [(bit c).mpr s] at this; cases this
  · refine (places c named).2.imp (fun h y arrow => ?_)
      (a.circles_sound _ 0 (by simp) c)
    cases hy : (a.supportedSet ||| 1 <<< missing).testBit y with
    | true =>
      rw [Nat.testBit_or, Bool.or_eq_true, bit_iff, bit] at hy
      exact hy.elim .inr fun eq => .inl eq.symm
    | false => rw [(a.openItemsspec).mpr ⟨y, arrow, hy⟩] at h; cases h
  · refine a.flip.spread_sound (fun x => ∃ c ∈ named, x = c ∨ a.Reaches x c) ?_ _ _ ?_ x h
    · rintro u v arrow ⟨c, hc, h⟩
      have back := a.flip_reaches (.direct arrow)
      exact ⟨c, hc, .inr (h.elim (fun eq => eq ▸ back) back.trans)⟩
    · intro z hz
      obtain ⟨c, hc, h⟩ := (bits_spec _ _ _).mp hz
      exact ⟨c, hc, .inl (bit_iff.mp h).symm⟩

/-! ## Taking evidence away -/

/-- The same argument after the evidence `gone` is no longer accepted. The items and arrows stay. -/
def withdraw (gone : List Nat) : Argument :=
  { a with evidence := a.evidence.filter fun e => !gone.contains e }

/-- **Exact impact of withdrawing evidence.** If the withdrawn items rest on nothing else, a claim is
still supported exactly when it was supported before and neither is, nor rests on, a withdrawn item. -/
theorem withdraw_iff {gone : List Nat} (leaf : ∀ e ∈ gone, ∀ y, (e, y) ∉ a.arrows) {x : Nat} :
    (a.withdraw gone).Supported x ↔
      a.Supported x ∧ ∀ e ∈ gone, x ≠ e ∧ ¬ a.Reaches x e := by
  constructor
  · intro h
    induction h with
    | @intro x dev _ ih =>
      have dev' : a.Developed x := dev.imp (fun h => (List.mem_filter.mp h).1) id
      refine ⟨.intro dev' fun y hy => (ih y hy).1, fun e he => ⟨?_, ?_⟩⟩
      · rintro rfl
        rcases dev with h | ⟨y, hy⟩
        · have := (List.mem_filter.mp h).2
          simp [he] at this
        · exact leaf _ he y hy
      · intro path
        cases path with
        | direct arrow => exact ((ih _ arrow).2 e he).1 rfl
        | onward arrow rest => exact ((ih _ arrow).2 e he).2 rest
  · rintro ⟨h, clear⟩
    induction h with
    | @intro x dev _ ih =>
      refine .intro ?_ fun y hy => ih y hy fun e he =>
        ⟨fun eq => (clear e he).2 (eq ▸ .direct hy), fun path => (clear e he).2 (.onward hy path)⟩
      refine dev.imp (fun h => List.mem_filter.mpr ⟨h, ?_⟩) id
      have : x ∉ gone := fun hx => (clear x hx).1 rfl
      simp [this]

/-- The claims that lose support are exactly the supported ones that are, or rest on, a withdrawn item. -/
theorem lost_iff {gone : List Nat} (leaf : ∀ e ∈ gone, ∀ y, (e, y) ∉ a.arrows) {x : Nat} :
    (a.Supported x ∧ ¬ (a.withdraw gone).Supported x) ↔
      a.Supported x ∧ ∃ e ∈ gone, x = e ∨ a.Reaches x e := by
  rw [withdraw_iff leaf]
  constructor
  · rintro ⟨h, no⟩
    refine ⟨h, Classical.byContradiction fun none => no ⟨h, fun e he => ⟨?_, ?_⟩⟩⟩
    · exact fun eq => none ⟨e, he, .inl eq⟩
    · exact fun path => none ⟨e, he, .inr path⟩
  · rintro ⟨h, e, he, hit⟩
    exact ⟨h, fun ⟨_, clear⟩ => hit.elim (clear e he).1 (clear e he).2⟩

end Argument
end WebGMELean
