import WebGMELean.Reach

/-!
# What a run is

`always`, `never` and `eventually` range over the runs of a language (docs/always.md). For a language with steps
(discrete runs), a run starts in a start state and moves along steps. Which runs count is part of the language and
its theory says it:

* `progress`, when a run may stop:
  - `events`: only where no step leads out (some event always comes);
  - `forced`: anywhere, unless a forced step leads out (no input need ever arrive);
  - `steps n`: after `n` steps, or earlier where no step leads out.
* `loops`, which runs that go on forever count:
  - `kept`: all of them;
  - `fair`: those that, passing a state again and again, take each step out of it again and again;
  - `dropped`: none.

A run is the state after each step; `has k` says that the run has a `k`-th state. Then `always P` holds when every
state of every run meets `P`, and `eventually P` when every run comes to a state that meets `P`. This file defines
that, and proves for each setting a description that can be computed (`always_iff`, `eventually_iff`, ...).

Only Lean's core library is used, and `Reach.lean`.
-/

namespace WebGMELean.Runs

/-- The steps of a language in one model, between states numbered as nodes are, and those that are forced. -/
structure Graph where
  steps : List (Nat × Nat)
  forced : List (Nat × Nat)

inductive Progress
  | events
  | forced
  | steps (n : Nat)
  deriving DecidableEq

inductive Loops
  | kept
  | fair
  | dropped
  deriving DecidableEq

variable (g : Graph)

namespace Graph

def Step (x y : Nat) : Prop := (x, y) ∈ g.steps

/-- No step leads out. -/
def Stuck (x : Nat) : Prop := ∀ y, ¬ g.Step x y

def Forced (x y : Nat) : Prop := g.Step x y ∧ (x, y) ∈ g.forced

/-- No forced step leads out. -/
def Free (x : Nat) : Prop := ∀ y, ¬ g.Forced x y

/-- Where a run may stop. -/
def MayStop : Progress → Nat → Prop
  | .events, x => g.Stuck x
  | .forced, x => g.Free x
  | .steps _, x => g.Stuck x

end Graph

/-- A sequence of states; `has k` says that it has a `k`-th one. -/
structure Run where
  state : Nat → Nat
  has : Nat → Prop
  has_zero : has 0
  has_down : ∀ k, has (k + 1) → has k

/-- It goes on forever. -/
def Run.Forever (r : Run) : Prop := ∀ k, r.has k

/-- Passing `x` again and again, it takes the step to `y` again and again. -/
def Run.Fair (g : Graph) (r : Run) : Prop :=
  ∀ x y, g.Step x y → (∀ k, ∃ j, k ≤ j ∧ r.state j = x) → ∀ k, ∃ j, k ≤ j ∧ r.state j = x ∧ r.state (j + 1) = y

/-- `r` is a run of the language from one of `starts`. -/
structure IsRun (starts : List Nat) (p : Progress) (l : Loops) (r : Run) : Prop where
  start : r.state 0 ∈ starts
  step : ∀ k, r.has (k + 1) → g.Step (r.state k) (r.state (k + 1))
  stop : ∀ k, r.has k → ¬ r.has (k + 1) → g.MayStop p (r.state k) ∨ (∃ n, p = .steps n ∧ k = n)
  bound : ∀ n, p = .steps n → ∀ k, r.has k → k ≤ n
  loops : r.Forever → match l with
    | .kept => True
    | .fair => r.Fair g
    | .dropped => False

/-- `always P`: every state of every run meets `P`. -/
def Always (starts : List Nat) (p : Progress) (l : Loops) (P : Nat → Prop) : Prop :=
  ∀ r, IsRun g starts p l r → ∀ k, r.has k → P (r.state k)

/-- `eventually P`: every run comes to a state that meets `P`. -/
def Eventually (starts : List Nat) (p : Progress) (l : Loops) (P : Nat → Prop) : Prop :=
  ∀ r, IsRun g starts p l r → ∃ k, r.has k ∧ P (r.state k)

/-- `never P` is `always` not `P`. -/
def Never (starts : List Nat) (p : Progress) (l : Loops) (P : Nat → Prop) : Prop :=
  Always g starts p l fun x => ¬ P x

/-! ## Building runs -/

/-- There is a path of `n` steps from one of `starts` to `y`. -/
def Reaches (starts : List Nat) (n y : Nat) : Prop :=
  ∃ pre : Nat → Nat, pre 0 ∈ starts ∧ pre n = y ∧ ∀ k, k < n → g.Step (pre k) (pre (k + 1))

theorem Run.has_le (r : Run) {j k : Nat} (h : r.has k) (le : j ≤ k) : r.has j := by
  induction k with
  | zero => exact (Nat.le_zero.mp le) ▸ h
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le le with lt | eq
    · exact ih (r.has_down k h) (Nat.le_of_lt_succ lt)
    · exact eq ▸ h

/-- Every state of a run is reached by a path, the run up to it. -/
theorem reaches_of_run {starts p l r} (run : IsRun g starts p l r) {k : Nat} (h : r.has k) :
    Reaches g starts k (r.state k) :=
  ⟨r.state, run.start, rfl, fun j lt => run.step j (r.has_le h lt)⟩

/-- Follow `pre` for `n` steps, then take `next k x` from the state `x` after `k` steps. -/
def seq (pre : Nat → Nat) (n : Nat) (next : Nat → Nat → Nat) : Nat → Nat
  | 0 => pre 0
  | k + 1 => if k + 1 ≤ n then pre (k + 1) else next k (seq pre n next k)

theorem seq_succ {pre : Nat → Nat} {n : Nat} {next : Nat → Nat → Nat} {k : Nat} (le : n ≤ k) :
    seq pre n next (k + 1) = next k (seq pre n next k) := by
  show (if k + 1 ≤ n then pre (k + 1) else next k (seq pre n next k)) = _
  rw [if_neg (by omega)]

theorem seq_le {pre : Nat → Nat} {n : Nat} {next : Nat → Nat → Nat} : ∀ {k : Nat}, k ≤ n → seq pre n next k = pre k
  | 0, _ => rfl
  | k + 1, le => by show (if k + 1 ≤ n then pre (k + 1) else next k (seq pre n next k)) = _; rw [if_pos le]

/-- The run that follows `pre` for `n` steps, then `next`, and stops at the first index from `n` on where `Stop`
holds. -/
def build (pre : Nat → Nat) (n : Nat) (next : Nat → Nat → Nat) (Stop : Nat → Prop) : Run where
  state := seq pre n next
  has k := ∀ j, n ≤ j → j < k → ¬ Stop j
  has_zero := fun _ _ lt => absurd lt (Nat.not_lt_zero _)
  has_down := fun _ h j le lt => h j le (Nat.lt_succ_of_lt lt)

section build
variable {pre : Nat → Nat} {n : Nat} {next : Nat → Nat → Nat} {Stop : Nat → Prop}

theorem build_has_le {k : Nat} (le : k ≤ n) : (build pre n next Stop).has k := fun _ h lt => absurd (Nat.lt_of_lt_of_le lt le) (Nat.not_lt.mpr h)

theorem build_state_le {k : Nat} (le : k ≤ n) : (build pre n next Stop).state k = pre k := seq_le le

theorem build_step (hpre : ∀ k, k < n → g.Step (pre k) (pre (k + 1)))
    (hnext : ∀ j, n ≤ j → ¬ Stop j → g.Step (seq pre n next j) (next j (seq pre n next j))) {k : Nat}
    (h : (build pre n next Stop).has (k + 1)) :
    g.Step ((build pre n next Stop).state k) ((build pre n next Stop).state (k + 1)) := by
  show g.Step (seq pre n next k) (seq pre n next (k + 1))
  rcases Nat.lt_or_ge k n with lt | ge
  · rw [seq_le (Nat.le_of_lt lt), seq_le (Nat.succ_le_of_lt lt)]; exact hpre k lt
  · rw [seq_succ ge]; exact hnext k ge (h k ge (Nat.lt_succ_self k))

theorem build_stop {k : Nat} (h : (build pre n next Stop).has k) (h' : ¬ (build pre n next Stop).has (k + 1)) :
    n ≤ k ∧ Stop k := by
  simp only [build] at h h'
  apply Classical.byContradiction; intro no
  apply h'; intro j le lt stop
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with lt' | rfl
  · exact h j le lt' stop
  · exact no ⟨le, stop⟩

end build

open Classical in
/-- Some step out of `x`, if there is one. -/
noncomputable def anyStep (x : Nat) : Nat := if h : ∃ y, g.Step x y then Classical.choose h else x

theorem anyStep_step {x : Nat} (h : ¬ g.Stuck x) : g.Step x (anyStep g x) := by
  have e : ∃ y, g.Step x y := Classical.byContradiction fun no => h fun y s => no ⟨y, s⟩
  simp only [anyStep, e, dif_pos]; exact Classical.choose_spec e

/-! ## `always` -/

/-- Runs that may stop where they are stuck, or earlier: `events` and `forced`. -/
def StopsWhenStuck : Progress → Prop
  | .events | .forced => True
  | .steps _ => False

theorem mayStop_of_stuck {p : Progress} {x : Nat} (h : g.Stuck x) : g.MayStop p x := by
  cases p with
  | events => exact h
  | forced => exact fun y f => h y f.1
  | steps _ => exact h

/-- **`always`, loops kept.** With `events` or `forced`, `always P` holds when every state that a path from a start
reaches meets `P`. -/
theorem always_iff {starts : List Nat} {p : Progress} (hp : StopsWhenStuck p) {P : Nat → Prop} :
    Always g starts p .kept P ↔ ∀ n y, Reaches g starts n y → P y := by
  constructor
  · intro h n y ⟨pre, start, last, steps⟩
    let r := build pre n (fun _ => anyStep g) fun j => g.Stuck (seq pre n (fun _ => anyStep g) j)
    have run : IsRun g starts p .kept r := {
      start := by rw [build_state_le (Nat.zero_le _)]; exact start
      step := fun k hk => build_step g steps (fun j _ ns => anyStep_step g ns) hk
      stop := fun k hk hk' => Or.inl (mayStop_of_stuck g (build_stop hk hk').2)
      bound := fun m e => by cases p <;> simp_all [StopsWhenStuck]
      loops := fun _ => trivial }
    have := h r run n (build_has_le (Nat.le_refl _))
    rwa [build_state_le (Nat.le_refl _), last] at this
  · intro h r run k hk
    exact h k _ (reaches_of_run g run hk)

/-! ## `eventually` -/

/-- From `x`, every run comes to a state that meets `P`: `x` meets it, or the run cannot stop at `x` and every step
leads to such a state. -/
inductive Hits (p : Progress) (P : Nat → Prop) : Nat → Prop
  | here {x : Nat} : P x → Hits p P x
  | next {x : Nat} : ¬ g.MayStop p x → (∀ y, g.Step x y → Hits p P y) → Hits p P x

/-- A run at a state where it may not stop goes on. -/
theorem run_goes_on {starts p l r} (run : IsRun g starts p l r) (hp : StopsWhenStuck p) {k : Nat} (h : r.has k)
    (no : ¬ g.MayStop p (r.state k)) : r.has (k + 1) := by
  apply Classical.byContradiction; intro h'
  rcases run.stop k h h' with stop | ⟨n, e, _⟩
  · exact no stop
  · cases p <;> simp_all [StopsWhenStuck]

theorem hits_run {starts p l r} (run : IsRun g starts p l r) (hp : StopsWhenStuck p) {P : Nat → Prop} {x : Nat}
    (hx : Hits g p P x) : ∀ k, r.has k → r.state k = x → ∃ j, r.has j ∧ P (r.state j) := by
  induction hx with
  | here px => intro k hk e; exact ⟨k, hk, e ▸ px⟩
  | next no _ ih =>
    intro k hk e
    have more := run_goes_on g run hp hk (e ▸ no)
    exact ih _ (e ▸ run.step k more) (k + 1) more rfl

open Classical in
/-- A step to a state from which some run avoids `P`, if there is one. -/
noncomputable def badStep (Bad : Nat → Nat → Prop) (k x : Nat) : Nat :=
  if h : ∃ y, g.Step x y ∧ Bad k y then Classical.choose h else x

theorem badStep_spec {Bad : Nat → Nat → Prop} {k x : Nat} (h : ∃ y, g.Step x y ∧ Bad k y) :
    g.Step x (badStep g Bad k x) ∧ Bad k (badStep g Bad k x) := by
  simp only [badStep, h, dif_pos]; exact Classical.choose_spec h

/-- **`eventually`, loops kept.** With `events` or `forced`, `eventually P` holds when every run from every start
comes to `P` in the sense of `Hits`. -/
theorem eventually_iff {starts : List Nat} {p : Progress} (hp : StopsWhenStuck p) {P : Nat → Prop} :
    Eventually g starts p .kept P ↔ ∀ s ∈ starts, Hits g p P s := by
  constructor
  · intro h s hs
    apply Classical.byContradiction; intro bad
    let Bad : Nat → Nat → Prop := fun _ y => ¬ Hits g p P y
    let next := badStep g Bad
    let Stop : Nat → Prop := fun j => ¬ ∃ y, g.Step (seq (fun _ => s) 0 next j) y ∧ Bad j y
    let r := build (fun _ => s) 0 next Stop
    have inv : ∀ k, r.has k → ¬ Hits g p P (r.state k) := by
      intro k
      induction k with
      | zero => intro _; exact bad
      | succ k ih =>
        intro hk
        have more : ∃ y, g.Step (seq (fun _ => s) 0 next k) y ∧ Bad k y :=
          Classical.byContradiction fun no => hk k (Nat.zero_le _) (Nat.lt_succ_self k) no
        show ¬ Hits g p P (seq (fun _ => s) 0 next (k + 1))
        rw [seq_succ (Nat.zero_le _)]; exact (badStep_spec g more).2
    have run : IsRun g starts p .kept r := {
      start := hs
      step := fun k hk => build_step g (fun _ lt => absurd lt (Nat.not_lt_zero _))
        (fun j _ ns => (badStep_spec g (Classical.byContradiction ns)).1) hk
      stop := by
        intro k hk hk'
        left
        have none := (build_stop hk hk').2
        have nh := inv k hk
        apply Classical.byContradiction; intro no
        exact nh (Hits.next no fun y st => Classical.byContradiction fun hy => none ⟨y, st, hy⟩)
      bound := fun m e => by cases p <;> simp_all [StopsWhenStuck]
      loops := fun _ => trivial }
    obtain ⟨k, hk, pk⟩ := h r run
    exact inv k hk (Hits.here pk)
  · intro h r run
    exact hits_run g run hp (h _ run.start) 0 r.has_zero rfl

/-! ## At most `m` steps -/

/-- **`always`, at most `m` steps.** Every state that a path of at most `m` steps from a start reaches meets `P`.
Runs this short never go on forever, so `loops` does not matter. -/
theorem always_steps_iff {starts : List Nat} {m : Nat} {l : Loops} {P : Nat → Prop} :
    Always g starts (.steps m) l P ↔ ∀ n y, n ≤ m → Reaches g starts n y → P y := by
  constructor
  · intro h n y le ⟨pre, start, last, steps⟩
    let next : Nat → Nat → Nat := fun _ => anyStep g
    let Stop : Nat → Prop := fun j => g.Stuck (seq pre n next j) ∨ m ≤ j
    let r := build pre n next Stop
    have bounded : ∀ k, r.has k → k ≤ m := fun k hk =>
      Nat.not_lt.mp fun lt => hk m le lt (Or.inr (Nat.le_refl _))
    have run : IsRun g starts (.steps m) l r := {
      start := by rw [build_state_le (Nat.zero_le _)]; exact start
      step := fun k hk => build_step g steps (fun j _ ns => anyStep_step g fun st => ns (Or.inl st)) hk
      stop := by
        intro k hk hk'
        rcases (build_stop hk hk').2 with st | ge
        · exact Or.inl st
        · exact Or.inr ⟨m, rfl, Nat.le_antisymm (bounded k hk) ge⟩
      bound := fun m' e k hk => by cases e; exact bounded k hk
      loops := fun forever => absurd (bounded (m + 1) (forever (m + 1))) (Nat.not_succ_le_self m) }
    have := h r run n (build_has_le (Nat.le_refl _))
    rwa [build_state_le (Nat.le_refl _), last] at this
  · intro h r run k hk
    exact h k _ (run.bound m rfl k hk) (reaches_of_run g run hk)

/-- From `x`, within `i` more steps every run comes to `P`. -/
inductive HitsIn (P : Nat → Prop) : Nat → Nat → Prop
  | here {i x : Nat} : P x → HitsIn P i x
  | next {i x : Nat} : ¬ g.Stuck x → (∀ y, g.Step x y → HitsIn P i y) → HitsIn P (i + 1) x

theorem hitsIn_run {starts m l r} (run : IsRun g starts (.steps m) l r) {P : Nat → Prop} {i x : Nat}
    (hx : HitsIn g P i x) : ∀ k, k + i ≤ m → r.has k → r.state k = x → ∃ j, r.has j ∧ P (r.state j) := by
  induction hx with
  | here px => intro k _ hk e; exact ⟨k, hk, e ▸ px⟩
  | @next i x no _ ih =>
    intro k le hk e
    have more : r.has (k + 1) := by
      apply Classical.byContradiction; intro h'
      rcases run.stop k hk h' with st | ⟨n, en, ek⟩
      · exact no (e ▸ st)
      · cases en; omega
    exact ih _ (e ▸ run.step k more) (k + 1) (by omega) more rfl

/-- **`eventually`, at most `m` steps.** Every run from every start comes to `P` within `m` steps, and none is stuck
before. -/
theorem eventually_steps_iff {starts : List Nat} {m : Nat} {l : Loops} {P : Nat → Prop} :
    Eventually g starts (.steps m) l P ↔ ∀ s ∈ starts, HitsIn g P m s := by
  constructor
  · intro h s hs
    apply Classical.byContradiction; intro bad
    let Bad : Nat → Nat → Prop := fun k y => ¬ HitsIn g P (m - (k + 1)) y
    let next := badStep g Bad
    let Stop : Nat → Prop := fun j => (¬ ∃ y, g.Step (seq (fun _ => s) 0 next j) y ∧ Bad j y) ∨ m ≤ j
    let r := build (fun _ => s) 0 next Stop
    have bounded : ∀ k, r.has k → k ≤ m := fun k hk =>
      Nat.not_lt.mp fun lt => hk m (Nat.zero_le _) lt (Or.inr (Nat.le_refl _))
    have inv : ∀ k, r.has k → ¬ HitsIn g P (m - k) (r.state k) := by
      intro k
      induction k with
      | zero => intro _; exact bad
      | succ k ih =>
        intro hk
        have more : ∃ y, g.Step (seq (fun _ => s) 0 next k) y ∧ Bad k y :=
          Classical.byContradiction fun no => hk k (Nat.zero_le _) (Nat.lt_succ_self k) (Or.inl no)
        show ¬ HitsIn g P (m - (k + 1)) (seq (fun _ => s) 0 next (k + 1))
        rw [seq_succ (Nat.zero_le _)]; exact (badStep_spec g more).2
    have run : IsRun g starts (.steps m) l r := {
      start := hs
      step := fun k hk => build_step g (fun _ lt => absurd lt (Nat.not_lt_zero _))
        (fun j _ ns => (badStep_spec g (Classical.byContradiction fun no => ns (Or.inl no))).1) hk
      stop := by
        intro k hk hk'
        rcases (build_stop hk hk').2 with none | ge
        · rcases Nat.lt_or_ge k m with lt | ge
          · left
            have nh := inv k hk
            have e : m - k = m - (k + 1) + 1 := by omega
            rw [e] at nh
            intro y st
            apply nh
            refine HitsIn.next (fun stuck => stuck y st) fun z sz => ?_
            exact Classical.byContradiction fun hz => none ⟨z, sz, hz⟩
          · exact Or.inr ⟨m, rfl, Nat.le_antisymm (bounded k hk) ge⟩
        · exact Or.inr ⟨m, rfl, Nat.le_antisymm (bounded k hk) ge⟩
      bound := fun m' e k hk => by cases e; exact bounded k hk
      loops := fun forever => absurd (bounded (m + 1) (forever (m + 1))) (Nat.not_succ_le_self m) }
    obtain ⟨k, hk, pk⟩ := h r run
    exact inv k hk (HitsIn.here pk)
  · intro h r run
    exact hitsIn_run g run (h _ run.start) 0 (by omega) r.has_zero rfl

/-! ## Loops dropped: only runs that end -/

/-- From `x`, a path through states that do not meet `P` leads to a state that meets `Goal`. -/
inductive Avoids (P Goal : Nat → Prop) : Nat → Prop
  | goal {x : Nat} : ¬ P x → Goal x → Avoids P Goal x
  | step {x y : Nat} : ¬ P x → g.Step x y → Avoids P Goal y → Avoids P Goal x

/-- From `x`, a path through states that do not meet `P` leads to a state where a run may stop. -/
def Escapes (p : Progress) (P : Nat → Prop) : Nat → Prop := Avoids g P (g.MayStop p)

/-- Some run from `x` ends. -/
def CanStop (p : Progress) (x : Nat) : Prop := Escapes g p (fun _ => False) x

theorem avoids_mono {P G H : Nat → Prop} (gh : ∀ x, G x → H x) {x : Nat} (h : Avoids g P G x) : Avoids g P H x := by
  induction h with
  | goal np gx => exact Avoids.goal np (gh _ gx)
  | step np st _ ih => exact Avoids.step np st ih

/-- A sequence of steps that never meets `P` and ends at `Goal` avoids `P` until `Goal`. -/
theorem avoids_of_seq {P G : Nat → Prop} (f : Nat → Nat) (j : Nat) (steps : ∀ i, i < j → g.Step (f i) (f (i + 1)))
    (ok : ∀ i, i ≤ j → ¬ P (f i)) (goal : G (f j)) : Avoids g P G (f 0) := by
  have : ∀ d i, i + d = j → Avoids g P G (f i) := by
    intro d
    induction d with
    | zero => intro i e; simp only [Nat.add_zero] at e; subst e; exact Avoids.goal (ok i (Nat.le_refl _)) goal
    | succ d ih => intro i e; exact Avoids.step (ok i (by omega)) (steps i (by omega)) (ih (i + 1) (by omega))
  exact this j 0 (by omega)

theorem escapes_path {p : Progress} {P : Nat → Prop} {x : Nat} (h : Escapes g p P x) :
    ∃ (n : Nat) (pre : Nat → Nat), pre 0 = x ∧ (∀ k, k < n → g.Step (pre k) (pre (k + 1))) ∧ (∀ k, k ≤ n → ¬ P (pre k)) ∧
      g.MayStop p (pre n) := by
  induction h with
  | @goal x np st => exact ⟨0, fun _ => x, rfl, fun _ lt => absurd lt (Nat.not_lt_zero _), fun k le => by
      simp only [Nat.le_zero.mp le]; exact np, st⟩
  | @step x y np st _ ih =>
    obtain ⟨n, pre, first, steps, ok, last⟩ := ih
    refine ⟨n + 1, fun k => match k with | 0 => x | k + 1 => pre k, rfl, ?_, ?_, last⟩
    · intro k lt
      cases k with
      | zero => show g.Step x (pre 0); rw [first]; exact st
      | succ k => exact steps k (by omega)
    · intro k le
      cases k with
      | zero => exact np
      | succ k => exact ok k (by omega)

theorem run_last {r : Run} (h : ¬ r.Forever) : ∃ j, r.has j ∧ ¬ r.has (j + 1) := by
  have ⟨k, hk⟩ : ∃ k, ¬ r.has k := Classical.byContradiction fun no => h fun k =>
    Classical.byContradiction fun nk => no ⟨k, nk⟩
  induction k with
  | zero => exact absurd r.has_zero hk
  | succ k ih => exact (Classical.em (r.has k)).elim (fun h' => ⟨k, h', hk⟩) ih

/-- The end of a run that ends, from any of its states, escapes `P` if it never meets it. -/
theorem escapes_tail {starts p l r} (run : IsRun g starts p l r) (hp : StopsWhenStuck p) {P : Nat → Prop} {j : Nat}
    (hj : r.has j) (hj' : ¬ r.has (j + 1)) (none : ∀ i, i ≤ j → ¬ P (r.state i)) :
    ∀ d i, i + d = j → Escapes g p P (r.state i) := by
  intro d
  induction d with
  | zero =>
    intro i e
    simp only [Nat.add_zero] at e; subst e
    rcases run.stop i hj hj' with st | ⟨n, en, _⟩
    · exact Avoids.goal (none i (Nat.le_refl _)) st
    · cases p <;> simp_all [StopsWhenStuck]
  | succ d ih =>
    intro i e
    exact Avoids.step (none i (by omega)) (run.step i (r.has_le hj (by omega))) (ih (i + 1) (by omega))

/-- The run that follows `pre` for `n` steps and stops there. -/
theorem path_run {starts : List Nat} {p : Progress} {l : Loops} {pre : Nat → Nat} {n : Nat} (start : pre 0 ∈ starts)
    (steps : ∀ k, k < n → g.Step (pre k) (pre (k + 1))) (last : g.MayStop p (pre n))
    (le : ∀ m, p = .steps m → n ≤ m) :
    IsRun g starts p l (build pre n (fun _ x => x) fun _ => True) ∧
      ∀ k, (build pre n (fun _ x => x) fun _ => True).has k → k ≤ n := by
  have bounded : ∀ k, (build pre n (fun _ x => x) fun _ => True).has k → k ≤ n :=
    fun k hk => Nat.not_lt.mp fun lt => hk n (Nat.le_refl _) lt trivial
  refine ⟨{
    start := by rw [build_state_le (Nat.zero_le _)]; exact start
    step := fun k hk => build_step g steps (fun _ _ no => absurd trivial no) hk
    stop := fun k hk hk' => by
      have e : k = n := Nat.le_antisymm (bounded k hk) (build_stop hk hk').1
      left; rw [e, build_state_le (Nat.le_refl _)]; exact last
    bound := fun m e k hk => Nat.le_trans (bounded k hk) (le m e)
    loops := fun forever => absurd (bounded (n + 1) (forever (n + 1))) (Nat.not_succ_le_self n) }, bounded⟩

/-- **`always`, loops dropped.** Every state that a path from a start reaches, and from which some run ends, meets
`P`. -/
theorem always_dropped_iff {starts : List Nat} {p : Progress} (hp : StopsWhenStuck p) {P : Nat → Prop} :
    Always g starts p .dropped P ↔ ∀ n y, Reaches g starts n y → CanStop g p y → P y := by
  constructor
  · intro h n y ⟨pre1, start, last1, steps1⟩ stops
    obtain ⟨n2, pre2, first2, steps2, _, last2⟩ := escapes_path g stops
    let pre : Nat → Nat := fun k => if k ≤ n then pre1 k else pre2 (k - n)
    have run := path_run g (l := .dropped) (pre := pre) (n := n + n2) (by simp [pre]; exact start)
      (fun k lt => by
        simp only [pre]
        by_cases a : k + 1 ≤ n
        · rw [if_pos (by omega), if_pos a]; exact steps1 k (by omega)
        · rw [if_neg a]
          by_cases b : k ≤ n
          · rw [if_pos b]
            have e : k = n := by omega
            subst e; rw [last1, ← first2, show k + 1 - k = 0 + 1 by omega]; exact steps2 0 (by omega)
          · rw [if_neg b, show k + 1 - n = (k - n) + 1 by omega]; exact steps2 (k - n) (by omega))
      (by
        simp only [pre]
        by_cases z : n2 = 0
        · subst z; rw [if_pos (by omega), Nat.add_zero, last1, ← first2]; exact last2
        · rw [if_neg (by omega), Nat.add_sub_cancel_left]; exact last2)
      (fun m e => by cases p <;> simp_all [StopsWhenStuck])
    have := h _ run.1 n (build_has_le (by omega))
    rwa [build_state_le (by omega), show pre n = y by simp [pre, last1]] at this
  · intro h r run k hk
    have finite : ¬ r.Forever := run.loops
    obtain ⟨j, hj, hj'⟩ := run_last finite
    have le : k ≤ j := Nat.not_lt.mp fun lt => hj' (r.has_le hk lt)
    exact h k _ (reaches_of_run g run hk) (escapes_tail g run hp hj hj' (fun _ _ no => no) (j - k) k (by omega))

/-- **`eventually`, loops dropped.** No path from a start avoids `P` up to a state where a run may stop. -/
theorem eventually_dropped_iff {starts : List Nat} {p : Progress} (hp : StopsWhenStuck p) {P : Nat → Prop} :
    Eventually g starts p .dropped P ↔ ∀ s ∈ starts, ¬ Escapes g p P s := by
  constructor
  · intro h s hs esc
    obtain ⟨n, pre, first, steps, ok, last⟩ := escapes_path g esc
    have run := path_run g (l := .dropped) (first ▸ hs) steps last (fun m e => by cases p <;> simp_all [StopsWhenStuck])
    obtain ⟨k, hk, pk⟩ := h _ run.1
    rw [build_state_le (run.2 k hk)] at pk
    exact ok k (run.2 k hk) pk
  · intro h r run
    apply Classical.byContradiction; intro no
    obtain ⟨j, hj, hj'⟩ := run_last (run.loops : ¬ r.Forever)
    exact h _ run.start (escapes_tail g run hp hj hj' (fun i _ pi => no ⟨i, r.has_le hj (by omega), pi⟩) j 0 (by omega))

/-! ## Walks as lists -/

/-- `l` is a walk from `x`: each element is a step from the one before. -/
def Chain : Nat → List Nat → Prop
  | _, [] => True
  | x, y :: l => g.Step x y ∧ Chain y l

/-- Where a walk from `x` ends. -/
def last : Nat → List Nat → Nat
  | x, [] => x
  | _, y :: l => last y l

/-- The steps a walk from `x` takes. -/
def pairs : Nat → List Nat → List (Nat × Nat)
  | _, [] => []
  | x, y :: l => (x, y) :: pairs y l

theorem last_append : ∀ {x : Nat} {l1 l2 : List Nat}, last x (l1 ++ l2) = last (last x l1) l2
  | _, [], _ => rfl
  | _, _ :: l1, _ => last_append (l1 := l1)

theorem pairs_append : ∀ {x : Nat} {l1 l2 : List Nat}, pairs x (l1 ++ l2) = pairs x l1 ++ pairs (last x l1) l2
  | _, [], _ => rfl
  | x, y :: l1, l2 => by show (x, y) :: pairs y (l1 ++ l2) = (x, y) :: (pairs y l1 ++ _); rw [pairs_append]; rfl

theorem chain_append : ∀ {x : Nat} {l1 l2 : List Nat}, Chain g x (l1 ++ l2) ↔ Chain g x l1 ∧ Chain g (last x l1) l2
  | _, [], _ => by simp [Chain, last]
  | x, y :: l1, l2 => by
    show (g.Step x y ∧ Chain g y (l1 ++ l2)) ↔ (g.Step x y ∧ Chain g y l1) ∧ Chain g (last y l1) l2
    rw [chain_append]; exact and_assoc.symm

theorem getD_zero {x : Nat} {l : List Nat} : (x :: l).getD 0 0 = x := rfl

theorem getD_length : ∀ {x : Nat} {l : List Nat}, (x :: l).getD l.length 0 = last x l
  | _, [] => rfl
  | _, _ :: l => getD_length (l := l)

theorem chain_getD : ∀ {x : Nat} {l : List Nat}, Chain g x l → ∀ i, i < l.length →
    g.Step ((x :: l).getD i 0) ((x :: l).getD (i + 1) 0)
  | _, [], _, _, lt => absurd lt (Nat.not_lt_zero _)
  | _, _ :: _, ⟨s, _⟩, 0, _ => s
  | _, _ :: l, ⟨_, c⟩, i + 1, lt => chain_getD c i (by simp at lt; omega)

theorem getD_mem : ∀ {x : Nat} {l : List Nat} {i : Nat}, i ≤ l.length → (x :: l).getD i 0 ∈ x :: l
  | _, _, 0, _ => List.mem_cons_self
  | _, [], _ + 1, le => absurd le (by simp)
  | _, y :: l, i + 1, le => List.mem_cons_of_mem _ (getD_mem (x := y) (l := l) (by simp at le; omega))

theorem pairs_index : ∀ {x : Nat} {l : List Nat} {u v : Nat}, (u, v) ∈ pairs x l →
    ∃ i, i < l.length ∧ (x :: l).getD i 0 = u ∧ (x :: l).getD (i + 1) 0 = v
  | _, [], _, _, h => absurd h (by simp [pairs])
  | x, y :: l, u, v, h => by
    rcases List.mem_cons.mp h with e | h
    · cases e; exact ⟨0, by simp, rfl, rfl⟩
    · obtain ⟨i, lt, e1, e2⟩ := pairs_index h
      exact ⟨i + 1, by simp; omega, e1, e2⟩

/-- `y` is reached from `x` by zero or more steps. -/
def Reach (x y : Nat) : Prop := ∃ l, Chain g x l ∧ last x l = y

theorem reach_refl (x : Nat) : Reach g x x := ⟨[], trivial, rfl⟩

theorem reach_trans {x y z : Nat} : Reach g x y → Reach g y z → Reach g x z
  | ⟨l1, c1, e1⟩, ⟨l2, c2, e2⟩ => ⟨l1 ++ l2, (chain_append g).mpr ⟨c1, e1 ▸ c2⟩, by rw [last_append, e1, e2]⟩

theorem reach_step {x y : Nat} (s : g.Step x y) : Reach g x y := ⟨[y], ⟨s, trivial⟩, rfl⟩

theorem chain_reach : ∀ {x : Nat} {l : List Nat}, Chain g x l → ∀ i, i ≤ l.length → Reach g x ((x :: l).getD i 0)
  | x, _, _, 0, _ => reach_refl g x
  | _, [], _, _ + 1, le => absurd le (by simp)
  | _, _ :: l, ⟨s, c⟩, i + 1, le => reach_trans g (reach_step g s) (chain_reach c i (by simp at le; omega))

theorem chain_stays {B : Nat → Prop} (closed : ∀ a b, B a → g.Step a b → B b) :
    ∀ {x : Nat} {l : List Nat}, B x → Chain g x l → ∀ w ∈ l, B w
  | _, [], _, _, _, h => absurd h (by simp)
  | _, y :: _, bx, ⟨s, c⟩, w, h => by
    rcases List.mem_cons.mp h with e | h
    · exact e ▸ closed _ _ bx s
    · exact chain_stays closed (closed _ _ bx s) c w h

theorem reach_mem {x w : Nat} : Reach g x w → w = x ∨ w ∈ g.steps.map Prod.snd := by
  intro ⟨l, c, e⟩
  induction l generalizing x with
  | nil => exact Or.inl e.symm
  | cons y l ih =>
    rcases ih c.2 e with e' | m
    · exact Or.inr (List.mem_map.mpr ⟨(x, y), c.1, e'.symm⟩)
    · exact Or.inr m

theorem reaches_reach {starts : List Nat} {n y : Nat} : Reaches g starts n y → ∃ s ∈ starts, Reach g s y := by
  intro ⟨pre, start, last, steps⟩
  have : ∀ k, k ≤ n → Reach g (pre 0) (pre k) := by
    intro k
    induction k with
    | zero => intro _; exact reach_refl g _
    | succ k ih => intro le; exact reach_trans g (ih (by omega)) (reach_step g (steps k (by omega)))
  exact ⟨pre 0, start, last ▸ this n (Nat.le_refl _)⟩

/-! ## Loops fair: building fair runs -/

/-- A run from its first state: it steps, stops only where it may, and if it goes on forever it is fair. -/
structure FairFrom (p : Progress) (r : Run) : Prop where
  step : ∀ k, r.has (k + 1) → g.Step (r.state k) (r.state (k + 1))
  stop : ∀ k, r.has k → ¬ r.has (k + 1) → g.MayStop p (r.state k)
  fair : r.Forever → r.Fair g

/-- Seen again and again. -/
def Run.Often (r : Run) (x : Nat) : Prop := ∀ k, ∃ j, k ≤ j ∧ r.state j = x

/-- The walk `l` from `x`, then the run `c`. -/
def glue (x : Nat) (l : List Nat) (c : Run) : Run where
  state k := if k ≤ l.length then (x :: l).getD k 0 else c.state (k - l.length)
  has k := c.has (k - l.length)
  has_zero := by rw [Nat.zero_sub]; exact c.has_zero
  has_down k h := c.has_le h (by omega)

section glue
variable {x : Nat} {l : List Nat} {c : Run}

theorem glue_zero : (glue x l c).state 0 = x := by simp [glue]

theorem glue_ge (hc : c.state 0 = last x l) {k : Nat} (ge : l.length ≤ k) :
    (glue x l c).state k = c.state (k - l.length) := by
  simp only [glue]
  rcases Nat.lt_or_eq_of_le ge with lt | rfl
  · rw [if_neg (by omega)]
  · rw [if_pos (Nat.le_refl _), Nat.sub_self, hc, getD_length]

theorem glue_le {k : Nat} (le : k ≤ l.length) : (glue x l c).state k = (x :: l).getD k 0 := by
  simp [glue, le]

theorem glue_fair {p : Progress} (chain : Chain g x l) (hc : c.state 0 = last x l) (fc : FairFrom g p c) :
    FairFrom g p (glue x l c) := by
  constructor
  · intro k hk
    rcases Nat.lt_or_ge k l.length with lt | ge
    · rw [glue_le (Nat.le_of_lt lt), glue_le lt]; exact chain_getD g chain k lt
    · rw [glue_ge hc ge, glue_ge hc (by omega), show k + 1 - l.length = (k - l.length) + 1 by omega]
      apply fc.step
      have : (glue x l c).has (k + 1) = c.has (k + 1 - l.length) := rfl
      rw [this, show k + 1 - l.length = (k - l.length) + 1 by omega] at hk; exact hk
  · intro k hk hk'
    have h1 : c.has (k - l.length) := hk
    have h2 : ¬ c.has (k + 1 - l.length) := hk'
    rcases Nat.lt_or_ge k l.length with lt | ge
    · exact absurd (show c.has (k + 1 - l.length) by rw [show k + 1 - l.length = 0 by omega]; exact c.has_zero) h2
    · rw [glue_ge hc ge]
      exact fc.stop _ h1 (by rw [show k + 1 - l.length = (k - l.length) + 1 by omega] at h2; exact h2)
  · intro forever
    have cf : c.Forever := fun j => by
      have := forever (j + l.length); simp only [glue] at this; rwa [Nat.add_sub_cancel] at this
    intro a b st often k
    have often' : c.Often a := by
      intro k'
      obtain ⟨j, le, e⟩ := often (k' + l.length)
      exact ⟨j - l.length, by omega, by rw [← glue_ge hc (by omega)]; exact e⟩
    obtain ⟨j, le, e1, e2⟩ := fc.fair cf a b st often' k
    refine ⟨j + l.length, by omega, ?_, ?_⟩
    · rw [glue_ge hc (by omega), Nat.add_sub_cancel]; exact e1
    · rw [glue_ge hc (by omega), show j + l.length + 1 - l.length = j + 1 by omega]; exact e2

theorem glue_all {Q : Nat → Prop} (hc : c.state 0 = last x l) (hl : ∀ i, i ≤ l.length → Q ((x :: l).getD i 0))
    (hr : ∀ k, c.has k → Q (c.state k)) : ∀ k, (glue x l c).has k → Q ((glue x l c).state k) := by
  intro k hk
  rcases Nat.lt_or_ge l.length k with lt | le
  · rw [glue_ge hc (Nat.le_of_lt lt)]; exact hr _ hk
  · rw [glue_le le]; exact hl k le
  /-
  -/

end glue

/-- Stay at `y`: a run of one state. -/
def stay (y : Nat) : Run where
  state _ := y
  has k := k = 0
  has_zero := rfl
  has_down _ h := absurd h (by omega)

theorem stay_fair {p : Progress} {y : Nat} (h : g.MayStop p y) : FairFrom g p (stay y) where
  step _ hk := absurd hk (by simp [stay])
  stop _ _ _ := h
  fair forever := absurd (forever 1) (by simp [stay])

theorem mod_succ {n k : Nat} (pos : 0 < n) : (k + 1) % n = if k % n + 1 = n then 0 else k % n + 1 := by
  rw [Nat.add_mod]
  have lt := Nat.mod_lt k pos
  by_cases one : n = 1
  · subst one; simp [Nat.mod_one]
  · rw [Nat.mod_eq_of_lt (show 1 < n by omega)]
    split
    · next e => rw [e, Nat.mod_self]
    · next e => exact Nat.mod_eq_of_lt (by omega)

/-- Round and round the closed walk `l` from `z`. -/
def cycle (z : Nat) (l : List Nat) : Run where
  state k := (z :: l).getD (k % l.length) 0
  has _ := True
  has_zero := trivial
  has_down _ _ := trivial

theorem cycle_next {z : Nat} {l : List Nat} (back : last z l = z) (pos : 0 < l.length) (k : Nat) :
    (cycle z l).state (k + 1) = (z :: l).getD (k % l.length + 1) 0 := by
  show (z :: l).getD ((k + 1) % l.length) 0 = _
  rw [mod_succ pos]
  split
  · next e => rw [e, getD_length, back]; rfl
  · rfl

/-- Going round a closed walk that takes every step out of every state on it is fair. -/
theorem cycle_fair {p : Progress} {z : Nat} {l : List Nat} (chain : Chain g z l) (back : last z l = z)
    (pos : 0 < l.length) (covers : ∀ a b, a ∈ z :: l → g.Step a b → (a, b) ∈ pairs z l) :
    FairFrom g p (cycle z l) where
  step k _ := by
    rw [cycle_next back pos]; exact chain_getD g chain _ (Nat.mod_lt _ pos)
  stop _ _ no := absurd trivial no
  fair _ := by
    intro a b st often k
    obtain ⟨j0, _, e0⟩ := often 0
    have ma : a ∈ z :: l := e0 ▸ getD_mem (Nat.le_of_lt (Nat.mod_lt _ pos))
    obtain ⟨i, lt, e1, e2⟩ := pairs_index (covers a b ma st)
    have mod : (l.length * k + i) % l.length = i := by
      rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt lt
    refine ⟨l.length * k + i, ?_, ?_, ?_⟩
    · have := Nat.le_mul_of_pos_left k pos; omega
    · show (z :: l).getD ((l.length * k + i) % l.length) 0 = a; rw [mod]; exact e1
    · rw [cycle_next back pos, mod]; exact e2

open Classical in
/-- A walk from `c` to `u`, if there is one. -/
noncomputable def walkTo (c u : Nat) : List Nat := if h : Reach g c u then Classical.choose h else []

theorem walkTo_spec {c u : Nat} (h : Reach g c u) : Chain g c (walkTo g c u) ∧ last c (walkTo g c u) = u := by
  simp only [walkTo, h, dif_pos]; exact Classical.choose_spec h

/-- From `c`, for each step `(u, v)` in turn, walk to `u` and take it. -/
noncomputable def cover : Nat → List (Nat × Nat) → List Nat
  | _, [] => []
  | c, (u, v) :: es => walkTo g c u ++ [v] ++ cover v es

theorem cover_spec {B : Nat → Prop} (conn : ∀ a b, B a → B b → Reach g a b) (closed : ∀ a b, B a → g.Step a b → B b) :
    ∀ (es : List (Nat × Nat)) (c : Nat), B c → (∀ e ∈ es, B e.1 ∧ g.Step e.1 e.2) →
      Chain g c (cover g c es) ∧ B (last c (cover g c es)) ∧ (∀ w ∈ cover g c es, B w) ∧
        (∀ e ∈ es, e ∈ pairs c (cover g c es)) ∧ (es ≠ [] → cover g c es ≠ [])
  | [], c, bc, _ => ⟨trivial, bc, fun _ h => absurd h (by simp [cover]), fun _ h => absurd h (by simp), fun no => absurd rfl no⟩
  | (u, v) :: es, c, bc, hes => by
    have ⟨bu, st⟩ := hes (u, v) List.mem_cons_self
    have bv := closed _ _ bu st
    have ⟨wc, wl⟩ := walkTo_spec g (conn c u bc bu)
    have ⟨rc, rb, rall, rpairs, _⟩ := cover_spec conn closed es v bv (fun e h => hes e (List.mem_cons_of_mem _ h))
    have lv : last c (walkTo g c u ++ [v]) = v := by rw [last_append]; rfl
    have cv : Chain g c (walkTo g c u ++ [v]) := (chain_append g).mpr ⟨wc, by rw [wl]; exact ⟨st, trivial⟩⟩
    show Chain g c (walkTo g c u ++ [v] ++ cover g v es) ∧ B (last c (walkTo g c u ++ [v] ++ cover g v es)) ∧
      (∀ w ∈ walkTo g c u ++ [v] ++ cover g v es, B w) ∧
      (∀ e ∈ (u, v) :: es, e ∈ pairs c (walkTo g c u ++ [v] ++ cover g v es)) ∧ _
    refine ⟨(chain_append g).mpr ⟨cv, by rw [lv]; exact rc⟩, by rw [last_append, lv]; exact rb, ?_, ?_, ?_⟩
    · intro w h
      rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact chain_stays g closed bc wc w h
        · rw [List.mem_singleton.mp h]; exact bv
      · exact rall w h
    · intro e h
      rw [pairs_append, pairs_append, wl, lv]
      rcases List.mem_cons.mp h with e' | h
      · subst e'; simp [pairs]
      · exact List.mem_append_right _ (rpairs e h)
    · intro _
      show walkTo g c u ++ [v] ++ cover g v es ≠ []
      simp

/-- From `y`, some state `b` is reached that can be reached back from every state it reaches. -/
theorem exists_bottom (y : Nat) : ∃ b, Reach g y b ∧ ∀ w, Reach g b w → Reach g w b := by
  classical
  let U := y :: g.steps.map Prod.snd
  have inU : ∀ w, Reach g y w → w ∈ U := fun w h => by
    rcases reach_mem g h with e | m
    · exact e ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ m
  let count : Nat → Nat := fun z => (U.filter fun w => decide (Reach g z w)).length
  have : ∀ n z, Reach g y z → count z < n → ∃ b, Reach g y b ∧ ∀ w, Reach g b w → Reach g w b := by
    intro n
    induction n with
    | zero => intro _ _ lt; exact absurd lt (Nat.not_lt_zero _)
    | succ n ih =>
      intro z yz lt
      by_cases bottom : ∀ w, Reach g z w → Reach g w z
      · exact ⟨z, yz, bottom⟩
      · have ⟨w, zw, wz⟩ : ∃ w, Reach g z w ∧ ¬ Reach g w z :=
          Classical.byContradiction fun no => bottom fun w zw =>
            Classical.byContradiction fun wz => no ⟨w, zw, wz⟩
        apply ih w (reach_trans g yz zw)
        have : count w < count z :=
          WebGMELean.Graph.filter_length_lt U (fun v h => by simp at h ⊢; exact reach_trans g zw h)
            (inU z yz) (by simp [wz]) (by simp [reach_refl])
        omega
  exact this _ y (reach_refl g y) (Nat.lt_succ_self _)

/-- From any state there is a run that is fair if it goes on forever, through states reached from it. -/
theorem exists_fair {p : Progress} (y : Nat) :
    ∃ c : Run, c.state 0 = y ∧ FairFrom g p c ∧ ∀ k, c.has k → Reach g y (c.state k) := by
  classical
  obtain ⟨b, yb, bottom⟩ := exists_bottom g y
  have ⟨wc, wl⟩ := walkTo_spec g yb
  have glued : ∀ c : Run, c.state 0 = b → FairFrom g p c → (∀ k, c.has k → Reach g b (c.state k)) →
      ∃ c : Run, c.state 0 = y ∧ FairFrom g p c ∧ ∀ k, c.has k → Reach g y (c.state k) := by
    intro c c0 fc rc
    refine ⟨glue y (walkTo g y b) c, glue_zero, glue_fair g wc (c0.trans wl.symm) fc, ?_⟩
    exact glue_all (c0.trans wl.symm) (chain_reach g wc) fun k hk => reach_trans g yb (rc k hk)
  by_cases stuck : g.Stuck b
  · apply glued (stay b) rfl (stay_fair g (mayStop_of_stuck g stuck)) fun _ _ => reach_refl g b
  · let B := Reach g b
    have conn : ∀ a c, B a → B c → Reach g a c := fun a c ba bc => reach_trans g (bottom a ba) bc
    have closed : ∀ a c, B a → g.Step a c → B c := fun a c ba st => reach_trans g ba (reach_step g st)
    let es := g.steps.filter fun e => decide (B e.1)
    have hes : ∀ e ∈ es, B e.1 ∧ g.Step e.1 e.2 := fun e h => by
      have := List.mem_filter.mp h; exact ⟨of_decide_eq_true this.2, this.1⟩
    have ⟨out, sout⟩ : ∃ v, g.Step b v := Classical.byContradiction fun no => stuck fun v s => no ⟨v, s⟩
    have ne : es ≠ [] := List.ne_nil_of_mem (List.mem_filter.mpr ⟨sout, decide_eq_true (reach_refl g b)⟩)
    have ⟨cc, cb, call, cpairs, cne⟩ := cover_spec g conn closed es b (reach_refl g b) hes
    have ⟨bc, bl⟩ := walkTo_spec g (conn _ b cb (reach_refl g b))
    let L := cover g b es ++ walkTo g (last b (cover g b es)) b
    have chain : Chain g b L := (chain_append g).mpr ⟨cc, bc⟩
    have back : last b L = b := by rw [last_append, bl]
    have pos : 0 < L.length := by
      have := cne ne; simp only [L, List.length_append]
      have : 0 < (cover g b es).length := List.length_pos_iff.mpr this
      omega
    have allB : ∀ w ∈ b :: L, B w := by
      intro w h
      rcases List.mem_cons.mp h with e | h
      · exact e ▸ reach_refl g b
      · rcases List.mem_append.mp h with h | h
        · exact call w h
        · exact chain_stays g closed cb bc w h
    have covers : ∀ a c, a ∈ b :: L → g.Step a c → (a, c) ∈ pairs b L := by
      intro a c ma st
      rw [pairs_append]
      exact List.mem_append_left _ (cpairs _ (List.mem_filter.mpr ⟨st, decide_eq_true (allB a ma)⟩))
    apply glued (cycle b L) rfl (cycle_fair g chain back pos covers)
    intro k _
    exact allB _ (getD_mem (Nat.le_of_lt (Nat.mod_lt _ pos)))

/-! ## Loops fair: the descriptions -/

theorem fairFrom_run {starts : List Nat} {p : Progress} (hp : StopsWhenStuck p) {r : Run} (start : r.state 0 ∈ starts)
    (f : FairFrom g p r) : IsRun g starts p .fair r where
  start := start
  step := f.step
  stop k hk hk' := Or.inl (f.stop k hk hk')
  bound m e := by cases p <;> simp_all [StopsWhenStuck]
  loops := f.fair

/-- **`always`, loops fair.** The same as with loops kept: every state a path from a start reaches meets `P`. -/
theorem always_fair_iff {starts : List Nat} {p : Progress} (hp : StopsWhenStuck p) {P : Nat → Prop} :
    Always g starts p .fair P ↔ ∀ n y, Reaches g starts n y → P y := by
  rw [← always_iff g hp]
  constructor
  · intro h r run k hk
    obtain ⟨s, hs, l, chain, e⟩ := reaches_reach g (reaches_of_run g run hk)
    obtain ⟨c, c0, fc, _⟩ := exists_fair g (p := p) (r.state k)
    have run' := fairFrom_run g hp (by rw [glue_zero]; exact hs) (glue_fair g chain (c0.trans e.symm) fc)
    have := h _ run' l.length (show c.has (l.length - l.length) by rw [Nat.sub_self]; exact c.has_zero)
    rwa [glue_le (Nat.le_refl _), getD_length, e] at this
  · intro h r run k hk
    exact h r { run with loops := fun _ => trivial } k hk

/-- Every state reached from `y` fails `P`. -/
def Closed (P : Nat → Prop) (y : Nat) : Prop := ∀ w, Reach g y w → ¬ P w

theorem often_reach {r : Run} (fair : r.Fair g) {x w : Nat} (h : Reach g x w) (often : r.Often x) : r.Often w := by
  obtain ⟨l, c, e⟩ := h
  induction l generalizing x with
  | nil => exact e ▸ often
  | cons y l ih =>
    refine ih ?_ c.2 e
    intro k
    obtain ⟨j, le, _, e2⟩ := fair x y c.1 often k
    exact ⟨j + 1, by omega, e2⟩

theorem exists_often {r : Run} (forever : r.Forever) (steps : ∀ k, g.Step (r.state k) (r.state (k + 1))) :
    ∃ x, r.Often x := by
  apply Classical.byContradiction; intro no
  have bound : ∀ L : List Nat, ∃ K, ∀ x ∈ L, ∀ j, K ≤ j → r.state j ≠ x := by
    intro L
    induction L with
    | nil => exact ⟨0, fun _ h => absurd h (by simp)⟩
    | cons x L ih =>
      obtain ⟨K, hK⟩ := ih
      have ⟨K', hK'⟩ : ∃ K', ∀ j, K' ≤ j → r.state j ≠ x :=
        Classical.byContradiction fun none => no ⟨x, fun k => Classical.byContradiction fun nk =>
          none ⟨k, fun j le e => nk ⟨j, le, e⟩⟩⟩
      refine ⟨K + K', fun y h j le => ?_⟩
      rcases List.mem_cons.mp h with e | h
      · exact e ▸ hK' j (by omega)
      · exact hK y h j (by omega)
  obtain ⟨K, hK⟩ := bound (g.steps.map Prod.snd)
  exact hK _ (List.mem_map.mpr ⟨_, steps K, rfl⟩) (K + 1) (by omega) rfl

/-- **`eventually`, loops fair.** No path from a start avoids `P` up to a state where a run may stop, or up to a
state from which every state reached fails `P`. -/
theorem eventually_fair_iff {starts : List Nat} {p : Progress} (hp : StopsWhenStuck p) {P : Nat → Prop} :
    Eventually g starts p .fair P ↔ ∀ s ∈ starts, ¬ Avoids g P (fun y => g.MayStop p y ∨ Closed g P y) s := by
  constructor
  · intro h s hs av
    have ⟨l, chain, ok, goal⟩ : ∃ l, Chain g s l ∧ (∀ i, i ≤ l.length → ¬ P ((s :: l).getD i 0)) ∧
        (g.MayStop p (last s l) ∨ Closed g P (last s l)) := by
      clear h hs
      induction av with
      | @goal x np gx => exact ⟨[], trivial, fun i le => by rw [Nat.le_zero.mp le]; exact np, gx⟩
      | @step x y np st _ ih =>
        obtain ⟨l, c, ok, gl⟩ := ih
        refine ⟨y :: l, ⟨st, c⟩, fun i le => ?_, gl⟩
        cases i with
        | zero => exact np
        | succ i => exact ok i (by simp at le; omega)
    have finish : ∀ c : Run, c.state 0 = last s l → FairFrom g p c → (∀ k, c.has k → ¬ P (c.state k)) → False := by
      intro c c0 fc none
      have run := fairFrom_run g hp (by rw [glue_zero]; exact hs) (glue_fair g chain c0 fc)
      obtain ⟨k, hk, pk⟩ := h _ run
      exact glue_all (Q := fun x => ¬ P x) c0 ok none k hk pk
    rcases goal with st | closed
    · exact finish (stay _) rfl (stay_fair g st) fun _ _ => ok l.length (Nat.le_refl _) ∘ (getD_length ▸ ·)
    · obtain ⟨c, c0, fc, rc⟩ := exists_fair g (p := p) (last s l)
      exact finish c c0 fc fun k hk => closed _ (rc k hk)
  · intro h r run
    apply Classical.byContradiction; intro no
    have none : ∀ k, r.has k → ¬ P (r.state k) := fun k hk pk => no ⟨k, hk, pk⟩
    by_cases forever : r.Forever
    · have steps : ∀ k, g.Step (r.state k) (r.state (k + 1)) := fun k => run.step k (forever _)
      obtain ⟨x, often⟩ := exists_often g forever steps
      obtain ⟨j, _, ej⟩ := often 0
      apply h _ run.start
      apply avoids_of_seq g r.state j (fun i _ => steps i) (fun i _ => none i (forever i))
      right
      intro w xw pw
      obtain ⟨j', _, e⟩ := often_reach g (run.loops forever) (ej ▸ xw) (ej ▸ often) 0
      exact none j' (forever j') (e ▸ pw)
    · obtain ⟨j, hj, hj'⟩ := run_last forever
      apply h _ run.start
      exact avoids_mono g (fun _ m => Or.inl m)
        (escapes_tail g run hp hj hj' (fun i _ => none i (r.has_le hj (by omega))) j 0 (by omega))

/-! ## Computing

Each description above is settled by a procedure: rounds that add states until nothing changes (`Op.fix`), as
`Reach.lean` does for chains. `alwaysB` and `eventuallyB` choose the procedure for the settings, and
`alwaysB_iff` and `eventuallyB_iff` say that they are right. -/

/-- An operator on sets of states, as tests: it reads its argument only on `U`, and more in gives more out. -/
structure Op where
  U : List Nat
  F : (Nat → Bool) → Nat → Bool
  mono : ∀ (a b : Nat → Bool) (x : Nat), (∀ y, a y = true → b y = true) → F a x = true → F b x = true
  loc : ∀ (a b : Nat → Bool) (x : Nat), (∀ y ∈ U, a y = b y) → F a x = F b x

namespace Op

variable (o : Op)

/-- The states found in `k` rounds. -/
def round : Nat → List Nat
  | 0 => []
  | k + 1 =>
    let found := round k
    o.U.filter (o.F fun y => found.contains y)

/-- Enough rounds: nothing changes after them. -/
def fix : List Nat := o.round (o.U.length + 1)

theorem mem_round {k : Nat} {x : Nat} : x ∈ o.round (k + 1) ↔ x ∈ o.U ∧ o.F (fun y => (o.round k).contains y) x = true := by
  simp [round]

theorem round_U {k x : Nat} (h : x ∈ o.round k) : x ∈ o.U := by
  cases k with
  | zero => simp [round] at h
  | succ k => exact ((o.mem_round).mp h).1

theorem round_sub : ∀ k x, x ∈ o.round k → x ∈ o.round (k + 1)
  | 0, _, h => by simp [round] at h
  | k + 1, x, h => by
    have ⟨u, f⟩ := (o.mem_round).mp h
    exact (o.mem_round).mpr ⟨u, o.mono _ _ x (fun y hy => by simp at hy ⊢; exact round_sub k y hy) f⟩

theorem round_mono {j k : Nat} (le : j ≤ k) {x : Nat} (h : x ∈ o.round j) : x ∈ o.round k := by
  induction k with
  | zero => rw [Nat.le_zero.mp le] at h; exact h
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le le with lt | e
    · exact o.round_sub k x (ih (Nat.le_of_lt_succ lt))
    · exact e ▸ h

/-- Once a round adds nothing, no later round does. -/
theorem stays {j : Nat} (st : ∀ x, x ∈ o.round (j + 1) → x ∈ o.round j) : ∀ d x, x ∈ o.round (j + d) → x ∈ o.round j := by
  intro d
  induction d with
  | zero => intro x h; exact h
  | succ d ih =>
    intro x h
    cases d with
    | zero => exact st x h
    | succ d =>
      have ⟨u, f⟩ := (o.mem_round (k := j + d + 1)).mp h
      have same : ∀ y ∈ o.U, (o.round (j + d + 1)).contains y = (o.round (j + d)).contains y := by
        intro y _
        have e : y ∈ o.round (j + d + 1) ↔ y ∈ o.round (j + d) :=
          ⟨fun h => o.round_mono (Nat.le_add_right j d) (ih y h), o.round_sub _ y⟩
        cases h1 : (o.round (j + d + 1)).contains y <;> cases h2 : (o.round (j + d)).contains y <;> simp_all
      rw [o.loc _ _ x same] at f
      exact ih x ((o.mem_round).mpr ⟨u, f⟩)

theorem grows {k : Nat} {x : Nat} (new : x ∈ o.round (k + 1)) (old : x ∉ o.round k) :
    (o.round k).length < (o.round (k + 1)).length := by
  cases k with
  | zero => show ([] : List Nat).length < (o.round 1).length; exact List.length_pos_of_mem new
  | succ k =>
    have u := o.round_U new
    apply WebGMELean.Graph.filter_length_lt o.U (w := x)
    · intro y hy; exact o.mono _ _ y (fun z hz => by simp at hz ⊢; exact o.round_sub k z hz) hy
    · exact u
    · cases f : o.F (fun y => (o.round k).contains y) x
      · rfl
      · exact absurd ((o.mem_round).mpr ⟨u, f⟩) old
    · exact ((o.mem_round).mp new).2

theorem settles : ∀ k, k ≤ (o.round k).length ∨ ∃ j, j < k ∧ ∀ x, x ∈ o.round (j + 1) → x ∈ o.round j
  | 0 => Or.inl (Nat.zero_le _)
  | k + 1 => by
    rcases settles k with le | ⟨j, lt, st⟩
    · by_cases st : ∀ x, x ∈ o.round (k + 1) → x ∈ o.round k
      · exact Or.inr ⟨k, Nat.lt_succ_self k, st⟩
      · have ⟨x, new, old⟩ : ∃ x, x ∈ o.round (k + 1) ∧ x ∉ o.round k :=
          Classical.byContradiction fun no => st fun x h => Classical.byContradiction fun nx => no ⟨x, h, nx⟩
        have := o.grows new old
        exact Or.inl (by omega)
    · exact Or.inr ⟨j, by omega, st⟩

theorem round_length (k : Nat) : (o.round k).length ≤ o.U.length := by
  cases k with
  | zero => simp [round]
  | succ k => exact List.length_filter_le _ _

/-- What the rounds find is closed: a state of `U` that `F` accepts from it is in it. -/
theorem fix_closed {x : Nat} (u : x ∈ o.U) (f : o.F (fun y => o.fix.contains y) x = true) : x ∈ o.fix := by
  have ⟨j, lt, st⟩ : ∃ j, j < o.U.length + 1 ∧ ∀ x, x ∈ o.round (j + 1) → x ∈ o.round j := by
    rcases o.settles (o.U.length + 1) with le | h
    · have := o.round_length (o.U.length + 1); omega
    · exact h
  have back := o.stays st (o.U.length + 2 - j) x
  rw [show j + (o.U.length + 2 - j) = o.U.length + 1 + 1 by omega] at back
  exact o.round_mono (by omega) (back ((o.mem_round).mpr ⟨u, f⟩))

/-- What the rounds find lies in every set that `F` cannot leave. -/
theorem fix_least (T : Nat → Prop) (closed : ∀ x ∈ o.U, ∀ a : Nat → Bool, (∀ y, a y = true → T y) → o.F a x = true → T x) :
    ∀ k x, x ∈ o.round k → T x
  | 0, _, h => by simp [round] at h
  | k + 1, x, h => by
    have ⟨u, f⟩ := (o.mem_round).mp h
    exact closed x u _ (fun y hy => fix_least T closed k y (by simpa using hy)) f

end Op

theorem all_mono {l : List Nat} {a b : Nat → Bool} (h : ∀ y, a y = true → b y = true) (ha : l.all a = true) :
    l.all b = true := by
  simp only [List.all_eq_true] at ha ⊢; exact fun y m => h y (ha y m)

theorem any_mono {l : List Nat} {a b : Nat → Bool} (h : ∀ y, a y = true → b y = true) (ha : l.any a = true) :
    l.any b = true := by
  simp only [List.any_eq_true] at ha ⊢; obtain ⟨y, m, e⟩ := ha; exact ⟨y, m, h y e⟩

theorem all_congr' {l : List Nat} {a b : Nat → Bool} (h : ∀ y ∈ l, a y = b y) : l.all a = l.all b := by
  induction l with
  | nil => rfl
  | cons y l ih => simp only [List.all_cons, h y List.mem_cons_self, ih fun z m => h z (List.mem_cons_of_mem _ m)]

theorem any_congr' {l : List Nat} {a b : Nat → Bool} (h : ∀ y ∈ l, a y = b y) : l.any a = l.any b := by
  induction l with
  | nil => rfl
  | cons y l ih => simp only [List.any_cons, h y List.mem_cons_self, ih fun z m => h z (List.mem_cons_of_mem _ m)]

namespace Graph

/-- The states that matter: the starts and the ends of steps. -/
def univ (starts : List Nat) : List Nat := starts ++ g.steps.map Prod.fst ++ g.steps.map Prod.snd

def succs (x : Nat) : List Nat := (g.steps.filter fun e => e.1 == x).map Prod.snd

def preds (x : Nat) : List Nat := (g.steps.filter fun e => e.2 == x).map Prod.fst

theorem mem_succs {x y : Nat} : y ∈ g.succs x ↔ g.Step x y := by
  simp only [succs, List.mem_map, List.mem_filter, beq_iff_eq, Step]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨m, rfl⟩, rfl⟩; exact m
  · intro m; exact ⟨(x, y), ⟨m, rfl⟩, rfl⟩

theorem mem_preds {x y : Nat} : y ∈ g.preds x ↔ g.Step y x := by
  simp only [preds, List.mem_map, List.mem_filter, beq_iff_eq, Step]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨m, rfl⟩, rfl⟩; exact m
  · intro m; exact ⟨(y, x), ⟨m, rfl⟩, rfl⟩

theorem target_univ {starts : List Nat} {x y : Nat} (s : g.Step x y) : y ∈ g.univ starts := by
  simp only [univ, List.mem_append, List.mem_map]; exact Or.inr ⟨(x, y), s, rfl⟩

theorem source_univ {starts : List Nat} {x y : Nat} (s : g.Step x y) : x ∈ g.univ starts := by
  simp only [univ, List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨(x, y), s, rfl⟩)

theorem start_univ {starts : List Nat} {x : Nat} (h : x ∈ starts) : x ∈ g.univ starts := by
  simp only [univ, List.mem_append]; exact Or.inl (Or.inl h)

def stuckB (x : Nat) : Bool := (g.succs x).isEmpty

def freeB (x : Nat) : Bool := !(g.steps.any fun e => e.1 == x && g.forced.contains e)

def mayStopB : Progress → Nat → Bool
  | .events, x => g.stuckB x
  | .forced, x => g.freeB x
  | .steps _, x => g.stuckB x

theorem stuckB_iff {x : Nat} : g.stuckB x = true ↔ g.Stuck x := by
  simp only [stuckB, List.isEmpty_iff, Stuck]
  constructor
  · intro e y s; have := (g.mem_succs).mpr s; rw [e] at this; simp at this
  · intro h; apply List.eq_nil_iff_forall_not_mem.mpr; intro y m; exact h y ((g.mem_succs).mp m)

theorem freeB_iff {x : Nat} : g.freeB x = true ↔ g.Free x := by
  simp only [freeB, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
    Free, Forced, Step, not_and]
  constructor
  · intro h y s f; exact h (x, y) s rfl f
  · intro h e m ex f; cases e; simp at ex; subst ex; exact h _ m f

theorem mayStopB_iff {p : Progress} {x : Nat} : g.mayStopB p x = true ↔ g.MayStop p x := by
  cases p with
  | events => exact g.stuckB_iff
  | forced => exact g.freeB_iff
  | steps _ => exact g.stuckB_iff

end Graph

/-- Reached from `starts`. -/
def reachOp (starts : List Nat) : Op where
  U := g.univ starts
  F a x := starts.contains x || (g.preds x).any a
  mono a b x h f := by simp only [Bool.or_eq_true] at f ⊢; exact f.imp id (any_mono h)
  loc a b x h := by
    rw [any_congr' fun y m => h y (g.source_univ ((g.mem_preds).mp m))]

/-- Every run comes to `P`: `P` holds, or the run may not stop and every step leads to such a state. -/
def hitsOp (starts : List Nat) (p : Progress) (P : Nat → Bool) : Op where
  U := g.univ starts
  F a x := P x || (!g.mayStopB p x && (g.succs x).all a)
  mono a b x h f := by
    simp only [Bool.or_eq_true, Bool.and_eq_true] at f ⊢; exact f.imp id fun f => ⟨f.1, all_mono h f.2⟩
  loc a b x h := by
    rw [all_congr' fun y m => h y (g.target_univ ((g.mem_succs).mp m))]

/-- A path through states that fail `P` leads to `Goal`. -/
def avoidsOp (starts : List Nat) (P Goal : Nat → Bool) : Op where
  U := g.univ starts
  F a x := !P x && (Goal x || (g.succs x).any a)
  mono a b x h f := by
    simp only [Bool.or_eq_true, Bool.and_eq_true] at f ⊢; exact ⟨f.1, f.2.imp id (any_mono h)⟩
  loc a b x h := by
    rw [any_congr' fun y m => h y (g.target_univ ((g.mem_succs).mp m))]

theorem reach_reaches {s y : Nat} (h : Reach g s y) : ∃ n, Reaches g [s] n y := by
  obtain ⟨l, c, e⟩ := h
  exact ⟨l.length, fun k => (s :: l).getD k 0, by simp, by show (s :: l).getD l.length 0 = y; rw [getD_length, e],
    fun k lt => chain_getD g c k lt⟩

theorem reachOp_iff {starts : List Nat} {x : Nat} : x ∈ (reachOp g starts).fix ↔ ∃ s ∈ starts, Reach g s x := by
  constructor
  · intro h
    apply (reachOp g starts).fix_least (fun x => ∃ s ∈ starts, Reach g s x) _ _ x h
    intro x _ a below f
    simp only [reachOp, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at f
    rcases f with m | ⟨y, m, ay⟩
    · exact ⟨x, m, reach_refl g x⟩
    · obtain ⟨s, hs, r⟩ := below y ay
      exact ⟨s, hs, reach_trans g r (reach_step g ((g.mem_preds).mp m))⟩
  · intro ⟨s, hs, l, c, e⟩
    subst e
    have start : s ∈ (reachOp g starts).fix :=
      (reachOp g starts).fix_closed (g.start_univ hs) (by simp [reachOp, hs])
    clear hs
    induction l generalizing s with
    | nil => exact start
    | cons y l ih =>
      apply ih y c.2
      apply (reachOp g starts).fix_closed (g.target_univ c.1)
      simp only [reachOp, Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem]
      exact Or.inr ⟨s, (g.mem_preds).mpr c.1, start⟩

theorem reaches_zero {starts : List Nat} {y : Nat} : Reaches g starts 0 y ↔ y ∈ starts := by
  constructor
  · intro ⟨pre, st, e, _⟩; exact e ▸ st
  · intro h; exact ⟨fun _ => y, h, rfl, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩

theorem reaches_succ {starts : List Nat} {n y : Nat} : Reaches g starts (n + 1) y ↔ ∃ x, Reaches g starts n x ∧ g.Step x y := by
  constructor
  · intro ⟨pre, st, e, steps⟩
    exact ⟨pre n, ⟨pre, st, rfl, fun k lt => steps k (by omega)⟩, e ▸ steps n (Nat.lt_succ_self n)⟩
  · intro ⟨x, ⟨pre, st, e, steps⟩, s⟩
    refine ⟨fun k => if k ≤ n then pre k else y, by simpa using st, by simp only [if_neg (Nat.not_succ_le_self n)], fun k lt => ?_⟩
    by_cases h : k + 1 ≤ n
    · simp only [if_pos (show k ≤ n by omega), if_pos h]; exact steps k (by omega)
    · have e' : k = n := by omega
      subst e'
      simp only [if_pos (Nat.le_refl _), if_neg h]; rw [e]; exact s

theorem reachOp_round {starts : List Nat} : ∀ (m : Nat) (y : Nat),
    y ∈ (reachOp g starts).round (m + 1) ↔ ∃ n, n ≤ m ∧ Reaches g starts n y
  | 0, y => by
    rw [Op.mem_round]
    have e : ((starts.contains y || (g.preds y).any fun y => ([] : List Nat).contains y)) = starts.contains y := by
      simp
    simp only [reachOp, Op.round, e, List.contains_iff_mem]
    constructor
    · intro ⟨_, h⟩; exact ⟨0, Nat.le_refl _, (reaches_zero g).mpr h⟩
    · intro ⟨n, le, r⟩
      rw [Nat.le_zero.mp le] at r
      have := (reaches_zero g).mp r
      exact ⟨g.start_univ this, this⟩
  | m + 1, y => by
    rw [Op.mem_round]
    simp only [reachOp, Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem]
    constructor
    · intro ⟨_, h⟩
      rcases h with st | ⟨x, m', hx⟩
      · exact ⟨0, Nat.zero_le _, (reaches_zero g).mpr st⟩
      · obtain ⟨n, le, r⟩ := (reachOp_round m x).mp hx
        exact ⟨n + 1, by omega, (reaches_succ g).mpr ⟨x, r, (g.mem_preds).mp m'⟩⟩
    · intro ⟨n, le, r⟩
      cases n with
      | zero => have := (reaches_zero g).mp r; exact ⟨g.start_univ this, Or.inl this⟩
      | succ n =>
        obtain ⟨x, rx, s⟩ := (reaches_succ g).mp r
        exact ⟨g.target_univ s, Or.inr ⟨x, (g.mem_preds).mpr s, (reachOp_round m x).mpr ⟨n, by omega, rx⟩⟩⟩

theorem hitsOp_iff {starts : List Nat} {p : Progress} {P : Nat → Bool} {x : Nat} (u : x ∈ g.univ starts) :
    x ∈ (hitsOp g starts p P).fix ↔ Hits g p (fun y => P y = true) x := by
  constructor
  · intro h
    apply (hitsOp g starts p P).fix_least (Hits g p fun y => P y = true) _ _ x h
    intro x _ a below f
    simp only [hitsOp, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at f
    rcases f with px | ⟨ms, all⟩
    · exact Hits.here px
    · refine Hits.next (fun m => by rw [← g.mayStopB_iff] at m; simp_all) fun y s => below y (all y ((g.mem_succs).mpr s))
  · intro h
    induction h with
    | @here x px =>
      exact (hitsOp g starts p P).fix_closed u (by simp [hitsOp, px])
    | @next x ms _ ih =>
      apply (hitsOp g starts p P).fix_closed u
      have : g.mayStopB p x = false := by cases e : g.mayStopB p x; rfl; exact absurd ((g.mayStopB_iff).mp e) ms
      simp only [hitsOp, this, Bool.not_false, Bool.true_and, Bool.or_eq_true, List.all_eq_true, List.contains_iff_mem]
      exact Or.inr fun y m => ih y ((g.mem_succs).mp m) (g.target_univ ((g.mem_succs).mp m))

theorem hitsOp_round {starts : List Nat} {m : Nat} {P : Nat → Bool} :
    ∀ (i : Nat) (x : Nat), x ∈ g.univ starts →
      (x ∈ (hitsOp g starts (.steps m) P).round (i + 1) ↔ HitsIn g (fun y => P y = true) i x)
  | 0, x, u => by
    rw [Op.mem_round]
    simp only [hitsOp, Op.round, List.contains_nil, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · intro ⟨_, h⟩
      rcases h with px | ⟨ns, all⟩
      · exact HitsIn.here px
      · exfalso
        have : g.stuckB x = false := ns
        simp only [Graph.stuckB, List.isEmpty_eq_false_iff] at this
        obtain ⟨y, m⟩ := List.exists_mem_of_ne_nil _ this
        simpa using List.all_eq_true.mp all y m
    · intro h; cases h with
      | here px => exact ⟨u, Or.inl px⟩
  | i + 1, x, u => by
    rw [Op.mem_round]
    simp only [hitsOp, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.contains_iff_mem]
    constructor
    · intro ⟨_, h⟩
      rcases h with px | ⟨ns, all⟩
      · exact HitsIn.here px
      · refine HitsIn.next (fun st => by have := (g.stuckB_iff).mpr st; simp_all [Graph.mayStopB]) fun y s => ?_
        exact (hitsOp_round i y (g.target_univ s)).mp (all y ((g.mem_succs).mpr s))
    · intro h; cases h with
      | here px => exact ⟨u, Or.inl px⟩
      | next ns all =>
        refine ⟨u, Or.inr ⟨?_, fun y m => (hitsOp_round i y (g.target_univ ((g.mem_succs).mp m))).mpr
          (all y ((g.mem_succs).mp m))⟩⟩
        cases e : g.stuckB x
        · exact e
        · exact absurd ((g.stuckB_iff).mp e) ns

theorem avoidsOp_iff {starts : List Nat} {P Goal : Nat → Bool} {x : Nat} (u : x ∈ g.univ starts) :
    x ∈ (avoidsOp g starts P Goal).fix ↔ Avoids g (fun y => P y = true) (fun y => Goal y = true) x := by
  constructor
  · intro h
    apply (avoidsOp g starts P Goal).fix_least (Avoids g (fun y => P y = true) fun y => Goal y = true) _ _ x h
    intro x _ a below f
    simp only [avoidsOp, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at f
    have np : ¬ P x = true := by simp [f.1]
    rcases f.2 with gx | ⟨y, m, ay⟩
    · exact Avoids.goal np gx
    · exact Avoids.step np ((g.mem_succs).mp m) (below y ay)
  · intro h
    induction h with
    | @goal x np gx =>
      exact (avoidsOp g starts P Goal).fix_closed u (by simp_all [avoidsOp])
    | @step x y np s _ ih =>
      apply (avoidsOp g starts P Goal).fix_closed u
      simp only [avoidsOp, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.contains_iff_mem]
      exact ⟨by simpa using np, Or.inr ⟨y, (g.mem_succs).mpr s, ih (g.target_univ s)⟩⟩

/-- Every state reached from `y` fails `P`. -/
def closedB (P : Nat → Bool) (y : Nat) : Bool := (reachOp g [y]).fix.all fun w => !P w

theorem closedB_iff {P : Nat → Bool} {y : Nat} : closedB g P y = true ↔ Closed g (fun w => P w = true) y := by
  simp only [closedB, List.all_eq_true, Bool.not_eq_true', Closed]
  constructor
  · intro h w r; have := h w ((reachOp_iff g).mpr ⟨y, List.mem_singleton_self y, r⟩); simp [this]
  · intro h w m
    obtain ⟨s, hs, r⟩ := (reachOp_iff g).mp m
    rw [List.mem_singleton.mp hs] at r
    have := h w r; simpa using this

/-- **`always`, computed.** -/
def alwaysB (starts : List Nat) : Progress → Loops → (Nat → Bool) → Bool
  | .steps m, _, P => ((reachOp g starts).round (m + 1)).all P
  | p, .dropped, P => (reachOp g starts).fix.all fun x =>
      !(avoidsOp g starts (fun _ => false) (g.mayStopB p)).fix.contains x || P x
  | _, _, P => (reachOp g starts).fix.all P

/-- **`eventually`, computed.** -/
def eventuallyB (starts : List Nat) : Progress → Loops → (Nat → Bool) → Bool
  | .steps m, _, P => starts.all fun s => ((hitsOp g starts (.steps m) P).round (m + 1)).contains s
  | p, .kept, P => starts.all fun s => (hitsOp g starts p P).fix.contains s
  | p, .dropped, P => starts.all fun s => !(avoidsOp g starts P (g.mayStopB p)).fix.contains s
  | p, .fair, P => starts.all fun s => !(avoidsOp g starts P fun y => g.mayStopB p y || closedB g P y).fix.contains s

theorem reachable_iff {starts : List Nat} {y : Nat} : (∃ n, Reaches g starts n y) ↔ y ∈ (reachOp g starts).fix := by
  rw [reachOp_iff]
  constructor
  · intro ⟨n, r⟩; exact reaches_reach g r
  · intro ⟨s, hs, r⟩
    obtain ⟨n, pre, st, e, steps⟩ := reach_reaches g r
    exact ⟨n, pre, by rw [List.mem_singleton.mp st]; exact hs, e, steps⟩

theorem reach_univ {starts : List Nat} {y : Nat} (h : y ∈ (reachOp g starts).fix) : y ∈ g.univ starts :=
  (reachOp g starts).round_U h

theorem avoids_congr {P P' G G' : Nat → Prop} (hp : ∀ x, P x ↔ P' x) (hg : ∀ x, G x ↔ G' x) {x : Nat} :
    Avoids g P G x → Avoids g P' G' x := by
  intro h
  induction h with
  | goal np gx => exact Avoids.goal (fun h => np ((hp _).mpr h)) ((hg _).mp gx)
  | step np st _ ih => exact Avoids.step (fun h => np ((hp _).mpr h)) st ih

theorem canStop_iff {starts : List Nat} {p : Progress} {y : Nat} (u : y ∈ g.univ starts) :
    y ∈ (avoidsOp g starts (fun _ => false) (g.mayStopB p)).fix ↔ CanStop g p y := by
  rw [avoidsOp_iff g u]
  constructor
  · exact avoids_congr g (fun _ => by simp) (fun _ => g.mayStopB_iff)
  · exact avoids_congr g (fun _ => by simp) (fun _ => (g.mayStopB_iff).symm)

theorem alwaysB_iff {starts : List Nat} {p : Progress} {l : Loops} {P : Nat → Bool} :
    alwaysB g starts p l P = true ↔ Always g starts p l fun x => P x = true := by
  have all_reach : ((reachOp g starts).fix.all P = true) ↔ ∀ n y, Reaches g starts n y → P y = true := by
    simp only [List.all_eq_true]
    exact ⟨fun h n y r => h y ((reachable_iff g).mp ⟨n, r⟩), fun h y m => by
      obtain ⟨n, r⟩ := (reachable_iff g).mpr m; exact h n y r⟩
  cases p with
  | steps m =>
    rw [always_steps_iff]
    simp only [alwaysB, List.all_eq_true]
    exact ⟨fun h n y le r => h y ((reachOp_round g m y).mpr ⟨n, le, r⟩), fun h y m' => by
      obtain ⟨n, le, r⟩ := (reachOp_round g m y).mp m'; exact h n y le r⟩
  | events =>
    cases l with
    | kept => rw [always_iff g (p := _) (by exact trivial)]; exact all_reach
    | fair => rw [always_fair_iff g (by exact trivial)]; exact all_reach
    | dropped =>
      rw [always_dropped_iff g (by exact trivial)]
      simp only [alwaysB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      constructor
      · intro h n y r cs
        have m := (reachable_iff g).mp ⟨n, r⟩
        rcases h y m with no | py
        · have := (canStop_iff g (reach_univ g m)).mpr cs
          simp_all
        · exact py
      · intro h y m
        obtain ⟨n, r⟩ := (reachable_iff g).mpr m
        by_cases c : CanStop g .events y
        · exact Or.inr (h n y r c)
        · left
          cases e : List.contains _ y
          · rfl
          · exact absurd ((canStop_iff g (reach_univ g m)).mp (by simpa using e)) c
  | forced =>
    cases l with
    | kept => rw [always_iff g (p := _) (by exact trivial)]; exact all_reach
    | fair => rw [always_fair_iff g (by exact trivial)]; exact all_reach
    | dropped =>
      rw [always_dropped_iff g (by exact trivial)]
      simp only [alwaysB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      constructor
      · intro h n y r cs
        have m := (reachable_iff g).mp ⟨n, r⟩
        rcases h y m with no | py
        · have := (canStop_iff g (reach_univ g m)).mpr cs
          simp_all
        · exact py
      · intro h y m
        obtain ⟨n, r⟩ := (reachable_iff g).mpr m
        by_cases c : CanStop g .forced y
        · exact Or.inr (h n y r c)
        · left
          cases e : List.contains _ y
          · rfl
          · exact absurd ((canStop_iff g (reach_univ g m)).mp (by simpa using e)) c

theorem eventuallyB_iff {starts : List Nat} {p : Progress} {l : Loops} {P : Nat → Bool} :
    eventuallyB g starts p l P = true ↔ Eventually g starts p l fun x => P x = true := by
  cases p with
  | steps m =>
    rw [eventually_steps_iff]
    simp only [eventuallyB, List.all_eq_true, List.contains_iff_mem]
    exact forall_congr' fun s => imp_congr_right fun hs => hitsOp_round g m s (g.start_univ hs)
  | events =>
    cases l with
    | kept =>
      rw [eventually_iff g (p := .events) (by exact trivial)]
      simp only [eventuallyB, List.all_eq_true, List.contains_iff_mem]
      exact forall_congr' fun s => imp_congr_right fun hs => hitsOp_iff g (g.start_univ hs)
    | dropped =>
      rw [eventually_dropped_iff g (by exact trivial)]
      simp only [eventuallyB, List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
      refine forall_congr' fun s => imp_congr_right fun hs => not_congr ?_
      rw [avoidsOp_iff g (g.start_univ hs)]
      exact ⟨avoids_congr g (fun _ => Iff.rfl) (fun _ => g.mayStopB_iff),
        avoids_congr g (fun _ => Iff.rfl) (fun _ => (g.mayStopB_iff).symm)⟩
    | fair =>
      rw [eventually_fair_iff g (by exact trivial)]
      simp only [eventuallyB, List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
      refine forall_congr' fun s => imp_congr_right fun hs => not_congr ?_
      rw [avoidsOp_iff g (g.start_univ hs)]
      have hg : ∀ y, ((g.mayStopB .events y || closedB g P y) = true) ↔ (g.MayStop .events y ∨ Closed g (fun w => P w = true) y) :=
        fun y => by rw [Bool.or_eq_true, g.mayStopB_iff, closedB_iff]
      exact ⟨avoids_congr g (fun _ => Iff.rfl) hg, avoids_congr g (fun _ => Iff.rfl) fun y => (hg y).symm⟩
  | forced =>
    cases l with
    | kept =>
      rw [eventually_iff g (p := .forced) (by exact trivial)]
      simp only [eventuallyB, List.all_eq_true, List.contains_iff_mem]
      exact forall_congr' fun s => imp_congr_right fun hs => hitsOp_iff g (g.start_univ hs)
    | dropped =>
      rw [eventually_dropped_iff g (by exact trivial)]
      simp only [eventuallyB, List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
      refine forall_congr' fun s => imp_congr_right fun hs => not_congr ?_
      rw [avoidsOp_iff g (g.start_univ hs)]
      exact ⟨avoids_congr g (fun _ => Iff.rfl) (fun _ => g.mayStopB_iff),
        avoids_congr g (fun _ => Iff.rfl) (fun _ => (g.mayStopB_iff).symm)⟩
    | fair =>
      rw [eventually_fair_iff g (by exact trivial)]
      simp only [eventuallyB, List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
      refine forall_congr' fun s => imp_congr_right fun hs => not_congr ?_
      rw [avoidsOp_iff g (g.start_univ hs)]
      have hg : ∀ y, ((g.mayStopB .forced y || closedB g P y) = true) ↔ (g.MayStop .forced y ∨ Closed g (fun w => P w = true) y) :=
        fun y => by rw [Bool.or_eq_true, g.mayStopB_iff, closedB_iff]
      exact ⟨avoids_congr g (fun _ => Iff.rfl) hg, avoids_congr g (fun _ => Iff.rfl) fun y => (hg y).symm⟩

/-- From every start some run ends. With loops dropped, a rule says nothing about a start without one. -/
def runsLeft (starts : List Nat) (p : Progress) : Bool :=
  starts.all fun s => (avoidsOp g starts (fun _ => false) (g.mayStopB p)).fix.contains s

theorem runsLeft_iff {starts : List Nat} {p : Progress} : runsLeft g starts p = true ↔ ∀ s ∈ starts, CanStop g p s := by
  simp only [runsLeft, List.all_eq_true, List.contains_iff_mem]
  exact forall_congr' fun s => imp_congr_right fun hs => canStop_iff g (g.start_univ hs)

instance decAlways (starts : List Nat) (p : Progress) (l : Loops) (P : Nat → Prop) [DecidablePred P] :
    Decidable (Always g starts p l P) :=
  decidable_of_iff (alwaysB g starts p l fun x => decide (P x)) (by rw [alwaysB_iff]; simp only [decide_eq_true_eq])

instance decEventually (starts : List Nat) (p : Progress) (l : Loops) (P : Nat → Prop) [DecidablePred P] :
    Decidable (Eventually g starts p l P) :=
  decidable_of_iff (eventuallyB g starts p l fun x => decide (P x)) (by rw [eventuallyB_iff]; simp only [decide_eq_true_eq])

/-! ## Graphs with the same steps

Only which steps, forced steps and starts there are matters, not their order or repetitions. -/

theorem mayStop_congr {g g' : Graph} (hs : ∀ e, e ∈ g.steps ↔ e ∈ g'.steps) (hf : ∀ e, e ∈ g.forced ↔ e ∈ g'.forced)
    {p : Progress} {x : Nat} (h : g.MayStop p x) : g'.MayStop p x := by
  cases p with
  | events => exact fun y st => h y ((hs _).mpr st)
  | forced => exact fun y f => h y ⟨(hs _).mpr f.1, (hf _).mpr f.2⟩
  | steps _ => exact fun y st => h y ((hs _).mpr st)

theorem isRun_congr {g g' : Graph} (hs : ∀ e, e ∈ g.steps ↔ e ∈ g'.steps) (hf : ∀ e, e ∈ g.forced ↔ e ∈ g'.forced)
    {S S' : List Nat} (hS : ∀ x, x ∈ S ↔ x ∈ S') {p : Progress} {l : Loops} {r : Run} (h : IsRun g S p l r) :
    IsRun g' S' p l r where
  start := (hS _).mp h.start
  step k hk := (hs _).mp (h.step k hk)
  stop k hk hk' := (h.stop k hk hk').imp (mayStop_congr hs hf) id
  bound := h.bound
  loops f := by
    have := h.loops f
    cases l with
    | kept => trivial
    | fair => exact fun x y st => this x y ((hs _).mpr st)
    | dropped => exact this

theorem always_congr {g g' : Graph} (hs : ∀ e, e ∈ g.steps ↔ e ∈ g'.steps) (hf : ∀ e, e ∈ g.forced ↔ e ∈ g'.forced)
    {S S' : List Nat} (hS : ∀ x, x ∈ S ↔ x ∈ S') {p : Progress} {l : Loops} {P P' : Nat → Prop} (hP : ∀ x, P x ↔ P' x) :
    Always g S p l P ↔ Always g' S' p l P' :=
  ⟨fun h r run k hk => (hP _).mp (h r (isRun_congr (fun e => (hs e).symm) (fun e => (hf e).symm) (fun x => (hS x).symm) run) k hk),
    fun h r run k hk => (hP _).mpr (h r (isRun_congr hs hf hS run) k hk)⟩

theorem eventually_congr {g g' : Graph} (hs : ∀ e, e ∈ g.steps ↔ e ∈ g'.steps) (hf : ∀ e, e ∈ g.forced ↔ e ∈ g'.forced)
    {S S' : List Nat} (hS : ∀ x, x ∈ S ↔ x ∈ S') {p : Progress} {l : Loops} {P P' : Nat → Prop} (hP : ∀ x, P x ↔ P' x) :
    Eventually g S p l P ↔ Eventually g' S' p l P' :=
  ⟨fun h r run => (h r (isRun_congr (fun e => (hs e).symm) (fun e => (hf e).symm) (fun x => (hS x).symm) run)).imp
      fun _ hk => ⟨hk.1, (hP _).mp hk.2⟩,
    fun h r run => (h r (isRun_congr hs hf hS run)).imp fun _ hk => ⟨hk.1, (hP _).mpr hk.2⟩⟩

/-! ## Where a rule breaks

Lists to name when a rule is broken. They are not part of any proof. -/

/-- The states that `always` asks about: those a run reaches, and with loops dropped, only those from which a run
ends. -/
def alwaysAt (starts : List Nat) : Progress → Loops → List Nat
  | .steps m, _ => (reachOp g starts).round (m + 1)
  | p, .dropped => (reachOp g starts).fix.filter fun x => (avoidsOp g starts (fun _ => false) (g.mayStopB p)).fix.contains x
  | _, _ => (reachOp g starts).fix

/-- Where runs escape `P`: from the starts that `eventually` fails at, through states that fail `P`, the states
where a run may stop and, unless loops are dropped, those on a circle of such states (with loops fair, from which
no state with `P` can be reached). The failing starts, if that names nothing. -/
def escapesAt (starts : List Nat) (p : Progress) (l : Loops) (P : Nat → Bool) : List Nat :=
  let bad := starts.filter fun s => !eventuallyB g [s] p l P
  let avoid : Graph := ⟨g.steps.filter (fun e => !P e.1 && !P e.2), g.forced⟩
  let region := (reachOp avoid (bad.filter fun s => !P s)).fix
  let found := region.filter fun x => g.mayStopB p x || match l with
    | .kept => (reachOp avoid (avoid.succs x)).fix.contains x
    | .fair => closedB g P x
    | .dropped => false
  if found.isEmpty then bad else found

/-! ## Examples -/

/-- 0 → 1 → 2, and 1 → 1. The loop at 1 is the only way not to reach 2. The steps 0 → 1 and 1 → 2 are forced. -/
private def loop : Graph := ⟨[(0, 1), (1, 1), (1, 2)], [(0, 1), (1, 2)]⟩

example : Always loop [0] .events .kept (· ≤ 2) := by decide
example : ¬ Eventually loop [0] .events .kept (· = 2) := by decide
example : Eventually loop [0] .events .fair (· = 2) := by decide
example : Eventually loop [0] .events .dropped (· = 2) := by decide
example : ¬ Eventually loop [0] .forced .kept (· = 2) := by decide
example : Eventually loop [0] .forced .fair (· = 2) := by decide
example : Eventually loop [0] .forced .kept (· = 1) := by decide

/-- 0 → 1, not forced: with `forced`, a run may stay at 0 forever. -/
private def wait : Graph := ⟨[(0, 1)], []⟩

example : Eventually wait [0] .events .kept (· = 1) := by decide
example : ¬ Eventually wait [0] .forced .kept (· = 1) := by decide
example : Eventually loop [0] (.steps 2) .kept (· = 1) := by decide
example : ¬ Eventually loop [0] (.steps 1) .kept (· = 2) := by decide
example : Always loop [0] (.steps 1) .kept (· ≤ 1) := by decide

/-- 0 → 1 → 1 forever: every run loops, so with loops dropped there is no run. -/
private def spin : Graph := ⟨[(0, 1), (1, 1)], []⟩

example : Eventually spin [0] .events .dropped (fun _ => False) := by decide
example : runsLeft spin [0] .events = false := by decide
example : runsLeft loop [0] .events = true := by decide
example : Always spin [0] .events .dropped (fun _ => False) := by decide
example : ¬ Eventually spin [0] .events .fair (· = 5) := by decide

end WebGMELean.Runs
