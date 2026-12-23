-- Feasibility prototype, not part of webgme-lean. Core Lean only.
-- A core of the rule language as data, an evaluator that records what it reads, and the theorem
-- that an edit which changes nothing that was read cannot change the verdict.
namespace WGL

inductive Query
  | kind (n : Nat) | kids (n : Nat) | attr (n : Nat) (a : String) | ptr (n : Nat) (p : String)
  deriving DecidableEq, Repr

inductive Val
  | null | bool (b : Bool) | int (i : Int) | str (s : String) | node (n : Nat) | nodes (l : List Nat)
  deriving DecidableEq, Repr

/-- A model answers queries. Any other model, so any edit, is another such function. -/
abbrev Model := Query → Val

/-! ## Computations that record their reads -/

abbrev Rec (α : Type) := Model → α × List Query

def ret (x : α) : Rec α := fun _ => (x, [])
def ask (q : Query) : Rec Val := fun m => (m q, [q])
def bind (c : Rec α) (f : α → Rec β) : Rec β := fun m =>
  let r := c m; let s := f r.1 m; (s.1, r.2 ++ s.2)

/-- The result, and the reads, depend on nothing but the answers that were read. -/
def Local (c : Rec α) : Prop := ∀ m m' : Model, (∀ q ∈ (c m).2, m' q = m q) → c m' = c m

theorem Local.ret (x : α) : Local (ret x) := fun _ _ _ => rfl
theorem Local.ask (q : Query) : Local (ask q) := fun m m' h => by
  have := h q (by simp [WGL.ask]); simp [WGL.ask, this]
theorem Local.bind {c : Rec α} {f : α → Rec β} (hc : Local c) (hf : ∀ x, Local (f x)) :
    Local (bind c f) := fun m m' h => by
  have h1 := hc m m' fun q hq => h q (by simp [WGL.bind, hq])
  have h2 := hf (c m).1 m m' fun q hq => h q (by simp [WGL.bind, hq])
  simp [WGL.bind, h1, h2]

def allR (f : α → Rec Bool) : List α → Rec Bool
  | [] => ret true
  | x :: xs => bind (f x) fun b => if b then allR f xs else ret false
def flatR (f : α → Rec (List β)) : List α → Rec (List β)
  | [] => ret []
  | x :: xs => bind (f x) fun a => bind (flatR f xs) fun b => ret (a ++ b)

theorem Local.allR {f : α → Rec Bool} (hf : ∀ x, Local (f x)) : ∀ l, Local (allR f l)
  | [] => .ret _
  | x :: xs => .bind (hf x) fun b => by cases b <;> simp <;> first | exact .ret _ | exact Local.allR hf xs
theorem Local.flatR {f : α → Rec (List β)} (hf : ∀ x, Local (f x)) : ∀ l, Local (flatR f l)
  | [] => .ret _
  | x :: xs => .bind (hf x) fun _ => .bind (Local.flatR hf xs) fun _ => .ret _

/-! ## The core language -/

inductive Term
  | var (i : Nat) | lit (v : Val) | attr (t : Term) (a : String) | ptr (t : Term) (p : String)
inductive Coll
  | children (kind : String) (t : Term) | descendants (kind : String) (t : Term)
inductive Rule
  | eq (s t : Term) | not (r : Rule) | and (r s : Rule) | or (r s : Rule) | implies (r s : Rule)
  | all (c : Coll) (body : Rule) | any (c : Coll) (body : Rule)
  /-- Follow `link` elements of the scope from `src` to `dst` until a `leaf` element is reached. -/
  | supported (t scope : Term) (link leaf : String)

def Val.list : Val → List Nat | .nodes l => l | _ => []
def isKind (k : String) (n : Nat) : Rec Bool := bind (ask (.kind n)) fun v => ret (v == .str k)
def filterKind (k : String) (l : List Nat) : Rec (List Nat) :=
  flatR (fun n => bind (isKind k n) fun b => ret (if b then [n] else [])) l
def below : Nat → Nat → Rec (List Nat)
  | 0, _ => ret []
  | d+1, n => bind (ask (.kids n)) fun v =>
      bind (flatR (below d) v.list) fun deeper => ret (v.list ++ deeper)

def evalT (env : List Nat) : Term → Rec Val
  | .var i => ret (match env[i]? with | some n => .node n | none => .null)
  | .lit v => ret v
  | .attr t a => bind (evalT env t) fun | .node n => ask (.attr n a) | _ => ret .null
  | .ptr t p => bind (evalT env t) fun | .node n => ask (.ptr n p) | _ => ret .null

def evalC (depth : Nat) (env : List Nat) : Coll → Rec (List Nat)
  | .children k t => bind (evalT env t) fun
      | .node n => bind (ask (.kids n)) fun v => filterKind k v.list | _ => ret []
  | .descendants k t => bind (evalT env t) fun
      | .node n => bind (below depth n) (filterKind k) | _ => ret []

def targets (links : List Nat) (x : Nat) : Rec (List Nat) :=
  flatR (fun l => bind (ask (.ptr l "src")) fun s =>
    if s = .node x then bind (ask (.ptr l "dst")) fun | .node y => ret [y] | _ => ret [] else ret []) links

def sup (links : List Nat) (leaf : String) : Nat → Nat → Rec Bool
  | 0, _ => ret false
  | d+1, x => bind (isKind leaf x) fun e => bind (targets links x) fun ys =>
      if e || !ys.isEmpty then allR (sup links leaf d) ys else ret false

def eval (depth : Nat) (env : List Nat) : Rule → Rec Bool
  | .eq s t => bind (evalT env s) fun a => bind (evalT env t) fun b => ret (a == b)
  | .not r => bind (eval depth env r) fun a => ret !a
  | .and r s => bind (eval depth env r) fun a => if a then eval depth env s else ret false
  | .or r s => bind (eval depth env r) fun a => if a then ret true else eval depth env s
  | .implies r s => bind (eval depth env r) fun a => if a then eval depth env s else ret true
  | .all c b => bind (evalC depth env c) (allR fun n => eval depth (n :: env) b)
  | .any c b => bind (bind (evalC depth env c)
      (allR fun n => bind (eval depth (n :: env) b) fun a => ret !a)) fun a => ret !a
  | .supported t sc link leaf => bind (evalT env t) fun
      | .node x => bind (evalC depth env (.descendants link sc)) fun ls => sup ls leaf (ls.length + 1) x
      | _ => ret false

/-! ## Every rule is local -/

theorem local_kind (k n) : Local (isKind k n) := .bind (.ask _) fun _ => .ret _
theorem local_filter (k l) : Local (filterKind k l) :=
  .flatR (fun _ => .bind (local_kind _ _) fun _ => .ret _) l
theorem local_below : ∀ d n, Local (below d n)
  | 0, _ => .ret _
  | d+1, _ => .bind (.ask _) fun _ => .bind (.flatR (local_below d) _) fun _ => .ret _
theorem local_term (env) : ∀ t, Local (evalT env t)
  | .var _ => .ret _
  | .lit _ => .ret _
  | .attr t _ => .bind (local_term env t) fun v => by cases v <;> first | exact .ask _ | exact .ret _
  | .ptr t _ => .bind (local_term env t) fun v => by cases v <;> first | exact .ask _ | exact .ret _
theorem local_coll (d env) : ∀ c, Local (evalC d env c)
  | .children _ t => .bind (local_term env t) fun v => by
      cases v <;> first | exact .bind (.ask _) fun _ => local_filter _ _ | exact .ret _
  | .descendants _ t => .bind (local_term env t) fun v => by
      cases v <;> first | exact .bind (local_below _ _) (local_filter _) | exact .ret _
theorem local_targets (ls x) : Local (targets ls x) := .flatR (fun _ => .bind (.ask _) fun s => by
  split
  · exact .bind (.ask _) fun v => by cases v <;> exact .ret _
  · exact .ret _) ls
theorem local_sup (ls leaf) : ∀ d x, Local (sup ls leaf d x)
  | 0, _ => .ret _
  | d+1, _ => .bind (local_kind _ _) fun e => .bind (local_targets _ _) fun ys => by
      split
      · exact .allR (local_sup ls leaf d) ys
      · exact .ret _

theorem local_rule (d) : ∀ (r : Rule) (env), Local (eval d env r)
  | .eq _ _, _ => .bind (local_term _ _) fun _ => .bind (local_term _ _) fun _ => .ret _
  | .not r, env => .bind (local_rule d r env) fun _ => .ret _
  | .and r s, env => .bind (local_rule d r env) fun b => by
      cases b <;> simp <;> first | exact .ret _ | exact local_rule d s env
  | .or r s, env => .bind (local_rule d r env) fun b => by
      cases b <;> simp <;> first | exact .ret _ | exact local_rule d s env
  | .implies r s, env => .bind (local_rule d r env) fun b => by
      cases b <;> simp <;> first | exact .ret _ | exact local_rule d s env
  | .all _ b, _ => .bind (local_coll _ _ _) fun l => .allR (fun n => local_rule d b _) l
  | .any _ b, _ => .bind (.bind (local_coll _ _ _) fun l =>
      .allR (fun n => .bind (local_rule d b _) fun _ => .ret _) l) fun _ => .ret _
  | .supported _ _ _ _, _ => .bind (local_term _ _) fun v => by
      cases v <;> first | exact .bind (local_coll _ _ _) fun _ => local_sup _ _ _ _ | exact .ret _

/-! ## Edits -/

/-- A commit: new answers for the queries it changes. -/
def edit (m : Model) (δ : List (Query × Val)) : Model := fun q => (δ.lookup q).getD (m q)

/-- **Carry-over.** For every rule, model and edit: a verdict, true or false, survives an edit that
changes nothing the rule read. The new reads are the old ones, so this can be repeated. -/
theorem carry {d env r m b F} {δ : List (Query × Val)} (old : eval d env r m = (b, F))
    (clear : (F.all fun q => (δ.lookup q).isNone) = true) : eval d env r (edit m δ) = (b, F) := by
  rw [← old]
  refine local_rule d r env m _ fun q hq => ?_
  rw [old] at hq
  have := List.all_eq_true.mp clear q hq
  simp [edit, Option.isNone_iff_eq_none.mp this]

/-! ## The recorded evaluator agrees with a plain logical reading -/

theorem allR_true {f : α → Rec Bool} {m} : ∀ l, (allR f l m).1 = true ↔ ∀ x ∈ l, (f x m).1 = true
  | [] => by simp [allR, ret]
  | x :: xs => by
    have ih := allR_true (f := f) (m := m) xs
    cases h : (f x m).1 <;> simp [allR, bind, h, ih, ret]

def Holds (d : Nat) (m : Model) : List Nat → Rule → Prop
  | env, .eq s t => (evalT env s m).1 = (evalT env t m).1
  | env, .not r => ¬ Holds d m env r
  | env, .and r s => Holds d m env r ∧ Holds d m env s
  | env, .or r s => Holds d m env r ∨ Holds d m env s
  | env, .implies r s => Holds d m env r → Holds d m env s
  | env, .all c b => ∀ n ∈ (evalC d env c m).1, Holds d m (n :: env) b
  | env, .any c b => ∃ n ∈ (evalC d env c m).1, Holds d m (n :: env) b
  | env, .supported t s l e => (eval d env (.supported t s l e) m).1 = true

theorem eval_iff (d m) : ∀ (r : Rule) env, (eval d env r m).1 = true ↔ Holds d m env r
  | .eq _ _, _ => by simp [eval, bind, ret, Holds]
  | .not r, env => by simp [eval, bind, ret, Holds, ← eval_iff d m r env]
  | .and r s, env => by
    have h1 := eval_iff d m r env; have h2 := eval_iff d m s env
    cases h : (eval d env r m).1 <;> simp_all [eval, bind, ret, Holds]
  | .or r s, env => by
    have h1 := eval_iff d m r env; have h2 := eval_iff d m s env
    cases h : (eval d env r m).1 <;> simp_all [eval, bind, ret, Holds]
  | .implies r s, env => by
    have h1 := eval_iff d m r env; have h2 := eval_iff d m s env
    cases h : (eval d env r m).1 <;> simp_all [eval, bind, ret, Holds]
  | .all c b, env => by simp [eval, bind, Holds, allR_true, ← eval_iff d m b]
  | .any c b, env => by
    have h := allR_true (f := fun n => bind (eval d (n :: env) b) fun a => ret !a) (m := m) (evalC d env c m).1
    simp only [eval, Holds, ← eval_iff d m b]
    simp only [bind, ret] at h ⊢
    rw [Bool.not_eq_true', ← Bool.not_eq_true, h]; simp
  | .supported _ _ _ _, _ => Iff.rfl

/-! ## A footprint read off the rule's text

No model is needed, and nothing has to be stored: a rule only reads the attributes and pointers it
names, plus kinds and containment. -/

def Within (S : Query → Prop) (c : Rec α) : Prop := ∀ m, ∀ q ∈ (c m).2, S q
theorem Within.ret {S} (x : α) : Within S (ret x) := fun _ _ h => by simp [WGL.ret] at h
theorem Within.ask {S : Query → Prop} {q} (h : S q) : Within S (ask q) := fun _ _ hq => by
  simp [WGL.ask] at hq; exact hq ▸ h
theorem Within.bind {S} {c : Rec α} {f : α → Rec β} (hc : Within S c) (hf : ∀ x, Within S (f x)) :
    Within S (bind c f) := fun m q hq => by
  simp only [WGL.bind, List.mem_append] at hq
  exact hq.elim (hc m q) (hf _ m q)
theorem Within.allR {S} {f : α → Rec Bool} (hf : ∀ x, Within S (f x)) : ∀ l, Within S (allR f l)
  | [] => .ret _
  | x :: xs => .bind (hf x) fun b => by cases b <;> simp <;> first | exact .ret _ | exact Within.allR hf xs
theorem Within.flatR {S} {f : α → Rec (List β)} (hf : ∀ x, Within S (f x)) : ∀ l, Within S (flatR f l)
  | [] => .ret _
  | x :: xs => .bind (hf x) fun _ => .bind (Within.flatR hf xs) fun _ => .ret _
theorem Within.mono {S S' : Query → Prop} {c : Rec α} (h : Within S c) (i : ∀ q, S q → S' q) : Within S' c :=
  fun m q hq => i q (h m q hq)

def Term.may : Term → Query → Bool
  | .var _, _ | .lit _, _ => false
  | .attr t a, q => t.may q || (match q with | .attr _ b => a == b | _ => false)
  | .ptr t p, q => t.may q || (match q with | .ptr _ b => p == b | _ => false)
def shape : Query → Bool | .kind _ | .kids _ => true | _ => false
def Coll.may : Coll → Query → Bool
  | .children _ t, q | .descendants _ t, q => t.may q || shape q
def Rule.may : Rule → Query → Bool
  | .eq s t, q => s.may q || t.may q
  | .not r, q => r.may q
  | .and r s, q | .or r s, q | .implies r s, q => r.may q || s.may q
  | .all c b, q | .any c b, q => c.may q || b.may q
  | .supported t s _ _, q => t.may q || s.may q || shape q ||
      (match q with | .ptr _ p => p == "src" || p == "dst" | _ => false)

theorem may_term (env) : ∀ t, Within (fun q => Term.may t q = true) (evalT env t)
  | .var _ | .lit _ => .ret _
  | .attr t _ | .ptr t _ => .bind ((may_term env t).mono fun q h => by simp [Term.may, h]) fun v => by
      cases v <;> first | exact .ask (by simp [Term.may]) | exact .ret _
theorem may_kind (k n) : Within (fun q => shape q = true) (isKind k n) := .bind (.ask rfl) fun _ => .ret _
theorem may_filter (k l) : Within (fun q => shape q = true) (filterKind k l) :=
  .flatR (fun _ => .bind (may_kind _ _) fun _ => .ret _) l
theorem may_kids (k n) : Within (fun q => shape q = true)
    (bind (ask (.kids n)) fun v => filterKind k v.list) := .bind (.ask rfl) fun _ => may_filter _ _
theorem may_below : ∀ d n, Within (fun q => shape q = true) (below d n)
  | 0, _ => .ret _
  | d+1, _ => .bind (.ask rfl) fun _ => .bind (.flatR (may_below d) _) fun _ => .ret _
theorem may_coll (d env) : ∀ c, Within (fun q => Coll.may c q = true) (evalC d env c)
  | .children _ t => .bind ((may_term env t).mono fun q h => by simp [Coll.may, h]) fun v => by
      cases v <;> first
        | exact (may_kids _ _).mono fun q h => by simp [Coll.may, h]
        | exact .ret _
  | .descendants _ t => .bind ((may_term env t).mono fun q h => by simp [Coll.may, h]) fun v => by
      cases v <;> first
        | exact Within.mono (.bind (may_below _ _) (may_filter _)) fun q h => by simp [Coll.may, h]
        | exact .ret _

def linkOrShape (q : Query) : Prop :=
  (shape q || (match q with | .ptr _ p => p == "src" || p == "dst" | _ => false)) = true
theorem may_sup (ls leaf) : ∀ d x, Within linkOrShape (sup ls leaf d x)
  | 0, _ => .ret _
  | d+1, _ => .bind ((may_kind _ _).mono fun q h => by simp [linkOrShape, h]) fun e =>
      .bind (.flatR (fun _ => .bind (.ask (by simp [linkOrShape])) fun s => by
        split
        · exact .bind (.ask (by simp [linkOrShape])) fun v => by cases v <;> exact .ret _
        · exact .ret _) ls) fun ys => by
      split
      · exact .allR (may_sup ls leaf d) ys
      · exact .ret _

theorem may_rule (d) : ∀ (r : Rule) (env), Within (fun q => r.may q = true) (eval d env r)
  | .eq s t, _ => .bind ((may_term _ s).mono fun q h => by simp [Rule.may, h]) fun _ =>
      .bind ((may_term _ t).mono fun q h => by simp [Rule.may, h]) fun _ => .ret _
  | .not r, env => .bind (may_rule d r env) fun _ => .ret _
  | .and r s, env => .bind ((may_rule d r env).mono fun q h => by simp [Rule.may, h]) fun b => by
      cases b <;> simp <;> first
        | exact .ret _ | exact (may_rule d s env).mono fun q h => by simp [Rule.may, h]
  | .or r s, env => .bind ((may_rule d r env).mono fun q h => by simp [Rule.may, h]) fun b => by
      cases b <;> simp <;> first
        | exact .ret _ | exact (may_rule d s env).mono fun q h => by simp [Rule.may, h]
  | .implies r s, env => .bind ((may_rule d r env).mono fun q h => by simp [Rule.may, h]) fun b => by
      cases b <;> simp <;> first
        | exact .ret _ | exact (may_rule d s env).mono fun q h => by simp [Rule.may, h]
  | .all c b, _ => .bind ((may_coll _ _ c).mono fun q h => by simp [Rule.may, h]) fun l =>
      .allR (fun n => (may_rule d b _).mono fun q h => by simp [Rule.may, h]) l
  | .any c b, _ => .bind (.bind ((may_coll _ _ c).mono fun q h => by simp [Rule.may, h]) fun l =>
      .allR (fun n => .bind ((may_rule d b _).mono fun q h => by simp [Rule.may, h]) fun _ => .ret _) l)
      fun _ => .ret _
  | .supported t s _ _, env => .bind ((may_term _ t).mono fun q h => by simp [Rule.may, h]) fun v => by
      cases v <;> first
        | exact .bind ((may_coll d env (.descendants _ s)).mono fun q h => by
              simp [Coll.may] at h; rcases h with h | h <;> simp [Rule.may, h]) fun _ =>
            (may_sup _ _ _ _).mono fun q h => by
              simp only [linkOrShape, Bool.or_eq_true] at h; rcases h with h | h <;> simp [Rule.may, h]
        | exact .ret _

/-- **Carry-over from the rule's text.** The check is on the edit and the rule alone. -/
theorem carry_text {d env r} (m : Model) {δ : List (Query × Val)}
    (clear : (δ.all fun e => !r.may e.1) = true) : eval d env r (edit m δ) = eval d env r m := by
  refine local_rule d r env m _ fun q hq => ?_
  have hm := may_rule d r env m q hq
  have : δ.lookup q = none := by
    induction δ with
    | nil => rfl
    | cons e δ ih =>
      simp only [List.all_cons, Bool.and_eq_true] at clear
      have ne : (q == e.1) = false := by
        rw [beq_eq_false_iff_ne]; rintro rfl; simp [hm] at clear
      simp [List.lookup, ne, ih clear.2]
  simp [edit, this]

end WGL
#print axioms WGL.carry
#print axioms WGL.eval_iff
#print axioms WGL.carry_text

/-! ## Edits that add or remove elements -/
namespace WGL
/-- Scope 0 holds goals 1 and 2 and note 3. Goal 4 is added later. -/
def tiny : Model
  | .kind 0 => .str "Assurance" | .kind 1 | .kind 2 => .str "Goal" | .kind 3 => .str "Note"
  | .kids 0 => .nodes [1, 2, 3]
  | .attr 1 "Id" => .str "G1" | .attr 2 "Id" => .str "G2" | .attr 3 "text" => .str "a"
  | _ => .null
def hasId : Rule := .all (.descendants "Goal" (.var 0)) (.not (.eq (.attr (.var 0) "Id") (.lit (.str ""))))
def two : Rule := .any (.descendants "Goal" (.var 0)) (.eq (.attr (.var 0) "Id") (.lit (.str "G2")))
def clearOf (r : Rule) (δ : List (Query × Val)) : Bool := (eval 3 [0] r tiny).2.all fun q => (δ.lookup q).isNone
def addGoal : List (Query × Val) := [(.kids 0, .nodes [1, 2, 3, 4]), (.kind 4, .str "Goal"), (.attr 4 "Id", .str "")]
def dropGoal : List (Query × Val) := [(.kids 0, .nodes [1, 3])]
def editNote : List (Query × Val) := [(.attr 3 "text", .str "b")]
def addNote : List (Query × Val) := [(.kids 0, .nodes [1, 2, 3, 4]), (.kind 4, .str "Note")]
-- Adding a goal without an id breaks `hasId`, and is refused by both tests.
example : (eval 3 [0] hasId tiny).1 = true ∧ (eval 3 [0] hasId (edit tiny addGoal)).1 = false := by decide +kernel
example : clearOf hasId addGoal = false ∧ (addGoal.all fun e => !hasId.may e.1) = false := by decide +kernel
-- Removing the goal that `two` needs is refused as well.
example : (eval 3 [0] two tiny).1 = true ∧ (eval 3 [0] two (edit tiny dropGoal)).1 = false := by decide +kernel
example : clearOf two dropGoal = false ∧ (dropGoal.all fun e => !two.may e.1) = false := by decide +kernel
-- Changing a note's text is accepted. Adding a note is refused although harmless: the tests are cautious.
example : clearOf hasId editNote = true ∧ (editNote.all fun e => !hasId.may e.1) = true := by decide +kernel
example : clearOf hasId addNote = false ∧ (eval 3 [0] hasId (edit tiny addNote)).1 = true := by decide +kernel
end WGL
