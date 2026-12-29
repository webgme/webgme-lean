import WebGMELean.Rules

/-! # Renames in the metamodel keep what rules mean

When the metamodel renames a concept, an attribute, a pointer or a set, and WebGME carries the rename through the
models, a rule with the same names renamed means on the new model exactly what it meant on the old one. -/

namespace WebGMELean.Rules

/-- New names for concepts, attributes, pointers and sets. -/
structure Renaming where
  c : String → String
  a : String → String
  p : String → String
  s : String → String

namespace Renaming
variable (ρ : Renaming)

def term : Term → Term
  | .var i => .var i
  | .lit v => .lit v
  | .attr t a => .attr (term t) (ρ.a a)
  | .ptr t p => .ptr (term t) (ρ.p p)
  | .parent t => .parent (term t)
  | .isInt t => .isInt (term t)
  | .toInt t => .toInt (term t)

def coll : Coll → Coll
  | .children c t => .children (ρ.c c) (ρ.term t)
  | .descendants c t => .descendants (ρ.c c) (ρ.term t)
  | .kids t => .kids (ρ.term t)
  | .siblings t => .siblings (ρ.term t)

def texts : Texts → Texts
  | .csv t => .csv (ρ.term t)

def runs (d : RunsDecl) : RunsDecl :=
  { d with start := ρ.c d.start, step := ρ.c d.step, state := ρ.c d.state,
           forced := d.forced.map fun f => (ρ.a f.1, f.2) }

def rule : Rule → Rule
  | .lit b => .lit b
  | .eq s t => .eq (ρ.term s) (ρ.term t)
  | .noTarget t p => .noTarget (ρ.term t) (ρ.p p)
  | .isSet t p => .isSet (ρ.term t) (ρ.p p)
  | .not r => .not (rule r)
  | .and r s => .and (rule r) (rule s)
  | .or r s => .or (rule r) (rule s)
  | .implies r s => .implies (rule r) (rule s)
  | .all c w b => .all (ρ.coll c) (rule w) (rule b)
  | .any c w b => .any (ρ.coll c) (rule w) (rule b)
  | .one c w b => .one (ρ.coll c) (rule w) (rule b)
  | .inSet t s set => .inSet (ρ.term t) (ρ.term s) (ρ.s set)
  | .lt s t => .lt (ρ.term s) (ρ.term t)
  | .le s t => .le (ρ.term s) (ρ.term t)
  | .inColl t c => .inColl (ρ.term t) (ρ.coll c)
  | .allText c b => .allText (ρ.texts c) (rule b)
  | .anyText c b => .anyText (ρ.texts c) (rule b)
  | .supported t s l e r => .supported (ρ.term t) (ρ.term s) (ρ.c l) (ρ.c e) (r.map fun x => (ρ.c x.1, ρ.p x.2))
  | .unique c a => .unique (ρ.coll c) (ρ.a a)
  | .always d s b => .always (ρ.runs d) (ρ.term s) (rule b)
  | .eventually d s b => .eventually (ρ.runs d) (ρ.term s) (rule b)

end Renaming

/-- `M'`, `m'` are `M`, `m` with the names renamed by `ρ`, and nothing else changed. Concepts must stay apart (`c_inj`);
the standard connection pointers `src` and `dst`, which `supported` and runs read, keep their names. -/
structure Renamed (ρ : Renaming) (M M' : Meta) (m m' : Model) : Prop where
  c_inj : ∀ x y, ρ.c x = ρ.c y → x = y
  c_empty : ρ.c "" = ""
  src : ρ.p "src" = "src"
  dst : ρ.p "dst" = "dst"
  chains : ∀ n, (m' (.chain n)).names = (m (.chain n)).names.map ρ.c
  kids : ∀ n, m' (.kids n) = m (.kids n)
  attr : ∀ n a, m' (.attr n (ρ.a a)) = m (.attr n a)
  ptr : ∀ n p, m' (.ptr n (ρ.p p)) = m (.ptr n p)
  set : ∀ n s, m' (.set n (ρ.s s)) = m (.set n s)
  parent : ∀ n, m' (.parent n) = m (.parent n)
  isA : ∀ x y, M'.isA (ρ.c x) (ρ.c y) = M.isA x y
  targets : ∀ x y, M'.targets (ρ.c x) (ρ.p y) = (M.targets x y).map ρ.c
  default : ∀ x y, M'.default (ρ.c x) (ρ.a y) = M.default x y

namespace Renamed
variable {ρ : Renaming} {M M' : Meta} {m m' : Model} (h : Renamed ρ M M' m m')
include h

theorem chain_eq (n : Nat) : Rules.chain m' n = (Rules.chain m n).map ρ.c := h.chains n

theorem concept_eq (n : Nat) : concept m' n = ρ.c (concept m n) := by
  unfold concept; rw [h.chain_eq]
  cases Rules.chain m n with
  | nil => simp [h.c_empty]
  | cons x l => simp

theorem inModel_eq (n : Nat) : inModel m' n = inModel m n := by
  simp [inModel, h.chain_eq]

theorem instOf_eq (t : String) (n : Nat) : instOf m' (ρ.c t) n = instOf m t n := by
  unfold instOf; rw [h.chain_eq]
  induction Rules.chain m n with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.contains_cons, ih]
    congr 1
    by_cases e : x = t
    · subst e; simp
    · have : ρ.c x ≠ ρ.c t := fun q => e (h.c_inj _ _ q)
      rw [beq_false_of_ne (Ne.symm this), beq_false_of_ne (Ne.symm e)]

theorem below_eq : ∀ d n, below m' d n = below m d n
  | 0, _ => rfl
  | d + 1, n => by simp [below, h.kids, below_eq d]

theorem siblings_eq (n : Nat) : siblingsOf m' n = siblingsOf m n := by
  simp [siblingsOf, h.parent, h.kids]

theorem parentVal_eq (n : Nat) : parentVal m' n = parentVal m n := by
  simp [parentVal, h.parent]

theorem members_eq (n : Nat) (s : String) : members m' n (ρ.s s) = members m n s := by
  simp [members, h.set]

theorem attrOf_eq (n : Nat) (a : String) : attrOf M' m' n (ρ.a a) = attrOf M m n a := by
  unfold attrOf; rw [h.attr, h.concept_eq, h.default]

theorem target_eq (n : Nat) (p : String) : target M' m' n (ρ.p p) = target M m n p := by
  unfold target
  rw [h.ptr]
  cases m (.ptr n p) with
  | node t =>
    simp only [h.concept_eq, h.targets, h.inModel_eq, List.isEmpty_map, List.any_map, Function.comp_def, h.isA]
  | _ => rfl

theorem hasTarget_eq (n : Nat) (p : String) : hasTarget m' n (ρ.p p) = hasTarget m n p := by
  simp [hasTarget, h.ptr]

theorem setPtr_eq (n : Nat) (p : String) : setPtr m' n (ρ.p p) = setPtr m n p := by
  simp [setPtr, h.ptr]

theorem evalT_eq (env : List Val) : ∀ t, evalT M' m' env (ρ.term t) = evalT M m env t
  | .var _ | .lit _ => rfl
  | .attr t a => by
    simp only [Renaming.term, evalT, evalT_eq env t]
    split <;> simp_all [h.attrOf_eq]
  | .ptr t p => by
    simp only [Renaming.term, evalT, evalT_eq env t]
    split <;> simp_all [h.target_eq]
  | .parent t => by
    simp only [Renaming.term, evalT, evalT_eq env t]
    split <;> simp_all [h.parentVal_eq]
  | .isInt t => by simp only [Renaming.term, evalT, evalT_eq env t]
  | .toInt t => by simp only [Renaming.term, evalT, evalT_eq env t]

theorem evalC_eq (d : Nat) (env : List Val) : ∀ c, evalC M' m' d env (ρ.coll c) = evalC M m d env c
  | .children c t => by
    simp only [Renaming.coll, evalC, h.evalT_eq]
    split <;> simp [h.kids, funext (h.instOf_eq c)]
  | .descendants c t => by
    simp only [Renaming.coll, evalC, h.evalT_eq]
    split <;> simp [h.below_eq, funext (h.instOf_eq c)]
  | .kids t => by
    simp only [Renaming.coll, evalC, h.evalT_eq]
    split <;> simp [h.kids]
  | .siblings t => by
    simp only [Renaming.coll, evalC, h.evalT_eq]
    split <;> simp [h.siblings_eq]

theorem evalS_eq (env : List Val) (c : Texts) : evalS M' m' env (ρ.texts c) = evalS M m env c := by
  cases c; simp only [Renaming.texts, evalS, h.evalT_eq]

theorem endOf_eq (v : Val) : endOf m' v = endOf m v := by
  cases v <;> simp [endOf, h.inModel_eq]

theorem linkArrow_eq (l : Nat) : linkArrow m' l = linkArrow m l := by
  have hs := h.ptr l "src"; have hd := h.ptr l "dst"
  rw [h.src] at hs; rw [h.dst] at hd
  simp [linkArrow, hs, hd, h.endOf_eq]

theorem runArrow_eq (l : Nat) : runArrow m' l = runArrow m l := by
  have hs := h.ptr l "src"; have hd := h.ptr l "dst"
  rw [h.src] at hs; rw [h.dst] at hd
  simp [runArrow, hs, hd, h.endOf_eq]

theorem argument_eq (d : Nat) (env : List Val) (s : Term) (l e : String) (r : Option (String × String)) :
    argument M' m' d env (ρ.term s) (ρ.c l) (ρ.c e) (r.map fun x => (ρ.c x.1, ρ.p x.2)) =
      argument M m d env s l e r := by
  have hc := fun c => h.evalC_eq d env (.descendants c s)
  simp only [Renaming.coll] at hc
  cases r with
  | none => simp [argument, hc, funext h.linkArrow_eq]
  | some x =>
    obtain ⟨r, p⟩ := x
    simp [argument, hc, funext h.linkArrow_eq, h.ptr, h.endOf_eq]

theorem isForced_eq (d : RunsDecl) (l : Nat) : isForced M' m' (ρ.runs d) l = isForced M m d l := by
  unfold isForced Renaming.runs
  cases d.forced with
  | none => rfl
  | some f => simp [h.attrOf_eq]

theorem runGraph_eq (dp : Nat) (env : List Val) (d : RunsDecl) (s : Term) :
    runGraph M' m' dp env (ρ.runs d) (ρ.term s) = runGraph M m dp env d s := by
  have hc := h.evalC_eq dp env (.descendants d.step s)
  simp only [Renaming.coll] at hc
  have hstep : (ρ.runs d).step = ρ.c d.step := rfl
  unfold runGraph
  rw [hstep, hc, funext h.runArrow_eq, funext (h.isForced_eq d)]

theorem runStarts_eq (dp : Nat) (env : List Val) (d : RunsDecl) (s : Term) :
    runStarts M' m' dp env (ρ.runs d) (ρ.term s) = runStarts M m dp env d s := by
  have hc := h.evalC_eq dp env (.descendants d.start s)
  simp only [Renaming.coll] at hc
  simpa [runStarts, Renaming.runs] using hc

theorem runStates_eq (dp : Nat) (env : List Val) (d : RunsDecl) (s : Term) :
    runStates M' m' dp env (ρ.runs d) (ρ.term s) = runStates M m dp env d s := by
  have hc := h.evalC_eq dp env (.descendants d.state s)
  simp only [Renaming.coll] at hc
  simpa [runStates, Renaming.runs] using hc

/-- **A renamed rule on the renamed model means what the rule meant on the old model.** -/
theorem holds_iff (d : Nat) : ∀ (r : Rule) (env : List Val), Holds M' m' d env (ρ.rule r) ↔ Holds M m d env r
  | .lit _, _ => Iff.rfl
  | .eq s t, env => by simp only [Renaming.rule, Holds, h.evalT_eq]
  | .noTarget t p, env => by
    simp only [Renaming.rule, Holds, noTarget, h.evalT_eq]
    split <;> simp [h.hasTarget_eq]
  | .isSet t p, env => by
    simp only [Renaming.rule, Holds, isSet, h.evalT_eq]
    split <;> simp [h.setPtr_eq]
  | .not r, env => by simp only [Renaming.rule, Holds, holds_iff d r env]
  | .and r s, env => by simp only [Renaming.rule, Holds, holds_iff d r env, holds_iff d s env]
  | .or r s, env => by simp only [Renaming.rule, Holds, holds_iff d r env, holds_iff d s env]
  | .implies r s, env => by simp only [Renaming.rule, Holds, holds_iff d r env, holds_iff d s env]
  | .all c w b, env => by
    simp only [Renaming.rule, Holds, h.evalC_eq, fun n => holds_iff d w (.node n :: env),
      fun n => holds_iff d b (.node n :: env)]
  | .any c w b, env => by
    simp only [Renaming.rule, Holds, h.evalC_eq, fun n => holds_iff d w (.node n :: env),
      fun n => holds_iff d b (.node n :: env)]
  | .one c w b, env => by
    simp only [Renaming.rule, Holds, h.evalC_eq, fun n => holds_iff d w (.node n :: env),
      fun n => holds_iff d b (.node n :: env)]
  | .inSet t s set, env => by
    simp only [Renaming.rule, Holds, inSet, h.evalT_eq]
    split <;> simp [h.members_eq]
  | .lt s t, env => by simp only [Renaming.rule, Holds, h.evalT_eq]
  | .le s t, env => by simp only [Renaming.rule, Holds, h.evalT_eq]
  | .inColl t c, env => by simp only [Renaming.rule, Holds, inColl, h.evalT_eq, h.evalC_eq]
  | .allText c b, env => by
    simp only [Renaming.rule, Holds, h.evalS_eq, fun s => holds_iff d b (.str s :: env)]
  | .anyText c b, env => by
    simp only [Renaming.rule, Holds, h.evalS_eq, fun s => holds_iff d b (.str s :: env)]
  | .supported t s l e r, env => by simp only [Renaming.rule, Holds, h.argument_eq, h.evalT_eq]
  | .unique c a, env => by
    simp only [Renaming.rule, Holds, h.evalC_eq, h.attrOf_eq]
  | .always dd s b, env => by
    simp only [Renaming.rule, Holds, h.runGraph_eq, h.runStarts_eq, h.runStates_eq,
      fun k => holds_iff d b (.node k :: env)]
    rfl
  | .eventually dd s b, env => by
    simp only [Renaming.rule, Holds, h.runGraph_eq, h.runStarts_eq, h.runStates_eq,
      fun k => holds_iff d b (.node k :: env)]
    rfl

end Renamed
end WebGMELean.Rules

