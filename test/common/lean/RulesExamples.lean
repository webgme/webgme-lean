import WebGMELean.Rules
import WebGMELean.Rename
/-! What `WebGMELean.Rules.Holds` says on a small model, one reading rule at a time (test/common/rules.spec.js). -/
namespace RulesExamples
open WebGMELean.Rules

/-- Case 0 holds targets 1 and 5, refs 2, 3, 4 and 7, goals 10, 11 and 15, solution 12, links 13 and 14.
Goal 15 is supported by reference 16 (link 17), which
stands for goal 11. Ref 2 points at target 1 and has `alt` set to null; ref 3 points outside the checked part; ref 4 has no
pointer set; ref 7 points at ref 2, a type the META does not allow. Target 5 has no label. -/
def m : Model
  | .chain 0 => .strs ["Case", "FCO"]
  | .chain 1 | .chain 5 => .strs ["Target", "FCO"]
  | .chain 2 | .chain 3 | .chain 4 | .chain 7 => .strs ["Ref", "FCO"]
  | .chain 10 | .chain 11 | .chain 15 => .strs ["Goal", "FCO"]
  | .chain 12 => .strs ["Solution", "FCO"]
  | .chain 13 | .chain 14 | .chain 17 => .strs ["SupportedBy", "FCO"]
  | .chain 16 => .strs ["SupportRef", "FCO"]
  | .kids 0 => .nodes [1, 2, 3, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 17]
  | .attr 1 "label" => .str "T"
  | .attr 1 "weight" => .num 2.0
  | .ptr 2 "ref" => .node 1
  | .ptr 2 "alt" => .null
  | .ptr 3 "ref" => .node 99
  | .ptr 7 "ref" => .node 2
  | .ptr 13 "src" => .node 10
  | .ptr 13 "dst" => .node 11
  | .ptr 14 "src" => .node 11
  | .ptr 14 "dst" => .node 12
  | .ptr 17 "src" => .node 15
  | .ptr 17 "dst" => .node 16
  | .ptr 16 "Ref" => .node 11
  | _ => .unset

def M : Meta where
  isA c t := c == t || t == "FCO"
  targets c p := if c == "Ref" && (p == "ref" || p == "alt") then ["Target"] else []
  default _ a := if a == "weight" then .num 0 else .str ""

def refs : Coll := .children "Ref" (.var 0)
/-- The refs, one quantifier further in: the scope is then variable 1. -/
def refs1 : Coll := .children "Ref" (.var 1)
def x : Term := .var 0

-- `forall r in Ref: r->ref != null`: ref 4 has no target.
theorem everyRefHasTarget : ¬ Holds M m 3 [.node 0] (.all refs (.lit true) (.not (.noTarget x "ref"))) := by decide
-- Null is set, but has no target: `exists r in Ref: isSet(r->alt) and r->alt == null`.
theorem nullIsSet : Holds M m 3 [.node 0] (.any refs (.lit true) (.and (.isSet x "alt") (.noTarget x "alt"))) := by decide
-- `forall r in Ref: isSet(r->alt)`: refs 3, 4 and 7 never set it.
theorem unsetIsNotSet : ¬ Holds M m 3 [.node 0] (.all refs (.lit true) (.isSet x "alt")) := by decide
-- A target outside the checked part has a target, but nothing can be read from it.
theorem outsideHasTarget : Holds M m 3 [.node 1, .node 0] (.not (.noTarget (.lit (.node 3)) "ref")) := by decide
theorem outsideReadsNothing :
    ¬ Holds M m 3 [.node 0] (.all refs (.not (.noTarget x "ref")) (.eq (.attr (.ptr x "ref") "label") (.lit (.str "T")))) := by
  decide
theorem outsideIsNotU : Holds M m 3 [.node 0] (.all refs (.lit true) (.not (.eq (.attr (.ptr x "ref") "label") (.lit (.str "U"))))) := by
  decide
-- Ref 7 leads to ref 2, which the META does not allow: no value, though the pointer has a target.
theorem wrongTypeReadsNothing : ¬ Holds M m 3 [.node 0] (.any refs (.lit true) (.any refs1 (.lit true) (.eq (.ptr (.var 1) "ref") (.var 0)))) := by
  decide
-- The same, with a META that lets `ref` lead anywhere: now ref 7 is read.
theorem anyTypeIsRead : Holds { M with targets := fun _ _ => [] } m 3 [.node 0]
    (.any refs (.lit true) (.any refs1 (.lit true) (.eq (.ptr (.var 1) "ref") (.var 0)))) := by
  decide
theorem onlyRightTypeIsRead : Holds M m 3 [.node 0] (.any (.children "Target" x) (.lit true) (.any refs1 (.lit true) (.eq (.ptr (.var 0) "ref") (.var 1)))) := by
  decide
-- An unset attribute reads as its default: target 5 has label "".
theorem defaultLabel : Holds M m 3 [.node 0] (.any (.children "Target" x) (.lit true) (.eq (.attr x "label") (.lit (.str "")))) := by decide
-- An integer and a float compare by value.
theorem numbers : Holds M m 3 [.node 0] (.any (.children "Target" x) (.lit true) (.eq (.attr x "weight") (.lit (.int 2)))) := by decide
-- `where` filters: every Ref with a target that can be read leads to a label "T".
theorem whereFilters : Holds M m 3 [.node 0]
    (.all refs (.not (.eq (.ptr x "ref") (.lit .null))) (.eq (.attr (.ptr x "ref") "label") (.lit (.str "T")))) := by decide
-- supported: goal 10 → 11 → solution 12; goal 15 leads only to reference 16, which counts only with `SupportRef->Ref`.
def goalSupported : Rule := .supported x (.var 1) "SupportedBy" "Solution" none
theorem goal10 : Holds M m 3 [.node 10, .node 0] goalSupported := by decide
theorem goal15 : ¬ Holds M m 3 [.node 15, .node 0] goalSupported := by decide
def viaReference : Rule := .supported x (.var 1) "SupportedBy" "Solution" (some ("SupportRef", "Ref"))
theorem goal15ByReference : Holds M m 3 [.node 15, .node 0] viaReference := by decide
theorem allGoalsByReference : Holds M m 3 [.node 0] (.all (.descendants "Goal" x) (.lit true) viaReference) := by decide
theorem notAllGoals : ¬ Holds M m 3 [.node 0] (.all (.descendants "Goal" x) (.lit true) goalSupported) := by decide
-- A link that leads nowhere supports nothing (docs/lean-encoding.md, "Support"): goal 19 has a link to solution 12, and
-- link 20, whose dst is null. Without link 20, goal 19 is supported.
def m2 : Model
  | .chain 19 => .strs ["Goal", "FCO"]
  | .chain 18 | .chain 20 => .strs ["SupportedBy", "FCO"]
  | .kids 0 => .nodes [12, 18, 19, 20]
  | .ptr 18 "src" => .node 19
  | .ptr 18 "dst" => .node 12
  | .ptr 20 "src" => .node 19
  | .ptr 20 "dst" => .null
  | q => m q
def m3 : Model
  | .kids 0 => .nodes [12, 18, 19]
  | q => m2 q
theorem danglingLink : ¬ Holds M m2 3 [.node 19, .node 0] goalSupported := by decide
theorem withoutDangling : Holds M m3 3 [.node 19, .node 0] goalSupported := by decide
-- A link to a node outside the checked part leads nowhere too.
def m4 : Model
  | .ptr 20 "dst" => .node 99
  | q => m2 q
theorem outsideLink : ¬ Holds M m4 3 [.node 19, .node 0] goalSupported := by decide
-- unique: the two targets have labels "T" and "" (the default); the refs all read "".
theorem targetLabelsUnique : Holds M m 3 [.node 0] (.unique (.children "Target" x) "label") := by decide
theorem refLabelsNotUnique : ¬ Holds M m 3 [.node 0] (.unique refs "label") := by decide
-- `descendants` goes only as deep as asked.
theorem depthZero : ¬ Holds M m 0 [.node 0] (.any (.descendants "Goal" x) (.lit true) (.lit true)) := by decide

-- `one`: exactly one target has label "T"; the refs all read "", so not exactly one does; with `where`, only target 5
-- has an empty label.
theorem oneLabelT : Holds M m 3 [.node 0] (.one (.children "Target" x) (.lit true) (.eq (.attr x "label") (.lit (.str "T")))) := by
  decide
theorem notOneEmptyRef : ¬ Holds M m 3 [.node 0] (.one refs (.lit true) (.eq (.attr x "label") (.lit (.str "")))) := by decide
theorem oneWhere : Holds M m 3 [.node 0] (.one (.children "Target" x) (.eq (.attr x "label") (.lit (.str ""))) (.lit true)) := by
  decide
-- `t in r[tags]`: ref 2 lists target 1 and a node outside the checked part among its tags.
def m5 : Model
  | .set 2 "tags" => .nodes [1, 99]
  | q => m q
theorem tagged : Holds M m5 3 [.node 0] (.any (.children "Target" x) (.lit true) (.any refs1 (.lit true) (.inSet (.var 1) (.var 0) "tags"))) := by
  decide
theorem notAllTagged : ¬ Holds M m5 3 [.node 0] (.all (.children "Target" x) (.lit true) (.any refs1 (.lit true) (.inSet (.var 1) (.var 0) "tags"))) := by
  decide

-- Runs: chart 30 holds start 31, states 32 and 33, and steps 34 (31 -> 32, no event, so forced), 35 (32 -> 32),
-- 36 (32 -> 33) and 37 (32 -> nowhere). A run can stay at 32 forever.
def m6 : Model
  | .chain 30 => .strs ["Chart", "FCO"]
  | .chain 31 => .strs ["Init", "State", "FCO"]
  | .chain 32 | .chain 33 => .strs ["State", "FCO"]
  | .chain 34 | .chain 35 | .chain 36 | .chain 37 => .strs ["Step", "FCO"]
  | .kids 30 => .nodes [31, 32, 33, 34, 35, 36, 37]
  | .attr 33 "name" => .str "end"
  | .attr 35 "event" | .attr 36 "event" | .attr 37 "event" => .str "e"
  | .ptr 34 "src" => .node 31
  | .ptr 34 "dst" => .node 32
  | .ptr 35 "src" | .ptr 35 "dst" | .ptr 36 "src" | .ptr 37 "src" => .node 32
  | .ptr 36 "dst" => .node 33
  | _ => .unset
def runsWith (p : WebGMELean.Runs.Progress) (l : WebGMELean.Runs.Loops) : RunsDecl :=
  ⟨"Init", "Step", "State", some ("event", .str ""), p, l⟩
def isEnd : Rule := .eq (.attr x "name") (.lit (.str "end"))
-- The step that leads nowhere is no step: from 32 the runs go to 32 or 33.
theorem stepsRead : (runGraph M m6 1 [.node 30] (runsWith .events .kept) (.var 0)).steps = [(31, 32), (32, 32), (32, 33)] := by decide
theorem forcedRead : (runGraph M m6 1 [.node 30] (runsWith .events .kept) (.var 0)).forced = [(31, 32)] := by decide
-- `always`: every reached state is a State; `never` the end: broken, since a run reaches it.
theorem alwaysState : Holds M m6 1 [.node 30] (.always (runsWith .events .kept) (.var 0) (.lit true)) := by decide
theorem endReached : ¬ Holds M m6 1 [.node 30] (.always (runsWith .events .kept) (.var 0) (.not isEnd)) := by decide
-- `eventually` the end: a run round 32 breaks it, unless loops are fair or dropped; with `forced`, a run may wait at 32.
theorem endKept : ¬ Holds M m6 1 [.node 30] (.eventually (runsWith .events .kept) (.var 0) isEnd) := by decide
theorem endFair : Holds M m6 1 [.node 30] (.eventually (runsWith .events .fair) (.var 0) isEnd) := by decide
theorem endDropped : Holds M m6 1 [.node 30] (.eventually (runsWith .events .dropped) (.var 0) isEnd) := by decide
theorem endForced : ¬ Holds M m6 1 [.node 30] (.eventually (runsWith .forced .fair) (.var 0) isEnd) := by decide
theorem endInTwo : ¬ Holds M m6 1 [.node 30] (.eventually (runsWith (.steps 2) .kept) (.var 0) isEnd) := by decide

/-! Texts: a list of names, and whole numbers. -/

theorem namesCut : WebGMELean.Text.csvToStrings " go, stop ,,reset" = ["go", "stop", "reset"] := by decide +kernel
theorem noNames : WebGMELean.Text.csvToStrings "" = [] := by decide +kernel
theorem wholeNumbers : WebGMELean.Text.isInt " -3 " && WebGMELean.Text.isInt "+4" && !WebGMELean.Text.isInt "1.5" && !WebGMELean.Text.isInt "" = true := by decide +kernel
theorem numberRead : WebGMELean.Text.stringToInt " -3 " = -3 ∧ WebGMELean.Text.stringToInt "x" = 0 := by decide +kernel
theorem everyName : Holds M m 3 [.node 0] (.allText (.csv (.lit (.str "a, b"))) (.not (.eq (.var 0) (.lit (.str ""))))) := by decide
theorem someName : ¬ Holds M m 3 [.node 0] (.anyText (.csv (.lit (.str "a, b"))) (.eq (.var 0) (.lit (.str "c")))) := by decide
theorem lessThan : Holds M m 3 [.node 0] (.lt (.toInt (.lit (.str "2"))) (.lit (.int 3))) := by decide
theorem notLessThan : ¬ Holds M m 3 [.node 0] (.lt (.lit (.num 2.5)) (.lit (.int 2))) := by decide

/-! A rename in the metamodel, carried through the model, keeps what a renamed rule means (WebGMELean.Rename). -/
theorem renameKeepsMeaning {ρ : Renaming} {M M' : Meta} {m m' : Model} (h : Renamed ρ M M' m m') (d : Nat) (r : Rule)
    (env : List Val) : Holds M' m' d env (ρ.rule r) ↔ Holds M m d env r := h.holds_iff d r env

end RulesExamples

#print axioms RulesExamples.everyRefHasTarget
#print axioms RulesExamples.nullIsSet
#print axioms RulesExamples.unsetIsNotSet
#print axioms RulesExamples.outsideHasTarget
#print axioms RulesExamples.outsideReadsNothing
#print axioms RulesExamples.outsideIsNotU
#print axioms RulesExamples.wrongTypeReadsNothing
#print axioms RulesExamples.anyTypeIsRead
#print axioms RulesExamples.onlyRightTypeIsRead
#print axioms RulesExamples.defaultLabel
#print axioms RulesExamples.numbers
#print axioms RulesExamples.whereFilters
#print axioms RulesExamples.goal10
#print axioms RulesExamples.goal15
#print axioms RulesExamples.goal15ByReference
#print axioms RulesExamples.allGoalsByReference
#print axioms RulesExamples.notAllGoals
#print axioms RulesExamples.depthZero
#print axioms RulesExamples.danglingLink
#print axioms RulesExamples.withoutDangling
#print axioms RulesExamples.outsideLink
#print axioms RulesExamples.targetLabelsUnique
#print axioms RulesExamples.refLabelsNotUnique
#print axioms RulesExamples.oneLabelT
#print axioms RulesExamples.notOneEmptyRef
#print axioms RulesExamples.oneWhere
#print axioms RulesExamples.tagged
#print axioms RulesExamples.notAllTagged
#print axioms RulesExamples.stepsRead
#print axioms RulesExamples.forcedRead
#print axioms RulesExamples.alwaysState
#print axioms RulesExamples.endReached
#print axioms RulesExamples.endKept
#print axioms RulesExamples.endFair
#print axioms RulesExamples.endDropped
#print axioms RulesExamples.endForced
#print axioms RulesExamples.endInTwo
#print axioms RulesExamples.namesCut
#print axioms RulesExamples.noNames
#print axioms RulesExamples.wholeNumbers
#print axioms RulesExamples.numberRead
#print axioms RulesExamples.everyName
#print axioms RulesExamples.someName
#print axioms RulesExamples.lessThan
#print axioms RulesExamples.notLessThan
#print axioms RulesExamples.renameKeepsMeaning
