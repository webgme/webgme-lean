import WebGMELean.Parse

/-! Worked examples of `WebGMELean.Parse.ruleOf`: what Lean reads from a rule's text (research/translation-check, Task 5).
Each is decided by the kernel. They follow `src/common/constraintCheck.js` and `ruleData` in `src/common/leanCheck.js`. -/

namespace ParseExamples

open WebGMELean.Parse WebGMELean.Rules

def doc := "constraintset S for Plant
uses Leaks
// a comment, with words that are \"not\" rules: forall
define named(x) = x.name != \"\"
define linked(a, b) = connectedStd(a, b, Flow, undirected)
define inside(t) = exists t2 in Tank: t2 == t
define clash(x) = forall t in Tank: t == x
constraint A [error]
forall t in Tank where t.level == 1.5: named(t) and t->next == null
constraint B [warning]
exists p in descendants(Pump): forall q in descendants(Pump, p): linked(p, q) or isSet(q->src)
constraint C
one t in Tank: unique(Tank, name) implies t in t[members]
constraint D
eventually active.name == \"end\"
constraint E
forall «my tank» in Tank: «my tank».full
constraint F
forall always in Tank: forall one in Tank: always.name == one.name
constraint G
forall t in Tank: clash(t)
constraint H
forall t in Tank: t.level == 2.0 or t.name == \"say \\\"hi\\\"\"
constraint I
forall t in Tank: t.level < 2
constraint J
forall t in Tank: t.parent == t.parent and all(n in csvToStrings(t.name), n != \"\") and any(c in t.children, t in c.siblings)
constraint K
forall t in Tank: isInt(t.name) implies stringToInt(t.name) >= 1
constraint L
forall t in Tank: count(Tank) > 0
"

/-- A rule, its `where`, a `define` with a parameter, a decimal, and a pointer without a target. -/
theorem readA : ruleOf doc "A" none = some (.all (.children "Tank" (.var 0)) (.eq (.attr (.var 0) "level") (.lit (.num 1.5)))
    (.and (.not (.eq (.attr (.var 0) "name") (.lit (.str "")))) (.noTarget (.var 0) "next"))) := by decide +kernel

/-- `descendants(T, x)`, and `connectedStd` both ways, through a `define`. -/
theorem readB : ruleOf doc "B" none = some (.any (.descendants "Pump" (.var 0)) (.lit true)
    (.all (.descendants "Pump" (.var 0)) (.lit true)
      (.or (.any (.descendants "Flow" (.var 2)) (.lit true)
        (.or (.and (.eq (.ptr (.var 0) "src") (.var 2)) (.eq (.ptr (.var 0) "dst") (.var 1)))
             (.and (.eq (.ptr (.var 0) "src") (.var 1)) (.eq (.ptr (.var 0) "dst") (.var 2)))))
        (.isSet (.var 0) "src")))) := by decide +kernel

/-- `one`, `unique` and a set, with `implies`. -/
theorem readC : ruleOf doc "C" none = some (.one (.children "Tank" (.var 0)) (.lit true)
    (.implies (.unique (.children "Tank" (.var 1)) "name") (.inSet (.var 0) (.var 0) "members"))) := by decide +kernel

def runs : RunsDecl := ⟨"InitState", "Transition", "State", some ("event", .str ""), .events, .kept⟩

/-- `eventually` over the runs the theory declares; without runs, nothing. -/
theorem readD : ruleOf doc "D" (some ("active", runs)) =
    some (.eventually runs (.var 0) (.eq (.attr (.var 0) "name") (.lit (.str "end")))) := by decide +kernel

theorem readDWithoutRuns : ruleOf doc "D" none = none := by decide +kernel

/-- A quoted name, and a Boolean attribute on its own. -/
theorem readE : ruleOf doc "E" none =
    some (.all (.children "Tank" (.var 0)) (.lit true) (.eq (.attr (.var 0) "full") (.lit (.bool true)))) := by decide +kernel

/-- `always` and `one` are names where they cannot be read otherwise. -/
theorem readF : ruleOf doc "F" none = some (.all (.children "Tank" (.var 0)) (.lit true)
    (.all (.children "Tank" (.var 1)) (.lit true) (.eq (.attr (.var 1) "name") (.attr (.var 0) "name")))) := by decide +kernel

/-- The variable of a `define` does not capture the argument, though both are called `t`. -/
theorem readG : ruleOf doc "G" none = some (.all (.children "Tank" (.var 0)) (.lit true)
    (.all (.children "Tank" (.var 1)) (.lit true) (.eq (.var 0) (.var 1)))) := by decide +kernel

/-- `2.0` is the whole number 2, as in JavaScript; `\"` in a string is a quote. -/
theorem readH : ruleOf doc "H" none = some (.all (.children "Tank" (.var 0)) (.lit true)
    (.or (.eq (.attr (.var 0) "level") (.lit (.int 2))) (.eq (.attr (.var 0) "name") (.lit (.str "say \"hi\""))))) := by
  decide +kernel

/-- `<` on numbers. -/
theorem readI : ruleOf doc "I" none = some (.all (.children "Tank" (.var 0)) (.lit true)
    (.lt (.attr (.var 0) "level") (.lit (.int 2)))) := by decide +kernel

/-- `.parent`, a list of texts, children and siblings: the text is variable 0 inside `all`. -/
theorem readJ : ruleOf doc "J" none = some (.all (.children "Tank" (.var 0)) (.lit true)
    (.and (.and (.eq (.parent (.var 0)) (.parent (.var 0)))
      (.allText (.csv (.attr (.var 0) "name")) (.not (.eq (.var 0) (.lit (.str ""))))))
      (.any (.kids (.var 0)) (.lit true) (.inColl (.var 1) (.siblings (.var 0)))))) := by decide +kernel

/-- `isInt`, `stringToInt`, and `>=` as `<=` turned round. -/
theorem readK : ruleOf doc "K" none = some (.all (.children "Tank" (.var 0)) (.lit true)
    (.implies (.eq (.isInt (.attr (.var 0) "name")) (.lit (.bool true)))
      (.le (.lit (.int 1)) (.toInt (.attr (.var 0) "name"))))) := by decide +kernel

/-- `count` is not a form the meaning covers: no rule. -/
theorem readL : ruleOf doc "L" none = none := by decide +kernel

/-- A rule set with an error is not read at all. -/
theorem unclosed : ruleOf "constraint A\nforall t in Tank: t.name == \"x" "A" none = none := by decide +kernel

theorem defineTwice : ruleOf "define f() = true\ndefine f() = false\nconstraint A\nf()" "A" none = none := by decide +kernel

theorem defineBuiltIn : ruleOf "define unique(x) = true\nconstraint A\nunique(1)" "A" none = none := by decide +kernel

theorem selfUse : ruleOf "define f() = f()\nconstraint A\nf()" "A" none = none := by decide +kernel

#print axioms readA
#print axioms readB
#print axioms readC
#print axioms readD
#print axioms readDWithoutRuns
#print axioms readE
#print axioms readF
#print axioms readG
#print axioms readH
#print axioms readI
#print axioms readJ
#print axioms readK
#print axioms readL
#print axioms unclosed
#print axioms defineTwice
#print axioms defineBuiltIn
#print axioms selfUse

end ParseExamples
