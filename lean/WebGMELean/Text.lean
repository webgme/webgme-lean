/-!
# Text functions for rules

`csvToStrings`, `isInt` and `stringToInt`: built into the rule language, so that a rule can read a text attribute that
holds a list of names or a number. The generated Lean calls these very functions, and `Rules.lean` gives them their
meaning with them, so a rule that uses them is proved to say what it means like any other.

They work on the characters of the text (`String.toList`), which the kernel computes, so `decide +kernel` settles them for
the texts of a model. A blank is a space, a tab or a line break.

Only Lean's core library is used.
-/

namespace WebGMELean.Text

/-- A space, a tab or a line break. -/
def isBlank (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- The characters without the blanks at either end. -/
def trimChars (l : List Char) : List Char := ((l.dropWhile isBlank).reverse.dropWhile isBlank).reverse

/-- The characters cut at each comma; `acc` holds the current piece, reversed. -/
def splitComma : List Char → List Char → List (List Char)
  | [], acc => [acc.reverse]
  | ',' :: rest, acc => acc.reverse :: splitComma rest []
  | c :: rest, acc => splitComma rest (c :: acc)

/-- `csvToStrings("a, b,,c ")` is `["a", "b", "c"]`: the text cut at each comma, each piece without blanks at its ends,
and empty pieces left out. The empty text gives no pieces. -/
def csvToStrings (s : String) : List String :=
  (((splitComma s.toList []).map trimChars).filter fun l => !l.isEmpty).map String.ofList

/-- At least one digit, and nothing else. -/
def digitsOk (l : List Char) : Bool := !l.isEmpty && l.all Char.isDigit

/-- The text is a whole number: digits, maybe after a `-` or `+`, maybe with blanks at either end. `"1.5"`, `""` and
`"1e3"` are not. -/
def isInt (s : String) : Bool :=
  match trimChars s.toList with
  | '-' :: ds => digitsOk ds
  | '+' :: ds => digitsOk ds
  | ds => digitsOk ds

/-- The number the digits write. -/
def natOf (l : List Char) : Nat := l.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0

/-- The whole number the text is, or 0 when it is not one (`isInt` says which). -/
def stringToInt (s : String) : Int :=
  if isInt s then
    match trimChars s.toList with
    | '-' :: ds => -(natOf ds : Int)
    | '+' :: ds => natOf ds
    | ds => natOf ds
  else 0

end WebGMELean.Text
