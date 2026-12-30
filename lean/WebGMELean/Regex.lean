/-!
# JavaScript regular expressions

`test r s` is JavaScript's `new RegExp(r).test(s)` (no flags): whether `r` matches somewhere in `s`. WebGME checks a
string attribute under a regular expression this way. `none` when `r` uses syntax not read here, or is not a valid
pattern.

Read here: characters, escapes (`\d \D \w \W \s \S \b \B`, `\n \r \t \v \f \0`, `\xHH`, `\uHHHH`, `\cX`, and an escaped
character for itself), classes `[...]` and `[^...]` with ranges, `.`, `^`, `$`, groups `(...)` and `(?:...)`,
alternation, and the quantifiers `* + ? {n} {n,} {n,m}` (also lazy, with `?`). Not read: back-references (`\1`),
lookaround (`(?=`, `(?!`, `(?<=`, `(?<!`), named groups, and the syntax of the `u` and `v` flags.

Matching follows every way the pattern can match at once (a set of positions), so it finds a match exactly when
JavaScript's backtracking does; for patterns without back-references and lookaround, which match does not change
whether one exists.

Only Lean's core library is used.
-/

namespace WebGMELean.Regex

/-- A part of a character class. -/
inductive ClassItem where
  | range (lo hi : Char)
  | digit (negated : Bool)
  | word (negated : Bool)
  | space (negated : Bool)
  deriving Repr

inductive Re where
  | empty
  | char (c : Char)
  /-- `.`: any character but a line terminator. -/
  | any
  | cls (negated : Bool) (items : List ClassItem)
  | seq (a b : Re)
  | alt (a b : Re)
  /-- `r{min,max}`; `max = none` for no upper bound. -/
  | rep (r : Re) (min : Nat) (max : Option Nat)
  | bol
  | eol
  /-- `\b` (`negated = false`) and `\B`. -/
  | boundary (negated : Bool)
  deriving Repr

def isLineTerminator (c : Char) : Bool := [10, 13, 8232, 8233].contains c.toNat

/-- `\s`: JavaScript's white space and line terminators. -/
def isSpace (c : Char) : Bool :=
  [9, 10, 11, 12, 13, 32, 160, 5760, 8232, 8233, 8239, 8287, 12288, 65279].contains c.toNat ||
    (8192 ≤ c.toNat && c.toNat ≤ 8202)

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def isWord (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || isDigit c || c == '_'

def ClassItem.has (c : Char) : ClassItem → Bool
  | .range lo hi => lo ≤ c && c ≤ hi
  | .digit n => isDigit c != n
  | .word n => isWord c != n
  | .space n => isSpace c != n

/-! ## Matching -/

def insertAll (xs ys : List Nat) : List Nat := xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) ys

/-- Where `lo` to `hi` copies of a pattern can end: `step` takes one copy further. `cur` is where `k` copies end,
`acc` where `lo` to `k` copies end. Past `lo` plus the length of the text plus one, no new position comes. -/
def repeatEnds (step : List Nat → List Nat) (lo : Nat) (hi : Option Nat) : Nat → Nat → List Nat → List Nat → List Nat
  | 0, _, _, acc => acc
  | fuel + 1, k, cur, acc =>
    let acc' := if lo ≤ k && (match hi with | some h => k ≤ h | none => true) then insertAll cur acc else acc
    if cur.isEmpty || (match hi with | some h => k ≥ h | none => false) then acc'
    else repeatEnds step lo hi fuel (k + 1) (step cur) acc'

/-- The positions where `r` can end, starting at any of `starts`, in `s`. -/
def ends (s : List Char) : Re → List Nat → List Nat
  | .empty, is => is
  | .char c, is => is.filterMap fun i => if s[i]? == some c then some (i + 1) else none
  | .any, is => is.filterMap fun i => match s[i]? with
    | some c => if isLineTerminator c then none else some (i + 1)
    | none => none
  | .cls n items, is => is.filterMap fun i => match s[i]? with
    | some c => if items.any (·.has c) != n then some (i + 1) else none
    | none => none
  | .seq a b, is => ends s b (ends s a is)
  | .alt a b, is => insertAll (ends s b is) (ends s a is)
  | .bol, is => is.filter (· == 0)
  | .eol, is => is.filter (· == s.length)
  | .boundary n, is => is.filter fun i =>
    let before := if i == 0 then false else (s[i - 1]?.map isWord).getD false
    let after := (s[i]?.map isWord).getD false
    (before != after) != n
  | .rep r lo hi, is => repeatEnds (ends s r) lo hi (lo + s.length + 2 + hi.getD 0) 0 is []

/-! ## Reading a pattern -/

def hexOf (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def hexChars : Nat → List Char → Option (Nat × List Char)
  | 0, cs => some (0, cs)
  | n + 1, c :: cs => do
    let d ← hexOf c
    let (v, rest) ← hexChars n cs
    some (d * 16 ^ n + v, rest)
  | _ + 1, [] => none

/-- The longest prefix of decimal digits, as a number (`none` if there is none). -/
def number (cs : List Char) : Option (Nat × List Char) :=
  let ds := cs.takeWhile isDigit
  if ds.isEmpty then none
  else some (ds.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0, cs.drop ds.length)

/-- What an escape stands for, outside or inside a class (`inClass`: `\b` is a backspace there). -/
inductive Escaped where
  | char (c : Char)
  | item (i : ClassItem)
  | boundary (negated : Bool)

def escape (inClass : Bool) : List Char → Option (Escaped × List Char)
  | 'd' :: cs => some (.item (.digit false), cs)
  | 'D' :: cs => some (.item (.digit true), cs)
  | 'w' :: cs => some (.item (.word false), cs)
  | 'W' :: cs => some (.item (.word true), cs)
  | 's' :: cs => some (.item (.space false), cs)
  | 'S' :: cs => some (.item (.space true), cs)
  | 'b' :: cs => if inClass then some (.char (Char.ofNat 8), cs) else some (.boundary false, cs)
  | 'B' :: cs => if inClass then none else some (.boundary true, cs)
  | 'n' :: cs => some (.char '\n', cs)
  | 'r' :: cs => some (.char '\r', cs)
  | 't' :: cs => some (.char '\t', cs)
  | 'v' :: cs => some (.char (Char.ofNat 11), cs)
  | 'f' :: cs => some (.char (Char.ofNat 12), cs)
  | '0' :: cs => if (cs.head?.map isDigit).getD false then none else some (.char (Char.ofNat 0), cs)
  | 'x' :: cs => (hexChars 2 cs).map fun (v, rest) => (.char (Char.ofNat v), rest)
  | 'u' :: cs => (hexChars 4 cs).map fun (v, rest) => (.char (Char.ofNat v), rest)
  | 'c' :: c :: cs =>
    if ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') then some (.char (Char.ofNat (c.toNat % 32)), cs) else none
  | c :: cs =>
    -- A digit is a back-reference (not read); `k` starts a named one.
    if isDigit c || c == 'k' || c == 'p' || c == 'P' then none else some (.char c, cs)
  | [] => none

/-- The items of a class up to its `]`. -/
def classItems : Nat → List Char → Option (List ClassItem × List Char)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, ']' :: cs => some ([], cs)
  | fuel + 1, cs => do
    let (first, rest) ← match cs with
      | '\\' :: e => escape true e
      | c :: r => some (Escaped.char c, r)
      | [] => none
    match first, rest with
    | .char lo, '-' :: c :: r =>
      if c == ']' then
        let (items, after) ← classItems fuel (']' :: r)
        some (.range lo lo :: .range '-' '-' :: items, after)
      else do
        let (hiE, after) ← match c with
          | '\\' => escape true r
          | _ => some (Escaped.char c, r)
        match hiE with
        | .char hi =>
          if hi < lo then none
          else do
            let (items, after') ← classItems fuel after
            some (.range lo hi :: items, after')
        | _ => none
    | .char c, _ => do
      let (items, after) ← classItems fuel rest
      some (.range c c :: items, after)
    | .item i, _ => do
      let (items, after) ← classItems fuel rest
      some (i :: items, after)
    | .boundary _, _ => none

/-- A quantifier after an atom: its bounds, and the rest (a lazy `?` after it is dropped). -/
def quantifier (cs : List Char) : Option ((Nat × Option Nat) × List Char) :=
  let lazy (b : Nat × Option Nat) (rest : List Char) := match rest with
    | '?' :: r => some (b, r)
    | r => some (b, r)
  match cs with
  | '*' :: r => lazy (0, none) r
  | '+' :: r => lazy (1, none) r
  | '?' :: r => lazy (0, some 1) r
  | '{' :: r =>
    match number r with
    | some (lo, '}' :: r') => lazy (lo, some lo) r'
    | some (lo, ',' :: '}' :: r') => lazy (lo, none) r'
    | some (lo, ',' :: r') => match number r' with
      | some (hi, '}' :: r'') => if hi < lo then none else lazy (lo, some hi) r''
      | _ => none
    | _ => none
  | _ => none

/-- `{` that does not start a quantifier is a character, as JavaScript reads it without the `u` flag. -/
def startsQuantifier (cs : List Char) : Bool := (quantifier cs).isSome

mutual
/-- Alternatives, up to the end or a `)`. -/
def alternatives : Nat → List Char → Option (Re × List Char)
  | 0, _ => none
  | fuel + 1, cs => do
    let (first, rest) ← sequence fuel cs
    match rest with
    | '|' :: r => do
      let (others, after) ← alternatives fuel r
      some (.alt first others, after)
    | _ => some (first, rest)

/-- Atoms with their quantifiers, up to the end, a `|` or a `)`. -/
def sequence : Nat → List Char → Option (Re × List Char)
  | 0, _ => none
  | _ + 1, [] => some (.empty, [])
  | _ + 1, '|' :: cs => some (.empty, '|' :: cs)
  | _ + 1, ')' :: cs => some (.empty, ')' :: cs)
  | fuel + 1, cs => do
    let (a, rest) ← atom fuel cs
    let (a', rest') ← match quantifier rest with
      | some ((lo, hi), r) => match a with
        | .bol | .eol | .boundary _ => none
        | _ => some (Re.rep a lo hi, r)
      | none =>
        match rest with
        | '*' :: _ | '+' :: _ | '?' :: _ => none
        | _ => some (a, rest)
    let (b, after) ← sequence fuel rest'
    some (.seq a' b, after)

def atom : Nat → List Char → Option (Re × List Char)
  | 0, _ => none
  | fuel + 1, cs =>
    match cs with
    | '(' :: '?' :: ':' :: r => do
      let (inner, rest) ← alternatives fuel r
      match rest with
      | ')' :: after => some (inner, after)
      | _ => none
    | '(' :: '?' :: _ => none
    | '(' :: r => do
      let (inner, rest) ← alternatives fuel r
      match rest with
      | ')' :: after => some (inner, after)
      | _ => none
    | '[' :: '^' :: r => (classItems (r.length + 1) r).map fun (items, after) => (.cls true items, after)
    | '[' :: r => (classItems (r.length + 1) r).map fun (items, after) => (.cls false items, after)
    | '.' :: r => some (.any, r)
    | '^' :: r => some (.bol, r)
    | '$' :: r => some (.eol, r)
    | '\\' :: r => (escape false r).map fun
      | (.char c, after) => (.char c, after)
      | (.item i, after) => (.cls false [i], after)
      | (.boundary n, after) => (.boundary n, after)
    | '{' :: r => if startsQuantifier ('{' :: r) then none else some (.char '{', r)
    | c :: r => if c == '*' || c == '+' || c == '?' || c == ')' then none else some (.char c, r)
    | [] => none
end

/-- The pattern `r` read, if all of it is read. -/
def parse (r : String) : Option Re :=
  match alternatives (4 * r.length + 4) r.toList with
  | some (re, []) => some re
  | _ => none

/-- `new RegExp(r).test(s)`; `none` when `r` is not read. -/
def test (r s : String) : Option Bool :=
  (parse r).map fun re =>
    let cs := s.toList
    !(ends cs re (List.range (cs.length + 1))).isEmpty

end WebGMELean.Regex
