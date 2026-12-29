import WebGMELean.Rules

/-!
# Reading a rule's text in Lean

`Parse.ruleOf text name runs` reads the text of a rule set, as the user wrote it, and gives the rule called `name` as
`WebGMELean.Rules.Rule`: what `Rules.Holds` gives a meaning to. For each rule the translation check covers, the generator
proves `Parse.ruleOf text "X" runs = some X_rule` by computation (research/translation-check/plan.md, Task 5). So the rule
that Lean checks is the one in the text, and the parser of `src/common/constraintCheck.js` need not be trusted.

It reads as that parser does, then as `src/common/leanCheck.js` turns the parsed rule into data:

- the text into tokens: names, words of the language, strings, numbers, signs; `//` starts a comment, and `«...»` is a
  name with any characters but a line break;
- the tokens into rules, with `and` binding tighter than `or`, and `or` than `implies` (which groups to the right);
- `define`: a call is replaced by the body, with the arguments in place of the parameters. Here variables are read by
  their position (`.var i`, counted from the innermost), and an argument is read where it was written, so no variable of a
  body can capture one of an argument;
- `connectedStd(a, b, C, directed)` as `exists c in descendants(C): c->src == a and c->dst == b`, and with `undirected`
  also the other way;
- `always P`, `never P` (as `always not P`) and `eventually P`, written as the whole rule, over the runs that `runs`
  declares: the name of the state, as the theory of the language says it, and which runs count;
- `x.parent`, `all`/`any` over `x.children`, `x.siblings` or `csvToStrings(t)`, `in` children or siblings, `<`, `<=`, `>`
  and `>=` (`s > t` as `t < s`), `isInt(t)` and `stringToInt(t)`.

Anything else gives `none`. The scope of the rule set is variable 0 of the rule.
-/

namespace WebGMELean.Parse

open WebGMELean.Rules

/-! ## Tokens -/

inductive Tok
  | kw (s : String)
  | ident (s : String)
  | str (s : String)
  | num (text : List Char)
  | sym (s : String)
  deriving DecidableEq, Repr

def keywords : List String :=
  ["constraintset", "constraint", "for", "define", "forall", "exists", "in", "where", "and", "or", "not", "implies",
    "true", "false", "null"]

def twoSigns : List String := ["->", "==", "!=", "<=", ">=", "&&", "||", "=>"]

def oneSigns : List Char := "()[],.:!=<>".toList

def isIdStart (c : Char) : Bool := c.isAlpha || c == '_'

def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- The rest of a string after its opening quote: `\` takes the next character as it is. -/
def strBody : List Char → List Char → Option (String × List Char)
  | [], _ => none
  | '"' :: rest, acc => some (String.ofList acc.reverse, rest)
  | '\\' :: d :: rest, acc => strBody rest (d :: acc)
  | c :: rest, acc => strBody rest (c :: acc)

def lex : Nat → List Char → List Tok → Option (List Tok)
  | 0, _, _ => none
  | _ + 1, [], acc => some acc.reverse
  | n + 1, c :: cs, acc =>
    if c == ' ' || c == '\t' || c == '\n' || c == '\r' then lex n cs acc
    else if c == '/' && cs.head? == some '/' then lex n (cs.dropWhile (· != '\n')) acc
    else if c == '"' then
      match strBody cs [] with
      | some (s, rest) => lex n rest (.str s :: acc)
      | none => none
    else if c.isDigit then
      let (more, rest) := cs.span fun d => d.isDigit || d == '.'
      lex n rest (.num (c :: more) :: acc)
    else if c == '«' then
      let (name, rest) := cs.span (· != '»')
      match rest with
      | _ :: rest => if name.contains '\n' then none else lex n rest (.ident (String.ofList name) :: acc)
      | [] => none
    else if isIdStart c then
      let (more, rest) := cs.span isIdChar
      let word := String.ofList (c :: more)
      lex n rest ((if keywords.contains word then .kw word else .ident word) :: acc)
    else
      match cs with
      | d :: rest =>
        if twoSigns.contains (String.ofList [c, d]) then lex n rest (.sym (String.ofList [c, d]) :: acc)
        else if oneSigns.contains c then lex n cs (.sym (String.ofList [c]) :: acc)
        else none
      | [] => if oneSigns.contains c then lex n [] (.sym (String.ofList [c]) :: acc) else none

def tokens (text : String) : Option (List Tok) :=
  lex (text.length + 1) text.toList []

/-! ## The rule as written -/

inductive Expr
  | bool (b : Bool)
  | null
  | num (text : List Char)
  | str (s : String)
  | name (x : String)
  | not (e : Expr)
  | bin (op : String) (l r : Expr)
  | call (f : String) (args : List Expr)
  | attr (e : Expr) (a : String)
  | ptr (e : Expr) (p : String)
  | set (e : Expr) (index : Expr)
  /-- `forall`, `exists` or `one` `x in T` or `x in descendants(T[, below])`, with an optional `where`. -/
  | quant (q x domain : String) (descendants : Bool) (below : Option String) (cond : Option Expr) (body : Expr)
  /-- `all(x in c, body)` and `any(...)`. -/
  | over (q x : String) (c body : Expr)
  /-- `always`, `never` or `eventually`. -/
  | temporal (word : String) (body : Expr)
  deriving Inhabited

def temporalWords : List String := ["always", "never", "eventually"]

/-- What may follow `always`, `never` or `eventually` when it is meant as one (else it is a name). -/
def startsExpr : Tok → Bool
  | .ident _ | .num _ | .str _ => true
  | .sym s => s == "(" || s == "!"
  | .kw s => s == "not" || s == "true" || s == "false"

def ident : List Tok → Option (String × List Tok)
  | .ident x :: rest => some (x, rest)
  | _ => none

def sym (s : String) : List Tok → Option (List Tok)
  | .sym t :: rest => if t == s then some rest else none
  | _ => none

def atSym (s : String) : List Tok → Bool
  | .sym t :: _ => t == s
  | _ => false

def atKw (s : String) : List Tok → Bool
  | .kw t :: _ => t == s
  | _ => false

def compareOp : List Tok → Option (String × List Tok)
  | .sym s :: rest => if ["==", "!=", "<", ">", "<=", ">="].contains s then some (s, rest) else none
  | .kw "in" :: rest => some ("in", rest)
  | _ => none

/-- `all(x in c, body)`: two arguments, the first an `in` with a name on the left. -/
def over (q : String) : List Expr → Option Expr
  | [.bin "in" (.name x) c, body] => some (.over q x c body)
  | _ => none

mutual
  def pExpr : Nat → List Tok → Option (Expr × List Tok)
    | 0, _ => none
    | n + 1, ts =>
      match ts with
      | .kw "forall" :: rest => pQuant n "forall" rest
      | .kw "exists" :: rest => pQuant n "exists" rest
      | .ident "one" :: .ident x :: .kw "in" :: rest => pDomain n "one" x rest
      | .ident w :: t :: rest =>
        if temporalWords.contains w && startsExpr t then do
          let (b, rest) ← pImplies n (t :: rest)
          some (.temporal w b, rest)
        else pImplies n ts
      | _ => pImplies n ts

  def pQuant : Nat → String → List Tok → Option (Expr × List Tok)
    | 0, _, _ => none
    | n + 1, q, ts => do
      let (x, ts) ← ident ts
      match ts with
      | .kw "in" :: ts => pDomain n q x ts
      | _ => none

  def pDomain : Nat → String → String → List Tok → Option (Expr × List Tok)
    | 0, _, _, _ => none
    | n + 1, q, x, ts => do
      let (domain, ts) ← ident ts
      let (domain, desc, below, ts) ←
        if domain == "descendants" && atSym "(" ts then do
          let ts ← sym "(" ts
          let (t, ts) ← ident ts
          let (below, ts) ← if atSym "," ts then do
              let ts ← sym "," ts
              let (b, ts) ← ident ts
              pure (some b, ts)
            else pure (none, ts)
          let ts ← sym ")" ts
          pure (t, true, below, ts)
        else pure (domain, false, none, ts)
      let (cond, ts) ← if atKw "where" ts then do
          let (c, ts) ← pImplies n ts.tail
          pure (some c, ts)
        else pure (none, ts)
      let ts ← sym ":" ts
      let (body, ts) ← pExpr n ts
      pure (.quant q x domain desc below cond body, ts)

  def pImplies : Nat → List Tok → Option (Expr × List Tok)
    | 0, _ => none
    | n + 1, ts => do
      let (l, ts) ← pOr n ts
      if atKw "implies" ts || atSym "=>" ts then do
        let (r, ts) ← pImplies n ts.tail
        pure (.bin "implies" l r, ts)
      else pure (l, ts)

  def pOr : Nat → List Tok → Option (Expr × List Tok)
    | 0, _ => none
    | n + 1, ts => do
      let (l, ts) ← pAnd n ts
      pOrRest n l ts

  def pOrRest : Nat → Expr → List Tok → Option (Expr × List Tok)
    | 0, _, _ => none
    | n + 1, l, ts =>
      if atKw "or" ts || atSym "||" ts then do
        let (r, ts) ← pAnd n ts.tail
        pOrRest n (.bin "or" l r) ts
      else some (l, ts)

  def pAnd : Nat → List Tok → Option (Expr × List Tok)
    | 0, _ => none
    | n + 1, ts => do
      let (l, ts) ← pNot n ts
      pAndRest n l ts

  def pAndRest : Nat → Expr → List Tok → Option (Expr × List Tok)
    | 0, _, _ => none
    | n + 1, l, ts =>
      if atKw "and" ts || atSym "&&" ts then do
        let (r, ts) ← pNot n ts.tail
        pAndRest n (.bin "and" l r) ts
      else some (l, ts)

  def pNot : Nat → List Tok → Option (Expr × List Tok)
    | 0, _ => none
    | n + 1, ts =>
      if atKw "not" ts || atSym "!" ts then do
        let (e, ts) ← pNot n ts.tail
        pure (.not e, ts)
      else pCompare n ts

  def pCompare : Nat → List Tok → Option (Expr × List Tok)
    | 0, _ => none
    | n + 1, ts => do
      let (l, ts) ← pPrimary n ts
      pCompareRest n l ts

  def pCompareRest : Nat → Expr → List Tok → Option (Expr × List Tok)
    | 0, _, _ => none
    | n + 1, l, ts =>
      match compareOp ts with
      | some (op, ts) => do
        let (r, ts) ← pPrimary n ts
        pCompareRest n (.bin op l r) ts
      | none => some (l, ts)

  def pPrimary : Nat → List Tok → Option (Expr × List Tok)
    | 0, _ => none
    | n + 1, ts =>
      match ts with
      | .kw "true" :: ts => some (.bool true, ts)
      | .kw "false" :: ts => some (.bool false, ts)
      | .kw "null" :: ts => some (.null, ts)
      | .num t :: ts => some (.num t, ts)
      | .str s :: ts => some (.str s, ts)
      | .sym "(" :: ts => do
        let (e, ts) ← pExpr n ts
        let ts ← sym ")" ts
        pPostfix n e ts
      | .ident f :: .sym "(" :: ts => do
        let (args, ts) ← if atSym ")" ts then pure ([], ts) else pArgs n ts
        let ts ← sym ")" ts
        let e ← if f == "all" then over "forall" args
          else if f == "any" then over "exists" args
          else pure (.call f args)
        pPostfix n e ts
      | .ident x :: ts => pPostfix n (.name x) ts
      | _ => none

  def pArgs : Nat → List Tok → Option (List Expr × List Tok)
    | 0, _ => none
    | n + 1, ts => do
      let (a, ts) ← pExpr n ts
      if atSym "," ts then do
        let (more, ts) ← pArgs n ts.tail
        pure (a :: more, ts)
      else pure ([a], ts)

  def pPostfix : Nat → Expr → List Tok → Option (Expr × List Tok)
    | 0, _, _ => none
    | n + 1, e, ts =>
      match ts with
      | .sym "." :: .ident a :: ts => pPostfix n (.attr e a) ts
      | .sym "->" :: .ident p :: ts => pPostfix n (.ptr e p) ts
      | .sym "[" :: .ident s :: .sym "]" :: ts => pPostfix n (.set e (.str s)) ts
      | .sym "[" :: ts => do
        let (index, ts) ← pExpr n ts
        let ts ← sym "]" ts
        pPostfix n (.set e index) ts
      | .sym "." :: _ | .sym "->" :: _ => none
      | _ => some (e, ts)
end

/-- A `define`: its name, parameters and body. -/
structure Define where
  name : String
  params : List String
  body : Expr

def pParams : Nat → List Tok → Option (List String × List Tok)
  | 0, _ => none
  | n + 1, ts => do
    let (x, ts) ← ident ts
    if atSym "," ts then do
      let (more, ts) ← pParams n ts.tail
      pure (x :: more, ts)
    else pure ([x], ts)

/-- The defines and the rules (name, body) of a rule set, in order. -/
def pDoc : Nat → List Tok → List Define → List (String × Expr) → Option (List Define × List (String × Expr))
  | 0, _, _, _ => none
  | _ + 1, [], defs, rules => some (defs.reverse, rules.reverse)
  | n + 1, ts, defs, rules =>
    match ts with
    | .kw "constraintset" :: .ident _ :: .kw "for" :: .ident _ :: ts => pDoc n ts defs rules
    | .ident "uses" :: .ident _ :: ts => pDoc n ts defs rules
    | .kw "define" :: .ident f :: .sym "(" :: ts => do
      let (params, ts) ← if atSym ")" ts then pure ([], ts) else pParams ts.length ts
      let ts ← sym ")" ts
      let ts ← sym "=" ts
      let (body, ts) ← pExpr (4 * ts.length + 16) ts
      pDoc n ts (⟨f, params, body⟩ :: defs) rules
    | .kw "constraint" :: .ident r :: ts => do
      let ts ← match ts with
        | .sym "[" :: .ident _ :: .sym "]" :: ts => pure ts
        | .sym "[" :: _ => none
        | _ => pure ts
      let (body, ts) ← pExpr (4 * ts.length + 16) ts
      pDoc n ts defs ((r, body) :: rules)
    | _ => none

/-- Names that a `define` may not take. -/
def builtIn : List String :=
  ["count", "sum", "isEmpty", "unique", "descendants", "supported", "pointingTo", "reachableStd", "reachableBy",
    "connectedStd", "all", "any", "children", "parent", "siblings", "always", "never", "eventually", "one", "isSet",
    "csvToStrings", "isInt", "stringToInt"] ++ keywords

def distinct (l : List String) : Bool := l.length == l.eraseDups.length

def definesOk (defs : List Define) : Bool :=
  distinct (defs.map (·.name)) && defs.all fun d => !builtIn.contains d.name && distinct d.params

/-! ## The rule as data -/

/-- What a name stands for: a variable, by its level (0 is the scope), or an argument of a `define`, with the names
where it was written. -/
inductive Bind
  | level (n : Nat)
  | arg (e : Expr) (env : List (String × Bind))
  deriving Inhabited

abbrev Env := List (String × Bind)

/-- The expression with each `define`d name and call at its head replaced, and each argument read where it was written. -/
def whnf (defs : List Define) : Nat → Expr → Env → Option (Expr × Env)
  | 0, _, _ => none
  | n + 1, e, env =>
    match e with
    | .name x =>
      match env.lookup x with
      | some (.arg a env') => whnf defs n a env'
      | _ =>
        match defs.find? (·.name == x) with
        | some d => if d.params.isEmpty then whnf defs n d.body env else some (e, env)
        | none => some (e, env)
    | .call f args =>
      match defs.find? (·.name == f) with
      | some d =>
        if d.params.length == args.length then
          whnf defs n d.body ((d.params.zip (args.map fun a => Bind.arg a env)) ++ env)
        else none
      | none => some (e, env)
    | _ => some (e, env)

def digits (l : List Char) : Nat := l.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0

/-- A number as the rule set reads it: whole when nothing but zeros follows the point. -/
def number (text : List Char) : Option Val :=
  let (whole, rest) := text.span Char.isDigit
  match rest with
  | [] => some (.int (digits whole))
  | '.' :: frac =>
    if !frac.all Char.isDigit then none
    else if frac.all (· == '0') then some (.int (digits whole))
    else some (.num (Float.ofScientific (digits whole * 10 ^ frac.length + digits frac) true frac.length))
  | _ => none

/-- The position of a variable, counted from the innermost, `depth` variables in. -/
def var (env : Env) (depth : Nat) (x : String) : Option Nat :=
  match env.lookup x with
  | some (.level l) => some (depth - 1 - l)
  | _ => none

def term (defs : List Define) : Nat → Expr → Env → Nat → Option Term
  | 0, _, _, _ => none
  | n + 1, e, env, depth => do
    let (e, env) ← whnf defs n e env
    match e with
    | .name x => (var env depth x).map .var
    | .str s => some (.lit (.str s))
    | .num t => (number t).map .lit
    | .bool b => some (.lit (.bool b))
    | .attr a name =>
      if name == "parent" then do pure (.parent (← term defs n a env depth))
      else if ["children", "siblings"].contains name then none
      else do pure (.attr (← term defs n a env depth) name)
    | .ptr a p => do pure (.ptr (← term defs n a env depth) p)
    | .call "isInt" [a] => do pure (.isInt (← term defs n a env depth))
    | .call "stringToInt" [a] => do pure (.toInt (← term defs n a env depth))
    | _ => none

/-- Whether the value is that of a pointer, which may have no target. -/
def optionValued (defs : List Define) : Nat → Expr → Env → Bool
  | 0, _, _ => false
  | n + 1, e, env =>
    match whnf defs n e env with
    | some (.ptr _ _, _) => true
    | some (.attr a name, env) => name != "parent" && name != "children" && optionValued defs n a env
    | _ => false

/-- The name of a concept, pointer or attribute, written as a name. -/
def nameOf (defs : List Define) (n : Nat) (e : Expr) (env : Env) : Option String :=
  match whnf defs n e env with
  | some (.name x, _) => some x
  | _ => none

/-- The variable that `descendants(T, x)` looks below: an argument in its place must be a variable. -/
def below (defs : List Define) : Nat → String → Env → Nat → Option Nat
  | 0, _, _, _ => none
  | n + 1, x, env, depth =>
    match env.lookup x with
    | some (.level l) => some (depth - 1 - l)
    | some (.arg (.name y) env') =>
      match defs.find? (·.name == y) with
      | some d => if d.params.isEmpty then none else below defs n y env' depth
      | none => below defs n y env' depth
    | _ => none

def coll (defs : List Define) (n : Nat) (domain : String) (desc : Bool) (under : Option String) (env : Env)
    (depth : Nat) : Option Coll :=
  let scope : Term := .var (depth - 1)
  if desc then
    match under with
    | none => some (.descendants domain scope)
    | some x => (below defs n x env depth).map fun i => .descendants domain (.var i)
  else some (.children domain scope)

/-- `T` or `descendants(T[, x])` as the argument of `unique`. -/
def collArg (defs : List Define) (n : Nat) (e : Expr) (env : Env) (depth : Nat) : Option Coll :=
  match whnf defs n e env with
  | some (.name t, _) => some (.children t (.var (depth - 1)))
  | some (.call "descendants" [t], env) => do
    pure (.descendants (← nameOf defs n t env) (.var (depth - 1)))
  | some (.call "descendants" [t, x], env) => do
    let t ← nameOf defs n t env
    match whnf defs n x env with
    | some (.name y, env) => (var env depth y).map fun i => .descendants t (.var i)
    | _ => none
  | _ => none

/-- `x.children` or `x.siblings`, as what `in`, `all` and `any` range over. -/
def kinColl (defs : List Define) (n : Nat) (e : Expr) (env : Env) (depth : Nat) : Option Coll :=
  match whnf defs n e env with
  | some (.attr a "children", ae) => (term defs n a ae depth).map .kids
  | some (.attr a "siblings", ae) => (term defs n a ae depth).map .siblings
  | _ => none

-- Names that no text can write, for the variables of `connectedStd`.
def hidden (s : String) : String := String.ofList ('\x00' :: s.toList)

def rule (defs : List Define) : Nat → Expr → Env → Nat → Option Rule
  | 0, _, _, _ => none
  | n + 1, e, env, depth => do
    let (e, env) ← whnf defs n e env
    match e with
    | .bool b => some (.lit b)
    | .not a => do pure (.not (← rule defs n a env depth))
    | .quant q x domain desc under cond body => do
      let c ← coll defs n domain desc under env depth
      let inner := (x, Bind.level depth) :: env
      let w ← match cond with
        | none => pure (.lit true)
        | some w => rule defs n w inner (depth + 1)
      let b ← rule defs n body inner (depth + 1)
      match q with
      | "forall" => some (.all c w b)
      | "exists" => some (.any c w b)
      | "one" => some (.one c w b)
      | _ => none
    | .over q x c body => do
      let inner := (x, Bind.level depth) :: env
      let b ← rule defs n body inner (depth + 1)
      match whnf defs n c env with
      | some (.call "csvToStrings" [t], te) => do
        let t ← term defs n t te depth
        match q with
        | "forall" => some (.allText (.csv t) b)
        | "exists" => some (.anyText (.csv t) b)
        | _ => none
      | _ => do
        let k ← kinColl defs n c env depth
        match q with
        | "forall" => some (.all k (.lit true) b)
        | "exists" => some (.any k (.lit true) b)
        | _ => none
    | .bin "and" l r => do pure (.and (← rule defs n l env depth) (← rule defs n r env depth))
    | .bin "or" l r => do pure (.or (← rule defs n l env depth) (← rule defs n r env depth))
    | .bin "implies" l r => do pure (.implies (← rule defs n l env depth) (← rule defs n r env depth))
    | .bin op l r =>
      if op == "==" || op == "!=" then do
        let (l', le) ← whnf defs n l env
        let (r', re) ← whnf defs n r env
        let isNull : Expr → Bool := fun | .null => true | _ => false
        let inner ← if isNull l' || isNull r' then
            let (v, ve) := if isNull l' then (r', re) else (l', le)
            match v with
            | .ptr a p =>
              if optionValued defs n a ve then do pure (.eq (← term defs n v ve depth) (.lit .null))
              else do pure (.noTarget (← term defs n a ve depth) p)
            | _ => do pure (.eq (← term defs n v ve depth) (.lit .null))
          else do pure (.eq (← term defs n l env depth) (← term defs n r env depth))
        pure (if op == "==" then inner else .not inner)
      else if op == "in" then do
        match whnf defs n r env with
        | some (.set s index, se) =>
          match whnf defs n index se with
          | some (.str name, _) => do pure (.inSet (← term defs n l env depth) (← term defs n s se depth) name)
          | _ => none
        | _ => do pure (.inColl (← term defs n l env depth) (← kinColl defs n r env depth))
      else if op == "<" then do pure (.lt (← term defs n l env depth) (← term defs n r env depth))
      else if op == ">" then do pure (.lt (← term defs n r env depth) (← term defs n l env depth))
      else if op == "<=" then do pure (.le (← term defs n l env depth) (← term defs n r env depth))
      else if op == ">=" then do pure (.le (← term defs n r env depth) (← term defs n l env depth))
      else none
    | .call "isSet" [a] =>
      match whnf defs n a env with
      | some (.ptr v p, ve) => do pure (.isSet (← term defs n v ve depth) p)
      | _ => none
    | .call "unique" [c, a] => do
      let c ← collArg defs n c env depth
      match whnf defs n a env with
      | some (.name s, _) | some (.str s, _) => some (.unique c s)
      | _ => none
    | .call "supported" (item :: link :: leaf :: more) => do
      let link ← nameOf defs n link env
      let leaf ← nameOf defs n leaf env
      let ref ← match more with
        | [] => pure none
        | [r] =>
          match whnf defs n r env with
          | some (.ptr t p, te) => do pure (some (← nameOf defs n t te, p))
          | _ => none
        | _ => none
      pure (.supported (← term defs n item env depth) (.var (depth - 1)) link leaf ref)
    | .call "connectedStd" [a, b, c, way] => do
      let concept ← nameOf defs n c env
      let way ← nameOf defs n way env
      let link := Expr.name (hidden "c")
      let arrow : Expr → Expr → Expr := fun x y =>
        .bin "and" (.bin "==" (.ptr link "src") x) (.bin "==" (.ptr link "dst") y)
      let fromA := Expr.name (hidden "a")
      let toB := Expr.name (hidden "b")
      let body ← if way == "directed" then pure (arrow fromA toB)
        else if way == "undirected" then pure (.bin "or" (arrow fromA toB) (arrow toB fromA))
        else none
      rule defs n (.quant "exists" (hidden "c") concept true none none body)
        ((hidden "a", .arg a env) :: (hidden "b", .arg b env) :: env) depth
    | .attr _ name =>
      if ["parent", "children", "siblings"].contains name then none
      else do pure (.eq (← term defs n e env depth) (.lit (.bool true)))
    | .call "isInt" [_] => do pure (.eq (← term defs n e env depth) (.lit (.bool true)))
    | _ => none

/-- How deep a rule's reading may go: more than any rule set that is read in full needs. -/
def fuel (ts : List Tok) : Nat := 64 * (ts.length + 4)

/-- The rule called `name` in the text of a rule set. `runs` is what the language's theory declares about its runs: the
name of the state a run is in, and which runs count. -/
def ruleOf (text : String) (name : String) (runs : Option (String × RunsDecl)) : Option Rule := do
  let ts ← tokens text
  let (defs, rules) ← pDoc (ts.length + 1) ts [] []
  guard (definesOk defs)
  let body ← rules.lookup name
  let n := fuel ts
  match whnf defs n body [] with
  | some (.temporal word b, env) =>
    match runs with
    | some (state, d) => do
      let inner ← rule defs n (if word == "never" then .not b else b) ((state, .level 1) :: env) 2
      pure (if word == "eventually" then .eventually d (.var 0) inner else .always d (.var 0) inner)
    | none => none
  | _ => rule defs n body [] 1

end WebGMELean.Parse
