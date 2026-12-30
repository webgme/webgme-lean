import WebGMELean.RulesFacts

/-!
# Spike: reading a WebGME export in Lean

The stored objects of a `.webgmex` export (`project.json`), as JSON values (`J`), are decoded into the nodes of a
checked part, as `RawNode`s keyed by GUID number, following `src/common/rawProject.js`. A Boolean check compares the
result with the generated `_rawTree`; `decide +kernel` runs it. Only Lean's core library; recursion is structural or
by fuel (a fuel that runs out gives a wrong answer, so the check fails: that is safe).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open WebGMELean.Rules

/-- A JSON value as stored. A number is `m * 10 ^ e`. -/
inductive J where
  | null
  | bool (b : Bool)
  | num (m : Int) (e : Int)
  | str (s : String)
  | arr (l : List J)
  | obj (l : List (String × J))
  deriving Inhabited

namespace J
def get : J → String → Option J
  | .obj l, k => l.lookup k
  | _, _ => none
def keys : J → List String
  | .obj l => l.map Prod.fst
  | _ => []
def has (v : J) (k : String) : Bool := (v.get k).isSome
def asStr? : J → Option String
  | .str s => some s
  | _ => none
end J

-- A search tree, as the generated files have it.
inductive _Tree (value : Type) where
  | nil
  | node (key : Nat) (item : value) (left right : _Tree value)

def _Tree.find {value : Type} : _Tree value → Nat → Option value
  | .nil, _ => none
  | .node key item left right, i =>
    bif i.blt key then left.find i else bif key.blt i then right.find i else some item

def _Tree.insert {value : Type} : _Tree value → Nat → value → _Tree value
  | .nil, k, v => .node k v .nil .nil
  | .node key item left right, k, v =>
    bif k.blt key then .node key item (left.insert k v) right
    else bif key.blt k then .node key item left (right.insert k v) else .node key v left right

def _Tree.size {value : Type} : _Tree value → Nat
  | .nil => 0
  | .node _ _ l r => l.size + r.size + 1

namespace Spike

/-! ## Characters, hashes, relids -/

def hexv (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - 48 else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 87
  else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 55 else 0
def isHexLower (c : Char) : Bool := ('0' ≤ c ∧ c ≤ '9') || ('a' ≤ c ∧ c ≤ 'f')
def hexOfList (l : List Char) : Nat := l.foldl (fun a c => a * 16 + hexv c) 0

/-- `#` and 40 lowercase hex digits: the number, or none. -/
def hashKey (s : String) : Option Nat :=
  match s.toList with
  | '#' :: r => if r.length == 40 && r.all isHexLower then some (hexOfList r) else none
  | _ => none

def POOL : List Char := "0123456789qwertyuiopasdfghjklzxcvbnmQWERTYUIOPASDFGHJKLZXCVBNM".toList
def poolIndex (c : Char) : Nat := (POOL.idxOf? c).getD 0

/-- WebGME's relid pattern: an optional `-`, then pool characters; not `atr`, `reg`, `ovr`. -/
def isRelid (s : String) : Bool :=
  s != "atr" && s != "reg" && s != "ovr" &&
  match s.toList with
  | [] => false
  | '-' :: r => !r.isEmpty && r.all (POOL.contains ·)
  | l => l.all (POOL.contains ·)

/-- Rounds to a JavaScript number (53 significant bits, ties to even). -/
def round53 (v : Nat) : Nat :=
  let b := Nat.log2 v + 1
  if b ≤ 53 then v else
    let s := b - 53
    let q := v >>> s
    let r := v - (q <<< s)
    let half := 1 <<< (s - 1)
    let q' := if r > half || (r == half && q % 2 == 1) then q + 1 else q
    q' <<< s

/-- Number of hex digits JavaScript's `toString(16)` writes. -/
def hexLen (n : Nat) : Nat := if n == 0 then 1 else Nat.log2 n / 4 + 1

/-- The relid as a 128-bit number, as rawProject.relidHex. -/
def relidNum (s : String) : Nat :=
  if !isRelid s then 0 else
  let n := s.toList.foldl (fun a c => if c == '-' then a else round53 (a * 62 + poolIndex c)) 0
  let l := hexLen n
  if l ≤ 32 then n * 16 ^ (32 - l) else n / 16 ^ (l - 32)

/-- A GUID string: dashes out, filled up to 32 hex digits on the right. -/
def guidText (s : String) : Nat :=
  let l := (s.toList.filter (· != '-')).take 32
  hexOfList l * 16 ^ (32 - l.length)

/-- A decimal integer, optionally signed (no spaces). -/
def intOf? (s : String) : Option Int :=
  let digits (l : List Char) : Option Nat :=
    if !l.isEmpty && l.all (fun c => '0' ≤ c ∧ c ≤ '9') then some (l.foldl (fun a c => a * 10 + (c.toNat - 48)) 0) else none
  match s.toList with
  | '-' :: r => (digits r).map fun n => -(n : Int)
  | '+' :: r => (digits r).map fun n => (n : Int)
  | l => (digits l).map fun n => (n : Int)

def splitPath (s : String) : List String :=
  ((s.toList.splitOn '/').map String.ofList).filter (· != "")
def pathText (p : List String) : String := String.join (p.map ("/" ++ ·))

/-! ## Objects and nodes -/

def objTree (objects : List J) : _Tree J :=
  objects.foldl (fun t o => match (o.get "_id").bind J.asStr? >>= hashKey with
    | some k => t.insert k o
    | none => t) .nil

/-- A node: its container, relid, path, data and base. -/
inductive Nd where
  | mk (parent : Option Nd) (relid : String) (path : List String) (data : J) (base : Option Nd)

namespace Nd
def parent : Nd → Option Nd | mk p _ _ _ _ => p
def relid : Nd → String | mk _ r _ _ _ => r
def path : Nd → List String | mk _ _ p _ _ => p
def data : Nd → J | mk _ _ _ d _ => d
def base : Nd → Option Nd | mk _ _ _ _ b => b
end Nd

def FUEL : Nat := 64

/-- The node, then its bases. -/
def chainOf : Nat → Option Nd → List Nd
  | 0, _ => []
  | _, none => []
  | f + 1, some n => n :: chainOf f n.base

/-- The node, then its containers. -/
def upOf : Nat → Option Nd → List Nd
  | 0, _ => []
  | _, none => []
  | f + 1, some n => n :: upOf f n.parent

/-- What a relation stored somewhere is: none (no relation), some none (null), some (some path). -/
abbrev Rel := Option (Option (List String))

structure Project where
  objs : _Tree J
  root : J

namespace Project

def resolve (P : Project) : J → J
  | .str s => match hashKey s with
    | some k => (P.objs.find k).getD (.obj [])
    | none => .obj []
  | .obj l => .obj l
  | _ => .obj []

/-- The entry of the relations stored at `n` for `source`. -/
def overlay (P : Project) (n : Nd) (source : String) : Option J :=
  let ovr := P.resolve ((n.data.get "ovr").getD .null)
  if (match ovr.get "sharded" with | some (.bool true) => true | _ => false) then
    (ovr.keys.filterMap fun k => match ovr.get k with
      | some (.str s) => if (hashKey s).isSome then ((P.resolve (.str s)).get "items").bind (·.get source) else none
      | _ => none).head?
  else ovr.get source

/-- rawProject.ownRelation: walk up from `n`, the source growing by the relids passed. -/
def ownRelationAux (P : Project) (name : String) : List Nd → String → Rel
  | [], _ => none
  | n :: up, source =>
    match (P.overlay n source).bind (·.get name) with
    | some (.str t) =>
      let target := n.path ++ splitPath t
      some (if target.contains "_nullptr" then none else some target)
    | _ => ownRelationAux P name up ("/" ++ n.relid ++ source)

def ownRelation (P : Project) (n : Nd) (source name : String) : Rel :=
  P.ownRelationAux name (upOf FUEL (some n)) source

def isInherited (n : Nd) : Bool :=
  match n.parent, n.base with
  | some p, some b => match p.base, b.parent with
    | some pb, some bp => bp.path == pb.path
    | _, _ => false
  | _, _ => false

def topOf : Nat → Nd → Nd
  | 0, n => n
  | f + 1, n => if isInherited n then (match n.parent with | some p => topOf f p | none => n) else n

/-- rawProject.relation over the base chain (given as a list, node first). -/
def relationAux (P : Project) (source name : String) : List Nd → Rel
  | [] => none
  | n :: bases =>
    match P.ownRelation n source name with
    | some t => some t
    | none =>
      match relationAux P source name bases with
      | some (some target) =>
        let top := topOf FUEL n
        match top.base with
        | some tb => if tb.path.isPrefixOf target then some (some (top.path ++ target.drop tb.path.length))
                     else some (some target)
        | none => some (some target)
      | r => r

def relation (P : Project) (n : Nd) (source name : String) : Rel :=
  P.relationAux source name (chainOf FUEL (some n))

def childRelids (n : Nd) : List String :=
  (chainOf FUEL (some n)).foldl (fun acc c =>
    acc ++ (c.data.keys.filter fun k => isRelid k && !acc.contains k)) []

/-- rawProject.child and byPath; `f` bounds the depth of the recursion through bases. -/
def child (P : Project) : Nat → Nd → String → Option Nd
  | 0, _, _ => none
  | f + 1, n, relid =>
    let own := n.data.has relid
    let data := if own then P.resolve ((n.data.get relid).getD .null) else .obj []
    let bare := Nd.mk (some n) relid (n.path ++ [relid]) data none
    let fromBase := match n.base with
      | some b => if (childRelids b).contains relid then some (child P f b relid) else none
      | none => none
    match fromBase with
    | some cb => some (Nd.mk (some n) relid (n.path ++ [relid]) data cb)
    | none =>
      if !own then none else
      match P.ownRelation bare "" "base" with
      | none => none
      | some none => some bare
      | some (some p) => some (Nd.mk (some n) relid (n.path ++ [relid]) data
          (p.foldl (fun acc r => acc.bind fun m => child P f m r) (some (Nd.mk none "" [] P.root none))))

def rootNd (P : Project) : Nd := Nd.mk none "" [] P.root none
def byPath (P : Project) (p : List String) : Option Nd :=
  p.foldl (fun acc r => acc.bind fun m => P.child FUEL m r) (some P.rootNd)

def dedupStr (l : List String) : List String := l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

def attributes (P : Project) (n : Nd) : List (String × J) :=
  (chainOf FUEL (some n)).foldl (fun acc c =>
    match P.resolve ((c.data.get "atr").getD .null) with
    | .obj l => acc ++ l.filter fun (k, _) => k != "" && k.front != '_' && !(acc.any (·.1 == k))
    | _ => acc) []

def ownRelationNames (P : Project) (n : Nd) : List String :=
  let rec go : List Nd → String → List String
    | [], _ => []
    | m :: up, source => ((P.overlay m source).map J.keys).getD [] ++ go up ("/" ++ m.relid ++ source)
  (go (upOf FUEL (some n)) "").filter fun k => k != "_mutable" && !k.endsWith "-inv"

def pointerNames (P : Project) (n : Nd) : List String :=
  dedupStr ((chainOf FUEL (some n)).flatMap (P.ownRelationNames ·)) |>.filter (· != "base")

def setNames (P : Project) (n : Nd) : List String :=
  dedupStr ((chainOf FUEL (some n)).flatMap fun c =>
    let sets := P.resolve ((c.data.get "_sets").getD .null)
    (((P.resolve ((sets.get "ovr").getD .null)).get "").map J.keys).getD [])
  |>.filter fun k => k != "_mutable" && k != "_mixins"

def memberPaths (P : Project) (n : Nd) (setName : String) : List (Option (List String)) :=
  let chain := chainOf FUEL (some n)
  let relids := dedupStr (chain.flatMap fun c =>
    (P.resolve (((P.resolve ((c.data.get "_sets").getD .null)).get setName).getD .null)).keys.filter isRelid)
  let found (relid : String) : Rel :=
    let source := "/_sets/" ++ setName ++ "/" ++ relid
    chain.foldl (fun acc c => match acc with
      | some (some p) => if p == [] then (match P.relation c source "member" with | none => acc | r => r) else acc
      | some none => acc
      | none => P.relation c source "member") none
  dedupStr' (relids.filterMap found)
where
  dedupStr' (l : List (Option (List String))) : List (Option (List String)) :=
    l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

def relguid (P : Project) (n : Nd) : Nat :=
  match (chainOf FUEL (some n)).findSome? fun c => ((P.resolve ((c.data.get "atr").getD .null)).get "_relguid").bind J.asStr? with
  | some s => guidText s
  | none => 0

def guid (P : Project) (n : Nd) : Nat :=
  (upOf FUEL (some n)).foldr (fun m acc =>
    Nat.xor (Nat.xor (if m.parent.isSome then relidNum m.relid else 0) (P.relguid m)) acc) 0

/-! ## Meta -/

def metaPaths (P : Project) : List (List String) :=
  (P.memberPaths (P.rootNd) "MetaAspectSet").filterMap id

def isMeta (metas : List (List String)) (n : Nd) : Bool := metas.contains n.path

def nameOf (P : Project) (n : Nd) : String :=
  match (P.attributes n).lookup "name" with
  | some (.str s) => s
  | _ => ""

/-- The concept chain: from the first META node among the bases, the META nodes of its base chain, by name. -/
def conceptChain (P : Project) (metas : List (List String)) (n : Nd) : List Nd :=
  ((chainOf FUEL (some n)).dropWhile fun c => !isMeta metas c).filter (isMeta metas)

/-- The type of an attribute in the META (`_meta.atr[name].type`), from the concept up. -/
def attrType (P : Project) (concepts : List Nd) (name : String) : Option String :=
  concepts.findSome? fun c =>
    let m := P.resolve ((c.data.get "_meta").getD .null)
    (((P.resolve ((m.get "atr").getD .null)).get name).bind (·.get "type")).bind J.asStr?

/-- leanCheck.rawValue for the values these models hold. -/
def rawValue (_P : Project) (ty : Option String) : J → Option Val
  | .null => some .null
  | .bool b => match ty with
    | some "boolean" | none => some (.bool b)
    | _ => some (.str (if b then "true" else "false"))
  | .str s => match ty with
    | some "boolean" => some (.bool (s == "true"))
    | some "integer" => if s == "" then none else ((intOf? s).map Val.int)
    | _ => some (.str s)
  | .num m e => match ty with
    | some "integer" | none => if e == 0 then some (.int m) else if e > 0 then some (.int (m * 10 ^ e.toNat)) else none
    | some "float" => some (.num (Float.ofInt m)) -- not compared: see `valEq`
    | _ => if e == 0 then some (.str (toString m)) else none
  | _ => none

/-! ## The checked part -/

def describeNode (P : Project) (metas : List (List String)) (rootPath : List String) (n : Nd)
    (kids : List Nd) : Nat × RawNode :=
  let concepts := P.conceptChain metas n
  let attrs := (P.attributes n).filterMap fun (k, v) => (P.rawValue (P.attrType concepts k) v).map (k, ·)
  let gp (p : Option (List String)) : Val := match p with
    | none => .null
    | some p => match P.byPath p with | some m => .node (P.guid m) | none => .null
  let ptrs := (P.pointerNames n).filterMap fun name => match P.relation n "" name with
    | none => none
    | some t => some (name, gp t)
  let sets := (P.setNames n).map fun s =>
    (s, (P.memberPaths n s).filterMap fun p => p.bind P.byPath |>.map P.guid)
  (P.guid n, ⟨concepts.map P.nameOf, (kids.filter fun k => !isMeta metas k).map P.guid, attrs, ptrs, sets,
    if n.path == rootPath then none else n.parent.map P.guid⟩)

/-- Breadth first from the node at `rootPath`, META nodes left out (their children are not). -/
def describeAux (P : Project) (metas : List (List String)) (rootPath : List String) :
    Nat → List Nd → List (Nat × RawNode)
  | 0, _ => []
  | _, [] => []
  | f + 1, n :: queue =>
    let kids := (childRelids n).filterMap (P.child FUEL n)
    let rest := describeAux P metas rootPath f (queue ++ kids)
    if isMeta metas n then rest else P.describeNode metas rootPath n kids :: rest

def describe (P : Project) (at_ : String) : List (Nat × RawNode) :=
  let p := splitPath at_
  match P.byPath p with
  | some n => P.describeAux (P.metaPaths) p 100000 [n]
  | none => []

end Project

def project (objects : List J) (rootHash : String) : Project :=
  let t := objTree objects
  ⟨t, match hashKey rootHash with | some k => (t.find k).getD (.obj []) | none => .obj []⟩

/-! ## The comparison -/

def valEq : Val → Val → Bool
  | .unset, .unset | .null, .null => true
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .str a, .str b => a == b
  | .node a, .node b => a == b
  | .nodes a, .nodes b => a == b
  | .strs a, .strs b => a == b
  | _, _ => false   -- a decimal is never found equal (as `Val.ident`)

def assocSame {α : Type} (eq : α → α → Bool) (a b : List (String × α)) : Bool :=
  a.length == b.length && a.all fun (k, v) => match b.lookup k with | some w => eq v w | none => false

def sameMembers (a b : List Nat) : Bool := a.length == b.length && a.all (b.contains ·) && b.all (a.contains ·)

def rawEq (a b : RawNode) : Bool :=
  a.chain == b.chain && sameMembers a.kids b.kids && assocSame valEq a.attrs b.attrs &&
  assocSame valEq a.ptrs b.ptrs && assocSame sameMembers a.sets b.sets && a.parent == b.parent

/-- Every decoded node is in the table, equal to it, and both have as many nodes. -/
def agrees (decoded : List (Nat × RawNode)) (raw : _Tree RawNode) : Bool :=
  decoded.length == raw.size && decoded.all fun (k, n) => match raw.find k with
    | some r => rawEq n r
    | none => false

end Spike
