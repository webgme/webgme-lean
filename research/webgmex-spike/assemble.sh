#!/bin/bash
# assemble.sh <file.webgmex> <model path> [eval]: one Lean file = Decoder + the seed's objects + the generated _rawTree +
# the check. Run getRaw.js on the same seed and model first.
set -e
D=$(cd "$(dirname "$0")" && pwd); FILE=$1; SEED=$(basename "$FILE" .webgmex); MP=$2; M=$(echo "$MP" | tr / _)
mkdir -p $D/gen
. ~/.nvm/nvm.sh >/dev/null
[ -f $D/gen/Objects_$SEED.lean ] || node $D/emitObjects.js "$FILE" $D/gen/Objects_$SEED.lean Obj >&2
F=$D/gen/Check_${SEED}${M}.lean
{
  cat $D/Decoder.lean
  echo; echo "open Spike"; echo
  cat $D/gen/Objects_$SEED.lean
  echo; echo "namespace Raw"
  awk '/^def _rawTree/,/^def _raw :/' $(grep -l "^def _rawTree" $D/out/$SEED/$M/MetaMeaning.lean $D/out/$SEED/$M/Meaning.lean 2>/dev/null | head -1) | grep -v '^def _raw :'
  echo "end Raw"; echo
  echo "def decoded : List (Nat × WebGMELean.Rules.RawNode) := (project Obj.objects Obj.rootHash).describe \"$MP\""
  if [ "$3" = eval ]; then
    echo "#eval decoded.length"
    echo "#eval Raw._rawTree.size"
    echo "#eval agrees decoded Raw._rawTree"
    echo "#eval (decoded.filter fun ((k : Nat), (n : WebGMELean.Rules.RawNode)) => match Raw._rawTree.find k with | some r => !rawEq n r | none => true).map fun (k, n) => (k, n.chain, n.kids, n.attrs.map (fun (x : String × WebGMELean.Rules.Val) => x.1), n.ptrs.map fun ((a : String), (v : WebGMELean.Rules.Val)) => (a, match v with | .node x => x | _ => 0), n.sets.map (fun (x : String × List Nat) => x.1), n.parent)"
  else
    echo "theorem reads : agrees decoded Raw._rawTree = true := by decide +kernel"
    echo "#print axioms reads"
  fi
} > $F
echo $F
