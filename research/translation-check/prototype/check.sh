#!/bin/sh
# Needs Lean 4.37.0. Usage: ./check.sh [path to lean]
cd "$(dirname "$0")" || exit 1
LEAN=${1:-lean}; export LEAN_PATH=.
"$LEAN" -o WGL.olean WGL.lean || exit 1
"$LEAN" Agree.lean || { echo "Agree.lean must pass"; exit 1; }
for f in BadRule BadAttribute BadMissingNode BadDepth; do
  if "$LEAN" $f.lean > $f.log 2>&1; then echo "$f.lean must be refused"; exit 1; fi
  echo "$f refused: $(grep -m1 error: $f.log | cut -c1-90)"
done
rm -f ./*.log WGL.olean; echo "All as expected."
