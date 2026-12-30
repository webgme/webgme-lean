#!/bin/bash
# Runs one Lean file under a 12 GB memory cap and a 900 s timeout; prints errors, axioms, time and max RSS.
. ~/.nvm/nvm.sh >/dev/null; . ~/.elan/env; unset WEBGME_LEAN_DIR
cd /home/tamas/_PROJECTS_/_NFM2027_/ext/webgme-lean/lean
systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 timeout ${T:-900} /usr/bin/time -v lake env lean "$@" 2>&1 \
  | egrep -v "^\s+(Average|Exit|Command|Major|Minor|Voluntary|Involuntary|Swaps|File system|Socket|Signals|Page size|Percent|System time|User time)" | grep -v "^\s*$"
echo "exit=${PIPESTATUS[0]}"
