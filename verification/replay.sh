#!/usr/bin/env bash
# Run a contiguous range of zero-based stages in the same clean workspace.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd lean
for ((i=$1; i<=$2; i++)); do
  lake env lean --trust=0 --tstack=400000 -j2 --run VerifyClosure.lean sources.tsv "$i" |
    tee "$RUNNER_TEMP/stage-$((i+1)).log"
done
