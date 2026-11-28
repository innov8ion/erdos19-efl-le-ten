#!/usr/bin/env bash
# Build the n = 10 checks a few modules at a time so memory stays bounded, then everything else.
# Each module peaks at about 2 GB; BATCH=6 suits a 32 GB machine.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/.."
PARTS=$(ls Erdos19LeTen/Data10/Part*.lean | wc -l | tr -d ' ')
BATCH=${BATCH:-6}
start=$(date +%s)
lake build Erdos19LeTen.Data10.R
for ((i=0; i<PARTS; i+=BATCH)); do
  mods=()
  for ((j=i; j<i+BATCH && j<PARTS; j++)); do mods+=("Erdos19LeTen.Data10.Part$j"); done
  t0=$(date +%s)
  lake build "${mods[@]}" 2>&1 | grep -E "error|✖" || true
  for m in "${mods[@]}"; do
    f=".lake/build/lib/lean/${m//.//}.olean"
    [ -f "$f" ] || { echo "MISSING $m"; exit 1; }
  done
  echo "parts $i-$((i+${#mods[@]}-1)) done in $(( $(date +%s)-t0 ))s"
done
echo "all parts done in $(( $(date +%s)-start ))s"
lake build 2>&1 | grep -E "error|✖|Build"
