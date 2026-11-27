#!/usr/bin/env bash
# Build the n = 10 checks a few modules at a time so memory stays bounded.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/.."
PARTS=${PARTS:-37}; BATCH=${BATCH:-3}
start=$(date +%s)
for ((i=0; i<PARTS; i+=BATCH)); do
  mods=()
  for ((j=i; j<i+BATCH && j<PARTS; j++)); do mods+=("Erdos19Lt10.Data10.Part$j"); done
  t0=$(date +%s)
  lake build "${mods[@]}" 2>&1 | grep -E "error|✖" || true
  for m in "${mods[@]}"; do f=".lake/build/lib/lean/${m//.//}.olean"; [ -f "$f" ] || { echo "MISSING $m"; exit 1; }; done
  echo "parts $i-$((i+BATCH-1)) done in $(( $(date +%s)-t0 ))s; swap: $(sysctl -n vm.swapusage | awk '{print $6}')"
done
echo "all parts done in $(( $(date +%s)-start ))s"
lake build Erdos19Lt10.Data10.Col Erdos19Lt10 2>&1 | grep -E "error|axioms|Build|✖"
