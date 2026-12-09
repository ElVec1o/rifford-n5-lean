#!/bin/bash
# Mutation check of the negative controls. usage: neg.sh LIST     (LIST = modules CertX.Corrupt, already compiled by build.sh)
# Each Corrupt module proves `ok ... = false` for corrupted certificates (theorems *_rejected) and compiles only if the
# checker rejects them. Here each theorem `*_rejected` is changed to claim `= true`; the mutant MUST fail to compile,
# and fail because the kernel evaluation gives false (not because of a missing import).
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
LIST="$(realpath "$1")"
cd "$ROOT/lean"
LP="$(lake env printenv LEAN_PATH)"
LEAN="$(lake env which lean)"
OUT=.lake/build/lib/lean
mkdir -p "$ROOT/out/neg"
rc=0
while read -r M; do
  rel=${M//.//}
  mut="$ROOT/out/neg/${M}.mutant.lean"
  sed -E 's/^(theorem [A-Za-z_]+_rejected :.*\) = )false( := by decide)/\1true\2/' "$rel.lean" > "$mut"
  n=$(diff "$rel.lean" "$mut" | grep -c '^>')
  if [ "$n" -lt 4 ]; then echo "NEG FAIL $M: only $n theorems mutated"; rc=1; continue; fi
  if LEAN_PATH="$PWD/$OUT:$LP" "$LEAN" "$mut" > "$ROOT/out/logs/$M.mutant.log" 2>&1; then
    echo "NEG FAIL $M: the mutant (claims corrupted certificates are accepted) compiled"; rc=1
  elif grep -qiE 'unknown (module|package)|object file|failed to read' "$ROOT/out/logs/$M.mutant.log"; then
    echo "NEG FAIL $M: the mutant failed for an import problem, not for the checker"; rc=1
  elif ! grep -qi 'decide' "$ROOT/out/logs/$M.mutant.log"; then
    echo "NEG FAIL $M: the mutant failed without a decide error"; rc=1
  else
    echo "NEG ok $M: $n mutated theorems rejected by the kernel"
  fi
done < "$LIST"
[ "$rc" = 0 ] && echo "NEG PASS" || echo "NEG FAIL"
exit $rc
