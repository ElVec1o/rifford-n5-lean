#!/bin/bash
# Compile the listed modules one at a time with `lean`, in list order, and record each in a ledger.
# usage: build.sh LIST NAME   -> out/ledger-NAME.tsv and out/oleans-NAME.tar
# ledger columns: module, source sha256, olean sha256, wall seconds, peak RSS KB, job name, run id, attempt, arch
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
LIST="$(realpath "$1")"; NAME="$2"
mkdir -p "$ROOT/out/logs"
LEDGER="$ROOT/out/ledger-$NAME.tsv"; : > "$LEDGER"
cd "$ROOT/lean"
LP="$(lake env printenv LEAN_PATH)"
LEAN="$(lake env which lean)"
OUT=.lake/build/lib/lean
n=0; total=$(wc -l < "$LIST" | tr -d ' ')
: > "$ROOT/out/built-$NAME.txt"
while read -r M; do
  n=$((n+1)); rel=${M//.//}
  mkdir -p "$OUT/${rel%/*}"
  test ! -e "$OUT/$rel.olean" || { echo "already present before its compilation: $M"; exit 1; }
  echo "[$n/$total] $M start $(date -u +%T)"
  if ! LEAN_PATH="$PWD/$OUT:$LP" /usr/bin/time -f '%e %M' -o "$ROOT/out/time.txt" \
       "$LEAN" -R . -o "$OUT/$rel.olean" "$rel.lean" < /dev/null > "$ROOT/out/logs/$M.log" 2>&1; then
    cat "$ROOT/out/logs/$M.log" "$ROOT/out/time.txt"; echo "BUILD FAIL $M"; exit 1
  fi
  read -r secs kb < "$ROOT/out/time.txt"
  echo "[$n/$total] $M ok wall=${secs}s peak=$((kb/1024))MB"
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$M" "$(sha256sum "$rel.lean" | cut -d' ' -f1)" \
    "$(sha256sum "$OUT/$rel.olean" | cut -d' ' -f1)" "$secs" "$kb" "$NAME" "$GITHUB_RUN_ID" "$GITHUB_RUN_ATTEMPT" "$(uname -m)" >> "$LEDGER"
  echo "$OUT/$rel.olean" >> "$ROOT/out/built-$NAME.txt"
done < "$LIST"
tar -cf "$ROOT/out/oleans-$NAME.tar" -T "$ROOT/out/built-$NAME.txt"
echo "BUILD PASS $NAME"
