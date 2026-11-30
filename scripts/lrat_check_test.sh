#!/usr/bin/env bash
# Check the output and exit codes of the `lrat_check` executable (scripts/LratCheck.lean) on
# valid text and binary refutations, a wrong proof, a formula that is not valid UTF-8, a missing
# file and a wrong argument count, and with `--lpr` on an LPR proof with PR steps and on the same
# proof with a wrong witness. Not run by CI.
# Usage: scripts/lrat_check_test.sh [LRAT_CHECK] (default .lake/build/bin/lrat_check; run
# `lake build lrat_check` first)
set -eu
cd "$(dirname "$0")/.."
bin=${1:-.lake/build/bin/lrat_check}
dir=$(mktemp -d) || exit 1
[ -n "$dir" ] && [ -d "$dir" ] || exit 1
trap 'rm -rf "$dir"' EXIT
# Every clause over two variables, refuted through a RAT step on the fresh variable 3.
printf 'p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n' > "$dir/f.cnf"
printf '5 3 0 0\n6 -3 1 0 -5 1 2 0\n7 1 0 6 5 0\n8 0 7 3 4 0\n' > "$dir/ok.lrat"
# Binary LRAT: each step is the byte `a`, the clause id, the literals and `0`, then the hints and
# `0`, every number in the variable-length encoding of 2 * |n| + (1 if n < 0), so here one byte.
# `ok.lrat` encoded by hand: `5 3 0 0` is `a` 0x0a 0x06 0x00 0x00, and the RAT hint -5 is 0x0b.
printf 'a\012\006\000\000a\014\007\002\000\013\002\004\000' > "$dir/rat.blrat"
printf 'a\016\002\000\014\012\000a\020\000\016\006\010\000' >> "$dir/rat.blrat"
# What CaDiCaL 3.0.1 writes for f.cnf with `cadical --lrat=1 --binary=1 f.cnf PROOF` (RUP steps
# `5 1 0 1 2 0`, `6 2 0 5 3 0` and `7 0 5 6 4 0`).
printf 'a\012\002\000\002\004\000a\014\004\000\012\006\000a\016\000\012\014\010\000' \
  > "$dir/cadical.blrat"
# The same proof without its empty-clause step.
printf '5 3 0 0\n6 -3 1 0 -5 1 2 0\n7 1 0 6 5 0\n' > "$dir/wrong.lrat"
# The formula with a byte that is not valid UTF-8 in a comment.
printf 'c \377\np cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n' > "$dir/bad.cnf"
# PHP(4, 3) and its LPR proof from Fig. 2 of Tan, Heule and Myreen (TACAS 2021), also
# `example.cnf` and `example.lpr` of the cake_lpr repository.
{ echo 'p cnf 12 22'; echo '1 2 3 0'; echo '4 5 6 0'; echo '7 8 9 0'; echo '10 11 12 0'
  for p in '1 4' '1 7' '1 10' '4 7' '4 10' '7 10'; do
    set -- $p; for j in 0 1 2; do echo "-$(($1 + j)) -$(($2 + j)) 0"; done
  done; } > "$dir/php.cnf"
cat > "$dir/php.lpr" <<'LPR'
23 -3 -10 -3 -10 1 12 0 -5 17 -8 20 -19 7 -22 10 0
24 -3 -11 -3 -11 2 12 0 -6 18 -9 21 -19 7 -22 10 0
25 -3 0 23 24 4 13 0
26 -6 -10 -6 -10 4 12 0 -5 11 -13 7 -14 20 -22 16 0
27 -6 -11 -6 -11 5 12 0 -6 12 -13 7 -15 21 -22 16 0
28 -6 0 26 27 4 19 0
29 -9 -10 -9 -10 7 12 0 -8 11 -13 10 -14 17 -19 16 0
30 -9 -11 -9 -11 8 12 0 -9 12 -13 10 -15 18 -19 16 0
31 -9 0 29 30 4 22 0
32 -2 0 6 9 28 31 2 3 14 0
33 -5 0 6 15 25 31 1 3 8 0
34 0 25 28 32 33 1 2 5 0
LPR
# The first witness without `12`: pigeon 4's clause `10 11 12` is reduced and not implied.
sed '1s/ 1 12 0/ 1 0/' "$dir/php.lpr" > "$dir/php-wrong.lpr"
fail=0
# check NAME EXIT STDOUT ARGS...: the exit code is EXIT and standard output is exactly STDOUT.
check() {
  local name=$1 want_rc=$2 want_out=$3; shift 3
  local out rc
  rc=0; out=$("$bin" "$@" 2> "$dir/err") || rc=$?
  if [ "$rc" = "$want_rc" ] && [ "$out" = "$want_out" ]; then
    echo "ok   $name: rc=$rc stdout=[$out]"
  else
    echo "FAIL $name: rc=$rc (want $want_rc) stdout=[$out] (want [$want_out])"; fail=1
  fi
  sed 's/^/       stderr: /' "$dir/err"
}
check "valid refutation" 0 "s VERIFIED UNSAT" "$dir/f.cnf" "$dir/ok.lrat"
check "binary RAT refutation" 0 "s VERIFIED UNSAT" "$dir/f.cnf" "$dir/rat.blrat"
check "binary CaDiCaL refutation" 0 "s VERIFIED UNSAT" "$dir/f.cnf" "$dir/cadical.blrat"
check "wrong proof" 1 \
  "s REJECTED the certificate does not derive the empty clause by valid steps" \
  "$dir/f.cnf" "$dir/wrong.lrat"
check "invalid UTF-8 formula" 1 "s REJECTED cannot read the formula: it is not valid UTF-8" \
  "$dir/bad.cnf" "$dir/ok.lrat"
check "missing proof file" 2 "" "$dir/f.cnf" "$dir/missing.lrat"
check "wrong argument count" 2 "" "$dir/f.cnf"
check "LPR refutation" 0 "s VERIFIED UNSAT" --lpr "$dir/php.cnf" "$dir/php.lpr"
check "LPR refutation read as LRAT" 1 \
  "s REJECTED the certificate does not derive the empty clause by valid steps" \
  "$dir/php.cnf" "$dir/php.lpr"
check "LPR wrong witness" 1 \
  "s REJECTED the certificate does not derive the empty clause by valid steps" \
  --lpr "$dir/php.cnf" "$dir/php-wrong.lpr"
check "LRAT refutation in LPR mode" 0 "s VERIFIED UNSAT" --lpr "$dir/f.cnf" "$dir/ok.lrat"
exit $fail
