#!/usr/bin/env bash
# Reproduces every check claimed in README.md. Usage: ./check.sh [--no-build]
# Prints one PASS/FAIL line per check and exits non-zero if any check fails.
set -u
cd "$(dirname "$0")"
fail=0
report() { if [ "$2" -eq 0 ]; then echo "PASS  $1"; else echo "FAIL  $1"; fail=1; fi; }

SOURCES="Definitions PaperDefinitions.lean Statement.lean Solution.lean Redundancy.lean Redundancy"
MATHLIB_ONLY="Definitions/BussThapen.lean Definitions/ExtendedResolution.lean Definitions/OtherSystems.lean Definitions/Frege.lean Definitions/Examples.lean PaperDefinitions.lean Statement.lean Challenge.lean"

# 1. Build.
if [ "${1:-}" != "--no-build" ]; then
  lake build > check-build.log 2>&1
  report "lake build exits with 0" $?
  if grep -q "warning:" check-build.log; then r=1; else r=0; fi
  report "the build prints no warning" $r
fi

# 2. Axioms.
lake env lean scripts/PrintAxioms.lean > check-axioms.log 2>&1
report "scripts/PrintAxioms.lean compiles" $?
expected=$(grep -c "^#print axioms" scripts/PrintAxioms.lean)
got=$(grep -c "depends on axioms\|does not depend on any axioms" check-axioms.log)
[ "$expected" -eq "$got" ]; report "one axiom report per theorem ($got of $expected)" $?
if tr '\n' ' ' < check-axioms.log | grep -o 'depends on axioms: \[[^]]*\]' | sed 's/.*\[\(.*\)\]/\1/' | tr ',' '\n' | sed 's/ //g' \
   | grep -v -x -e propext -e Classical.choice -e Quot.sound | grep -q .; then r=1; else r=0; fi
report "only propext, Classical.choice, Quot.sound are used" $r

# 3. Forbidden tokens (Challenge.lean is the one file allowed to contain sorry).
# forbid NAME REGEX [FILE]: fails if REGEX matches a line of a source file, other than FILE.
forbid() {
  hits=$(grep -rnE --include='*.lean' -- "$2" $SOURCES scripts)
  if [ -n "${3:-}" ]; then hits=$(printf '%s\n' "$hits" | grep -v -F "$3:"); fi
  if [ -n "$hits" ]; then r=1; else r=0; fi; report "$1" $r; }
forbid "no sorry"            '(^|[^A-Za-z_])sorry([^A-Za-z_]|$)'
forbid "no axiom declaration" '^[[:space:]]*(private |protected )?axiom[[:space:]]'
forbid "no native_decide"    'native_decide'
forbid "no set_option"       'set_option'
forbid "no unsafe or implemented_by" '(^|[^A-Za-z_])(unsafe|implemented_by)([^A-Za-z_]|$)'
# The next patterns are anchored to attributes and to the start of a command, so that the same
# words in comments ("partial assignment", "syntax") do not count.
forbid "no extern or csimp attribute" '\[([^]]*[^A-Za-z_])?(extern|csimp)([^A-Za-z_]|$)'
forbid "no opaque or partial def" \
  '^[[:space:]]*(@\[[^]]*\][[:space:]]*)?((private|protected|noncomputable|unsafe)[[:space:]]+)*(opaque[[:space:]]|partial[[:space:]]+(def|instance|abbrev)[[:space:]])'
forbid "no debug options"    '(^|[^A-Za-z_.])debug\.[A-Za-z]'
# Redundancy/Hosting/Example.lean declares one tactic macro, `ex_tac`, which expands to
# `simp [...]; all_goals decide` to check the side conditions of a small worked example; it adds
# no axiom and no trusted code, and is the only file exempt from this check.
forbid "no macro, elab or syntax command (except ex_tac)" \
  '^[[:space:]]*(@\[[^]]*\][[:space:]]*)?((private|protected|scoped|local)[[:space:]]+)*(macro|macro_rules|elab|elab_rules|syntax|declare_syntax_cat)([[:space:]]|$)' \
  Redundancy/Hosting/Example.lean

# 4. The statement files import Mathlib and each other only.
r=0
for f in $MATHLIB_ONLY; do
  if grep -E '^import ' "$f" | grep -v -x -E 'import (Mathlib|Definitions\.BussThapen|Definitions\.ExtendedResolution|Definitions\.OtherSystems|Definitions\.Frege|PaperDefinitions|Statement)' | grep -q .; then r=1; fi
done
report "definitions, statements and Challenge.lean import Mathlib only" $r

# 5. Solution.lean proves exactly the statements listed in Challenge.lean.
a=$(grep -E '^theorem ' Challenge.lean | sed -E 's/^theorem ([A-Za-z0-9_]+) : ([A-Za-z0-9_]+) :=.*/\1 \2/' | sort)
b=$(grep -E '^theorem ' Solution.lean  | sed -E 's/^theorem ([A-Za-z0-9_]+) : ([A-Za-z0-9_]+) :=.*/\1 \2/' | sort)
[ "$a" = "$b" ]; report "Solution.lean and Challenge.lean list the same theorems with the same types" $?

# 6. No private paths or addresses.
if grep -rnIE --exclude-dir=.lake --exclude-dir=.git --exclude='check-*.log' --exclude=check.sh -- '/Users/|/home/[a-z]|[A-Za-z0-9._-]+@[A-Za-z0-9-]+\.[a-z]{2,}' . > /dev/null; then r=1; else r=0; fi
report "no private paths or e-mail addresses" $r

if [ $fail -eq 0 ]; then echo "ALL CHECKS PASSED"; else echo "SOME CHECKS FAILED"; fi
exit $fail
