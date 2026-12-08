# Hygiene report

## How to reproduce

```
lake exe cache get
./check.sh            # or: rm -rf .lake/build && ./check.sh, for a cold build
```

`check.sh` prints one `PASS` or `FAIL` line per check, then `ALL CHECKS PASSED` or
`SOME CHECKS FAILED`, and exits with a non-zero status if a check fails. `./check.sh --no-build`
skips step 1.

## What `check.sh` checks

1. **Build.** `lake build` (the default target `Redundancy`, which includes `Solution.lean`)
   exits with status 0, and its log (`check-build.log`) contains no `warning:`.
2. **Axioms.** `scripts/PrintAxioms.lean` compiles; it contains one `#print axioms` for each of
   the 108 theorems of `Solution.lean` and for 79 theorems of the library `Redundancy/` behind
   them, four of which are behind Theorem 16(a) for DBC⁻ and `Res(k)` (187 in all), and
   the log (`check-axioms.log`) contains one report for each. Every reported axiom is one of
   `propext`, `Classical.choice`, `Quot.sound`.
3. **Forbidden tokens**, searched in `Definitions/`, `PaperDefinitions.lean`, `Statement.lean`,
   `Solution.lean`, `Redundancy.lean`, `Redundancy/` and `scripts/` (every source file except
   `Challenge.lean`):
   * `sorry`;
   * `axiom` declarations;
   * `native_decide`;
   * `set_option`;
   * `unsafe`, `implemented_by`;
   * the attributes `extern` and `csimp`;
   * `opaque` declarations and `partial def`;
   * `debug.` options;
   * `macro`, `macro_rules`, `elab`, `elab_rules`, `syntax` and `declare_syntax_cat` commands.

   The last four patterns are anchored to attributes and to the start of a command, so that the
   same words inside comments do not count. One file is exempt from the last check:
   `Redundancy/Hosting/Example.lean` declares a tactic macro `ex_tac`, which expands to
   `simp [...]; all_goals decide` and discharges the side conditions of a small worked example.
4. **Imports of the statement files.** `Definitions/*.lean`, `PaperDefinitions.lean`,
   `Statement.lean` and `Challenge.lean` import only Mathlib and one another.
5. **Challenge and solution agree.** `Solution.lean` and `Challenge.lean` declare the same
   theorems with the same types (108 theorems).
6. **No private data.** No file contains a home-directory path or an e-mail address.

## Expected axioms

Every theorem listed in `scripts/PrintAxioms.lean` depends on `propext`, `Classical.choice` and
`Quot.sound`, or on a subset of them; `AXIOMS.md` records the output. `sorry` would appear as
`sorryAx`, and `native_decide` as `Lean.ofReduceBool` or `Lean.trustCompiler`.

## `Challenge.lean`

`Challenge.lean` states the theorems of `Solution.lean` with `sorry` in place of the proofs, for
the Comparator tool (`comparator.json`). It is the only file that contains `sorry` and is not a
default build target; `lake build Challenge` builds it with one `declaration uses sorry` warning
per theorem.

## Last recorded run

The last full run of `./check.sh` on the sources listed in `sources.sha256` was an incremental
build. `check-build.log` is its build log: `Build completed successfully (9127 jobs).`, no
warning. That run printed 187 axiom reports and `ALL CHECKS PASSED`; its terminal output was not
saved. `check-axioms.log` is rewritten by every run of `check.sh`, also by `./check.sh
--no-build`, so the copy in this directory is that of the most recent run on the same sources,
not necessarily of the run that wrote `check-build.log`. `leanchecker.log` and `comparator.log`
were produced from the same sources; each records the sha256 of `sources.sha256`.

The only cold build (`rm -rf .lake/build && ./check.sh`, Mathlib's build products present) was
made on an earlier state of the sources, before the statements added from
`Redundancy/Bridge/Answers.lean` onwards, and before the forbidden-token patterns for `extern`,
`csimp`, `opaque`, `partial def`, `debug.`, `macro`, `elab` and `syntax` were added to
`check.sh`. Its log was not kept, so no wall time or job count of a cold build is recorded. The
incremental runs made after each later addition were not logged either.

## Continuous integration

The workflow `.github/workflows/build.yml`, at the root of the repository, builds the library on
every push and pull request and then runs `./check.sh --no-build`. The independent kernel replay
and the Comparator run are not part of it; they are recorded in `leanchecker.log` and
`comparator.log` (see `REFEREE.md`, section 6).

## Not done

* Many internal declarations and namespaces of the library keep working names (for example
  `structure3J`, `DRATvsER`), and module paths agree with namespaces only for the main
  developments.
