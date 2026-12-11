# formal-math

Machine-checked Lean 4 formalizations published by DatacenterDotDev. Each subdirectory is
self-contained: a paper and a Lake project with its own toolchain pin, README and build
instructions.

| Project | Statement | Lean / Mathlib |
|---|---|---|
| [`lower-bounds-for-substitution-redundancy/`](lower-bounds-for-substitution-redundancy/) | With high probability, an unsatisfiable random 3-XOR system needs SR⁻ refutations of size 2^Ω(n) but has a polynomial-size Frege refutation, so SR⁻ does not simulate Frege systems; with deletion, DBC⁻, …, DSR⁻ are equivalent, on formulas in which every variable occurs, to in-place extended resolution. This answers two questions of Buss and Thapen (Tristen Harr, [paper](lower-bounds-for-substitution-redundancy/paper/paper.pdf) in the folder) | `leanprover/lean4:v4.33.1` / Mathlib `0df444a` |

## Lower bounds for substitution redundancy

* [`paper/paper.pdf`](lower-bounds-for-substitution-redundancy/paper/paper.pdf): the paper,
  *Lower Bounds for Substitution Redundancy and Equivalence with In-Place Extended Resolution*
  (LaTeX source alongside).
* [`lean/`](lower-bounds-for-substitution-redundancy/lean/): the Lean 4 formalisation. Start
  with its [README](lower-bounds-for-substitution-redundancy/lean/README.md);
  [`Statement.lean`](lower-bounds-for-substitution-redundancy/lean/Statement.lean) holds every
  result as a `Prop`, [`Solution.lean`](lower-bounds-for-substitution-redundancy/lean/Solution.lean)
  proves them, and [`REFEREE.md`](lower-bounds-for-substitution-redundancy/lean/REFEREE.md) maps
  the paper's numbering to the Lean names.

To check it yourself (needs [elan](https://github.com/leanprover/elan)):

```
cd lower-bounds-for-substitution-redundancy/lean && lake exe cache get && ./check.sh
```

The last line of the output is expected to be `ALL CHECKS PASSED`. The theorems use no axioms
other than `propext`, `Classical.choice` and `Quot.sound`.

## Citing

Cite the paper, and name the commit if you rely on the Lean sources. GitHub's *Cite this
repository* button gives the same entry in APA and BibTeX from [`CITATION.cff`](CITATION.cff).

```bibtex
@unpublished{Harr2026SubstitutionRedundancy,
  author = {Harr, Tristen},
  title  = {Lower Bounds for Substitution Redundancy and Equivalence with
            In-Place Extended Resolution},
  year   = {2026},
  month  = dec,
  note   = {Manuscript with Lean~4 formalization,
            folder \texttt{lower-bounds-for-substitution-redundancy}.
            First presented and distributed in print on 7 December 2026},
  url    = {https://github.com/Brahmastra-Labs/formal-math}
}
```

The results were first presented publicly on the evening of 2026-12-07 (US Pacific time), at
Session 3 of the Future of Compilers & Programming Languages Working Group, where printed copies
of the paper were handed out. The [recording](https://www.youtube.com/watch?v=nVUpfAkzylk) was
published on YouTube on 2026-12-08 at 21:09:21 UTC (13:09:21 PST), and the paper and the Lean
sources have been public in this repository since 2026-12-08.

## License

MIT, see [LICENSE](LICENSE).
