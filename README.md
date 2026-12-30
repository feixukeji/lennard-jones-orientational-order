# Long-range orientational order in two-dimensional Lennard–Jones crystals

Xulei Sun (Yale University) and Ruiyang Hu (Shanghai Jiao Tong University)

[Paper, version 2](main.pdf) · [LaTeX source](main.tex) · [Lean statements](lean/Statement.lean) · [Coverage](lean/COVERAGE.md)

This repository contains version 2 of the paper (27 December 2026)
and the Lean proof of Theorem 1.1. For real exponents $m>n\ge 6$ at
sufficiently low positive temperature, there is a translation-invariant
Gibbs measure with long-range sixfold bond order. The bond and particle
count correlations have limits at infinite separation. The ratio of the
limits and the normalized one-point order are at least $1-C/\beta$ on
the same measure, which breaks rotational symmetry. The constants are
uniform on compact intervals of chemical potentials above the ground-state
energy.

The proof is `Orient.theorem11 : Orient.Main` in
[lean/Main.lean](lean/Main.lean). `Orient.theorem11_full` also gives
the bounds for all compatible local marks and the absence of long-range
positional order in the sense of Corollary 9.1.

## Verification

Use Lean 4.34.1 and the Mathlib revision pinned in `lean/lake-manifest.json`.
With the pinned dependencies available, run:

```sh
cd lean
export LEAN_NUM_THREADS=4
lake build
lake env lean Audit.lean
```

The [audit](lean/audit-output.txt) checks 41,850 declarations. Both main
results use the three standard Lean axioms and the 25 native certificates
from the sharp auxiliary function proof. See the [Lean README](lean/README.md)
for the build measurements, dependency versions and trust assumptions.

## Licenses

The [paper](LICENSE-paper.md) is licensed under CC BY 4.0 and the
[code](LICENSE) under Apache 2.0. The vendored OpenAI mathematics files
retain their [license and attribution](lean/OAI/NOTICE.md).
