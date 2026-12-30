# Long-range orientational order in two-dimensional Lennard–Jones crystals

Xulei Sun (Yale University) and Ruiyang Hu (Shanghai Jiao Tong University)

This is the Lean 4 proof of Theorem 1.1 of the [paper](../main.pdf),
version 2. It covers real exponents `6 ≤ n < m`. For each sufficiently
small fixed positive tolerance, the constants are uniform on a compact
interval of chemical potentials above the ground-state energy.

| Result | Declaration in [Main.lean](Main.lean) |
| --- | --- |
| Theorem 1.1 | `Orient.theorem11 : Orient.Main` |
| Theorem 1.1 with all compatible marks and Corollary 9.1 | `Orient.theorem11_full : Orient.Full` |
| No long-range positional order | `Orient.corollary91` |
| Ordinary limits for every Gibbs state in the stated range | `Orient.uniform_limits : Orient.UniformLimits` |

[Statement.lean](Statement.lean) defines the model, observables and
quantifiers. `Orient.Order` requires the two limits, the ratio and count
bounds, the one-point estimate and broken rotational symmetry on one
translation-invariant Gibbs measure. Both limits are taken as the norm of
the displacement tends to infinity at fixed inverse temperature.
[COVERAGE.md](COVERAGE.md) maps the numbered results to proofs, including
the auxiliary estimates proved in a different form or bypassed.

## Build

Use the toolchain in `lean-toolchain` (Lean 4.34.1) and a C toolchain
for the certificate checkers. The [manifest](lake-manifest.json) pins
Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612` and records its
dependencies. Run in this directory:

```sh
export LEAN_NUM_THREADS=4
lake build
lake env lean Audit.lean
```

Lake builds `Main` and its imports. A fresh installation needs access to
the pinned packages. The measured builds used the existing dependency
cache with an empty project build directory. No compiled files from
another Lennard–Jones project are needed.

### Measured runs

Both runs used Linux x86-64, four CPU cores and Lean 4.34.1. Each build
completed all 6,814 Lake jobs. Both commands exited successfully in each
run, and the audit outputs were byte-for-byte identical.

| Source tree | Build time | Build max RSS (KiB) | Audit time | Audit max RSS (KiB) |
| --- | ---: | ---: | ---: | ---: |
| Original | 1:50:48 | 5,526,348 | 12.66 s | 4,997,980 |
| Public copy | 1:34:40 | 5,516,720 | 10.57 s | 4,908,148 |

Times are elapsed wall time. Maximum resident set size is the value
reported by GNU `time -v` for each command, not a sum over concurrent
processes. Both builds emitted warnings in the included `LJ`, `LJLocal`,
`LJLow` and `LJExp` sources, including deprecated names and unused
simplification arguments.

## Audit and trust assumptions

[Audit.lean](Audit.lean) checks the transitive axiom dependencies of each
declaration in every project module imported by `Main`, including `Main`
itself, private declarations and generated declarations. It fails on an
unexpected axiom or a missing certificate. After `All declarations passed.`
it prints the dependencies of selected results, ending with both versions
of Theorem 1.1.

The [audit output](audit-output.txt) covers 2,692 modules and 41,850
declarations, including 32,014 theorems. Of these declarations, 41,581 use
at most `propext`, `Classical.choice` and `Quot.sound`. The two main
proofs also depend on 25 existing `native_decide` certificates in
[`LJ/Cert`](LJ/Cert) for the sharp auxiliary functions. Their exact names
are listed in the audit. These computations rely on the Lean compiler and
runtime. The four files in [`data`](data) are inputs to the checkers.

For example, the proofs of Lemmas 2.1, 4.2 and 6.1, Proposition 4.3 and
Corollary 9.1 use only the three standard axioms. The static estimate uses
the numerical certificates. These dependencies pass through the defective
mass estimate, the exchange and evolution estimates, and the finite-period
bound to Theorem 1.1.

## Sources

`Order` and `Orient` contain the multiscale argument. `SunHu` includes
the static estimates, geometric and probabilistic tools used in this
proof. The required parts of the authors' crystallization and
low-temperature libraries are included in `LJ`, `LJLocal`, `LJLow`,
`LJExp` and `LJCheck`. See also [Sun and Hu, version 3](https://doi.org/10.5281/zenodo.25646155),
reference [SH] in the paper. The common definitions and imports have
been aligned, and only modules needed for this project are included.

The code is licensed under [Apache 2.0](../LICENSE). The seven source
files from the OpenAI mathematics repository are listed in
[OAI/VENDORED_FILES.txt](OAI/VENDORED_FILES.txt) and retain their
[notice](OAI/NOTICE.md) and [license](OAI/LICENSE).
