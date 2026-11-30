# Lean Formal Conjectures Proofs

Public repository of kernel-verified Lean 4 proofs, finite certificates, Mathlib statement bridges, and companion release papers referenced by submissions to [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

## Standalone Packages

Each package below builds standalone with zero external dependencies and depends only on the standard Lean 4 kernel axioms `{propext, Classical.choice, Quot.sound}` (or a subset thereof), with zero `sorry`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`, or `set_option` escapes.

| Problem / Sequence | Lean Package | Toolchain | Companion Paper |
|---|---|---|---|
| [OEIS A089676](https://oeis.org/A089676) (Cubic Acute Sets) | [`lean/cubic-acute-sets/`](lean/cubic-acute-sets/README.md) | `leanprover/lean4:v4.35.0` | [`Part I`](docs/cubic-acute-sets/cubic-acute-sets.pdf) ([doi:10.5281/zenodo.24210870](https://doi.org/10.5281/zenodo.24210870)), [`Part II`](docs/cubic-acute-sets-ii/cubic-acute-sets-ii.pdf), [`Part III`](docs/cubic-acute-sets-iii/cubic-acute-sets-iii.pdf) |
| [OEIS A245211](https://oeis.org/A245211) ($\sum_{d \mid n, d < n} d \cdot \tau(d)$) | [`lean/oeis-a245211/`](lean/oeis-a245211/README.md) | `leanprover/lean4:v4.35.0` | [`docs/oeis-a245211/oeis-a245211.pdf`](docs/oeis-a245211/oeis-a245211.pdf) |
| Tao Optimization Constant 1a (Sidon Autoconvolution $C_{1a}$) | [`lean/sidon-c1a/`](lean/sidon-c1a/README.md) | `leanprover/lean4:v4.35.0` | [`docs/sidon-c1a/sidon-c1a.pdf`](docs/sidon-c1a/sidon-c1a.pdf) |
| Open Quantum Problem 13 (Mutually Unbiased Bases) | [`lean/mub-phase-certify/`](lean/mub-phase-certify/README.md) | `leanprover/lean4:v4.35.0` | [`docs/mub-phase-certify/mub-phase-certify.pdf`](docs/mub-phase-certify/mub-phase-certify.pdf) |
| Open Quantum Problem 35 (Absolutely Maximally Entangled States) | [`lean/ame-mds-certify/`](lean/ame-mds-certify/README.md) | `leanprover/lean4:v4.35.0` | [`docs/ame-mds-certify/ame-mds-certify.pdf`](docs/ame-mds-certify/ame-mds-certify.pdf) |
| Open Quantum Problem 2 (3-Copy Werner NPT Bound Entanglement) | [`lean/werner-3copy-certify/`](lean/werner-3copy-certify/README.md) | `leanprover/lean4:v4.35.0` | [`docs/werner-3copy-certify/werner-3copy-certify.pdf`](docs/werner-3copy-certify/werner-3copy-certify.pdf) |
| Circulant Weighing Matrices (36 Existence + 119 Nonexistence Cases) | [`lean/cw-2026-certify/`](lean/cw-2026-certify/README.md), [`lean/cw-2026-nonexist/`](lean/cw-2026-nonexist/README.md) | `leanprover/lean4:v4.35.0` | [`docs/cw-2026/cw-2026.pdf`](docs/cw-2026/cw-2026.pdf) |
| [OEIS A001116](https://oeis.org/A001116) (Kissing Numbers $d=11, 13$ & Leech Components) | [`lean/kissing-codes-certify/`](lean/kissing-codes-certify/README.md) | `leanprover/lean4:v4.35.0` | [`docs/kissing-codes-certify/kissing-codes-certify.pdf`](docs/kissing-codes-certify/kissing-codes-certify.pdf) |
| Qubit Quantum Hamming Bound (`arXiv:2606.15558v1`) | [`lean/qhb-qubit-certify/`](lean/qhb-qubit-certify/README.md) | `leanprover/lean4:v4.35.0` | [`docs/qhb-qubit-certify/qhb-qubit-certify.pdf`](docs/qhb-qubit-certify/qhb-qubit-certify.pdf) |

## Mathlib Statement Bridges (`lean/fc-bridges/`)

[`lean/fc-bridges/`](lean/fc-bridges/README.md) targets `leanprover/lean4:v4.33.1` with Mathlib `v4.33.1` (matching `google-deepmind/formal-conjectures`) and proves the verbatim Mathlib definitions used in `google-deepmind/formal-conjectures` directly from the standalone certificates above:

- `FcBridges.SidonC1a`: `Constant1a.C1a ≤ 161356128776814592 / 107374188298240081`, closing `mem_Ico_c1a` (`< 1.5028628587`) and `c1a_upper_bound` (`≤ 1.5029`).
- `FcBridges.MubPhase`: `OpenQuantumProblem13.HasMUBs` for `(12, 5)`, `(36, 7)`, `(48, 6)`, `(96, 6)`, `(108, 7)`, `(192, 6)`, and `(648, 10)`.
- `FcBridges.AmeMds`: general odd-prime Weyl–Heisenberg stabilizer projector bridge (`existsAME_of_evenTableau`, `existsAME_of_oddTableau`) and `OpenQuantumProblem35.ExistsAME` for `(18, 11)`, `(17, 11)`, `(18, 13)`, and `(17, 13)` (`(12, 5)` is certified in standalone `lean/ame-mds-certify/` and already solved upstream in `35.lean`).
- `FcBridges.Kissing`: Euclidean unit-sphere kissing configurations `IsKissingConfig 11 604` and `IsKissingConfig 13 1146`.
- `FcBridges.CirculantWeighing`: `Matrix (Fin n) (Fin n) ℤ` bridges for all 36 proper existence cases, all 119 nonexistence cases, and `prime_power_multiplier_fixed_translate`.

## Verification

```bash
# Standalone zero-dependency packages (example):
cd lean/sidon-c1a && lake clean && lake build

# Mathlib bridges matching google-deepmind/formal-conjectures (v4.33.1):
cd lean/fc-bridges && lake exe cache get && lake build
```

## License

All Lean 4 source code and verification scripts are licensed under the Apache License, Version 2.0 ([`LICENSE`](LICENSE), [`NOTICE`](NOTICE)). Release papers under `docs/` are licensed under CC-BY-4.0.
