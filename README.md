# Lean Formal Conjectures Proofs

Public repository of kernel-verified Lean 4 proofs, finite certificates, and companion release papers referenced by submissions to [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

## Packages

| Sequence / Problem | Lean Package | Toolchain | Public Theorems | Companion Paper |
|---|---|---|---|---|
| [OEIS A089676](https://oeis.org/A089676) (Cubic Acute Sets) | [`lean/cubic-acute-sets/`](lean/cubic-acute-sets/README.md) | `leanprover/lean4:v4.35.0` | 386 | [`docs/cubic-acute-sets/cubic-acute-sets.pdf`](docs/cubic-acute-sets/cubic-acute-sets.pdf) (Part I, [doi:10.5281/zenodo.24210870](https://doi.org/10.5281/zenodo.24210870)), [`docs/cubic-acute-sets-ii/cubic-acute-sets-ii.pdf`](docs/cubic-acute-sets-ii/cubic-acute-sets-ii.pdf) (Part II) |
| [OEIS A245211](https://oeis.org/A245211) (Sum of $d \cdot \tau(d)$ over proper divisors $d < n$) | [`lean/oeis-a245211/`](lean/oeis-a245211/README.md) | `leanprover/lean4:v4.35.0` | 200 | [`docs/oeis-a245211/oeis-a245211.pdf`](docs/oeis-a245211/oeis-a245211.pdf) |

## Verification

Each package under `lean/` builds standalone with zero external dependencies:

```bash
cd lean/cubic-acute-sets && lake clean && lake build
cd ../oeis-a245211 && lake clean && lake build
```

All exported theorems depend only on the standard Lean 4 kernel axioms `{propext, Classical.choice, Quot.sound}` (or a subset thereof), with zero `sorry`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`, or `set_option` escapes.

## License

All Lean 4 source code and verification scripts are licensed under the Apache License, Version 2.0 ([`LICENSE`](LICENSE), [`NOTICE`](NOTICE)). Release papers under `docs/` are licensed under CC-BY-4.0.
