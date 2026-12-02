# `fc-bridges`: Mathlib Statement Bridges for `google-deepmind/formal-conjectures`

This Lean 4 package (`leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`) bridges the standalone zero-dependency certificate packages in this repository to the exact Mathlib statement types used in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

## Modules

| Module | Upstream Target | Certified Theorems |
|---|---|---|
| `FcBridges.SidonC1a` | `FormalConjectures/OptimizationConstants/1a.lean` | `c1a_le_certified`, `mem_Ico_c1a`, `c1a_upper_bound` |
| `FcBridges.MubPhase` | `FormalConjectures/OpenQuantumProblems/13.lean` | `hasMUBs_of_muAtLeast`, `mub_dim{12,36,48,96,108,192,648}` |
| `FcBridges.AmeMds` | `FormalConjectures/OpenQuantumProblems/35.lean` | `existsAME_of_evenTableau`, `existsAME_of_oddTableau`, `ame_{18_11,17_11,18_13,17_13}_exists` |
| `FcBridges.Kissing` | `FormalConjectures/OEIS/257479.lean` | `kissing_11_config`, `kissing_13_config` |
| `FcBridges.CirculantWeighing` | `FormalConjectures/Other/CirculantWeighingMatrix.lean` | `cw_2026_existence_36`, `no_cw_858_361`, `cw_2026_nonexistence_119`, `prime_power_multiplier_fixed_translate` |

## Build

```bash
cd lean/fc-bridges
lake exe cache get
LEAN_NUM_THREADS=1 lake build
```

All exported theorems depend only on the standard Lean 4 kernel axioms `{propext, Classical.choice, Quot.sound}`.
