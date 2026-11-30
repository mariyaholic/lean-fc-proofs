# Certificates for 36 circulant weighing matrix cases

This Lean 4.35.0 package proves existence and properness for all 39 stored representatives across the 36 parameter pairs selected by `explicit_matrix_in_dataset=yes` in the 2026 CSV. The La Jolla dataset stores four representatives for CW(182,81) under the key `CW(182,9)` and one for each other pair. A key `CW(n,s)` corresponds to the mathematical weight `k = s²`. The certificates establish existence for the listed supports. Classification up to equivalence is a separate question. [La Jolla dataset, pinned revision](https://github.com/dmgordo/circulant-weighing-matrices/blob/a0b0e52c720bf9719941e4ab129728f067107cf8/cwm.json)

## What Lean proves

For each pair, `CwCertify.cw_<n>_<k>_exists` proves `ExistsCW n k` and `CwCertify.cw_<n>_<k>_proper_exists` proves `ExistsProperCW n k`. The theorem `CwCertify.all2026` collects all 36 proper existence statements. Each representative has its own proof about the two explicit lists.

`IsCW` requires a positive order, bounded disjoint supports without repetitions, the stated weight and the periodic dot product at every shift. For the signed first row $v$, `rowDot_identity` proves that the matrix with entries $v((j+n-i)\bmod n)$ has row Gram matrix $kI_n$. `ProperSupport` rules out containment of the support in a single residue class modulo any divisor of $n$ greater than one. [Definitions used by the repository](https://dmgordon.org/circulant-weighing-matrices/)

The checker evaluates the first-row polynomial and its reversal at a power-of-two base $B>n+k+2$, using shifts to construct their terms. Reduction modulo $B^n-1$ wraps exponents cyclically. `correlation_product` proves that this product is congruent to the evaluation of the full cyclic correlation polynomial. The bound on $B$ ensures that a zero residue for the polynomial of coefficient errors forces every signed error to vanish. `checkCW_sound` transfers the computed result to `IsCW`. `Refutations.lean` proves rejection of invalid supports, incorrect weights and failed dot products.

## Reproduce the certificates

With Elan installed, run these commands from the repository root. The build uses only the Lean distribution and the included witness modules. [Lean 4, de Moura and Ullrich (2021)](https://doi.org/10.1007/978-3-030-79876-5_37)

```sh
cd lean/cw-2026-certify
elan toolchain install leanprover/lean4:v4.35.0
export LEAN_NUM_THREADS=1
lake clean
lake build --wfail
```

From the repository root, use Python 3.9 or later to reproduce the independent check. The script validates the input hashes, computes all dense periodic dot products, checks the gcd of the support differences with the order and compares the text of every generated module. Omit `--check` to regenerate the modules.

```sh
curl -fL https://raw.githubusercontent.com/dmgordo/circulant-weighing-matrices/a0b0e52c720bf9719941e4ab129728f067107cf8/cwm.json -o /tmp/cwm.json
python3 solver/verify_cw_2026.py --cwm-json /tmp/cwm.json --check
python3 scripts/audit_cw_2026.py
```

After building the package, run a kernel benchmark from the package directory. Choose `packed` for polynomial multiplication, `sparse` for explicit ordered support differences or `full` for the complete CW checker. The cases `98`, `381` and `990` use actual representatives. The `stress` case embeds the weight-361 row from order 381 into order 990 and checks that it fails. Each invocation times a fresh kernel reduction and checks the resulting Boolean.

```sh
CW_METHOD=packed CW_CASE=381 LEAN_NUM_THREADS=1 lake env lean bench/Compare.lean
CW_METHOD=sparse CW_CASE=381 LEAN_NUM_THREADS=1 lake env lean bench/Compare.lean
CW_METHOD=full CW_CASE=stress LEAN_NUM_THREADS=1 lake env lean bench/Compare.lean
```
