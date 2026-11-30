# Circulant weighing matrix nonexistence certificates

This Lean package proves nonexistence for **119 distinct order–weight pairs**. The August 2026 multiplier-orbit certificates cover 118 pairs. A parity contraction proves the September case `CW(858,361)`. The case inventory comes from the [repository CSV](../../data/cw_unreviewed_2026_results.csv).

| Weight | August cases | September cases |
| ---: | ---: | ---: |
| 121 | 2 | 0 |
| 169 | 27 | 0 |
| 256 | 3 | 0 |
| 289 | 41 | 0 |
| 361 | 45 | 1 |

## Theorems

Import `CwNonexistCertify` and open the namespace of the same name. Each case has a theorem named `noCW_n_k`, where `n` is the order and `k` is the weight. The table `certified2026` stores all 119 triples `(n, s, p)`, where the weight is `s*s` and `p` is the prime multiplier. The August subset is `cases2026`.

```lean
import CwNonexistCertify
open CwNonexistCertify

example : ∀ a, ¬ IsCW 858 361 a := noCW_858_361

example {n s p : Nat} (h : (n, s, p) ∈ certified2026) :
    ∀ a, ¬ IsCW n (s*s) a := all_certified_2026 h
```

`IsCW n k a` describes the first row of a circulant matrix. Its entries lie in `{-1, 0, 1}`, exactly `k` are nonzero, and the periodic autocorrelation equals `k` at zero and vanishes at every other shift.

`prime_power_multiplier` proves that, for prime `p` coprime to `n`, every CW row of weight `p^e` admits a shift `u` with `a (p*i + u) = a i` for all indices modulo `n`. For weight `p^(2*r)`, `prime_power_multiplier_fixed_translate` gives a translate fixed by multiplication by `p`. See Arasu, Gordon and Zhang, [Theorem 2.4](https://www.riversideresearch.org/uploads/2021ArasuGordonZhang-Reprint-CWPaper.pdf).

For an invariant row, the positive and negative entries occupy disjoint unions of multiplier orbits. Up to exchanging signs, their sizes must be `(s*s+s)/2` and `(s*s-s)/2`. Lean checks that the listed walks partition all indices, then checks both counts together using a bit table.

For order 858, the even and odd index classes each have the multiplier orbits of order 429. Multiplying the odd entries by −1 preserves the CW conditions. The original and modified row sums both have absolute value 19, so one parity class has equally many positive and negative entries. Lean checks all 172 possible counts in that class against the required counts in the other class.

## Verification

The package uses [Lean 4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0) and its standard library. Run the following commands from this directory.

```sh
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 lake --wfail clean && LEAN_NUM_THREADS=1 lake --wfail build
lake env leanchecker CwNonexistCertify
```

Run the two Python checks from the repository root.

```sh
python3 scripts/audit_cw_nonexist.py
python3 solver/verify_cw_nonexist.py
```

The audit checks the dependencies of each public theorem. The independent verifier reconstructs the 118 August orbit partitions from the CSV and checks all 316 affine shift classes. For order 858 it replays contractions to both the two- and six-element quotients. Its additional September calculations lie outside the count of 119 Lean certificates.
