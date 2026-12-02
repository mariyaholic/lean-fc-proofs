module

/-!
# Fixed points of the proper-divisor moment

For a positive integer $n$, let $\tau(n)$ count its positive divisors and let
$a(n)$ sum $d\,\tau(d)$ over the positive proper divisors $d$ of $n$.
Krizek's question for OEIS A245211 asks whether 21 is the only positive fixed point.
The statements below establish uniqueness in restricted ranges and give necessary
conditions on prime factorization. Unrestricted uniqueness remains open.
-/

@[expose] public section

namespace OeisA245211

/-- Linear range sum `f (a + 1) + f (a + 2) + ... + f (a + len)` used to
    prove the additivity of the balanced binary-tree range sum. -/
def sumRangeLinear (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => sumRangeLinear f a len + f (a + len + 1)

/-- Sum `f (a + 1) + ... + f (a + len)` by bisecting the interval while fuel
    remains and using the linear sum for any remaining interval. -/
def sumRangeBin (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | _, _, 0 => 0
  | _, a, 1 => f (a + 1)
  | 0, a, len + 2 => sumRangeLinear f a (len + 2)
  | fuel + 1, a, len + 2 =>
    let half := (len + 2) / 2
    sumRangeBin f fuel a half + sumRangeBin f fuel (a + half) ((len + 2) - half)

/-- Sum of `f 1 + f 2 + ... + f k` over `1 ≤ i ≤ k`. -/
def sumUpTo (f : Nat → Nat) (k : Nat) : Nat :=
  sumRangeBin f 16 0 k

/-- Decidable positive divisor test: `0 < d` and `d ∣ n`. -/
def dividesB (d n : Nat) : Bool :=
  0 < d && n % d == 0

/-- Weighted sum over positive divisors `d` of `n` in `1 ≤ d ≤ k`. -/
def sumDivUpTo (n : Nat) (w : Nat → Nat) (k : Nat) : Nat :=
  sumUpTo (fun d => if dividesB d n then w d else 0) k

/-- Weighted sum over all positive divisors `d ∣ n` (`1 ≤ d ≤ n`). -/
def sumDiv (n : Nat) (w : Nat → Nat) : Nat :=
  sumDivUpTo n w n

/-- Weighted sum over all proper positive divisors `d ∣ n` (`1 ≤ d < n`). -/
def sumProperDiv (n : Nat) (w : Nat → Nat) : Nat :=
  sumDivUpTo n w (n - 1)

/-- Number of positive divisors $\tau(n)$ for `n > 0` (OEIS A000005).
    At `n = 0` the summation range is empty and the value is zero. -/
def tau (n : Nat) : Nat :=
  sumDiv n (fun _ => 1)

/-- Proper-divisor moment $a(n) = \sum_{d \mid n,\, d < n} d \cdot \tau(d)$ (OEIS A245211). -/
def a (n : Nat) : Nat :=
  sumProperDiv n (fun d => d * tau d)

/-- Fixed-point predicate for OEIS A245211: $0 < n$ and $a(n) = n$. -/
def IsFixedPoint (n : Nat) : Prop :=
  0 < n ∧ a n = n

/-- Arithmetic primality predicate on `Nat`: `p ≥ 2` and every divisor of `p`
    is `1` or `p`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Search for the first divisor of `n` that is at least two, starting at
    `n - k` and continuing upwards through `n - 1`. Return `n` on exhaustion. -/
def leastFactorAux (n k : Nat) : Nat :=
  Nat.casesOn k n fun k =>
    let d := n - (k + 1)
    if 2 ≤ d ∧ d ∣ n then d else leastFactorAux n k

/-- Smallest divisor `≥ 2` of `n` (equals `n` if `n ≤ 1`). -/
def minFac (n : Nat) : Nat :=
  if n ≤ 1 then n else leastFactorAux n (n - 2)

/-- Every divisor returned by `leastFactorAux n k` for `n ≥ 2` is at least two. -/
theorem two_le_leastFactorAux (n : Nat) (hn : 2 ≤ n) (k : Nat) : 2 ≤ leastFactorAux n k :=
  Nat.recOn k hn fun k ih =>
    if h : 2 ≤ n - (k + 1) ∧ (n - (k + 1)) ∣ n then
      Eq.mpr (congrArg (2 ≤ ·) (ite_eq_left h)) h.1
    else
      Eq.mpr (congrArg (2 ≤ ·) (ite_eq_right h)) ih

/-- For every `n`, `minFac (n + 2) ≥ 2`. -/
theorem two_le_minFac (n : Nat) : 2 ≤ minFac (n + 2) :=
  Eq.mpr
    (congrArg (2 ≤ ·) (ite_eq_right (Nat.not_le_of_lt (Nat.succ_lt_succ (Nat.zero_lt_succ n)))))
    (two_le_leastFactorAux (n + 2) (Nat.le_add_left 2 n) (n + 2 - 2))

/-- Total prime factor count with multiplicity $\Omega(n)$ (OEIS A001222).
    Each division by the least prime factor removes one occurrence of a prime.
    The count for `1` is zero, and `0` is assigned zero by convention. -/
def omegaBig : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    let p := minFac (n + 2)
    1 + omegaBig ((n + 2) / p)
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (Nat.zero_lt_succ (n + 1)) (two_le_minFac n)

/-- The only fixed point up to 150 is 21. -/
theorem fixedPoint_iff_eq_21_upto_150 (n : Nat) (hn1 : 1 ≤ n) (hn150 : n ≤ 150) :
    IsFixedPoint n ↔ n = 21 := by sorry

/-- Positive powers of primes are never fixed points. -/
theorem ne_self_of_prime_pow {p k : Nat} (hp : IsPrime p) (hk : 1 ≤ k) :
    a (p ^ k) ≠ p ^ k := by sorry

/-- Among multiples of three, 21 is the only fixed point. The hypothesis also
    allows zero, which is excluded by the positivity condition in `IsFixedPoint`. -/
theorem three_dvd_fixedPoint_iff_eq_21 (n : Nat) (h3 : 3 ∣ n) :
    IsFixedPoint n ↔ n = 21 := by sorry

/-- At a fixed point with even divisor count, the exact exponent of any prime
    is zero or one modulo four. A prime that does not divide `n` has exponent zero. -/
theorem exact_exponent_mod_four_of_isFixedPoint {n p e : Nat}
    (hfp : IsFixedPoint n) (htau_even : tau n % 2 = 0)
    (hp : IsPrime p) (hdvd : p ^ e ∣ n) (hndvd : ¬ (p ^ (e + 1) ∣ n)) :
    e % 4 = 0 ∨ e % 4 = 1 := by sorry

/-- The only fixed point with at most four prime factors counted with multiplicity is 21. -/
theorem fixedPoint_eq_21_of_omegaBig_le_four {n : Nat}
    (hfp : IsFixedPoint n) (ho : omegaBig n ≤ 4) :
    n = 21 := by sorry

/-- The only fixed point with at most five prime factors counted with multiplicity is 21. -/
theorem fixedPoint_eq_21_of_omegaBig_le_five {n : Nat}
    (hfp : IsFixedPoint n) (ho : omegaBig n ≤ 5) :
    n = 21 := by sorry

/-- The only fixed point with at most six prime factors counted with multiplicity is 21. -/
theorem fixedPoint_eq_21_of_omegaBig_le_six {n : Nat}
    (hfp : IsFixedPoint n) (ho : omegaBig n ≤ 6) :
    n = 21 := by sorry

end OeisA245211

end
