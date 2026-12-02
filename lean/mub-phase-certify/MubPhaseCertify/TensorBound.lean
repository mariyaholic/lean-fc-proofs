module

public import Std

@[expose] public section

namespace MubPhaseCertify

/-- The largest power of p dividing n, for p ≥ 2 and n > 0.
Each successful division consumes one unit of fuel. -/
def fullPower (p n : Nat) : Nat → Nat
  | 0 => 1
  | fuel + 1 => if n % p == 0 then p * fullPower p (n / p) fuel else 1

/-- The prime-power tensor bound 1 + min {p^v_p(d) : prime p dividing d}, for d ≥ 2. -/
def tensorBound (d : Nat) : Nat :=
  1 + (List.range (d+1)).foldl (fun least p =>
    if 2 ≤ p && d % p == 0 && (List.range (p-2)).all (fun k => p % (k+2) != 0)
    then min least (fullPower p d d)
    else least) d

theorem gain12 : tensorBound 12 = 4 ∧ tensorBound 12 < 5 := by decide +kernel
theorem gain36 : tensorBound 36 = 5 ∧ tensorBound 36 < 7 := by decide +kernel
theorem gain48 : tensorBound 48 = 4 ∧ tensorBound 48 < 6 := by decide +kernel
theorem gain96 : tensorBound 96 = 4 ∧ tensorBound 96 < 6 := by decide +kernel
theorem gain108 : tensorBound 108 = 5 ∧ tensorBound 108 < 7 := by decide +kernel
theorem gain192 : tensorBound 192 = 4 ∧ tensorBound 192 < 6 := by decide +kernel
theorem gain648 : tensorBound 648 = 9 ∧ tensorBound 648 < 10 := by decide +kernel

end MubPhaseCertify
