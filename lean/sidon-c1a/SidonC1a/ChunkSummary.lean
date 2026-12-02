module

public import SidonC1a.PackedInput

@[expose] public section

namespace SidonC1a

theorem base_mod_pred (base : Nat) (hb : 3 ≤ base) : base % (base - 1) = 1 := by
  have h : base = (base - 1) + 1 := by omega
  conv => lhs; rw [h]
  rw [Nat.add_mod]
  simp [Nat.mod_eq_of_lt (by omega : 1 < base - 1)]

theorem packed_mod_pred (base n : Nat) (f : Nat → Nat) (hb : 3 ≤ base) :
    packed base n f % (base - 1) = sumUp f n % (base - 1) := by
  have hbase : base % (base - 1) = 1 := by
    exact base_mod_pred base hb
  have hone : 1 % (base - 1) = 1 := Nat.mod_eq_of_lt (by omega)
  unfold packed
  induction n with
  | zero => simp [sumUp]
  | succ n ih =>
    simp only [sumUp]
    rw [Nat.add_mod, Nat.add_mod, ih, Nat.mul_mod, Nat.pow_mod, hbase]
    simp [hone]

theorem packed_sum_eq (base n p total bound : Nat)
    (hb : 3 ≤ base) (hp : p < base ^ n)
    (hf : ∀ i, i < n → boundedDigit base p n i ≤ bound)
    (hsmall : n * bound < base - 1) (htotal : p % (base - 1) = total) :
    sumUp (boundedDigit base p n) n = total := by
  have hsum : sumUp (boundedDigit base p n) n ≤ n * bound := by
    rw [← sumUp_const bound n]
    exact sumUp_le _ _ n hf
  have hmod := packed_mod_pred base n (boundedDigit base p n) hb
  rw [packed_bounded_digits base p n hp, htotal, Nat.mod_eq_of_lt (by omega)] at hmod
  exact hmod.symm

end SidonC1a
