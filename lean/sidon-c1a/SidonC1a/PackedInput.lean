module

public import SidonC1a.PackedSquare

@[expose] public section

namespace SidonC1a

def digit (base p i : Nat) : Nat := (p / base ^ i) % base

def boundedDigit (base p n i : Nat) : Nat :=
  if i < n then digit base p i else 0

theorem digit_lt (base p i : Nat) (hb : 0 < base) : digit base p i < base := by
  exact Nat.mod_lt _ hb

theorem boundedDigit_lt (base p n i : Nat) (hb : 0 < base) :
    boundedDigit base p n i < base := by
  simp only [boundedDigit]
  split
  · exact digit_lt base p i hb
  · exact hb

theorem boundedDigit_support (base p n i : Nat) (hi : n ≤ i) :
    boundedDigit base p n i = 0 := by
  simp [boundedDigit, Nat.not_lt.mpr hi]

theorem packed_digits_mod (base p n : Nat) :
    packed base n (digit base p) = p % base ^ n := by
  induction n with
  | zero => simp [packed, sumUp, Nat.mod_one]
  | succ n ih =>
    simp only [packed, sumUp] at ih ⊢
    rw [ih, Nat.pow_succ, Nat.mod_mul]
    simp only [digit, Nat.mul_comm]

theorem packed_bounded_digits (base p n : Nat) (hp : p < base ^ n) :
    packed base n (boundedDigit base p n) = p := by
  unfold packed
  rw [sumUp_congr (g := fun i => digit base p i * base ^ i)
    (fun i hi => by simp [boundedDigit, hi])]
  change packed base n (digit base p) = p
  rw [packed_digits_mod, Nat.mod_eq_of_lt hp]

end SidonC1a
