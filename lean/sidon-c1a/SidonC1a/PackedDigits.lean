module

public import SidonC1a.PackedSquare

@[expose] public section

namespace SidonC1a

def series (base : Nat) (f : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => f start + base * series base f (start + 1) n

theorem series_digit (base : Nat) (f : Nat → Nat) (start n m : Nat)
    (hb : 0 < base) (hf : ∀ i, f i < base) (hm : m < n) :
    (series base f start n / base ^ m) % base = f (start + m) := by
  induction m generalizing start n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp [series, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf start)]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [series, Nat.pow_succ]
      rw [Nat.mul_comm (base ^ m) base, ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hf start)]
      simp only [Nat.zero_add]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        ih (start + 1) n (by omega)


theorem sumUp_shift (f : Nat → Nat) (n : Nat) :
    sumUp f (n + 1) = f 0 + sumUp (fun i => f (i + 1)) n := by
  induction n with
  | zero => simp [sumUp]
  | succ n ih =>
    change sumUp f (n + 1) + f (n + 1) =
      f 0 + (sumUp (fun i => f (i + 1)) n + f (n + 1))
    rw [ih]
    omega

theorem series_eq_sumUp (base : Nat) (f : Nat → Nat) (start n : Nat) :
    series base f start n = sumUp (fun i => f (start + i) * base ^ i) n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [series, sumUp_shift, ih]
    simp only [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
    rw [← sumUp_mul_left]
    congr 1
    apply sumUp_congr
    intro i hi
    rw [Nat.pow_succ]
    simp only [Nat.add_comm, Nat.add_left_comm,
      Nat.mul_assoc, Nat.mul_comm]

theorem series_eq_packed (base : Nat) (f : Nat → Nat) (n : Nat) :
    series base f 0 n = packed base n f := by
  simpa [packed] using series_eq_sumUp base f 0 n

end SidonC1a
