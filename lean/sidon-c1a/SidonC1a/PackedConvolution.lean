module

public import SidonC1a.PackedDigits
public import SidonC1a.Convolution

@[expose] public section

namespace SidonC1a

theorem packed_square_eq_series (f : Nat → Nat) (base n : Nat)
    (support : ∀ i, n ≤ i → f i = 0) :
    packed base n f * packed base n f =
      series base (convolution f) 0 (2 * n) := by
  rw [series_eq_sumUp]
  simp only [Nat.zero_add]
  rw [packed_square_expansion]
  rw [← pair_polynomial]
  apply sumUp_congr
  intro m hm
  rw [pairCoefficient_eq_convolution f n m support]

theorem packed_square_digit (f : Nat → Nat) (base n m : Nat)
    (support : ∀ i, n ≤ i → f i = 0)
    (hb : 0 < base) (hc : ∀ i, convolution f i < base) (hm : m < 2 * n) :
    (packed base n f * packed base n f / base ^ m) % base = convolution f m := by
  rw [packed_square_eq_series f base n support]
  simpa using series_digit base (convolution f) 0 (2*n) m hb hc hm

end SidonC1a

namespace SidonC1a

theorem convolution_lt_base (f : Nat → Nat) (n bound base : Nat)
    (support : ∀ i, n ≤ i → f i = 0)
    (bounded : ∀ i, f i ≤ bound)
    (hb : 0 < base) (hsize : 2 * n * (bound * bound) < base) :
    ∀ m, convolution f m < base := by
  intro m
  by_cases hm : m < 2 * n
  · have hc := convolution_le f m bound bounded
    have hd : (m + 1) * (bound * bound) ≤ 2 * n * (bound * bound) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · rw [convolution_outside f n m support (by omega)]
    exact hb

end SidonC1a

namespace SidonC1a

theorem convolution_tail (f : Nat → Nat) (n m : Nat)
    (support : ∀ i, n ≤ i → f i = 0) (hm : 2 * n - 1 ≤ m) :
    convolution f m = 0 := by
  unfold convolution
  apply sumUp_zero
  intro i hi
  by_cases h : n ≤ i
  · simp [support i h]
  · have h' : n ≤ m - i := by omega
    simp [support (m - i) h']

theorem packed_square_eq_short_series (f : Nat → Nat) (base n : Nat)
    (support : ∀ i, n ≤ i → f i = 0) :
    packed base n f * packed base n f =
      series base (convolution f) 0 (2 * n - 1) := by
  rw [packed_square_eq_series f base n support, series_eq_packed, series_eq_packed]
  unfold packed
  apply sumUp_truncate _ (by omega)
  intro i hi
  simp [convolution_tail f n i support hi]

end SidonC1a
