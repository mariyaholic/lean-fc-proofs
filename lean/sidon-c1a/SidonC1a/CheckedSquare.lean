module

public import SidonC1a.PackedConvolution
public import SidonC1a.BulkBound

@[expose] public section

namespace SidonC1a

theorem witness_peak (k n maxHeight M P : Nat) (f : Nat → Nat)
    (support : ∀ i, n ≤ i → f i = 0)
    (bounded : ∀ i, f i ≤ maxHeight)
    (hp : P = packed (2^(k+1)) n f)
    (hsize : 2*n*(maxHeight*maxHeight) < 2^k)
    (hM : M < 2^k)
    (check : (P*P + (2^k-1-M) * laneOnes (k+1) (2*n-1)) &&&
      (2^k * laneOnes (k+1) (2*n-1)) = 0) :
    ∀ i, convolution f i ≤ M := by
  have hcoeff : ∀ i, convolution f i < 2^k :=
    convolution_lt_base f n maxHeight (2^k) support bounded (Nat.two_pow_pos _) hsize
  have hP : P*P = packed (2^(k+1)) (2*n-1) (convolution f) := by
    rw [hp, packed_square_eq_short_series f _ n support, series_eq_packed]
  intro i
  by_cases hi : i < 2*n-1
  · exact swar_bound k (2*n-1) M (P*P) (convolution f) hP hcoeff hM check i hi
  · rw [convolution_tail f n i support (by omega)]
    exact Nat.zero_le M

end SidonC1a

namespace SidonC1a

theorem witness_coefficient (k n maxHeight P : Nat) (f : Nat → Nat)
    (support : ∀ i, n ≤ i → f i = 0)
    (bounded : ∀ i, f i ≤ maxHeight)
    (hp : P = packed (2^(k+1)) n f)
    (hsize : 2*n*(maxHeight*maxHeight) < 2^k)
    (i : Nat) (hi : i < 2*n) :
    (P*P / (2^(k+1))^i) % (2^(k+1)) = convolution f i := by
  have hc : ∀ j, convolution f j < 2^(k+1) := by
    intro j
    have h := convolution_lt_base f n maxHeight (2^k) support bounded (Nat.two_pow_pos _) hsize j
    have hh : 2^k < 2^(k+1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
    omega
  rw [hp]
  exact packed_square_digit f _ n i support (Nat.two_pow_pos _) hc hi

end SidonC1a
