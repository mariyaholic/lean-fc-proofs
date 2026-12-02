module

public import SidonC1a.ChunkSummary
public import SidonC1a.BulkBound
public import SidonC1a.Witness

@[expose] public section

namespace SidonC1a

noncomputable def input : Nat → Nat := boundedDigit (2^64) Witness.packed Witness.n

theorem input_support (i : Nat) (hi : Witness.n ≤ i) : input i = 0 :=
  boundedDigit_support _ _ _ i hi

theorem input_packed : Witness.packed = packed (2^64) Witness.n input := by
  apply Eq.symm
  apply packed_bounded_digits
  have h := Witness.packed_size
  simpa only [Witness.width, Nat.shiftLeft_eq, Nat.one_mul, ← Nat.pow_mul] using h

theorem input_height (i : Nat) : input i ≤ Witness.maxHeight := by
  have hfull (j : Nat) : input j < 2^64 := boundedDigit_lt _ _ _ _ (by decide)
  have hbase2 : Witness.base / 2 = 2^63 := by decide
  have hones : Witness.inputOnes = laneOnes 64 Witness.n := rfl
  have hraw : ∀ j, input j < 2^63 := by
    intro j
    by_cases hj : j < Witness.n
    · apply raw_bound 63 Witness.n Witness.packed input input_packed hfull ?_ j hj
      have h := Witness.input_guard
      unfold Witness.inputGuard at h
      rw [hbase2, hones] at h
      exact h
    · rw [input_support j (by omega)]
      decide
  by_cases hi : i < Witness.n
  · apply swar_bound 63 Witness.n Witness.maxHeight Witness.packed input input_packed hraw (by decide) ?_ i hi
    have h := Witness.input_peak_check
    unfold Witness.inputPeakCheck at h
    rw [hbase2, hones] at h
    exact h
  · rw [input_support i (by omega)]
    omega

theorem input_sum : sumUp input Witness.n = Witness.total := by
  apply packed_sum_eq (2^64) Witness.n Witness.packed Witness.total Witness.maxHeight
    (by decide) ?_ (fun i _ => input_height i) ?_ ?_
  · have h := Witness.packed_size
    simpa only [Witness.width, Nat.shiftLeft_eq, Nat.one_mul, ← Nat.pow_mul] using h
  · exact Witness.sum_bound
  · exact Witness.packed_mod

theorem input_asymmetric : input 0 ≠ input (Witness.n - 1) := by
  have h := Witness.asymmetric
  have hbase : Witness.base = 2^64 := by decide
  have hw : Witness.width = 64 := rfl
  have h0 : input 0 = Witness.packed % Witness.base := by
    unfold input boundedDigit digit
    rw [if_pos (by decide : 0 < Witness.n), Nat.pow_zero, Nat.div_one, hbase]
  have hlast : input (Witness.n - 1) = (Witness.packed >>> (Witness.width * (Witness.n - 1))) % Witness.base := by
    unfold input boundedDigit digit
    rw [if_pos (by decide : Witness.n - 1 < Witness.n),
      Nat.shiftRight_eq_div_pow, hw, ← Nat.pow_mul, hbase]
  rw [h0, hlast]
  exact h

end SidonC1a
