module

public import SidonC1a.ConcreteInput
public import SidonC1a.CheckedSquare

@[expose] public section

namespace SidonC1a

theorem input_convolution_bound : ∀ i, convolution input i ≤ Witness.peak := by
  apply witness_peak 63 Witness.n Witness.maxHeight Witness.peak Witness.packed input
    input_support input_height input_packed
  · exact Witness.no_carry_bound
  · decide +kernel
  · have hbase2 : Witness.base / 2 = 2^63 := by decide
    have hones : Witness.coefficientOnes = laneOnes 64 (2 * Witness.n - 1) := rfl
    have h := Witness.coefficient_peak_check
    unfold Witness.coefficientPeakCheck at h
    rw [hbase2, hones] at h
    exact h

theorem input_convolution_attained : convolution input 76024 = Witness.peak := by
  have hd := witness_coefficient 63 Witness.n Witness.maxHeight Witness.packed input
    input_support input_height input_packed Witness.no_carry_bound 76024 (by decide +kernel)
  have hbase : (2^(63+1) : Nat) = Witness.base := by decide
  have hcongr :
      digit (2^(63+1)) (Witness.packed * Witness.packed) 76024 =
      digit Witness.base (Witness.packed * Witness.packed) 76024 :=
    congrArg (fun b => digit b (Witness.packed * Witness.packed) 76024) hbase
  exact hd.symm.trans (hcongr.trans Witness.peak_at_index)

end SidonC1a
