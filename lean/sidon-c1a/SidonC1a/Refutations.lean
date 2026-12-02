module

public import SidonC1a.Interpolation
public import SidonC1a.BulkBound

@[expose] public section

namespace SidonC1a

theorem zero_has_no_mass (n : Nat) : ¬0 < sumUp (fun _ => 0) n := by
  rw [sumUp_const]; simp

def uniformBins (n height i : Nat) : Nat := if i < n then height else 0

theorem uniform_sum (n height : Nat) : sumUp (uniformBins n height) n = n*height := by
  rw [← sumUp_const]
  apply sumUp_congr
  intro i hi
  simp [uniformBins, hi]

theorem uniform_central_peak (n height : Nat) (hn : 0 < n) :
    convolution (uniformBins n height) (n-1) = n*(height*height) := by
  unfold convolution
  rw [show n-1+1=n by omega, ← sumUp_const]
  apply sumUp_congr
  intro i hi
  simp [uniformBins, hi, show n-1-i < n by omega]

theorem uniform_ratio_two (n height : Nat) (hn : 0 < n) (hh : 0 < height) :
    ratioBound n (convolution (uniformBins n height) (n-1)) (sumUp (uniformBins n height) n) = 2 := by
  rw [uniform_central_peak n height hn, uniform_sum]
  unfold ratioBound
  have hpos := Rat.natCast_pos.mpr (Nat.mul_pos hn hh)
  have hs := Rat.pow_pos (n := 2) hpos
  have hz : ((n * height : Nat) : Rat)^2 ≠ 0 := Rat.ne_of_gt hs
  have eq := Rat.div_mul_cancel (a := ((2*n*(n*(height*height)):Nat):Rat)) hz
  simp only [Rat.natCast_mul, Rat.natCast_ofNat] at *
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right (hc := hs) <;> grind

theorem uniform_fails_target (n h : Nat) (hn : 0 < n) (hh : 0 < h) :
    ¬ ratioBound n (convolution (uniformBins n h) (n-1)) (sumUp (uniformBins n h) n) ≤ 15029/10000 := by
  rw [uniform_ratio_two n h hn hh]; decide +kernel

/-- The single input height 3 has square 9. Testing it against 8 sets the guard. -/
theorem rejects_peak_eight :
    ((3*3 + (16-1-8)*laneOnes 5 1) &&& (16*laneOnes 5 1)) ≠ 0 := by decide +kernel

end SidonC1a
