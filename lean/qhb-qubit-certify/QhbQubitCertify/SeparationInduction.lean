module

public import QhbQubitCertify.ChargingBound
public import QhbQubitCertify.CoordinateTypes
public import QhbQubitCertify.LoadCertificates

@[expose] public section

namespace QhbQubitCertify

/-- A boundary charge at separation s carries the overlap estimate to s+1. -/
theorem boundary_overlap_step (t s : Nat) (ht : 2 ≤ t) (hs : 2 ≤ s) (hst : s < 2*t)
    (charge : Load.targetDen t s * intersection (6*t-1) s t ≤
      Load.targetNum t s * shellIntersection (6*t-2) s t)
    (prev : (volume (6*t-1) t : Int)*intersection (6*t-1) s t ≤ lloyd (6*t-1) s t ^ 2) :
    (volume (6*t-1) t : Int)*intersection (6*t-1) (s+1) t ≤ lloyd (6*t-1) (s+1) t ^ 2 := by
  have ⟨_,pos,bound⟩ := boundary_lloyd_decrement t s ht hs hst
  have c := Int.ofNat_le.mpr charge
  simp only [Load.targetDen, Load.targetNum, Int.natCast_pow, Int.natCast_mul,
    Int.cast_ofNat_Int] at c
  have coeff : (↑(18*t-5*s-1) : Int)-2*t = ↑(16*t-5*s-1) := by omega
  rw [← coeff] at c
  have loss := decrement_from_charging _ _ _ _ _ _ (Int.natCast_nonneg _) pos
    (by omega) (by omega) bound c
  have diff := Fourier.separation_ratio_decrement (6*t-2) s (t-1) (by omega)
  rw [show 6*t-2+1=6*t-1 by omega, show t-1+1=t by omega] at diff
  have ratio := diff.mpr loss
  let V : Int := volume (6*t-1) t
  let C : Int := intersection (6*t-1) s t
  let C' : Int := intersection (6*t-1) (s+1) t
  let L := lloyd (6*t-1) s t
  let L' := lloyd (6*t-1) (s+1) t
  change V*C' ≤ L'^2
  apply Int.le_of_mul_le_mul_left (a := L^2) _ (Int.pow_pos pos)
  calc
    _ = V*(C'*L^2) := by ac_rfl
    _ ≤ V*(C*L'^2) := Int.mul_le_mul_of_nonneg_left ratio (Int.natCast_nonneg _)
    _ = (V*C)*L'^2 := by ac_rfl
    _ ≤ _ := Int.mul_le_mul_of_nonneg_right prev (Int.sq_nonneg L')

end QhbQubitCertify

end
