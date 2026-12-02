module

public import CwCertify.Packed
public import CwCertify.SupportChecker

@[expose] public section

namespace CwCertify

/-- Check the signed supports and the packed cyclic product. -/
def checkCW (n k : Nat) (pos neg : List Nat) : Bool :=
  checkSupports n k pos neg && checkCorrelation n k pos neg

theorem checkCW_sound {n k : Nat} {pos neg : List Nat} (h : checkCW n k pos neg = true) :
    IsCW n k pos neg := by
  obtain ⟨hs, hc⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨checkSupports_sound hs, checkCorrelation_sound (checkSupports_sound hs) hc⟩

end CwCertify
