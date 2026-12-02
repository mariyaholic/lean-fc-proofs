module

public import QhbQubitCertify.ShortLength

@[expose] public section

namespace QhbQubitCertify
open Lean.Grind

/-- Each coefficient of the unscaled quantum shadow enumerator is nonnegative. -/
structure ShadowWeightEnumerators (R : Type) [CommRing R] [LE R] (n K d : Nat)
    extends WeightEnumerators R n K d where
  shadowNonneg : ∀ j, j ≤ n → 0 ≤ shadowTransform toWeightEnumerators j

/-- The length conclusion of Rains' shadow bound for a nontrivial binary code. -/
def RainsLengthBound (n K d : Nat) : Prop :=
  ∀ t, 1 < K → 2*t < d → 6*t ≤ n+1

theorem rainsLengthBound_iff (n K d : Nat) :
    RainsLengthBound n K d ↔ ∀ t, 1 < K → 2*t < d → t ≤ (n+1)/6 := by
  unfold RainsLengthBound
  constructor <;> intro h t hK hd <;> have := h t hK hd <;> omega

theorem shortLP_has_no_shadow_extension :
    ¬ ∃ E : ShadowWeightEnumerators Int 10 2 5,
      E.toWeightEnumerators = shortLPEnumerators := by
  rintro ⟨E, he⟩
  have h := E.shadowNonneg 2 (by decide)
  rw [he, shortLP_shadow_negative] at h
  omega

end QhbQubitCertify

end
