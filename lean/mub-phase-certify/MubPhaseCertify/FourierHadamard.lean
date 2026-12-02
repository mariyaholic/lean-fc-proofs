module

public import MubPhaseCertify.Fourier

@[expose] public section

namespace MubPhaseCertify
namespace FourierHadamard

/-- Two signs in quadrature always have squared magnitude two. -/
theorem quadrature (a b : Int) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    Cyc.normSq (⟨a, b, 0, 0⟩ : Cyc) = Cyc.ofInt 2 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

/-- After Fourier selection, two signed terms in quadrature have squared
magnitude 648.  This is the unnormalized overlap condition in dimension 648. -/
theorem selected_overlap (a b : Int) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    Cyc.normSq (Cyc.ofInt 18 * (⟨a, b, 0, 0⟩ : Cyc)) = Cyc.ofInt 648 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

/-- Fourier character sum on Z/2 × Z/3 × Z/3; q encodes its frequency. -/
def characterSum (q : Nat) : Cyc :=
  (List.range 18).foldl (fun v r =>
    v + root12 (Int.ofNat (6 * (q%2) * (r/9) +
      4 * ((q/2)%3) * ((r/3)%3) + 4 * ((q/6)%3) * (r%3)))) 0

def characterCheck : Bool :=
  (List.range 18).all fun q =>
    decide (characterSum q = if q = 0 then Cyc.ofInt 18 else 0)

/-- Orthogonality of all 18 characters, without floating-point arithmetic. -/
theorem character_orthogonality_check : characterCheck = true := by decide +kernel

theorem character_orthogonality (q : Nat) (hq : q < 18) :
    characterSum q = if q = 0 then Cyc.ofInt 18 else 0 := by
  have h := character_orthogonality_check
  simp only [characterCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h q hq

end FourierHadamard
end MubPhaseCertify
