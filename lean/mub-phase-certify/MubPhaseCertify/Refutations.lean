module

public import MubPhaseCertify.Basic
public import MubPhaseCertify.Fourier

@[expose] public section

namespace MubPhaseCertify

/-- Two different labels cannot name the same basis when the dimension is at least two. -/
theorem duplicate_basis_impossible {ι β : Type} [DecidableEq ι]
    (rows : List ι) (d : Int) (family : β → Matrix ι) (scale : β → Int)
    (hd : 2 ≤ d) (b c : β) (hbc : b ≠ c) (heq : family b = family c) :
    ¬ IsMUB rows d family scale := by
  intro h
  have hlen : 2 ≤ rows.length := by
    have hh := h.dimension_eq
    omega
  obtain ⟨u, v, huv⟩ : ∃ u v : ι, u ≠ v := by
    cases rows with
    | nil => simp at hlen
    | cons u tail =>
      cases tail with
      | nil => simp at hlen
      | cons v tail =>
        have hn := h.nodup
        have huv : u ≠ v := by
          intro e
          subst v
          exact (List.nodup_cons.mp hn).1 (by simp)
        exact ⟨u, v, huv⟩
  have ho := h.orthogonal b u v
  have hu := h.unbiased b c hbc u v
  rw [← heq, ho, if_neg huv, Cyc.normSq, Cyc.conj_zero, Cyc.zero_mul, Cyc.mul_zero] at hu
  have hz := congrArg Cyc.a hu
  change (0 : Int) = scale b * scale c at hz
  have hp := Int.mul_pos (h.scale_pos b) (h.scale_pos c)
  omega

/-- A zero column contradicts the positive norm of a basis vector. -/
theorem zero_column_impossible {ι β : Type} [DecidableEq ι]
    (rows : List ι) (d : Int) (family : β → Matrix ι) (scale : β → Int)
    (b : β) (u : ι) (hz : ∀ r, family b r u = 0) :
    ¬ IsMUB rows d family scale := by
  intro h
  have hi : inner rows (family b) (family b) u u = 0 := by
    unfold inner
    calc
      csum rows (fun r => Cyc.conj (family b r u) * family b r u) =
          csum rows (fun _ => 0) := by
            apply csum_congr
            intro r _
            rw [hz, Cyc.conj_zero, Cyc.zero_mul]
      _ = 0 := csum_all_zero rows
  have ho := h.orthogonal b u u
  simp only [↓reduceIte, hi] at ho
  have hh := congrArg Cyc.a ho
  change (0 : Int) = scale b at hh
  have hp := h.scale_pos b
  omega

/-- A dimension-twelve Fourier matrix in the row order used by the phase table. -/
def refuteFourier12 : Matrix (Fin 12) :=
  fun r u => root12 (character [6,2] r.val u.val)

/-- Change one phase by a sixth root while keeping every phase on the unit circle. -/
def corruptedPhase12 (a : Fin 4) (r : Fin 12) : Cyc :=
  root12 (PhaseVectors.d12 a.val r.val + if a.val = 1 ∧ r.val = 0 then 2 else 0)

theorem corrupted_phase12_stays_unit :
    ∀ a : Fin 4, ∀ r : Fin 12, Cyc.normSq (corruptedPhase12 a r) = 1 := by
  decide +kernel

/-- This changed unit phase breaks unbiasedness between two columns. -/
theorem corrupted_phase12_impossible :
    ¬ IsMUB (List.finRange 12) 12 (phaseFamily refuteFourier12 corruptedPhase12)
      (phaseScale 12) := by
  intro h
  have hb : (some (0 : Fin 4) : Option (Fin 4)) ≠ some 1 := by decide
  have hc := h.unbiased (some 0) (some 1) hb 0 0
  have bad : Cyc.ofInt 12 * Cyc.normSq
      (inner (List.finRange 12) (phased refuteFourier12 corruptedPhase12 0)
        (phased refuteFourier12 corruptedPhase12 1) 0 0) ≠ Cyc.ofInt (12 * 12) := by
    decide +kernel
  exact bad hc

def refuteFourier2 : Matrix (Fin 2) :=
  fun r u => if r = 1 ∧ u = 1 then -1 else 1

def nonunitPhase2 (_ : Unit) (r : Fin 2) : Cyc :=
  if r = 0 then Cyc.ofInt 2 else 1

theorem nonunit_phase2_has_norm_four : Cyc.normSq (nonunitPhase2 () 0) = Cyc.ofInt 4 := by
  decide

/-- A phase of magnitude two destroys the expected norm of a Fourier column. -/
theorem nonunit_phase2_impossible :
    ¬ IsMUB (List.finRange 2) 2 (phaseFamily refuteFourier2 nonunitPhase2)
      (phaseScale 2) := by
  intro h
  have ho := h.orthogonal (some ()) 0 0
  have bad : inner (List.finRange 2) (phased refuteFourier2 nonunitPhase2 ())
      (phased refuteFourier2 nonunitPhase2 ()) 0 0 ≠ Cyc.ofInt 2 := by
    decide +kernel
  exact bad ho

end MubPhaseCertify
