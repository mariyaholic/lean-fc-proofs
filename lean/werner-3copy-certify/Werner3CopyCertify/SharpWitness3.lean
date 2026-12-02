module

public import Werner3CopyCertify.Minimizers

@[expose] public section

namespace Werner3CopyCertify

/-- A rank-two projector on the first local two-plane, with fixed product factors. -/
def sharpWitness3 : Matrix 3 := fun i j =>
  delta i (0,0,0) * delta j (0,0,0) + delta i (1,0,0) * delta j (1,0,0)

def rotatedWitness3 : Matrix 3 := fun i j =>
  delta i (0,0,0) * delta j (0,1,1) + delta i (1,0,0) * delta j (1,1,1)

theorem sharp3_rank_bound : RankAtMostTwo sharpWitness3 := by
  exact ⟨fun i => delta i (0,0,0), fun i => delta i (0,0,0),
    fun i => delta i (1,0,0), fun i => delta i (1,0,0), fun _ _ => rfl⟩

theorem rotated3_rank_bound : RankAtMostTwo rotatedWitness3 := by
  exact ⟨fun i => delta i (0,0,0), fun i => delta i (0,1,1),
    fun i => delta i (1,0,0), fun i => delta i (1,1,1), fun _ _ => rfl⟩

theorem sharp3_coefficients :
    t0 sharpWitness3 = 2 ∧ t1 sharpWitness3 = 8 ∧
    t2 sharpWitness3 = 10 ∧ t3 sharpWitness3 = 4 := by decide +kernel

theorem rotated3_coefficients :
    t0 rotatedWitness3 = 2 ∧ t1 rotatedWitness3 = 4 ∧
    t2 rotatedWitness3 = 0 ∧ t3 rotatedWitness3 = 0 := by decide +kernel

theorem sharp3_value (a : Rat) : q a sharpWitness3 = 2 * curve a := by
  rcases sharp3_coefficients with ⟨h0,h1,h2,h3⟩
  simp only [q, h0, h1, h2, h3, curve]
  grind only

theorem rotated3_value (a : Rat) : q a rotatedWitness3 = 2 * (1-2*a) := by
  rcases rotated3_coefficients with ⟨h0,h1,h2,h3⟩
  simp only [q, h0, h1, h2, h3]
  grind only

theorem rotated3_negative (a : Rat) (h : 1/2 < a) : q a rotatedWitness3 < 0 := by
  rw [rotated3_value]
  grind only

/-- The dimension-three witness attains the conditional sharp lower bound. -/
theorem sharp3_attains (a : Rat) (c : Matrix 3) (ha : 0 ≤ a) (ha2 : a ≤ 1/2)
    (hc : t0 c = 2) (he : 0 ≤ endpoint c) (ho : 0 ≤ oneSite c)
    (hcut : 0 ≤ cutAverage c) : q a sharpWitness3 ≤ q a c := by
  have h := curve_lower_bound a c ha ha2 he ho hcut
  rw [hc] at h
  rw [sharp3_value]
  grind only

/-- Above one half, the rank-two nonnegativity statement fails. -/
theorem rank_two_nonneg_refuted3 (a : Rat) (ha : 1/2 < a) :
    ¬ (∀ c : Matrix 3, RankAtMostTwo c → 0 ≤ q a c) := by
  intro h
  have hpos := h rotatedWitness3 rotated3_rank_bound
  have hneg := rotated3_negative a ha
  exact (Rat.not_le.mpr hneg) hpos

end Werner3CopyCertify

end
