module

public import Werner3CopyCertify.Minimizers

@[expose] public section

namespace Werner3CopyCertify

/-- A rank-two projector on the first local two-plane, with fixed product factors. -/
def sharpWitness4 : Matrix 4 := fun i j =>
  delta i (0,0,0) * delta j (0,0,0) + delta i (1,0,0) * delta j (1,0,0)

def rotatedWitness4 : Matrix 4 := fun i j =>
  delta i (0,0,0) * delta j (0,1,1) + delta i (1,0,0) * delta j (1,1,1)

theorem sharp4_rank_bound : RankAtMostTwo sharpWitness4 := by
  exact ⟨fun i => delta i (0,0,0), fun i => delta i (0,0,0),
    fun i => delta i (1,0,0), fun i => delta i (1,0,0), fun _ _ => rfl⟩

theorem rotated4_rank_bound : RankAtMostTwo rotatedWitness4 := by
  exact ⟨fun i => delta i (0,0,0), fun i => delta i (0,1,1),
    fun i => delta i (1,0,0), fun i => delta i (1,1,1), fun _ _ => rfl⟩

theorem sharp4_coefficients :
    t0 sharpWitness4 = 2 ∧ t1 sharpWitness4 = 8 ∧
    t2 sharpWitness4 = 10 ∧ t3 sharpWitness4 = 4 := by decide +kernel

theorem rotated4_coefficients :
    t0 rotatedWitness4 = 2 ∧ t1 rotatedWitness4 = 4 ∧
    t2 rotatedWitness4 = 0 ∧ t3 rotatedWitness4 = 0 := by decide +kernel

theorem sharp4_value (a : Rat) : q a sharpWitness4 = 2 * curve a := by
  rcases sharp4_coefficients with ⟨h0,h1,h2,h3⟩
  simp only [q, h0, h1, h2, h3, curve]
  grind only

theorem rotated4_value (a : Rat) : q a rotatedWitness4 = 2 * (1-2*a) := by
  rcases rotated4_coefficients with ⟨h0,h1,h2,h3⟩
  simp only [q, h0, h1, h2, h3]
  grind only

theorem rotated4_negative (a : Rat) (h : 1/2 < a) : q a rotatedWitness4 < 0 := by
  rw [rotated4_value]
  grind only

/-- The dimension-four witness attains the conditional sharp lower bound. -/
theorem sharp4_attains (a : Rat) (c : Matrix 4) (ha : 0 ≤ a) (ha2 : a ≤ 1/2)
    (hc : t0 c = 2) (he : 0 ≤ endpoint c) (ho : 0 ≤ oneSite c)
    (hcut : 0 ≤ cutAverage c) : q a sharpWitness4 ≤ q a c := by
  have h := curve_lower_bound a c ha ha2 he ho hcut
  rw [hc] at h
  rw [sharp4_value]
  grind only

/-- Above one half, the rank-two nonnegativity statement fails. -/
theorem rank_two_nonneg_refuted4 (a : Rat) (ha : 1/2 < a) :
    ¬ (∀ c : Matrix 4, RankAtMostTwo c → 0 ≤ q a c) := by
  intro h
  have hpos := h rotatedWitness4 rotated4_rank_bound
  have hneg := rotated4_negative a ha
  exact (Rat.not_le.mpr hneg) hpos

end Werner3CopyCertify

end
