module

public import Werner3CopyCertify.SharpCurve

@[expose] public section

namespace Werner3CopyCertify

/-- A sum of two outer products, giving an explicit rank-at-most-two factorisation. -/
def RankAtMostTwo {d : Nat} (c : Matrix d) : Prop :=
  ∃ u v x y : Index d → Rat, ∀ i j, c i j = u i * v j + x i * y j

/-- A nonzero two-by-two minor witnesses rank at least two. -/
def HasRankTwoMinor {d : Nat} (c : Matrix d) : Prop :=
  ∃ i j k l, c i k * c j l - c i l * c j k ≠ 0

def delta {d : Nat} (i j : Index d) : Rat := if i = j then 1 else 0

/-- Unnormalised projector onto the first local two-plane, tensored with two product projectors. -/
def sharpWitness : Matrix 2 := fun i j =>
  delta i (0,0,0) * delta j (0,0,0) + delta i (1,0,0) * delta j (1,0,0)

/-- The rotated product factors remain effective at parameter one. -/
def rotatedWitness : Matrix 2 := fun i j =>
  delta i (0,0,0) * delta j (0,1,1) + delta i (1,0,0) * delta j (1,1,1)

theorem sharp_rank_bound : RankAtMostTwo sharpWitness := by
  exact ⟨fun i => delta i (0,0,0), fun i => delta i (0,0,0),
    fun i => delta i (1,0,0), fun i => delta i (1,0,0), fun _ _ => rfl⟩

theorem rotated_rank_bound : RankAtMostTwo rotatedWitness := by
  exact ⟨fun i => delta i (0,0,0), fun i => delta i (0,1,1),
    fun i => delta i (1,0,0), fun i => delta i (1,1,1), fun _ _ => rfl⟩

theorem sharp_rank_minor : HasRankTwoMinor sharpWitness := by
  refine ⟨(0,0,0), (1,0,0), (0,0,0), (1,0,0), ?_⟩
  decide +kernel

theorem rotated_rank_minor : HasRankTwoMinor rotatedWitness := by
  refine ⟨(0,0,0), (1,0,0), (0,1,1), (1,1,1), ?_⟩
  decide +kernel

theorem sharp_coefficients :
    t0 sharpWitness = 2 ∧ t1 sharpWitness = 8 ∧
    t2 sharpWitness = 10 ∧ t3 sharpWitness = 4 := by decide +kernel

theorem rotated_coefficients :
    t0 rotatedWitness = 2 ∧ t1 rotatedWitness = 4 ∧
    t2 rotatedWitness = 0 ∧ t3 rotatedWitness = 0 := by decide +kernel

theorem sharp_value (a : Rat) : q a sharpWitness = 2 * curve a := by
  rcases sharp_coefficients with ⟨h0,h1,h2,h3⟩
  simp only [q, h0, h1, h2, h3, curve]
  grind

theorem rotated_value (a : Rat) : q a rotatedWitness = 2 * (1-2*a) := by
  rcases rotated_coefficients with ⟨h0,h1,h2,h3⟩
  simp only [q, h0, h1, h2, h3]
  grind

theorem rotated_negative (a : Rat) (h : 1/2 < a) : q a rotatedWitness < 0 := by
  rw [rotated_value]
  grind

/-- With all lower-bound inputs and norm squared two, the sharp witness attains the bound. -/
theorem sharp_attains (a : Rat) (c : Matrix 2) (ha : 0 ≤ a) (ha2 : a ≤ 1/2)
    (hc : t0 c = 2) (he : 0 ≤ endpoint c) (ho : 0 ≤ oneSite c)
    (hq : 0 ≤ cutAverage c) : q a sharpWitness ≤ q a c := by
  have h := curve_lower_bound a c ha ha2 he ho hq
  rw [hc] at h
  rw [sharp_value]
  grind

end Werner3CopyCertify

end
