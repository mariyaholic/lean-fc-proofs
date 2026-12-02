module

public import Werner3CopyCertify.Embedding
public import Werner3CopyCertify.PartialTranspose
public import Werner3CopyCertify.SharpWitness4

@[expose] public section

namespace Werner3CopyCertify

/-- The three-copy test over the package's rational matrix space. -/
def ThreeCopyDistillable (d : Nat) (a : Rat) : Prop :=
  ∃ c : Matrix d, RankAtMostTwo c ∧ q a c < 0

theorem negative_witness {d : Nat} (hd : 2 ≤ d) {a : Rat} (ha : 1/2 < a) :
    let c := embed (d := d) rotatedWitness
    RankAtMostTwo c ∧ HasRankTwoMinor c ∧ q a c < 0 := by
  exact ⟨embed_rank rotated_rank_bound, embed_minor hd rotated_rank_minor,
    by rw [embed_q hd]; exact rotated_negative a ha⟩

theorem negative_witness_four :
    RankAtMostTwo rotatedWitness4 ∧ HasRankTwoMinor rotatedWitness4 ∧
    q (51/100) rotatedWitness4 = -1/25 ∧ q (51/100) rotatedWitness4 < 0 := by
  refine ⟨rotated4_rank_bound, ⟨(0,0,0), (1,0,0), (0,1,1), (1,1,1), by decide +kernel⟩, ?_,
    rotated4_negative _ (by decide +kernel)⟩
  rw [rotated4_value]
  decide +kernel

theorem no_qubit_uniform_window : ¬ ∃ a : Rat, 1/2 < a ∧ a ≤ 37/80 := by
  rintro ⟨a,ha,hb⟩
  grind only

theorem ppt_of_le_inverse_dimension {d : Nat} (hd : 0 < d) {a : Rat} (ha : a ≤ 1/d) :
    IsPPT d a := (ppt_iff hd a).2 ha

theorem qubit_npt_distillable {a : Rat} (hnpt : ¬ IsPPT 2 a) : ThreeCopyDistillable 2 a := by
  have h : 1/2 < a := Rat.not_le.mp (fun h => hnpt ((ppt_iff (d := 2) (by decide) a).2 h))
  exact ⟨rotatedWitness, rotated_rank_bound, rotated_negative a h⟩

theorem endpoint_zeros {d : Nat} (hd : 2 ≤ d) :
    let s := embed (d := d) sharpWitness
    let r := embed (d := d) rotatedWitness
    (RankAtMostTwo s ∧ HasRankTwoMinor s ∧ q (1/2) s = 0) ∧
    (RankAtMostTwo r ∧ HasRankTwoMinor r ∧ q (1/2) r = 0) := by
  refine ⟨⟨embed_rank sharp_rank_bound, embed_minor hd sharp_rank_minor, ?_⟩,
    ⟨embed_rank rotated_rank_bound, embed_minor hd rotated_rank_minor, ?_⟩⟩
  · rw [embed_q hd, sharp_value]
    decide +kernel
  · rw [embed_q hd, rotated_value]
    decide +kernel

end Werner3CopyCertify

end
