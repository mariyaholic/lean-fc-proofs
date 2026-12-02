module

public import Werner3CopyCertify.Basic
public import Werner3CopyCertify.Brauer
public import Werner3CopyCertify.CutBound
public import Werner3CopyCertify.Descent
public import Werner3CopyCertify.Dyad
public import Werner3CopyCertify.Embedding
public import Werner3CopyCertify.EndpointFamilies
public import Werner3CopyCertify.FiniteSums
public import Werner3CopyCertify.FrameDeterminant
public import Werner3CopyCertify.KForm
public import Werner3CopyCertify.Minimizers
public import Werner3CopyCertify.OneSite
public import Werner3CopyCertify.PartialTranspose
public import Werner3CopyCertify.Refutations
public import Werner3CopyCertify.SharpCurve
public import Werner3CopyCertify.SharpWitness3
public import Werner3CopyCertify.SharpWitness4
public import Werner3CopyCertify.UniformAlgebra
public import Werner3CopyCertify.UniformBlock005
public import Werner3CopyCertify.UniformBlocks
public import Werner3CopyCertify.UniformCert
public import Werner3CopyCertify.UniformCoefficients
public import Werner3CopyCertify.UniformEightBlock00
public import Werner3CopyCertify.UniformEightBlock01
public import Werner3CopyCertify.UniformMediumBlock00
public import Werner3CopyCertify.UniformMediumBlock01
public import Werner3CopyCertify.UniformMediumBlock02
public import Werner3CopyCertify.UniformMediumBlock03
public import Werner3CopyCertify.UniformSmallBlock00
public import Werner3CopyCertify.UniformSmallBlock01

@[expose] public section

namespace Werner3CopyCertify

/-- For a nonpositive parameter every squared partial trace contributes nonnegatively. -/
theorem q_nonnegative_of_nonpos {d : Nat} {a : Rat} (ha : a ≤ 0) (c : Matrix d) : 0 ≤ q a c := by
  have linear (f : Descent.Probe d → Rat) (hf : ∀ p, 0 ≤ f p) :
      0 ≤ Descent.weigh a f := by
    have hs := sumFin_nonneg d _ fun i => sumFin_nonneg d _ fun j => hf (.entry i j)
    have hm := Rat.mul_nonneg (show 0 ≤ -a by grind only) (hf .diag)
    unfold Descent.weigh
    grind only
  rw [← Descent.form_eq_q]
  exact linear _ fun _ => linear _ fun _ => linear _ fun _ => square_nonneg _

/-- An endpoint inequality in dimension d suffices for the strict rational threshold. -/
theorem threshold_of_endpoint {d : Nat} (hd : 2 ≤ d)
    (he : ∀ c : Matrix d, RankAtMostTwo c → 0 ≤ endpoint c) (a : Rat) :
    1/2 < a ↔ ThreeCopyDistillable d a := by
  constructor
  · intro h
    obtain ⟨hr, _, hn⟩ := negative_witness hd h
    exact ⟨_, hr, hn⟩
  · rintro ⟨c,hr,hn⟩
    apply Classical.byContradiction
    intro h
    have hb := Rat.not_lt.mp h
    by_cases h0 : 0 ≤ a
    · exact (Rat.not_le.mpr hn) (Descent.interval_of_nonnegAt hd (by decide +kernel) h0 hb he c hr)
    · exact (Rat.not_le.mpr hn) (q_nonnegative_of_nonpos (by grind only) c)

theorem threshold_four_of_endpoint
    (he : ∀ c : Matrix 4, RankAtMostTwo c → 0 ≤ endpoint c) (a : Rat) :
    1/2 < a ↔ ThreeCopyDistillable 4 a :=
  threshold_of_endpoint (by decide) he a

/-- The minimum at squared norm two, with the endpoint and mean-cut bounds as inputs. -/
theorem sharp_curve_of_endpoint_and_cuts {d : Nat} (hd : 2 ≤ d)
    (he : ∀ c : Matrix d, RankAtMostTwo c → 0 ≤ endpoint c)
    (hcut : ∀ c : Matrix d, RankAtMostTwo c → 0 ≤ cutAverage c)
    {a : Rat} (ha : 0 ≤ a) (hb : a ≤ 1/2) :
    (∀ c : Matrix d, RankAtMostTwo c → curve a * t0 c ≤ q a c) ∧
    ∃ c : Matrix d, RankAtMostTwo c ∧ HasRankTwoMinor c ∧ t0 c = 2 ∧ q a c = 2 * curve a :=
  ⟨fun c hr => curve_of_rank_two c hr ha hb (he c hr) (hcut c hr),
   embed sharpWitness, embed_rank sharp_rank_bound, embed_minor hd sharp_rank_minor,
   (embed_t0 hd sharpWitness).trans sharp_coefficients.1, (embed_q hd a sharpWitness).trans (sharp_value a)⟩

theorem sharp_curve_four_of_endpoint_and_cuts
    (he : ∀ c : Matrix 4, RankAtMostTwo c → 0 ≤ endpoint c)
    (hcut : ∀ c : Matrix 4, RankAtMostTwo c → 0 ≤ cutAverage c)
    {a : Rat} (ha : 0 ≤ a) (hb : a ≤ 1/2) :
    (∀ c : Matrix 4, RankAtMostTwo c → curve a * t0 c ≤ q a c) ∧
    (RankAtMostTwo sharpWitness4 ∧ t0 sharpWitness4 = 2 ∧ q a sharpWitness4 = 2 * curve a) :=
  ⟨(sharp_curve_of_endpoint_and_cuts (by decide) he hcut ha hb).1,
   sharp4_rank_bound, sharp4_coefficients.1, sharp4_value a⟩

/-- Evaluated frame certificates at 37/80 imply the entire interval in each dimension. -/
theorem uniform_nondistillable_of_frames {d : Nat} (hd : 3 ≤ d)
    (diagonal : ∀ u v : Index d → Rat, 0 ≤ q (37/80) (dyad u v))
    (frames : ∀ u v x y : Index d → Rat, FrameCertificate (37/80) (dyad u v) (dyad x y))
    {a : Rat} (ha : a ≤ 37/80) : ¬ ThreeCopyDistillable d a := by
  rintro ⟨c,hr,hn⟩
  apply Rat.not_le.mpr hn
  by_cases h0 : 0 ≤ a
  · exact Descent.interval_of_nonnegAt (by omega) (by decide +kernel) h0 ha
      (rankTwo_nonnegative_of_frame_certificates _ diagonal frames) c hr
  · exact q_nonnegative_of_nonpos (by grind only) c

/-- In the convention with swap coefficient beta, the parameter of q is -beta. -/
theorem e1_window_of_frames {d : Nat} (hd : 3 ≤ d)
    (diagonal : ∀ u v : Index d → Rat, 0 ≤ q (37/80) (dyad u v))
    (frames : ∀ u v x y : Index d → Rat, FrameCertificate (37/80) (dyad u v) (dyad x y))
    {beta : Rat} (hlo : -37/80 ≤ beta) (hhi : beta < -(1/(d : Rat))) :
    ¬ IsPPT d (-beta) ∧ ¬ ThreeCopyDistillable d (-beta) :=
  ⟨uniformWindow_npt hd (by grind only), uniform_nondistillable_of_frames hd diagonal frames (by grind only)⟩

end Werner3CopyCertify

end
