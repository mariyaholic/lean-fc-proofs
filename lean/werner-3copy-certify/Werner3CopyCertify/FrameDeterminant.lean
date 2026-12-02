module

public import Werner3CopyCertify.Dyad
public import Werner3CopyCertify.UniformCert

@[expose] public section

namespace Werner3CopyCertify

/-- A finite Gram certificate together with the vector at which it is evaluated. -/
structure EvaluatedGram where
  size : Nat
  matrix : List (List Rat)
  squares : List UniformCert.EncodedSquare
  valid : UniformCert.check size matrix squares = true
  coordinates : Nat → Rat

/-- The value of an evaluated finite Gram certificate. -/
def EvaluatedGram.value (b : EvaluatedGram) : Rat :=
  UniformCert.quadratic b.size (UniformCert.decodeMatrix b.matrix) b.coordinates

theorem EvaluatedGram.nonnegative (b : EvaluatedGram) : 0 ≤ b.value :=
  UniformCert.check_sound b.size b.matrix b.squares b.valid b.coordinates

private theorem gramValues_nonnegative (bs : List EvaluatedGram) :
    0 ≤ (bs.map EvaluatedGram.value).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Rat.add_nonneg b.nonnegative ih

/-- The determinant of the quadratic form on two matrix directions. -/
def frameDeterminant {d : Nat} (a : Rat) (A B : Matrix d) : Rat :=
  q a A * q a B - polarQ a A B * polarQ a A B

/-- An evaluated certificate expresses the determinant as a nonnegative hand
term and a sum of finite Gram forms. The equality is a separate input: callers
must establish the connection from the coefficient identity, ideal relations,
and block representations to these particular dyads. -/
structure FrameCertificate {d : Nat} (a : Rat) (A B : Matrix d) where
  multiplier : Rat
  multiplier_nonnegative : 0 ≤ multiplier
  hand : Rat
  hand_nonnegative : 0 ≤ hand
  blocks : List EvaluatedGram
  identity : frameDeterminant a A B = multiplier * hand + (blocks.map EvaluatedGram.value).sum

theorem FrameCertificate.determinant_nonnegative {d : Nat} {a : Rat} {A B : Matrix d}
    (cert : FrameCertificate a A B) : 0 ≤ frameDeterminant a A B := by
  rw [cert.identity]
  exact Rat.add_nonneg (Rat.mul_nonneg cert.multiplier_nonnegative cert.hand_nonnegative)
    (gramValues_nonnegative cert.blocks)

/-- Nonnegative diagonal entries and determinant make the quadratic form
nonnegative, including the case where its first diagonal entry vanishes. -/
theorem q_combine_of_nonnegative_frame {d : Nat} (a s t : Rat) (A B : Matrix d)
    (hA : 0 ≤ q a A) (hB : 0 ≤ q a B)
    (hdet : 0 ≤ frameDeterminant a A B) : 0 ≤ q a (combine s t A B) := by
  have hd : polarQ a A B * polarQ a A B ≤ q a A * q a B := by
    simp only [frameDeterminant] at hdet
    grind only
  by_cases hp : 0 < q a A
  · exact q_combine_of_det a s t A B hp hd
  · have hz : q a A = 0 := by grind only
    have hs := square_nonneg (polarQ a A B)
    have hs0 : polarQ a A B * polarQ a A B = 0 := by rw [hz, Rat.zero_mul] at hd; grind only
    have hcross : polarQ a A B = 0 := by
      rcases Rat.mul_eq_zero.mp hs0 with h | h <;> exact h
    rw [q_combine, hz, hcross]
    have ht := Rat.mul_nonneg (square_nonneg t) hB
    grind only

/-- A frame certificate proves positivity for any combination once the two
dyad diagonal inequalities have been established. -/
theorem q_combine_of_certificate {d : Nat} (a s t : Rat) (A B : Matrix d)
    (hA : 0 ≤ q a A) (hB : 0 ≤ q a B) (cert : FrameCertificate a A B) :
    0 ≤ q a (combine s t A B) :=
  q_combine_of_nonnegative_frame a s t A B hA hB cert.determinant_nonnegative

/-- Positivity for rank-at-most-two rational matrices follows from a rank-one
diagonal bound and evaluated determinant certificates for every dyad pair. -/
theorem rankTwo_nonnegative_of_frame_certificates {d : Nat} (a : Rat)
    (diagonal : ∀ u v : Index d → Rat, 0 ≤ q a (dyad u v))
    (certificates : ∀ u v x y : Index d → Rat,
      FrameCertificate a (dyad u v) (dyad x y))
    (c : Matrix d) (rank : RankAtMostTwo c) : 0 ≤ q a c := by
  rcases rank with ⟨u,v,x,y,h⟩
  have hc : c = combine 1 1 (dyad u v) (dyad x y) := by
    funext i j
    simp only [combine, dyad, Rat.one_mul]
    exact h i j
  rw [hc]
  exact q_combine_of_certificate a 1 1 _ _ (diagonal u v) (diagonal x y)
    (certificates u v x y)

end Werner3CopyCertify

end
