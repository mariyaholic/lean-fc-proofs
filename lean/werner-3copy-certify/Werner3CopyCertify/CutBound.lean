module

public import Werner3CopyCertify.FiniteSums

@[expose] public section

namespace Werner3CopyCertify

/-- The two-site form for the cut separating the first tensor factor. -/
def cutFirst {d : Nat} (c : Matrix d) : Rat :=
  t0 c - (1/2)*((sumFin d fun i => sumFin d fun j => sumFin d fun a =>
    sumFin d fun b => sq (tr1 c i j a b)) +
    (sumFin d fun i => sumFin d fun a => sq (tr23 c i a))) + (1/4)*t3 c

/-- The two-site form for the cut separating the second tensor factor. -/
def cutSecond {d : Nat} (c : Matrix d) : Rat :=
  t0 c - (1/2)*((sumFin d fun i => sumFin d fun j => sumFin d fun a =>
    sumFin d fun b => sq (tr2 c i j a b)) +
    (sumFin d fun i => sumFin d fun a => sq (tr13 c i a))) + (1/4)*t3 c

/-- The two-site form for the cut separating the third tensor factor. -/
def cutThird {d : Nat} (c : Matrix d) : Rat :=
  t0 c - (1/2)*((sumFin d fun i => sumFin d fun j => sumFin d fun a =>
    sumFin d fun b => sq (tr3 c i j a b)) +
    (sumFin d fun i => sumFin d fun a => sq (tr12 c i a))) + (1/4)*t3 c

/-- The mean-cut term is exactly the average of the three two-site forms. -/
theorem cutAverage_eq {d : Nat} (c : Matrix d) :
    cutAverage c = (1/3)*(cutFirst c + cutSecond c + cutThird c) := by
  simp only [cutAverage, cutFirst, cutSecond, cutThird, t1, t2]
  grind only

/-- Three two-site bounds imply the mean-cut bound used in the interpolation. -/
theorem cutAverage_nonneg_of_cuts {d : Nat} (c : Matrix d)
    (h1 : 0 ≤ cutFirst c) (h2 : 0 ≤ cutSecond c) (h3 : 0 ≤ cutThird c) :
    0 ≤ cutAverage c := by
  rw [cutAverage_eq]
  exact Rat.mul_nonneg (by decide +kernel) (Rat.add_nonneg (Rat.add_nonneg h1 h2) h3)

/-- The four coordinates of the doubly antisymmetrised tensor x ⊗ y. -/
def cutWedge {d e : Nat} (x y : Fin d → Fin e → Rat)
    (i k : Fin d) (j l : Fin e) : Rat :=
  x i j * y k l - x i l * y k j - x k j * y i l + x k l * y i j

/-- The squared norm of the unnormalised doubly antisymmetric component. -/
def cutWedgeNorm {d e : Nat} (x y : Fin d → Fin e → Rat) : Rat :=
  sumFin d fun i => sumFin d fun k => sumFin e fun j => sumFin e fun l =>
    sq (cutWedge x y i k j l)

/-- This component has nonnegative norm for every pair of rational vectors. -/
theorem cutWedgeNorm_nonneg {d e : Nat} (x y : Fin d → Fin e → Rat) :
    0 ≤ cutWedgeNorm x y := by
  apply sumFin_nonneg
  intro i
  apply sumFin_nonneg
  intro k
  apply sumFin_nonneg
  intro j
  exact sumFin_nonneg e _ (fun _ => square_nonneg _)

/-- A product vector tensored with itself has no doubly antisymmetric component. -/
theorem cutWedge_product_self {d e : Nat} (u : Fin d → Rat) (v : Fin e → Rat)
    (i k : Fin d) (j l : Fin e) :
    cutWedge (fun a b => u a * v b) (fun a b => u a * v b) i k j l = 0 := by
  simp only [cutWedge]
  grind only

/-- Scalar part of the balanced two-site sum-of-squares calculation. The three
identities are the contraction equalities that must be proved for the chosen
factorisation before this lemma can be applied. -/
theorem balanced_cut_sos (n1 n2 w t sX sY s1 s2 rX rY cross delta : Rat)
    (hX : rX = n1*n2 + w*w - sX)
    (hY : rY = n1*n2 + w*w - sY)
    (hdelta : delta = rX + rY - 2*cross) :
    n1*n1+n2*n2+2*w*w -
        (1/2)*((n1*n1+t*t-s1)+(n2*n2+t*t-s2)) - cross + t*t =
      (1/2)*(n1-n2)*(n1-n2)+w*w+(1/2)*(sX+sY+s1+s2+delta) := by
  grind only

/-- The scalar expression is nonnegative once its five norm terms are nonnegative. -/
theorem balanced_cut_sos_nonneg (n1 n2 w t sX sY s1 s2 rX rY cross delta : Rat)
    (hX : rX = n1*n2 + w*w - sX)
    (hY : rY = n1*n2 + w*w - sY)
    (hdelta : delta = rX + rY - 2*cross)
    (hsX : 0 ≤ sX) (hsY : 0 ≤ sY) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2)
    (hdeltaPos : 0 ≤ delta) :
    0 ≤ n1*n1+n2*n2+2*w*w -
        (1/2)*((n1*n1+t*t-s1)+(n2*n2+t*t-s2)) - cross + t*t := by
  rw [balanced_cut_sos n1 n2 w t sX sY s1 s2 rX rY cross delta hX hY hdelta]
  have hsq := square_nonneg (n1-n2)
  have hw := square_nonneg w
  have hsum : 0 ≤ sX+sY+s1+s2+delta :=
    Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg hsX hsY) hs1) hs2) hdeltaPos
  have hhalf : (0 : Rat) ≤ 1/2 := by decide +kernel
  have hp := Rat.mul_nonneg hhalf hsq
  have hp' := Rat.mul_nonneg hhalf hsum
  grind only

end Werner3CopyCertify

end
