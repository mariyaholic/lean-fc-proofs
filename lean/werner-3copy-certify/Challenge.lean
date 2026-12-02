module

public import Init.Data.Rat

/-!
# Threshold and sharp curve for the rational three-copy Werner form

These reductions adapt the endpoint argument of MacCormack and Bao
(`oqp02-three-copy-werner`) to rational matrices written as sums of two dyads.
Both theorems assume endpoint nonnegativity. The sharp-curve theorem also
assumes nonnegativity of the average of the three cut forms. Passing from
rational dyads to complex rank-two tests and connecting those tests to
physical distillability are outside the scope of these statements.

DiVincenzo et al. (2000, `quant-ph/9910026`) supply the background on negative
partial transpose and distillability. Liu and Qiao's two-ququart manuscript
supplies an exact rational certificate for the dimension-four endpoint. In
this Challenge, endpoint nonnegativity remains a hypothesis even in dimension four.
-/

@[expose] public section

namespace Werner3CopyCertify

/-- A triple of local indices, each ranging from zero to d − 1. -/
abbrev Index (d : Nat) := Fin d × Fin d × Fin d

/-- A rational matrix on the tensor product of three d-dimensional spaces. -/
abbrev Matrix (d : Nat) := Index d → Index d → Rat

/-- Sum a rational-valued function over all local indices. -/
def sumFin (d : Nat) (f : Fin d → Rat) : Rat := ((List.finRange d).map f).sum

/-- The squared Frobenius norm of the matrix. -/
def normSq {d : Nat} (c : Matrix d) : Rat :=
  sumFin d fun i => sumFin d fun j => sumFin d fun k =>
  sumFin d fun a => sumFin d fun b => sumFin d fun e =>
    c (i,j,k) (a,b,e) * c (i,j,k) (a,b,e)

/-- Partial trace over the first tensor factor. -/
def tr1 {d : Nat} (c : Matrix d) (j k b e : Fin d) : Rat :=
  sumFin d fun i => c (i,j,k) (i,b,e)

/-- Partial trace over the second tensor factor. -/
def tr2 {d : Nat} (c : Matrix d) (i k a e : Fin d) : Rat :=
  sumFin d fun j => c (i,j,k) (a,j,e)

/-- Partial trace over the third tensor factor. -/
def tr3 {d : Nat} (c : Matrix d) (i j a b : Fin d) : Rat :=
  sumFin d fun k => c (i,j,k) (a,b,k)

/-- Partial trace over the first and second tensor factors. -/
def tr12 {d : Nat} (c : Matrix d) (k e : Fin d) : Rat :=
  sumFin d fun i => sumFin d fun j => c (i,j,k) (i,j,e)

/-- Partial trace over the first and third tensor factors. -/
def tr13 {d : Nat} (c : Matrix d) (j b : Fin d) : Rat :=
  sumFin d fun i => sumFin d fun k => c (i,j,k) (i,b,k)

/-- Partial trace over the second and third tensor factors. -/
def tr23 {d : Nat} (c : Matrix d) (i a : Fin d) : Rat :=
  sumFin d fun j => sumFin d fun k => c (i,j,k) (a,j,k)

/-- Trace over all three tensor factors. -/
def trace {d : Nat} (c : Matrix d) : Rat :=
  sumFin d fun i => sumFin d fun j => sumFin d fun k => c (i,j,k) (i,j,k)

/-- The square of a rational scalar. -/
def sq (x : Rat) : Rat := x*x

/-- The squared norm of the original matrix. -/
def t0 {d : Nat} (c : Matrix d) : Rat := normSq c

/-- The sum of squared norms of the three one-factor partial traces. -/
def t1 {d : Nat} (c : Matrix d) : Rat :=
  (sumFin d fun i => sumFin d fun j => sumFin d fun a => sumFin d fun b => sq (tr1 c i j a b)) +
  (sumFin d fun i => sumFin d fun j => sumFin d fun a => sumFin d fun b => sq (tr2 c i j a b)) +
  (sumFin d fun i => sumFin d fun j => sumFin d fun a => sumFin d fun b => sq (tr3 c i j a b))

/-- The sum of squared norms of the three two-factor partial traces. -/
def t2 {d : Nat} (c : Matrix d) : Rat :=
  (sumFin d fun i => sumFin d fun j => sq (tr12 c i j)) +
  (sumFin d fun i => sumFin d fun j => sq (tr13 c i j)) +
  (sumFin d fun i => sumFin d fun j => sq (tr23 c i j))

/-- The square of the full trace. -/
def t3 {d : Nat} (c : Matrix d) : Rat := sq (trace c)

/-- The three-copy Werner quadratic form, with `-a` as the swap coefficient
in the unnormalized one-copy operator. Each squared partial-trace norm is
weighted by `(-a)` to the power of the number of factors traced out. -/
def q {d : Nat} (a : Rat) (c : Matrix d) : Rat :=
  t0 c - a * t1 c + a*a * t2 c - a*a*a * t3 c

/-- The three-copy form at parameter one half. -/
def endpoint {d : Nat} (c : Matrix d) : Rat := q (1/2) c

/-- The mean of the three two-site forms at parameter one half. For each
form, one of the three factors is one site and the other two are grouped
together as the second site. -/
def cutAverage {d : Nat} (c : Matrix d) : Rat :=
  t0 c - (1/6) * (t1 c + t2 c) + (1/4) * t3 c

/-- The sharp lower-bound coefficient (1 − 2a)(1 − a)². -/
def curve (a : Rat) : Rat := (1-2*a)*(1-a)*(1-a)

/-- A sum of two outer products, giving an explicit rank-at-most-two factorization. -/
def RankAtMostTwo {d : Nat} (c : Matrix d) : Prop :=
  ∃ u v x y : Index d → Rat, ∀ i j, c i j = u i * v j + x i * y j

/-- A nonzero two-by-two minor witnesses rank at least two. -/
def HasRankTwoMinor {d : Nat} (c : Matrix d) : Prop :=
  ∃ i j k l, c i k * c j l - c i l * c j k ≠ 0

/-- There exists a rational matrix written as a sum of two dyads on which the
three-copy form is strictly negative. This is the rational matrix test. -/
def ThreeCopyDistillable (d : Nat) (a : Rat) : Prop :=
  ∃ c : Matrix d, RankAtMostTwo c ∧ q a c < 0

/-- Fix a local dimension `d ≥ 2` and assume the form at `a = 1/2` is
nonnegative on every rational sum of two dyads in that dimension. For every
rational `a`, a rational sum of two dyads has negative form exactly when
`a > 1/2`. In particular, the endpoint itself has no negative witness. -/
theorem threshold_of_endpoint {d : Nat} (hd : 2 ≤ d)
    (he : ∀ c : Matrix d, RankAtMostTwo c → 0 ≤ endpoint c) (a : Rat) :
    1/2 < a ↔ ThreeCopyDistillable d a := by sorry

/-- Fix a local dimension `d ≥ 2` and a rational parameter `0 ≤ a ≤ 1/2`.
Assume the endpoint form and the mean of the three cut forms are both
nonnegative on every rational sum of two dyads in that dimension. Then the
three-copy form of each such matrix is at least `(1 − 2a)(1 − a)²` times its
squared Frobenius norm. Equality is attained by a rational matrix of squared
Frobenius norm two whose nonzero two-by-two minor certifies rank exactly two. -/
theorem sharp_curve_of_endpoint_and_cuts {d : Nat} (hd : 2 ≤ d)
    (he : ∀ c : Matrix d, RankAtMostTwo c → 0 ≤ endpoint c)
    (hcut : ∀ c : Matrix d, RankAtMostTwo c → 0 ≤ cutAverage c)
    {a : Rat} (ha : 0 ≤ a) (hb : a ≤ 1/2) :
    (∀ c : Matrix d, RankAtMostTwo c → curve a * t0 c ≤ q a c) ∧
    ∃ c : Matrix d, RankAtMostTwo c ∧ HasRankTwoMinor c ∧ t0 c = 2 ∧ q a c = 2 * curve a := by sorry

end Werner3CopyCertify

end
