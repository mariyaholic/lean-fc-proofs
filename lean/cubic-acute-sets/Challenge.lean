module

/-!
# Acute sets of cube vertices

Let `a(n)` be the maximum size of a subset of the vertices of `{0, 1}^n`
such that every triangle from three distinct vertices has three strictly acute angles.
The cube is embedded in Euclidean space. The integer dot product at a vertex
equals the real dot product because the coordinates are integers.

We represent a finite set by a list with no repeated entries. Its length is its
cardinality, and the angle condition ranges over every ordered triple of
distinct entries. For fewer than three distinct vertices the angle condition
is vacuous. The three statements assert `a(8) = 10`, `a(16) ≥ 129`, and
`a(26) ≥ 250`. Only the dimension-eight statement includes an upper bound.
-/

@[expose] public section

namespace CubicAcuteSets

/-- A vertex of the `n`-dimensional unit hypercube `{0, 1}^n`. -/
abbrev Point (n : Nat) := Fin n → Bool

/-- Integer embedding of `{0, 1}^n` into `ℤ^n`. -/
def toIntVec {n : Nat} (p : Point n) : Fin n → Int :=
  fun i => if p i then 1 else 0

/-- Sum of `f 0 + ... + f (k - 1)` in `ℤ`. -/
def sumIntBelow (f : Nat → Int) : Nat → Int :=
  Nat.rec 0 (fun k sum => sum + f k)

/-- Standard inner product on `ℤ^n`. -/
def dotZ {n : Nat} (u v : Fin n → Int) : Int :=
  sumIntBelow (fun i => if h : i < n then u ⟨i, h⟩ * v ⟨i, h⟩ else 0) n

/-- Coordinate-wise difference `p - q` in `ℤ^n`. -/
def diffZ {n : Nat} (p q : Point n) : Fin n → Int :=
  fun i => toIntVec p i - toIntVec q i

/-- `p, q, r` form an acute angle at `q` in `ℤ^n`. -/
def IsAcuteAngleZ {n : Nat} (p q r : Point n) : Prop :=
  0 < dotZ (diffZ p q) (diffZ r q)

/-- A duplicate-free list of vertices in `{0, 1}^n` where every three distinct vertices determine
    only acute angles (equivalently, no right angle and no Boolean sandwich). -/
def IsAcute {n : Nat} (S : List (Point n)) : Prop :=
  S.Nodup ∧
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → q ≠ r → p ≠ r → IsAcuteAngleZ p q r

/-- Existence of an acute set of cardinality `k` in dimension `n`. -/
def HasAcuteSet (n k : Nat) : Prop :=
  ∃ S : List (Point n), IsAcute S ∧ S.length = k

/-- Upper bound predicate: every acute set in `{0, 1}^n` has size at most `u`. -/
def AcuteUpperBound (n u : Nat) : Prop :=
  ∀ S : List (Point n), IsAcute S → S.length ≤ u

/-- The largest acute subset of the eight-dimensional cube has ten vertices. -/
theorem exact_a_8 : HasAcuteSet 8 10 ∧ AcuteUpperBound 8 10 := by sorry

/-- The sixteen-dimensional cube contains an acute set of 129 vertices. -/
theorem hasAcuteSet_16_129 : HasAcuteSet 16 129 := by sorry

/-- The twenty-six-dimensional cube contains an acute set of 250 vertices. -/
theorem hasAcuteSet_26_250 : HasAcuteSet 26 250 := by sorry

end CubicAcuteSets

end
