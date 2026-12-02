module

public import Init.Grind.Ordered.Ring

/-!
# The overlap inequality and binary quantum Hamming bound

The two-ball inequality of Zhang and Chen (arXiv:2606.15558v1) counts words
over an alphabet of four symbols, corresponding to the four Pauli error
labels for a qubit. Its only hypothesis is the numerical length condition
`6*t ≤ n + 1`. The dimension bounds use abstract normalized weight enumerators.
For radii `t ≥ 5`, the all-radius dimension theorem takes `RainsLengthBound n K d`
as an explicit hypothesis. Its signature includes that hypothesis at every
radius. The separate theorem for `t ≤ 4` needs only the enumerator, dimension
and distance hypotheses, at every length.

Zhang and Chen's arXiv:2606.22538v2 treats nonbinary quantum codes of local
dimension `q ≥ 3` and is background here.
-/

@[expose] public section

namespace QhbQubitCertify

open Lean.Grind Std

/-- The binomial coefficient `choose n j`, including zero when `j > n`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n+1, j+1 => choose n j + choose n (j+1)

/-- Sum over the indices strictly below the first argument. -/
def sumBelow {α : Type} [Zero α] [Add α] : Nat → (Nat → α) → α
  | 0, _ => 0
  | n+1, f => sumBelow n f + f n

/-- The number of quaternary words at distance j from a fixed word. -/
def shell (n j : Nat) : Nat := 3^j * choose n j

/-- The number of quaternary words at distance at most t from a fixed word. -/
def volume (n t : Nat) : Nat := sumBelow (t+1) (shell n)

/-- For `s ≤ n`, the degree-`j` coefficient of `(1 − X)^s (1 + 3X)^(n − s)`.
The defining sum uses natural-number subtraction for `n - s` at all inputs. -/
def krawtchouk (n s j : Nat) : Int :=
  sumBelow (j+1) fun i =>
    (-1 : Int)^i * (3 : Int)^(j-i) * choose s i * choose (n-s) (j-i)

/-- The sum of quaternary Krawtchouk coefficients through degree t. -/
def lloyd (n s t : Nat) : Int := sumBelow (t+1) (krawtchouk n s)

/-- For centers at distance `s` in `n` coordinates and valid coordinate counts,
the number of words matching only the second center in `b` coordinates, neither
center in `c` coordinates, and differing from the common symbol in `k` of the
`n - s` coordinates where the centers agree. -/
def typeMultiplicity (n s c b k : Nat) : Nat :=
  choose s c * 2 ^ c * choose (s - c) b * choose (n - s) k * 3 ^ k

/-- The size of the intersection of radius-t balls at separation s in n
quaternary coordinates. Invalid center separation has count zero. -/
def intersection (n s t : Nat) : Nat :=
  if s ≤ n then
    sumBelow (s + 1) fun c =>
      sumBelow (s - c + 1) fun b =>
        sumBelow (n - s + 1) fun k =>
          if b + c + k ≤ t ∧ s - b + k ≤ t then
            typeMultiplicity n s c b k
          else 0
  else 0

attribute [local instance] Ring.intCast Semiring.natCast

/-- The normalized Shor–Laflamme enumerator constraints for length `n`, code
dimension `K` and distance at least `d`. Here `A 0 = 1` and, for weights through
`n`, `A` is nonnegative, is bounded above by `B`, and agrees with `B` below
`d`. The inverse MacWilliams transform of `B` gives `K * 2^n` times `A` through
weight `n`. -/
structure WeightEnumerators (R : Type) [CommRing R] [LE R] (n K d : Nat) where
  A : Nat → R
  B : Nat → R
  atZero : A 0 = 1
  nonneg : ∀ i, i ≤ n → 0 ≤ A i
  dominates : ∀ i, i ≤ n → A i ≤ B i
  distance : ∀ i, i ≤ n → i < d → A i = B i
  macWilliams : ∀ j, j ≤ n →
    ((K * 2^n : Nat) : R) * A j =
      sumBelow (n+1) (fun i => (krawtchouk n i j : R) * B i)

/-- The length consequence of Rains' shadow bound for binary quantum codes.
For every natural radius `t`, `K > 1` and `2*t < d` imply `6*t ≤ n + 1`. -/
def RainsLengthBound (n K d : Nat) : Prop :=
  ∀ t, 1 < K → 2*t < d → 6*t ≤ n+1

/-- For all natural `n`, `s` and `t` satisfying `6*t ≤ n + 1`, the product
of the radius-`t` ball volume and the intersection count at separation `s` is
at most the squared Lloyd value. The comparison is in the integers. The
intersection count is zero by definition when `s > n`. -/
theorem all_t_overlap (n s t : Nat) (hlen : 6*t ≤ n+1) :
    (volume n t : Int) * intersection n s t ≤ lloyd n s t ^ 2 := by sorry

/-- Normalized weight enumerators over a linearly ordered commutative ring,
`K > 1`, `2*t < d`, and the explicit hypothesis `RainsLengthBound n K d`
imply the binary quantum Hamming bound `K * volume n t ≤ 2^n`. The theorem
assumes the Rains bound for every radius, including `t ≥ 5`. -/
theorem qubit_quantum_hamming_bound {R : Type} [CommRing R] [LE R] [LT R]
    [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] {n K d t : Nat}
    (E : WeightEnumerators R n K d) (hK : 1 < K) (hd : 2*t < d)
    (rains : RainsLengthBound n K d) : K * volume n t ≤ 2^n := by sorry

/-- At every length, normalized weight enumerators over a linearly ordered
commutative ring, `K > 1`, `2*t < d`, and `t ≤ 4` suffice for the binary
quantum Hamming bound `K * volume n t ≤ 2^n`. These are the only hypotheses. -/
theorem qubit_quantum_hamming_bound_t_le_4 {R : Type} [CommRing R] [LE R] [LT R]
    [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] {n K d t : Nat}
    (E : WeightEnumerators R n K d) (hK : 1 < K) (hd : 2*t < d) (ht : t ≤ 4) :
    K * volume n t ≤ 2^n := by sorry

end QhbQubitCertify

end
