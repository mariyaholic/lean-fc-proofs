module

public import SidonC1a.PackedSquare

@[expose] public section

namespace SidonC1a

/-- The physical coordinate of knot k in the convolution grid. -/
def knot (n k : Nat) : Rat := -1/2 + (k : Rat) / (2*n)

/-- Width of a bin in the input step function. -/
def binWidth (n : Nat) : Rat := 1 / (2*n)

/-- Half-open bins partition the support beginning at -1/4. -/
def stepFunction (n : Nat) (a : Nat → Nat) (x : Rat) : Nat :=
  let cell := ((x + 1/4) * (2*n)).floor
  if 0 ≤ cell ∧ cell.toNat < n then a cell.toNat else 0

/-- Area under the step function, summing height times width over its bins. -/
def stepMass (n : Nat) (a : Nat → Nat) : Rat := (sumUp a n : Rat) / (2*n)

def ratSum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => ratSum f n + f n

/-- Length of the intersection of intervals with endpoints l,r and s,t. -/
def overlap (l r s t : Rat) : Rat := max 0 (min r t - max l s)

/-- In bin units the first interval is [i,i+1], the reflected one [x-j-1,x-j].
Translating both by -i makes their overlap depend only on m=i+j. -/
def diagonalLength (x : Rat) (m : Nat) : Rat :=
  overlap 0 1 (x - (m : Rat) - 1) (x - (m : Rat))

theorem binPair_overlap (x : Rat) (i j : Nat) :
    overlap i ((i : Rat)+1) (x-j-1) (x-j) = diagonalLength x (i+j) := by
  simp only [diagonalLength, overlap, Rat.natCast_add, Rat.min_def, Rat.max_def]
  grind

/-- Sum the integrals of the products of bin indicators by the diagonal i+j.
In bin units the reflecting coordinate is x = (t+1/2)·2n. -/
def autoIntegral (n : Nat) (a : Nat → Nat) (t : Rat) : Rat :=
  ratSum (fun m => (convolution a m : Rat) * diagonalLength ((t+1/2)*(2*n)) m)
    (2*n-1) / (2*n)

/-- The coefficient at knot k before multiplying by the bin width. -/
def knotPeak (n : Nat) (a : Nat → Nat) (k : Nat) : Nat :=
  if 0 < k ∧ k ≤ 2*n-1 then convolution a (k-1) else 0

def ratioBound (n peak massSum : Nat) : Rat := (2*n*peak : Nat) / (massSum : Rat)^2

end SidonC1a
