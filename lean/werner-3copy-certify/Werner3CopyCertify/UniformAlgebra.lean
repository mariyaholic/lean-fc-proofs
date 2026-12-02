module

public import Werner3CopyCertify.UniformCoefficients
public import Std

@[expose] public section

namespace Werner3CopyCertify.Coefficients

/-- Common denominator for the eight orbit tensors and both determinant forms. -/
def denominator : Nat := 36028797018963968000000

def bias : Nat := 2^80
def base : Nat := 2^96

/-- Extract one signed coefficient, scaled by the common denominator. -/
def component (word index : Nat) : Int :=
  Int.ofNat ((word >>> (96*index)) % base) - Int.ofNat bias

def tensorSum (word : Nat) : Int :=
  component word 0 + component word 1 + component word 2 + component word 3 +
  component word 4 + component word 5 + component word 6 + component word 7

/-- The four local permutations for each product in the determinant, as
indices into the lexicographically ordered permutations of 0,1,2,3. -/
def localBits (cross : Bool) (p : Nat) : Option (Nat × Nat) :=
  if cross then
    match p with
    | 16 => some (0,0) | 10 => some (0,1) | 13 => some (1,0) | 7 => some (1,1)
    | _ => none
  else
    match p with
    | 0 => some (0,0) | 1 => some (0,1) | 6 => some (1,0) | 7 => some (1,1)
    | _ => none

def tensorTerm (w : Nat → Int) (cross : Bool) (i j k : Nat) : Int :=
  match localBits cross i, localBits cross j, localBits cross k with
  | some a, some b, some c => w (a.1+b.1+c.1) * w (a.2+b.2+c.2)
  | _, _, _ => 0

def kCoefficient (w : Nat → Int) (i j k : Nat) : Int :=
  tensorTerm w false i j k - tensorTerm w true i j k

def alphaWeight (n : Nat) : Int := (-37)^n * (80 : Int)^(3-n)

def handWeight : Nat → Int
  | 0 => 34 | 1 => -16 | 2 => 8 | _ => -5

def alphaK (i j k : Nat) : Int :=
  Int.ofNat (denominator / 80^6) * kCoefficient alphaWeight i j k

def handK (i j k : Nat) : Int :=
  796570481880293 * Int.ofNat (denominator / (9007199254740992*256)) *
    kCoefficient handWeight i j k

/-- Two bits per image, least significant image first. -/
def permutations : Array Nat :=
  #[228,180,216,120,156,108,225,177,201,57,141,45,
    210,114,198,54,78,30,147,99,135,39,75,27]

def imageAt (p a : Nat) : Nat := ((permutations[p]?.getD 0) >>> (2*a)) % 4

def commonImage (i j k a b : Nat) : Bool :=
  imageAt i a == b && imageAt j a == b && imageAt k a == b

def inIdeal (i j k : Nat) : Bool :=
  commonImage i j k 2 0 || commonImage i j k 0 2 ||
    commonImage i j k 1 3 || commonImage i j k 3 1

/-- The tensor is invariant under permutations of the three sites. -/
noncomputable def word (i j k : Nat) : Nat :=
  ((slices[i]?.getD #[])[j-i]?.getD #[])[k-j]?.getD 0

noncomputable def checkSlice (i : Nat) : Bool :=
  (List.range (24-i)).all fun a =>
    (List.range (24-(i+a))).all fun b =>
      let j := i+a
      let k := j+b
      inIdeal i j k || decide (alphaK i j k = tensorSum (word i j k) + handK i j k)

private theorem allSlices : ∀ i : Fin 24, checkSlice i.val = true := by
  intro i
  match i with
  | ⟨0, _⟩ => exact (by decide +kernel : checkSlice 0 = true)
  | ⟨1, _⟩ => exact (by decide +kernel : checkSlice 1 = true)
  | ⟨2, _⟩ => exact (by decide +kernel : checkSlice 2 = true)
  | ⟨3, _⟩ => exact (by decide +kernel : checkSlice 3 = true)
  | ⟨4, _⟩ => exact (by decide +kernel : checkSlice 4 = true)
  | ⟨5, _⟩ => exact (by decide +kernel : checkSlice 5 = true)
  | ⟨6, _⟩ => exact (by decide +kernel : checkSlice 6 = true)
  | ⟨7, _⟩ => exact (by decide +kernel : checkSlice 7 = true)
  | ⟨8, _⟩ => exact (by decide +kernel : checkSlice 8 = true)
  | ⟨9, _⟩ => exact (by decide +kernel : checkSlice 9 = true)
  | ⟨10, _⟩ => exact (by decide +kernel : checkSlice 10 = true)
  | ⟨11, _⟩ => exact (by decide +kernel : checkSlice 11 = true)
  | ⟨12, _⟩ => exact (by decide +kernel : checkSlice 12 = true)
  | ⟨13, _⟩ => exact (by decide +kernel : checkSlice 13 = true)
  | ⟨14, _⟩ => exact (by decide +kernel : checkSlice 14 = true)
  | ⟨15, _⟩ => exact (by decide +kernel : checkSlice 15 = true)
  | ⟨16, _⟩ => exact (by decide +kernel : checkSlice 16 = true)
  | ⟨17, _⟩ => exact (by decide +kernel : checkSlice 17 = true)
  | ⟨18, _⟩ => exact (by decide +kernel : checkSlice 18 = true)
  | ⟨19, _⟩ => exact (by decide +kernel : checkSlice 19 = true)
  | ⟨20, _⟩ => exact (by decide +kernel : checkSlice 20 = true)
  | ⟨21, _⟩ => exact (by decide +kernel : checkSlice 21 = true)
  | ⟨22, _⟩ => exact (by decide +kernel : checkSlice 22 = true)
  | ⟨23, _⟩ => exact (by decide +kernel : checkSlice 23 = true)
  | ⟨n+24, hn⟩ => omega

/-- Every sorted triple outside the orthogonality ideal satisfies the integer
coefficient identity. The eight signed components are decoded individually. -/
theorem sorted_coefficient_identity {i j k : Nat} (hij : i ≤ j) (hjk : j ≤ k)
    (hk : k < 24) (h : inIdeal i j k = false) :
    alphaK i j k = tensorSum (word i j k) + handK i j k := by
  have hs := allSlices ⟨i, by omega⟩
  simp only [checkSlice, List.all_eq_true, List.mem_range] at hs
  have eqn := hs (j-i) (by omega) (k-j) (by omega)
  simp only [show i+(j-i) = j by omega, show j+(k-j) = k by omega, h,
    Bool.false_or, decide_eq_true_eq] at eqn
  exact eqn

end Werner3CopyCertify.Coefficients

end
