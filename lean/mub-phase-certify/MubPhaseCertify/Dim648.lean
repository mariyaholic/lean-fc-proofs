module

public import MubPhaseCertify.FourierHadamard

@[expose] public section

namespace MubPhaseCertify
namespace Dim648

/-- Entry bits encode the supplement digits e1 + 2e2 + 4t1 + 12t2. -/
def differenceTable : Array (Array Nat) := #[
  #[0,0,0,0,0,0,0,0,0],
  #[0,2,31,4,10,6,5,3,1],
  #[0,1,20,5,4,10,15,6,7],
  #[0,3,28,2,7,11,29,21,30],
  #[0,12,10,3,9,27,33,26,23],
  #[0,14,26,9,5,28,20,33,18],
  #[0,13,19,1,2,35,14,32,16],
  #[0,15,18,10,8,25,2,7,9],
  #[0,24,7,11,6,13,35,17,34],
  #[0,26,33,8,3,17,6,22,27],
  #[0,25,13,7,11,20,28,19,33],
  #[0,27,5,6,1,18,23,24,12],
  #[0,4,8,12,24,16,32,28,20],
  #[0,6,27,16,34,22,25,31,21],
  #[0,5,16,17,28,14,11,34,15],
  #[0,7,24,14,31,15,13,1,2],
  #[0,16,6,15,33,7,17,18,31],
  #[0,18,34,21,29,8,4,13,26],
  #[0,17,15,13,26,3,10,12,24],
  #[0,19,14,22,32,5,34,35,17],
  #[0,28,3,23,30,29,19,9,6],
  #[0,30,29,20,27,33,26,2,11],
  #[0,29,21,19,35,24,12,11,5],
  #[0,31,1,18,25,34,7,16,32],
  #[0,8,4,24,12,32,16,20,28],
  #[0,10,35,28,22,26,21,23,29],
  #[0,9,12,29,16,30,31,14,35],
  #[0,11,32,26,19,31,9,29,22],
  #[0,20,2,27,21,23,1,10,3],
  #[0,22,30,33,17,12,24,5,10],
  #[0,21,23,25,14,19,30,4,8],
  #[0,23,22,34,20,21,18,15,25],
  #[0,32,11,35,18,9,3,25,14],
  #[0,34,25,32,15,1,22,30,19],
  #[0,33,17,31,23,4,8,27,13],
  #[0,35,9,30,13,2,27,8,4],
]

def entry (row col : Nat) : Nat := (differenceTable[row]?.getD #[])[col]?.getD 0

def diff (r a b : Nat) : Nat :=
  let x := entry r a
  let y := entry r b
  ((x%2 + 2 - y%2)%2) + 2*((x/2%2 + 2 - y/2%2)%2) +
    4*((x/4%3 + 3 - y/4%3)%3) + 12*((x/12%3 + 3 - y/12%3)%3)

def differences (a b : Nat) : Nat :=
  (List.range 36).foldl (fun mask r => mask ||| (1 <<< diff r a b)) 0

def differenceCheck : Bool :=
  (List.range 9).all fun a => (List.range 9).all fun b =>
    a >= b || differences a b == 68719476735

/-- Every pair of columns has all 36 group differences exactly once. -/
theorem differences_complete : differenceCheck = true := by decide +kernel

/-- Exact multiplicity of a group element among the 36 row differences. -/
def differenceCount (a b t : Nat) : Nat :=
  ((List.range 36).filter fun r => diff r a b == t).length

def multiplicityCheck : Bool :=
  (List.range 9).all fun a => (List.range 9).all fun b =>
    a >= b || (List.range 36).all fun t => differenceCount a b t == 1

/-- Each group difference occurs once for each ordered pair a < b. -/
theorem difference_multiplicities : multiplicityCheck = true := by decide +kernel

theorem difference_count (a b t : Nat) (ha : a < 9) (hb : b < 9)
    (hab : a < b) (ht : t < 36) : differenceCount a b t = 1 := by
  have h := difference_multiplicities
  simp only [multiplicityCheck, List.all_eq_true, List.mem_range] at h
  have hh := h a ha b hb
  simp only [Nat.not_le.mpr hab, decide_false, Bool.false_or] at hh
  have ht' := List.all_eq_true.mp hh t (List.mem_range.mpr ht)
  exact beq_iff_eq.mp ht'

/-- Rows of the Paley type-II Hadamard matrix as positive-entry bitsets. -/
def paleyRows : Array Nat := #[68719476733,22906492244,65233751287,24068400721,54776574943,27554126149,12947869567,41497027861,51791478259,28549157977,1007482831,45477155173,4029931315,44469667225,16119725251,40439715433,64478900995,24319908265,51757173775,28560156325,870264895,45521148565,3481059571,44645640793,13924238275,41143609705,55696953091,27135485353,16629382159,39822464677,66517528627,21850905241,59911684303,18684144229,33488307007,6017100181]

def paleyBit (r c : Nat) : Bool := ((paleyRows[r]?.getD 0 >>> c) &&& 1) == 1

/-- Symmetric Paley conference matrix over the field with 17 elements. -/
def conference17 (r c : Nat) : Int :=
  if r == c then 0 else if r == 0 || c == 0 then 1
  else if [1,2,4,8,9,13,15,16].contains ((c + 17 - r) % 17) then 1 else -1

/-- The type-II doubling of the order-18 Paley conference matrix. -/
def paleyEntry (r c : Nat) : Int :=
  let a : Int := if r%2 == 1 && c%2 == 1 then -1 else 1
  let b : Int := if r%2 == 0 && c%2 == 0 then 1 else -1
  conference17 (r/2) (c/2) * a + if r/2 == c/2 then b else 0

def paleyConstructionCheck : Bool :=
  (List.range 36).all fun r => (List.range 36).all fun c =>
    paleyBit r c == decide (paleyEntry r c = 1) &&
      decide (paleyEntry r c = 1 ∨ paleyEntry r c = -1)

/-- The packed rows equal the Paley construction, and every entry is a sign. -/
theorem paley_construction : paleyConstructionCheck = true := by decide +kernel

def sumBits (r s : Nat) : Nat :=
  (List.range 36).foldl (fun n c => n + if paleyBit r c == paleyBit s c then 1 else 0) 0

def hadamardCheck : Bool :=
  (List.range 36).all fun r => (List.range 36).all fun s =>
    if r == s then sumBits r s == 36 else sumBits r s == 18

/-- Each pair of distinct rows agrees in exactly half the positions. -/
theorem paley_orthogonality : hadamardCheck = true := by decide +kernel

theorem paley_agreement (r s : Nat) (hr : r < 36) (hs : s < 36) :
    sumBits r s = if r = s then 36 else 18 := by
  have h := paley_orthogonality
  simp only [hadamardCheck, List.all_eq_true, List.mem_range] at h
  have hh := h r hr s hs
  by_cases e : r = s <;> simp_all

/-- Exact row inner product of the explicit sign matrix. -/
def dot (r s : Nat) : Int :=
  (List.range 36).foldl (fun v c => v + paleyEntry r c * paleyEntry s c) 0

def dotCheck : Bool :=
  (List.range 36).all fun r => (List.range 36).all fun s =>
    decide (dot r s = if r = s then 36 else 0)

theorem paley_dot_check : dotCheck = true := by decide +kernel

/-- The actual Paley type-II rows are orthogonal with squared norm 36. -/
theorem paley_dot (r s : Nat) (hr : r < 36) (hs : s < 36) :
    dot r s = if r = s then 36 else 0 := by
  have h := paley_dot_check
  simp only [dotCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h r hr s hs

/-- Exact column inner product of the same sign matrix. -/
def columnDot (r s : Nat) : Int :=
  (List.range 36).foldl (fun v c => v + paleyEntry c r * paleyEntry c s) 0

def columnDotCheck : Bool :=
  (List.range 36).all fun r => (List.range 36).all fun s =>
    decide (columnDot r s = if r = s then 36 else 0)

theorem paley_column_dot_check : columnDotCheck = true := by decide +kernel

/-- The Paley columns are orthogonal with squared norm 36. -/
theorem paley_column_dot (r s : Nat) (hr : r < 36) (hs : s < 36) :
    columnDot r s = if r = s then 36 else 0 := by
  have h := paley_column_dot_check
  simp only [columnDotCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h r hr s hs

end Dim648
end MubPhaseCertify
