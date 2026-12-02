module

public import KissingCodesCertify.Basic

@[expose] public section

namespace KissingCodesCertify.PackedGram

/-- Bit j of each plane is one binary digit of lane j, least significant first. -/
def read (j : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (x.testBit j).toNat + 2 * read j xs

def majority (a b c : Nat) := (a &&& b) ||| ((a ^^^ b) &&& c)

private theorem digit_add (a b c j : Nat) :
    ((a ^^^ b ^^^ c).testBit j).toNat + 2 * ((majority a b c).testBit j).toNat =
    (a.testBit j).toNat + (b.testBit j).toNat + (c.testBit j).toNat := by
  simp only [majority, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit j <;> cases b.testBit j <;> cases c.testBit j <;> decide

def addTail : List Nat → Nat → List Nat
  | [], c => [c]
  | x :: xs, c => (x ^^^ c) :: addTail xs (x &&& c)

private theorem read_tail (xs : List Nat) (c j : Nat) :
    read j (addTail xs c) = read j xs + (c.testBit j).toNat := by
  induction xs generalizing c with
  | nil => simp [addTail, read]
  | cons x xs ih =>
    have h := digit_add x 0 c j
    simp [majority] at h
    simp [addTail, read, ih]
    omega

def add (xs ys : List Nat) (carry : Nat := 0) : List Nat :=
  match xs with
  | [] => addTail ys carry
  | x :: xt =>
    match ys with
    | [] => addTail (x :: xt) carry
    | y :: yt => (x ^^^ y ^^^ carry) :: add xt yt (majority x y carry)
termination_by structural xs

theorem read_add (xs ys : List Nat) (c j : Nat) :
    read j (add xs ys c) = read j xs + read j ys + (c.testBit j).toNat := by
  induction xs generalizing ys c with
  | nil => simp [add, read, read_tail]
  | cons x xt ih =>
    cases ys with
    | nil => simp only [add, read_tail, read, Nat.add_zero]
    | cons y yt =>
      have h := digit_add x y c j
      simp only [add, read, ih]
      omega

def more (a b c : Nat) := (a ^^^ (a &&& b)) ||| (c ^^^ (c &&& (a ^^^ b)))

private theorem more_bit (a b c j : Nat) :
    (more a b c).testBit j =
    decide ((b.testBit j).toNat < (a.testBit j).toNat ∨
      (b.testBit j = a.testBit j ∧ c.testBit j = true)) := by
  simp only [more, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit j <;> cases b.testBit j <;> cases c.testBit j <;> decide

def greaterTail (xs : List Nat) (c : Nat) : Nat :=
  match xs with
  | [] => c
  | x :: xt => greaterTail xt (more 0 x c)

def greater (xs ys : List Nat) (carry : Nat := 0) : Nat :=
  match xs with
  | [] => greaterTail ys carry
  | x :: xt =>
    match ys with
    | [] => greater xt [] (more x 0 carry)
    | y :: yt => greater xt yt (more x y carry)
termination_by structural xs

private theorem ordered_bit (u v : Nat) (x y c : Bool) :
    (v < u ∨ v = u ∧ (y.toNat < x.toNat ∨ y = x ∧ c = true)) ↔
    y.toNat + 2*v < x.toNat + 2*u ∨ y.toNat + 2*v = x.toNat + 2*u ∧ c = true := by
  cases x <;> cases y <;> cases c <;> simp <;> omega

theorem greater_bit (xs ys : List Nat) (c j : Nat) :
    (greater xs ys c).testBit j = true ↔
    read j ys < read j xs ∨ read j ys = read j xs ∧ c.testBit j = true := by
  induction xs generalizing ys c with
  | nil =>
    simp only [greater, read]
    induction ys generalizing c with
    | nil => simp [greaterTail, read]
    | cons y yt ih =>
      simpa [greaterTail, ih, more_bit, read] using
        (ordered_bit 0 (read j yt) false (y.testBit j) (c.testBit j))
  | cons x xt ih =>
    cases ys with
    | nil =>
      simpa [greater, ih, more_bit, read] using
        (ordered_bit (read j xt) 0 (x.testBit j) false (c.testBit j))
    | cons y yt =>
      simpa [greater, ih, more_bit, read] using
        (ordered_bit (read j xt) (read j yt) (x.testBit j) (y.testBit j) (c.testBit j))

structure Column where
  pos : List Nat
  neg : List Nat

def value (col : Column) (j : Nat) : Int := (read j col.pos : Int) - read j col.neg

def zero : Column := ⟨[], []⟩

def plus (a b : Column) : Column := ⟨add a.pos b.pos, add a.neg b.neg⟩

theorem value_plus (a b : Column) (j : Nat) : value (plus a b) j = value a j + value b j := by
  simp [value, plus, read_add]
  omega

/-- Multiplication by a binary numeral via shifts of the planes. -/
def scaleFuel (fuel n : Nat) (x : Column) : Column :=
  match fuel with
  | 0 => zero
  | fuel+1 =>
    if n = 0 then zero else
      let y := scaleFuel fuel (n / 2) x
      let twice : Column := ⟨0 :: y.pos, 0 :: y.neg⟩
      if n % 2 = 1 then plus x twice else twice

def scaleNat (n : Nat) (x : Column) := scaleFuel n n x

private theorem value_scaleFuel (fuel n : Nat) (x : Column) (j : Nat) (hf : n ≤ fuel) :
    value (scaleFuel fuel n x) j = (n : Int) * value x j := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by omega
    simp [scaleFuel, hn, zero, value, read]
  | succ fuel ih =>
    rw [scaleFuel]
    split
    · rename_i h; simp [h, zero, value, read]
    · rename_i h
      have hrec := ih (n/2) (by omega)
      have hd : value ⟨0 :: (scaleFuel fuel (n/2) x).pos, 0 :: (scaleFuel fuel (n/2) x).neg⟩ j =
          2 * value (scaleFuel fuel (n/2) x) j := by simp [value, read]; omega
      split
      · rename_i he
        rw [value_plus, hd, hrec]
        have hn : (n : Int) = 1 + 2 * (↑(n/2) : Int) := by omega
        conv => rhs; rw [hn]
        simp [Int.add_mul, Int.mul_assoc]
      · rename_i he
        rw [hd, hrec]
        have hn : (n : Int) = 2 * (↑(n/2) : Int) := by omega
        conv => rhs; rw [hn]
        rw [Int.mul_assoc]

theorem value_scaleNat (n : Nat) (x : Column) (j : Nat) :
    value (scaleNat n x) j = (n : Int) * value x j := value_scaleFuel n n x j (Nat.le_refl _)

def scale (z : Int) (x : Column) : Column :=
  let a := scaleNat z.natAbs x
  if 0 ≤ z then a else ⟨a.neg, a.pos⟩

theorem value_scale (z : Int) (x : Column) (j : Nat) : value (scale z x) j = z * value x j := by
  unfold scale
  split
  · rename_i h
    rw [value_scaleNat, Int.natAbs_of_nonneg h]
  · rename_i h
    have hs := value_scaleNat z.natAbs x j
    have hz : (↑z.natAbs : Int) = -z := Int.ofNat_natAbs_of_nonpos (by omega)
    simp only [value] at hs ⊢
    rw [hz, Int.neg_mul] at hs
    omega

def linear {d : Nat} (u : Fin d → Int) (cols : Fin d → Column) : Column :=
  match d with
  | 0 => zero
  | n+1 => plus (linear (fun i : Fin n => u i.castSucc) (fun i => cols i.castSucc))
      (scale (u (Fin.last n)) (cols (Fin.last n)))

theorem value_linear {d : Nat} (u : Fin d → Int) (cols : Fin d → Column) (j : Nat) :
    value (linear u cols) j = dot u (fun k => value (cols k) j) := by
  induction d with
  | zero => rfl
  | succ n ih => simp only [linear, value_plus, ih, value_scale, dot]

/-- A diagonal bit exempts self-products from the upper bound. -/
theorem offDiagonal (a : Column) (limit : List Nat) (i j : Nat) (hij : i ≠ j)
    (h : greater a.pos (add a.neg limit) = 2^i) : value a j ≤ (read j limit : Int) := by
  have hg : ¬ (greater a.pos (add a.neg limit)).testBit j = true := by
    simp [h, hij]
  rw [greater_bit] at hg
  simp [read_add] at hg
  unfold value
  omega

end KissingCodesCertify.PackedGram
