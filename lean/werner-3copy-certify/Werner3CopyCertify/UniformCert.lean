module

public import Lean

@[expose] public section

namespace Werner3CopyCertify.UniformCert

/-- Sum indexed by the initial segment of the natural numbers. -/
def sumN : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

theorem sumN_congr (n : Nat) (f g : Nat → Rat)
    (h : ∀ i, i < n → f i = g i) : sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumN]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumN_add (n : Nat) (f g : Nat → Rat) :
    sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => simp only [sumN, Rat.zero_add]
  | succ n ih => simp only [sumN]; rw [ih]; grind

theorem sumN_mul_left (n : Nat) (a : Rat) (f : Nat → Rat) :
    sumN n (fun i => a * f i) = a * sumN n f := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp only [sumN]; rw [ih]; grind

theorem sumN_mul_right (n : Nat) (a : Rat) (f : Nat → Rat) :
    sumN n (fun i => f i * a) = sumN n f * a := by
  simp only [Rat.mul_comm (f _) a, sumN_mul_left]
  exact Rat.mul_comm a (sumN n f)

theorem sumN_nonneg (n : Nat) (f : Nat → Rat)
    (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumN n f := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    apply Rat.add_nonneg
    · exact ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    · exact h n (Nat.lt_succ_self n)

theorem square_nonneg (a : Rat) : 0 ≤ a * a := by
  rcases Rat.nonneg_total a with h | h
  · exact Rat.mul_nonneg h h
  · have hh := Rat.mul_nonneg h h
    have e : -a * -a = a * a := by grind
    rw [e] at hh
    exact hh

/-- A rational matrix and its quadratic form. -/
abbrev Matrix := Nat → Nat → Rat

def quadratic (n : Nat) (A : Matrix) (x : Nat → Rat) : Rat :=
  sumN n (fun i => sumN n (fun j => x i * A i j * x j))

def dot (n : Nat) (u x : Nat → Rat) : Rat := sumN n (fun i => u i * x i)

/-- The outer product used in an exact sum-of-squares certificate. -/
def outer (w : Rat) (u : Nat → Rat) : Matrix := fun i j => w * u i * u j

theorem quadratic_outer (n : Nat) (w : Rat) (u x : Nat → Rat) :
    quadratic n (outer w u) x = w * (dot n u x * dot n u x) := by
  unfold quadratic outer dot
  calc
    sumN n (fun i => sumN n (fun j => x i * (w * u i * u j) * x j)) =
        sumN n (fun i => (w * (u i * x i)) * sumN n (fun j => u j * x j)) := by
          apply sumN_congr
          intro i hi
          rw [← sumN_mul_left]
          apply sumN_congr
          intro j hj
          grind
    _ = w * (sumN n (fun i => u i * x i) * sumN n (fun j => u j * x j)) := by
      rw [← sumN_mul_right, ← sumN_mul_left]
      apply sumN_congr
      intro i hi
      grind

structure Square where
  weight : Rat
  row : Nat → Rat

def gram : List Square → Matrix
  | [], _ , _ => 0
  | s :: ss, i, j => outer s.weight s.row i j + gram ss i j

theorem quadratic_add (n : Nat) (A B : Matrix) (x : Nat → Rat) :
    quadratic n (fun i j => A i j + B i j) x = quadratic n A x + quadratic n B x := by
  unfold quadratic
  rw [← sumN_add]
  apply sumN_congr
  intro i hi
  rw [← sumN_add]
  apply sumN_congr
  intro j hj
  grind

theorem gram_nonneg (n : Nat) (ss : List Square) (x : Nat → Rat)
    (h : ∀ s ∈ ss, 0 ≤ s.weight) : 0 ≤ quadratic n (gram ss) x := by
  induction ss with
  | nil =>
    have zsum : ∀ m, sumN m (fun _ => (0 : Rat)) = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => simp only [sumN, ih, Rat.zero_add]
    have hz : quadratic n (gram []) x = 0 := by
      unfold quadratic gram
      have inner (i : Nat) : sumN n (fun j => x i * 0 * x j) = 0 := by
        calc
          _ = sumN n (fun _ => 0) := by
            apply sumN_congr
            intro j hj
            simp
          _ = 0 := zsum n
      calc
        _ = sumN n (fun _ => 0) := by
          apply sumN_congr
          intro i hi
          exact inner i
        _ = 0 := zsum n
    rw [hz]
    exact Rat.le_refl
  | cons s ss ih =>
    change 0 ≤ quadratic n (fun i j => outer s.weight s.row i j + gram ss i j) x
    rw [quadratic_add, quadratic_outer]
    apply Rat.add_nonneg
    · exact Rat.mul_nonneg (h s (by simp)) (square_nonneg _)
    · apply ih
      intro t ht
      exact h t (by simp [ht])

/-- A coefficient identity and nonnegative weights certify a quadratic form. -/
theorem quadratic_nonneg_of_gram (n : Nat) (A : Matrix) (ss : List Square)
    (hA : ∀ i < n, ∀ j < n, A i j = gram ss i j)
    (hw : ∀ s ∈ ss, 0 ≤ s.weight) (x : Nat → Rat) : 0 ≤ quadratic n A x := by
  have eq : quadratic n A x = quadratic n (gram ss) x := by
    unfold quadratic
    apply sumN_congr
    intro i hi
    apply sumN_congr
    intro j hj
    rw [hA i hi j hj]
  rw [eq]
  exact gram_nonneg n ss x hw

/-- Finite encoded rows use zero outside their supplied entries. -/
structure EncodedSquare where
  weight : Rat
  entries : List Rat

def decodeSquare (s : EncodedSquare) : Square := ⟨s.weight, fun i => s.entries[i]?.getD 0⟩

def decodeMatrix (a : List (List Rat)) : Matrix :=
  fun i j => ((a[i]?.getD [])[j]?).getD 0

def check (n : Nat) (a : List (List Rat)) (ss : List EncodedSquare) : Bool :=
  (a.length == n) && a.all (fun r => r.length == n) &&
  ss.all (fun s => (s.entries.length == n) && decide (0 ≤ s.weight)) &&
  (List.range n).all (fun i => (List.range n).all
    (fun j => decide (decodeMatrix a i j = gram (ss.map decodeSquare) i j)))

/-- A successful finite check proves nonnegativity for every rational vector. -/
theorem check_sound (n : Nat) (a : List (List Rat)) (ss : List EncodedSquare)
    (h : check n a ss = true) (x : Nat → Rat) : 0 ≤ quadratic n (decodeMatrix a) x := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨⟨_, _⟩, hw⟩, ha⟩
  apply quadratic_nonneg_of_gram n (decodeMatrix a) (ss.map decodeSquare)
  · intro i hi j hj
    have hi' : i ∈ List.range n := List.mem_range.mpr hi
    have hj' : j ∈ List.range n := List.mem_range.mpr hj
    exact of_decide_eq_true (ha i hi' j hj')
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    have ht' := hw t ht
    exact of_decide_eq_true ht'.2

/-- A negative scalar matrix cannot pass the coefficient check with no squares. -/
theorem rejects_negative_scalar : check 1 [[(-1 : Rat)]] [] = false := by
  decide +kernel

/-- Negative square weights are rejected even when the dimensions match. -/
theorem rejects_negative_weight :
    check 1 [[(-1 : Rat)]] [⟨-1, [1]⟩] = false := by
  decide +kernel

/-- A matrix with a missing row is rejected. -/
theorem rejects_wrong_dimension : check 1 [] [] = false := by
  decide +kernel

end Werner3CopyCertify.UniformCert

end
