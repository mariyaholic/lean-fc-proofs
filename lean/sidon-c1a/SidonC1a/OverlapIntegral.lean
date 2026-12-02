module

public import SidonC1a.Definitions

@[expose] public section

namespace SidonC1a

private theorem sum_congr {f g : Nat → Rat} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : ratSum f n = ratSum g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ratSum]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem sum_add (f g : Nat → Rat) (n : Nat) :
    ratSum (fun i => f i + g i) n = ratSum f n + ratSum g n := by
  induction n with
  | zero => simp only [ratSum]; grind
  | succ n ih => simp only [ratSum, ih]; grind

private theorem sum_mul (f : Nat → Rat) (c : Rat) (n : Nat) :
    ratSum (fun i => f i * c) n = ratSum f n * c := by
  induction n with
  | zero => simp [ratSum]
  | succ n ih => simp only [ratSum, ih]; grind

private theorem sum_swap (f : Nat → Nat → Rat) (n m : Nat) :
    ratSum (fun i => ratSum (f i) m) n = ratSum (fun j => ratSum (fun i => f i j) n) m := by
  induction n with
  | zero =>
    simp only [ratSum]
    induction m with
    | zero => rfl
    | succ m ih => simp only [ratSum]; rw [ih]; grind
  | succ n ih =>
    simp only [ratSum, ih]
    rw [← sum_add]

private theorem sum_pick (n k : Nat) (v : Rat) :
    ratSum (fun i => if i = k then v else 0) n = if k < n then v else 0 := by
  induction n with
  | zero => simp [ratSum]
  | succ n ih => simp only [ratSum, ih]; split <;> split <;> grind

private theorem cast_sum (f : Nat → Nat) (n : Nat) :
    (sumUp f n : Rat) = ratSum (fun i => (f i : Rat)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumUp, ratSum, Rat.natCast_add, ih]

private theorem sum_extend (f : Nat → Rat) (n k : Nat)
    (h : ∀ i, n ≤ i → f i = 0) : ratSum f (n+k) = ratSum f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, ratSum, ih, h (n+k) (by omega)]
    grind

private theorem coefficient (a : Nat → Nat) (n m : Nat)
    (support : ∀ i, n ≤ i → a i = 0) :
    ratSum (fun i => ratSum (fun j => if i+j=m then (a i : Rat)*(a j : Rat) else 0) n) n =
      (convolution a m : Rat) := by
  let f : Nat → Rat := fun i => if i ≤ m then (a i : Rat)*(a (m-i) : Rat) else 0
  have sum_zero (k : Nat) : ratSum (fun _ => 0) k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [ratSum, ih]; grind
  have row (i : Nat) :
      ratSum (fun j => if i+j=m then (a i : Rat)*(a j : Rat) else 0) n = f i := by
    by_cases hi : i ≤ m
    · calc
        _ = ratSum (fun j => if j=m-i then (a i : Rat)*(a (m-i) : Rat) else 0) n := by
          apply sum_congr
          intro j hj
          by_cases h : j=m-i
          · subst j; simp [Nat.add_sub_of_le hi]
          · have : i+j ≠ m := by omega
            simp [h, this]
        _ = _ := by
          rw [sum_pick]
          dsimp only [f]
          simp only [hi, ↓reduceIte]
          split
          · rfl
          · simp [support (m-i) (by omega)]
    · have hz : ratSum (fun j => if i+j=m then (a i : Rat)*(a j : Rat) else 0) n = 0 := by
        calc
          _ = ratSum (fun _ => 0) n := by
            apply sum_congr
            intro j hj
            have : i+j ≠ m := by omega
            simp [this]
          _ = 0 := sum_zero n
      simpa [f, hi] using hz
  have outer : ratSum f n = ratSum f (m+1) := by
    by_cases h : n ≤ m+1
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
      rw [hk]
      exact (sum_extend f n k (by
        intro i hi
        dsimp [f]
        simp [support i hi])).symm
    · have h' : m+1 ≤ n := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h'
      rw [hk]
      apply sum_extend
      intro i hi
      dsimp [f]
      simp [show ¬i ≤ m by omega]
  rw [show ratSum (fun i => ratSum (fun j => if i+j=m then (a i : Rat)*(a j : Rat) else 0) n) n = ratSum f n from sum_congr (fun i _ => row i), outer]
  unfold convolution
  rw [cast_sum]
  apply sum_congr
  intro i hi
  dsimp only [f]
  simp only [show i ≤ m by omega, ↓reduceIte, Rat.natCast_mul]

/-- The sum of the exact overlap integrals over all ordered pairs of bins. -/
def pairOverlapIntegral (n : Nat) (a : Nat → Nat) (t : Rat) : Rat :=
  ratSum (fun i => ratSum (fun j => (a i : Rat) * (a j : Rat) *
    overlap i ((i : Rat)+1) ((t+1/2)*(2*n)-j-1) ((t+1/2)*(2*n)-j)) n) n / (2*n)

private theorem rectangle_diagonal (a : Nat → Nat) (n : Nat) (g : Nat → Rat)
    (hn : 0 < n) (support : ∀ i, n ≤ i → a i = 0) :
    ratSum (fun i => ratSum (fun j => (a i : Rat)*(a j : Rat)*g (i+j)) n) n =
      ratSum (fun m => (convolution a m : Rat)*g m) (2*n-1) := by
  let b := 2*n-1
  have hindex : ∀ i j, i < n → j < n → i+j < b := by
    intro i j hi hj
    dsimp [b]
    omega
  calc
    _ = ratSum (fun i => ratSum (fun j => ratSum (fun m =>
          if m=i+j then (a i : Rat)*(a j : Rat)*g m else 0) b) n) n := by
        apply sum_congr
        intro i hi
        apply sum_congr
        intro j hj
        symm
        calc
          _ = ratSum (fun m => if m=i+j then (a i : Rat)*(a j : Rat)*g (i+j) else 0) b := by
            apply sum_congr
            intro m hm
            split
            · rename_i h
              rw [h]
            · rfl
          _ = _ := by rw [sum_pick]; simp [hindex i j hi hj]
    _ = ratSum (fun m => ratSum (fun i => ratSum (fun j =>
          if m=i+j then (a i : Rat)*(a j : Rat)*g m else 0) n) n) b := by
        calc
          _ = ratSum (fun i => ratSum (fun m => ratSum (fun j =>
                if m=i+j then (a i : Rat)*(a j : Rat)*g m else 0) n) b) n := by
              apply sum_congr
              intro i hi
              rw [sum_swap]
          _ = _ := sum_swap _ _ _
    _ = _ := by
      apply sum_congr
      intro m hm
      calc
        _ = ratSum (fun i => ratSum (fun j =>
              if i+j=m then (a i : Rat)*(a j : Rat) else 0) n * g m) n := by
            apply sum_congr
            intro i hi
            rw [← sum_mul]
            apply sum_congr
            intro j hj
            by_cases h : i+j=m
            · simp [h]
            · have h' : m ≠ i+j := by omega
              simp [h, h']
        _ = ratSum (fun i => ratSum (fun j =>
              if i+j=m then (a i : Rat)*(a j : Rat) else 0) n) n * g m := sum_mul _ _ _
        _ = _ := by rw [coefficient a n m support]

/-- Regrouping the pairwise bin overlaps by their shared convolution diagonal. -/
theorem pairOverlapIntegral_eq_autoIntegral (n : Nat) (a : Nat → Nat) (t : Rat)
    (hn : 0 < n) (support : ∀ i, n ≤ i → a i = 0) :
    pairOverlapIntegral n a t = autoIntegral n a t := by
  unfold pairOverlapIntegral autoIntegral
  congr 1
  calc
    _ = ratSum (fun i => ratSum (fun j => (a i : Rat) * (a j : Rat) *
        diagonalLength ((t+1/2)*(2*n)) (i+j)) n) n := by
          apply sum_congr
          intro i hi
          apply sum_congr
          intro j hj
          rw [binPair_overlap]
    _ = _ := rectangle_diagonal a n _ hn support

/-- A point in the half-open bin has the assigned height. -/
theorem stepFunction_on_bin (n : Nat) (a : Nat → Nat) (x : Rat) (i : Nat)
    (hi : i < n) (lo : (i : Rat) ≤ (x+1/4)*(2*n))
    (up : (x+1/4)*(2*n) < (i : Rat)+1) : stepFunction n a x = a i := by
  have hlo : (i : Int) ≤ ((x+1/4)*(2*n)).floor := Rat.le_floor_iff.mpr (by simpa only [Rat.intCast_natCast] using lo)
  have hup : ((x+1/4)*(2*n)).floor < (i : Int)+1 := Rat.floor_lt_iff.mpr (by simpa only [Rat.intCast_add, Rat.intCast_ofNat, Rat.intCast_natCast] using up)
  have heq : ((x+1/4)*(2*n)).floor = (i : Int) := by omega
  simp [stepFunction, heq, hi]

/-- The step function vanishes to the left of the first bin. -/
theorem stepFunction_left (n : Nat) (a : Nat → Nat) (x : Rat)
    (h : (x+1/4)*(2*n) < 0) : stepFunction n a x = 0 := by
  have hf : ((x+1/4)*(2*n)).floor < 0 := Rat.floor_lt_iff.mpr (by simpa only [Rat.intCast_ofNat] using h)
  simp [stepFunction, show ¬ 0 ≤ ((x+1/4)*(2*n)).floor by omega]

/-- The step function vanishes from the right boundary onward. -/
theorem stepFunction_right (n : Nat) (a : Nat → Nat) (x : Rat)
    (h : (n : Rat) ≤ (x+1/4)*(2*n)) : stepFunction n a x = 0 := by
  have hf : (n : Int) ≤ ((x+1/4)*(2*n)).floor := Rat.le_floor_iff.mpr (by simpa only [Rat.intCast_natCast] using h)
  have hn : n ≤ ((x+1/4)*(2*n)).floor.toNat := by omega
  simp [stepFunction, show ¬ ((x+1/4)*(2*n)).floor.toNat < n by omega]

/-- The prescribed mass is the sum of bin heights times their common width. -/
theorem stepMass_eq_bin_sum (n : Nat) (a : Nat → Nat) :
    stepMass n a = ratSum (fun i => (a i : Rat) * binWidth n) n := by
  unfold stepMass binWidth
  rw [sum_mul, ← cast_sum]
  grind

end SidonC1a
