module

public import CwCertify.Product

@[expose] public section

namespace CwCertify

/-- The value of a list of signed coefficients, least significant first. -/
def evalCoeffs (base : Int) : List Int → Int
  | [] => 0
  | c :: cs => c + base * evalCoeffs base cs

/-- Bounded signed coefficients have a unique zero encoding. -/
theorem evalCoeffs_eq_zero_iff (base : Int) (hbase : base ≠ 0) (cs : List Int)
    (bound : ∀ c ∈ cs, c.natAbs < base.natAbs) :
    evalCoeffs base cs = 0 ↔ ∀ c ∈ cs, c = 0 := by
  induction cs with
  | nil => simp [evalCoeffs]
  | cons c cs ih =>
    have hc : c.natAbs < base.natAbs := bound c (by simp)
    have ht : ∀ x ∈ cs, x.natAbs < base.natAbs := by
      intro x hx
      exact bound x (by simp [hx])
    constructor
    · intro heval
      have hdvd : base ∣ c := by
        refine ⟨-evalCoeffs base cs, ?_⟩
        simp only [evalCoeffs] at heval
        simp only [Int.mul_neg]
        omega
      have hzero : c = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hc
      have htail : evalCoeffs base cs = 0 := by
        simp only [evalCoeffs, hzero, Int.zero_add] at heval
        exact (Int.mul_eq_zero.mp heval).resolve_left hbase
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hzero
      · exact (ih ht).mp htail x hx
    · intro hall
      have hzero : c = 0 := hall c (by simp)
      have htail : ∀ x ∈ cs, x = 0 := by
        intro x hx
        exact hall x (by simp [hx])
      simp [evalCoeffs, hzero, (ih ht).mpr htail]

/-- The packed value stays inside one base-power interval. -/
theorem evalCoeffs_bounds (base : Int) (hb : 2 ≤ base) (cs : List Int)
    (hc : ∀ c ∈ cs, 2 - base ≤ c ∧ c ≤ base - 2) :
    -(base ^ cs.length - 1) ≤ evalCoeffs base cs ∧
      evalCoeffs base cs ≤ base ^ cs.length - 1 := by
  induction cs with
  | nil => simp [evalCoeffs]
  | cons c cs ih =>
    have hc' := hc c (by simp)
    have hcs : ∀ x ∈ cs, 2 - base ≤ x ∧ x ≤ base - 2 := by
      intro x hx
      exact hc x (by simp [hx])
    have ih' := ih hcs
    have hlo := Int.mul_le_mul_of_nonneg_left ih'.1 (by omega : 0 ≤ base)
    have hhi := Int.mul_le_mul_of_nonneg_left ih'.2 (by omega : 0 ≤ base)
    simp only [List.length_cons, evalCoeffs, Int.pow_succ]
    rw [Int.mul_comm (base ^ cs.length) base]
    rw [Int.mul_neg, Int.mul_sub, Int.mul_one] at hlo
    rw [Int.mul_sub, Int.mul_one] at hhi
    constructor <;> omega

theorem evalCoeffs_strict_bounds (base : Int) (hb : 2 ≤ base) (c : Int) (cs : List Int)
    (hc : ∀ x ∈ c :: cs, 2 - base ≤ x ∧ x ≤ base - 2) :
    -(base ^ (c :: cs).length - 1) < evalCoeffs base (c :: cs) ∧
      evalCoeffs base (c :: cs) < base ^ (c :: cs).length - 1 := by
  have hc' := hc c (by simp)
  have hcs : ∀ x ∈ cs, 2 - base ≤ x ∧ x ≤ base - 2 := by
    intro x hx
    exact hc x (by simp [hx])
  have ih' := evalCoeffs_bounds base hb cs hcs
  have hlo := Int.mul_le_mul_of_nonneg_left ih'.1 (by omega : 0 ≤ base)
  have hhi := Int.mul_le_mul_of_nonneg_left ih'.2 (by omega : 0 ≤ base)
  simp only [List.length_cons, evalCoeffs, Int.pow_succ]
  rw [Int.mul_comm (base ^ cs.length) base]
  rw [Int.mul_neg, Int.mul_sub, Int.mul_one] at hlo
  rw [Int.mul_sub, Int.mul_one] at hhi
  constructor <;> omega

theorem evalCoeffs_mod_zero (base : Int) (hb : 2 ≤ base) (c : Int) (cs : List Int)
    (hc : ∀ x ∈ c :: cs, 2 - base ≤ x ∧ x ≤ base - 2)
    (hmod : evalCoeffs base (c :: cs) % (base ^ (c :: cs).length - 1) = 0) :
    evalCoeffs base (c :: cs) = 0 := by
  have hbds := evalCoeffs_strict_bounds base hb c cs hc
  have hdvd := Int.dvd_of_emod_eq_zero hmod
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
  by_cases hval : 0 ≤ evalCoeffs base (c :: cs)
  · have hmodpos : 0 ≤ base ^ (c :: cs).length - 1 := by omega
    have hvalnat := Int.natAbs_of_nonneg hval
    have hmodnat := Int.natAbs_of_nonneg hmodpos
    omega
  · have hmodpos : 0 ≤ base ^ (c :: cs).length - 1 := by omega
    have hvalnat := Int.ofNat_natAbs_of_nonpos (by omega : evalCoeffs base (c :: cs) ≤ 0)
    have hmodnat := Int.natAbs_of_nonneg hmodpos
    omega

theorem evalCoeffs_append (base : Int) (xs ys : List Int) :
    evalCoeffs base (xs ++ ys) = evalCoeffs base xs + base ^ xs.length * evalCoeffs base ys := by
  induction xs with
  | nil => simp [evalCoeffs]
  | cons x xs ih =>
    simp only [List.cons_append, evalCoeffs, ih, List.length_cons, Int.pow_succ]
    rw [Int.mul_add]
    simp only [Int.add_assoc]
    rw [← Int.mul_assoc base (base ^ xs.length),
      Int.mul_comm base (base ^ xs.length)]

theorem evalCoeffs_range (base : Int) (f : Nat → Int) (n : Nat) :
    evalCoeffs base ((List.range n).map f) =
      ((List.range n).map (fun d => base ^ d * f d)).sum := by
  induction n with
  | zero => simp [evalCoeffs]
  | succ n ih =>
    rw [List.range_succ, List.map_append, evalCoeffs_append]
    simp only [List.map_singleton, List.length_map, List.length_range, evalCoeffs,
      Int.mul_zero, Int.add_zero]
    rw [ih]
    simp

theorem entry_product_bounds (pos neg : List Nat) (i j : Nat) :
    -1 ≤ entry pos neg i * entry pos neg j ∧ entry pos neg i * entry pos neg j ≤ 1 := by
  unfold entry
  split <;> split <;> split <;> split <;> decide

theorem sum_bounded (xs : List Nat) (f : Nat → Int)
    (h : ∀ i ∈ xs, -1 ≤ f i ∧ f i ≤ 1) :
    -((xs.length : Nat) : Int) ≤ (xs.map f).sum ∧ (xs.map f).sum ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs : ∀ i ∈ xs, -1 ≤ f i ∧ f i ≤ 1 := by
      intro i hi
      exact h i (by simp [hi])
    have ih' := ih hs
    simp only [List.length_cons, List.map_cons, List.sum_cons, Int.natCast_succ]
    omega

theorem correlation_bounds (n : Nat) (pos neg : List Nat) (d : Nat) :
    -(n : Int) ≤ correlation n pos neg d ∧ correlation n pos neg d ≤ n := by
  unfold correlation
  have h := sum_bounded (List.range n) (fun i => entry pos neg i * entry pos neg ((i + d) % n))
    (by intro i _; exact entry_product_bounds pos neg i ((i + d) % n))
  simpa using h

/-- Number of bits in a coefficient lane, with a spare sign and carry margin. -/
def laneBits (n k : Nat) : Nat := Nat.log2 (n + k + 2) + 1

def lanePow (bits i : Nat) : Int := ((1 <<< (bits * i) : Nat) : Int)

theorem lanePow_eq (bits i : Nat) : lanePow bits i = lanePow bits 1 ^ i := by
  simp only [lanePow, Nat.one_shiftLeft, Nat.mul_one, Nat.pow_mul, Int.natCast_pow]

theorem laneBase_gt (n k : Nat) : (n : Int) + k + 2 < lanePow (laneBits n k) 1 := by
  have hn : n + k + 2 ≠ 0 := by omega
  have h := (Nat.log2_lt hn).mp (Nat.lt_succ_self (Nat.log2 (n + k + 2)))
  simp only [laneBits, lanePow, Nat.mul_one, Nat.one_shiftLeft]
  have hcast := Int.ofNat_lt.mpr h
  simp only [Int.natCast_add] at hcast
  exact hcast

/-- The two packed signed polynomials encode the row and its reversal. -/
def checkCorrelation (n k : Nat) (pos neg : List Nat) : Bool :=
  let b := laneBits n k
  let modulus := lanePow b n - 1
  decide ((sparseEval (lanePow b) pos neg *
    sparseEval (fun i => lanePow b (n - i)) pos neg) % modulus = (k : Int) % modulus)

theorem sum_map_sub (xs : List Nat) (f g : Nat → Int) :
    (xs.map (fun i => f i - g i)).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_delta (base : Int) (k : Nat) {n : Nat} (hn : 0 < n) :
    ((List.range n).map (fun d => base ^ d * (if d = 0 then (k : Int) else 0))).sum = k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append]
    simp only [List.map_singleton, List.sum_append, List.sum_singleton]
    by_cases hn' : n = 0
    · subst n; simp
    · have ht := ih (by omega)
      simp only [hn', ↓reduceIte, Int.mul_zero, Int.add_zero]
      exact ht

theorem eval_correlation (base : Int) (n k : Nat) (pos neg : List Nat) (hn : 0 < n) :
    evalCoeffs base ((List.range n).map (fun d => correlation n pos neg d -
      (if d = 0 then (k : Int) else 0))) =
    ((List.range n).map (fun d => base ^ d * correlation n pos neg d)).sum - k := by
  rw [evalCoeffs_range]
  simp only [Int.mul_sub]
  rw [sum_map_sub, sum_delta base k hn]

theorem checkCorrelation_sound {n k : Nat} {pos neg : List Nat}
    (h : Supports n k pos neg) (hcheck : checkCorrelation n k pos neg = true) :
    ∀ d, d < n → correlation n pos neg d = if d = 0 then (k : Int) else 0 := by
  let bits := laneBits n k
  let base := lanePow bits 1
  let coeff := fun d => correlation n pos neg d - (if d = 0 then (k : Int) else 0)
  let cs := (List.range n).map coeff
  have hbase : (n : Int) + k + 2 < base := laneBase_gt n k
  have hb : 2 ≤ base := by omega
  have hc : ∀ c ∈ cs, 2 - base ≤ c ∧ c ≤ base - 2 := by
    intro c hmem
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hmem
    have hcorr := correlation_bounds n pos neg d
    simp only [coeff]
    split <;> omega
  have hevalmod : evalCoeffs base cs % (base ^ n - 1) = 0 := by
    have hprod := correlation_product h base
    have hcheck' : (sparseEval (fun i => base ^ i) pos neg *
        sparseEval (fun i => base ^ (n - i)) pos neg) % (base ^ n - 1) =
        (k : Int) % (base ^ n - 1) := by
      have hf : lanePow bits = fun i => base ^ i := by
        funext i
        exact lanePow_eq bits i
      change decide ((sparseEval (lanePow bits) pos neg *
        sparseEval (fun i => lanePow bits (n - i)) pos neg) % (lanePow bits n - 1) =
        (k : Int) % (lanePow bits n - 1)) = true at hcheck
      rw [hf] at hcheck
      exact of_decide_eq_true hcheck
    have hsum := hprod.trans hcheck'
    have hdiff := (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hsum)
    change evalCoeffs base ((List.range n).map (fun d => correlation n pos neg d -
      (if d = 0 then (k : Int) else 0))) % (base ^ n - 1) = 0
    rw [eval_correlation base n k pos neg h.positive]
    exact hdiff
  have hzero : evalCoeffs base cs = 0 := by
    cases hcs : cs with
    | nil =>
      have hl := congrArg List.length hcs
      simp only [cs, List.length_map, List.length_range, List.length_nil] at hl
      simp [evalCoeffs]
    | cons c rest =>
      have hm : evalCoeffs base (c :: rest) % (base ^ (c :: rest).length - 1) = 0 := by
        have hl := congrArg List.length hcs
        simp only [cs, List.length_map, List.length_range] at hl
        rw [← hl, ← hcs]
        exact hevalmod
      have hc' : ∀ x ∈ c :: rest, 2 - base ≤ x ∧ x ≤ base - 2 := by
        intro x hx
        exact hc x (by rw [hcs]; exact hx)
      exact evalCoeffs_mod_zero base hb c rest hc' hm
  have habs : ∀ c ∈ cs, c.natAbs < base.natAbs := by
    intro c hmem
    have hc' := hc c hmem
    have hbn := Int.natAbs_of_nonneg (by omega : 0 ≤ base)
    by_cases hc0 : 0 ≤ c
    · have hcn := Int.natAbs_of_nonneg hc0
      omega
    · have hcn := Int.ofNat_natAbs_of_nonpos (by omega : c ≤ 0)
      omega
  have hbase0 : base ≠ 0 := by omega
  have hall := (evalCoeffs_eq_zero_iff base hbase0 cs habs).mp hzero
  intro d hd
  have hcd : coeff d = 0 := hall (coeff d) (List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩)
  dsimp [coeff] at hcd
  omega

end CwCertify
