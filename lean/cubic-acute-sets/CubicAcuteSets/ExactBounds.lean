module

public import CubicAcuteSets.Basic
public import CubicAcuteSets.FastCheck
public import CubicAcuteSets.Structure
public import CubicAcuteSets.Witnesses
public import CubicAcuteSets.ExactCerts
public import CubicAcuteSets.ExactCerts8Defs
public import CubicAcuteSets.ExactCerts8A
public import CubicAcuteSets.ExactCerts8B
public import CubicAcuteSets.ExactCerts8C
public import CubicAcuteSets.ExactCerts8D

/-!
# Cubic Acute Sets: Exact Optimality Proofs (`n = 0..8`)

Proves exact upper bounds `AcuteUpperBound n a(n)` and exactness pairs
`HasAcuteSet n a(n) ∧ AcuteUpperBound n a(n)` for dimensions `n = 0` through `8`:
- `n = 0, 1` follow from `isAcute_length_le_pow2`;
- `n = 2, 3` follow from `isAcute_length_le_pow2_pred`;
- `n = 4..7` follow by canonical root reduction, soundness of `checkAllRoots`
  and `checkCert`, and theorems `verify4` through `verify7`;
- `n = 8` follows from canonical root reduction, soundness of `checkRootEntriesF`,
  `enumRoots` completeness, and certificates `verify8_0` through `verify8_23`.
-/

@[expose] public section

namespace CubicAcuteSets

section SmallUpperBounds

theorem acuteUpperBound_0 : AcuteUpperBound 0 1 := fun _ hS =>
  Nat.le_trans (isAcute_length_le_pow2 hS) (by decide)

theorem acuteUpperBound_1 : AcuteUpperBound 1 2 := fun _ hS =>
  Nat.le_trans (isAcute_length_le_pow2 hS) (by decide)

theorem acuteUpperBound_2 : AcuteUpperBound 2 2 := fun _ hS =>
  Nat.le_trans (isAcute_length_le_pow2_pred (by omega) hS) (by decide)

theorem acuteUpperBound_3 : AcuteUpperBound 3 4 := fun _ hS =>
  Nat.le_trans (isAcute_length_le_pow2_pred (by omega) hS) (by decide)

theorem exact_a_0 : HasAcuteSet 0 1 ∧ AcuteUpperBound 0 1 := ⟨hasAcuteSet_0_1, acuteUpperBound_0⟩
theorem exact_a_1 : HasAcuteSet 1 2 ∧ AcuteUpperBound 1 2 := ⟨hasAcuteSet_1_2, acuteUpperBound_1⟩
theorem exact_a_2 : HasAcuteSet 2 2 ∧ AcuteUpperBound 2 2 := ⟨hasAcuteSet_2_2, acuteUpperBound_2⟩
theorem exact_a_3 : HasAcuteSet 3 4 ∧ AcuteUpperBound 3 4 := ⟨hasAcuteSet_3_4, acuteUpperBound_3⟩

end SmallUpperBounds

section BitWeightAndMasks

/-- Hamming weight (popcount) of a natural number via binary expansion. -/
def bitWeight (x : Nat) : Nat :=
  if h : x = 0 then 0 else x % 2 + bitWeight (x / 2)
decreasing_by omega

@[simp] theorem bitWeight_zero : bitWeight 0 = 0 := by
  rw [bitWeight]
  simp

theorem bitWeight_pos_eq {x : Nat} (hx : 0 < x) :
    bitWeight x = x % 2 + bitWeight (x / 2) := by
  rw [bitWeight]
  simp [Nat.ne_of_gt hx]

theorem bitWeight_double (k : Nat) : bitWeight (2 * k) = bitWeight k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [bitWeight_pos_eq (by omega)]
    have hmod : (2 * (k + 1)) % 2 = 0 := by omega
    have hdiv : (2 * (k + 1)) / 2 = k + 1 := by omega
    rw [hmod, hdiv, Nat.zero_add]

theorem bitWeight_double_succ (k : Nat) : bitWeight (2 * k + 1) = 1 + bitWeight k := by
  rw [bitWeight_pos_eq (by omega)]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hmod, hdiv]

theorem bitWeight_eq_zero_iff : ∀ x : Nat, bitWeight x = 0 ↔ x = 0
  | 0 => by simp
  | x + 1 => by
    constructor
    · intro h
      exfalso
      have hx : 0 < x + 1 := by omega
      rw [bitWeight_pos_eq hx] at h
      have hmod : (x + 1) % 2 = 0 := by omega
      have hdiv_zero : bitWeight ((x + 1) / 2) = 0 := by omega
      have hdiv_eq : (x + 1) / 2 = 0 := (bitWeight_eq_zero_iff ((x + 1) / 2)).mp hdiv_zero
      omega
    · intro h; omega
termination_by x => x

private theorem mul2_and_eq (x y : Nat) :
    (2 * x) &&& (2 * y + 1) = 2 * (x &&& y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [Nat.testBit_and, Nat.testBit_zero]
    have hm1 : (2 * x) % 2 = 0 := by omega
    have hm2 : (2 * (x &&& y)) % 2 = 0 := by omega
    simp [hm1, Nat.testBit_zero, hm2]
  | succ i =>
    rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have hd1 : (2 * x) / 2 = x := by omega
    have hd2 : (2 * y + 1) / 2 = y := by omega
    have hd3 : (2 * (x &&& y)) / 2 = x &&& y := by omega
    rw [hd1, hd2, hd3, Nat.testBit_and]

private theorem odd_and_even_eq (k : Nat) :
    (2 * k + 1) &&& (2 * k) = 2 * k := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero]
    have hm : (2 * k) % 2 = 0 := by omega
    simp [hm]
  | succ i =>
    rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ]
    have hd1 : (2 * k + 1) / 2 = k := by omega
    have hd2 : (2 * k) / 2 = k := by omega
    rw [hd1, hd2, Bool.and_self]

theorem bitWeight_and_pred (x : Nat) (hx : 0 < x) :
    bitWeight (x &&& (x - 1)) + 1 = bitWeight x := by
  cases x with
  | zero => omega
  | succ x =>
    by_cases hpar : (x + 1) % 2 = 1
    · have hxeq : x + 1 = 2 * ((x + 1) / 2) + 1 := by omega
      have hxsub : x + 1 - 1 = 2 * ((x + 1) / 2) := by omega
      have hand : (x + 1) &&& (x + 1 - 1) = 2 * ((x + 1) / 2) := by
        rw [hxsub]
        have h1 : (2 * ((x + 1) / 2) + 1) &&& (2 * ((x + 1) / 2)) = 2 * ((x + 1) / 2) :=
          odd_and_even_eq ((x + 1) / 2)
        rwa [← hxeq] at h1
      have hbw : bitWeight (x + 1) = 1 + bitWeight ((x + 1) / 2) := by
        have h1 := bitWeight_double_succ ((x + 1) / 2)
        rwa [← hxeq] at h1
      rw [hand, bitWeight_double, hbw]
      omega
    · have hkpos : 0 < (x + 1) / 2 := by omega
      have hxeq : x + 1 = 2 * ((x + 1) / 2) := by omega
      have hxsub : x + 1 - 1 = 2 * (((x + 1) / 2) - 1) + 1 := by omega
      have hand : (x + 1) &&& (x + 1 - 1) = 2 * (((x + 1) / 2) &&& (((x + 1) / 2) - 1)) := by
        rw [hxsub]
        have h1 := mul2_and_eq ((x + 1) / 2) (((x + 1) / 2) - 1)
        rwa [← hxeq] at h1
      have hbw : bitWeight (x + 1) = bitWeight ((x + 1) / 2) := by
        have h1 := bitWeight_double ((x + 1) / 2)
        rwa [← hxeq] at h1
      have ih := bitWeight_and_pred ((x + 1) / 2) hkpos
      rw [hand, bitWeight_double, hbw]
      omega
termination_by x

theorem popcntAux_eq :
    ∀ (f x acc : Nat), bitWeight x ≤ f → popcntAux f x acc = acc + bitWeight x
  | 0, x, acc, h => by
    have hz : bitWeight x = 0 := by omega
    have hx0 : x = 0 := (bitWeight_eq_zero_iff x).mp hz
    subst hx0
    simp [popcntAux]
  | _ + 1, 0, acc, _ => by simp [popcntAux]
  | f + 1, x + 1, acc, h => by
    have hand := bitWeight_and_pred (x + 1) (by omega)
    rw [Nat.add_sub_cancel] at hand
    have hle : bitWeight ((x + 1) &&& x) ≤ f := by omega
    simp only [popcntAux, Nat.add_sub_cancel]
    rw [popcntAux_eq f ((x + 1) &&& x) (acc + 1) hle]
    omega

theorem popcntLt_eq_true :
    ∀ (k x : Nat), popcntLt k x = true ↔ bitWeight x < k
  | 0, _ => by simp [popcntLt]
  | k + 1, 0 => by simp [popcntLt]
  | k + 1, x + 1 => by
    have hne : (x + 1 == 0) = false := beq_false_of_ne (by omega)
    simp only [popcntLt, hne, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
    rw [popcntLt_eq_true k ((x + 1) &&& x)]
    have hand := bitWeight_and_pred (x + 1) (by omega)
    rw [Nat.add_sub_cancel] at hand
    omega

/-- Number of set bits among indices `0 .. k - 1`. -/
def testBitCount (x : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => testBitCount x k + if x.testBit k then 1 else 0

theorem testBitCount_succ_shift (x : Nat) :
    ∀ k : Nat, testBitCount x (k + 1) = (if x.testBit 0 then 1 else 0) + testBitCount (x / 2) k
  | 0 => by simp [testBitCount]
  | k + 1 => by
    rw [testBitCount, testBitCount_succ_shift x k, testBitCount, Nat.testBit_div_two]
    omega

theorem testBitCount_le (x : Nat) : ∀ k : Nat, testBitCount x k ≤ k
  | 0 => Nat.zero_le _
  | k + 1 => by
    have ih := testBitCount_le x k
    simp only [testBitCount]
    cases x.testBit k <;> simp <;> omega

theorem bitWeight_eq_testBitCount :
    ∀ (k x : Nat), x < 2 ^ k → bitWeight x = testBitCount x k
  | 0, x, hx => by
    have hx0 : x = 0 := by omega
    subst hx0
    simp [testBitCount]
  | k + 1, x, hx => by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have hdiv_lt : x / 2 < 2 ^ k := by omega
    have ih := bitWeight_eq_testBitCount k (x / 2) hdiv_lt
    rw [testBitCount_succ_shift, ← ih]
    by_cases hx0 : x = 0
    · subst hx0
      simp
    · rw [bitWeight_pos_eq (by omega), Nat.testBit_zero]
      have hm : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      rcases hm with h0 | h1
      · simp [h0]
      · simp [h1]

theorem bitWeight_le_of_lt_pow2 {n x : Nat} (hx : x < 2 ^ n) : bitWeight x ≤ n := by
  rw [bitWeight_eq_testBitCount n x hx]
  exact testBitCount_le x n

theorem popcnt_eq_bitWeight {n x : Nat} (hx : x < 2 ^ n) : popcnt n x = bitWeight x := by
  unfold popcnt
  rw [popcntAux_eq n x 0 (bitWeight_le_of_lt_pow2 hx), Nat.zero_add]

theorem testBit_allOnes_sub (m i : Nat) :
    ((1 <<< m) - 1).testBit i = decide (i < m) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    have hpow : 0 < 2 ^ m := Nat.two_pow_pos m
    have heq : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
      rw [Nat.pow_succ]
      omega
    rw [heq]
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      have hm : (2 * (2 ^ m - 1) + 1) % 2 = 1 := by omega
      simp [hm]
    | succ i =>
      rw [Nat.testBit_succ]
      have hd : (2 * (2 ^ m - 1) + 1) / 2 = 2 ^ m - 1 := by omega
      rw [hd, ih i]
      by_cases him : i < m
      · simp [him, show i + 1 < m + 1 by omega]
      · have hnot : ¬ (i + 1 < m + 1) := by omega
        simp [him, hnot]

theorem testBit_blockMask (r s i : Nat) :
    (((1 <<< r) - 1) <<< s).testBit i = decide (s ≤ i ∧ i < s + r) := by
  rw [Nat.testBit_shiftLeft, testBit_allOnes_sub]
  by_cases hs : s ≤ i
  · have hge : decide (i ≥ s) = true := decide_eq_true (by omega)
    rw [hge, Bool.true_and]
    by_cases hr : i - s < r
    · have h1 : s ≤ i ∧ i < s + r := by omega
      simp [hr, h1]
    · have h1 : ¬ (s ≤ i ∧ i < s + r) := by omega
      simp [hr, h1]
  · have hge : decide (i ≥ s) = false := decide_eq_false (by omega)
    have hnot : ¬ (s ≤ i ∧ i < s + r) := by omega
    simp [hge, hnot]

theorem testBit_clearBit (m v i : Nat) :
    (clearBit m v).testBit i = (decide (i ≠ v) && m.testBit i) := by
  unfold clearBit
  have h1v : (1 <<< v) = 2 ^ v := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [h1v]
  by_cases hv : m.testBit v = true
  · have hm_and : m &&& 2 ^ v = 2 ^ v := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hj : v = j
      · subst hj; simp [hv]
      · have hdec : decide (v = j) = false := decide_eq_false hj
        simp [hdec]
    rw [hm_and]
    have hsub : ∀ k y j : Nat, y.testBit k = true → (y - 2 ^ k).testBit j =
        (decide (j ≠ k) && y.testBit j) := by
      intro k
      induction k with
      | zero =>
        intro y j hy
        rw [Nat.pow_zero]
        rw [Nat.testBit_zero, decide_eq_true_iff] at hy
        have hy_ge : 1 ≤ y := by omega
        have heq : y - 1 = 2 * (y / 2) := by omega
        rw [heq]
        cases j with
        | zero =>
          have hm : (2 * (y / 2)) % 2 = 0 := by omega
          simp [Nat.testBit_zero, hm]
        | succ j =>
          rw [Nat.testBit_succ]
          have hd : (2 * (y / 2)) / 2 = y / 2 := by omega
          rw [hd, ← Nat.testBit_succ]
          simp
      | succ k ih =>
        intro y j hy
        rw [Nat.testBit_succ] at hy
        have hkpos : 2 ^ k ≤ y / 2 := by
          by_cases hlt : y / 2 < 2 ^ k
          · exact False.elim (Bool.noConfusion (hy.symm.trans (Nat.testBit_lt_two_pow hlt)))
          · omega
        have hy_ge : 2 ^ (k + 1) ≤ y := by
          rw [Nat.pow_succ]; omega
        have hd : (y - 2 ^ (k + 1)) / 2 = y / 2 - 2 ^ k := by
          rw [Nat.pow_succ]; omega
        have hm : (y - 2 ^ (k + 1)) % 2 = y % 2 := by
          rw [Nat.pow_succ]; omega
        cases j with
        | zero =>
          simp [Nat.testBit_zero, hm]
        | succ j =>
          rw [Nat.testBit_succ, hd, ih (y / 2) j hy, ← Nat.testBit_succ]
          simp
    exact hsub v m i hv
  · have hvf : m.testBit v = false := Bool.eq_false_iff.mpr hv
    have hm_and : m &&& 2 ^ v = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hj : v = j
      · subst hj; simp [hvf]
      · have hdec : decide (v = j) = false := decide_eq_false hj
        simp [hdec]
    rw [hm_and, Nat.sub_zero]
    by_cases hiv : i = v
    · subst hiv; simp [hvf]
    · have hdec : decide (i ≠ v) = true := decide_eq_true hiv
      simp [hdec]

theorem clearBit_lt_pow2 {M m v : Nat} (hm : m < 2 ^ M) : clearBit m v < 2 ^ M := by
  unfold clearBit
  omega

theorem bitWeight_add_pow2_of_testBit_false :
    ∀ (v y : Nat), y.testBit v = false → bitWeight (y + 2 ^ v) = bitWeight y + 1
  | 0, y, hy => by
    rw [Nat.testBit_zero] at hy
    have hpar : y % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one y with h0 | h1
      · exact h0
      · simp [h1] at hy
    have hy2 : y = 2 * (y / 2) := by omega
    rw [Nat.pow_zero, hy2, bitWeight_double, bitWeight_double_succ]
    omega
  | v + 1, y, hy => by
    rw [Nat.testBit_succ] at hy
    have ih := bitWeight_add_pow2_of_testBit_false v (y / 2) hy
    have hpow : 2 ^ (v + 1) = 2 * 2 ^ v := by rw [Nat.pow_succ]; omega
    rw [hpow]
    rcases Nat.mod_two_eq_zero_or_one y with h0 | h1
    · have hy2 : y = 2 * (y / 2) := by omega
      have hsum : 2 * (y / 2) + 2 * 2 ^ v = 2 * (y / 2 + 2 ^ v) := by omega
      rw [hy2, hsum, bitWeight_double, bitWeight_double, ih]
    · have hy2 : y = 2 * (y / 2) + 1 := by omega
      have hsum : (2 * (y / 2) + 1) + 2 * 2 ^ v = 2 * (y / 2 + 2 ^ v) + 1 := by omega
      rw [hy2, hsum, bitWeight_double_succ, bitWeight_double_succ, ih]
      omega

theorem clearBit_add_pow2 {m v : Nat} (hv : m.testBit v = true) :
    clearBit m v + 2 ^ v = m := by
  unfold clearBit
  have h1v : (1 <<< v) = 2 ^ v := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hm_and : m &&& 2 ^ v = 2 ^ v := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hj : v = j
    · subst hj; simp [hv]
    · have hdec : decide (v = j) = false := decide_eq_false hj
      simp [hdec]
  have hle : 2 ^ v ≤ m := by
    by_cases hlt : m < 2 ^ v
    · exact False.elim (Bool.noConfusion (hv.symm.trans (Nat.testBit_lt_two_pow hlt)))
    · omega
  rw [h1v, hm_and]
  omega

theorem bitWeight_clearBit {m v : Nat} (hv : m.testBit v = true) :
    bitWeight (clearBit m v) + 1 = bitWeight m := by
  have hfalse : (clearBit m v).testBit v = false := by simp [testBit_clearBit]
  have h := bitWeight_add_pow2_of_testBit_false v (clearBit m v) hfalse
  rw [clearBit_add_pow2 hv] at h
  exact h.symm

theorem nodup_length_le_bitWeight :
    ∀ (K : List Nat) (rem : Nat), K.Nodup → (∀ i ∈ K, rem.testBit i = true) → K.length ≤ bitWeight rem
  | [], _, _, _ => Nat.zero_le _
  | v :: K', rem, hnd, hrem => by
    rw [List.nodup_cons] at hnd
    have hv : rem.testBit v = true := hrem v (.head _)
    have ih := nodup_length_le_bitWeight K' (clearBit rem v) hnd.2 fun i hi => by
      have hiv : i ≠ v := fun heq => hnd.1 (heq ▸ hi)
      simp [testBit_clearBit, hiv, hrem i (.tail _ hi)]
    have hbw := bitWeight_clearBit hv
    simp only [List.length_cons]
    omega

theorem or_lt_pow2 {k x y : Nat} (hx : x < 2 ^ k) (hy : y < 2 ^ k) : (x ||| y) < 2 ^ k := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  have hp : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
  rw [Nat.testBit_or, Nat.testBit_lt_two_pow (by omega : x < 2 ^ i),
    Nat.testBit_lt_two_pow (by omega : y < 2 ^ i)]
  rfl

theorem testBit_zero_eq_mod2 (b : Nat) :
    (b &&& 1 == 0) = !b.testBit 0 := by
  have hand1 : b &&& 1 = b % 2 := by
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
      · simp [h0]
      · simp [h1]
    | succ i =>
      have hp : 2 ≤ 2 ^ (i + 1) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hm : b % 2 < 2 := Nat.mod_lt b (by omega)
      rw [Nat.testBit_and, Nat.testBit_lt_two_pow (by omega : 1 < 2 ^ (i + 1)), Bool.and_false,
        Nat.testBit_lt_two_pow (by omega : b % 2 < 2 ^ (i + 1))]
  rw [hand1, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
  · simp [h0]
  · simp [h1]

theorem shiftBit_zero_eq (x k : Nat) :
    ((x >>> k) &&& 1 == 0) = !x.testBit k := by
  rw [testBit_zero_eq_mod2, Nat.testBit_shiftRight, Nat.add_zero]

theorem testBit_of_lt_pow2 {m x i : Nat} (hm : x < 2 ^ m) (hx : x.testBit i = true) :
    i < m := by
  by_cases hi : i < m
  · exact hi
  · exfalso
    have hp : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    have hf := Nat.testBit_lt_two_pow (by omega : x < 2 ^ i)
    rw [hx] at hf
    cases hf

end BitWeightAndMasks

section PointWeightAndPermutation

/-- Hamming weight of a Boolean cube point `p : Point n`. -/
def wt {n : Nat} (p : Point n) : Nat :=
  ((List.finRange n).filter p).length

/-- Hamming distance between two points in `{0, 1}^n`. -/
def dist {n : Nat} (p q : Point n) : Nat :=
  wt (xorPoint p q)

private theorem length_le_of_nodup_subset_here {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l1, l2, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (.head _)
    have hsub' : ∀ x ∈ l1, x ∈ l2.erase a := by
      intro x hx
      have hxa : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hsub x (.tail _ hx))
    have ih := length_le_of_nodup_subset_here l1 (l2.erase a) hnd.2 hsub'
    have hlen : (l2.erase a).length + 1 = l2.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l2.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

private theorem getElem_inj_of_nodup_here {α : Type} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i]'hi = l[j]'hj → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | _ :: l, hnd, 0, j + 1, _, hj, heq => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact False.elim (hnd.1 (heq ▸ List.getElem_mem (l := l) (by simp at hj; omega)))
  | _ :: l, hnd, i + 1, 0, hi, _, heq => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact False.elim (hnd.1 (heq.symm ▸ List.getElem_mem (l := l) (by simp at hi; omega)))
  | _ :: l, hnd, i + 1, j + 1, hi, hj, heq => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_succ] at heq
    exact congrArg Nat.succ
      (getElem_inj_of_nodup_here hnd.2 (by simp at hi; omega) (by simp at hj; omega) heq)

private theorem nodup_map_here {α β : Type} (f : α → β) (hinj : ∀ x y, f x = f y → x = y) :
    ∀ l : List α, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_here f hinj l hnd.2⟩
    intro hin
    rcases List.mem_map.mp hin with ⟨y, hy, heq⟩
    have hya := hinj y a heq
    subst hya
    exact hnd.1 hy

private theorem nodup_map_of_mem_inj_here {α β : Type} (f : α → β) :
    ∀ S : List α, S.Nodup → (∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) → (S.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: rest, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_mem_inj_here f rest hnd.2
      (fun x hx y hy => hinj x (.tail _ hx) y (.tail _ hy))⟩
    intro hin
    rcases List.mem_map.mp hin with ⟨q, hq, hfeq⟩
    have hqa := hinj q (.tail _ hq) a (.head _) hfeq
    subst hqa
    exact hnd.1 hq

private theorem nodup_filter_here {α : Type} (p : α → Bool) {xs : List α} (h : xs.Nodup) :
    (xs.filter p).Nodup :=
  h.sublist List.filter_sublist

theorem filter_split_length {α : Type} :
    ∀ (l : List α) (f g : α → Bool),
      (l.filter f).length =
        (l.filter (fun i => f i && g i)).length +
        (l.filter (fun i => f i && !g i)).length
  | [], _, _ => rfl
  | x :: xs, f, g => by
    have ih := filter_split_length xs f g
    simp only [List.filter_cons]
    cases hf : f x <;> cases hg : g x <;> simp [ih] <;> omega

theorem filter_ne_length_succ {α : Type} [DecidableEq α] :
    ∀ (S : List α) (f : α → Bool) (u : α),
      S.Nodup → u ∈ S → f u = true →
      (S.filter (fun x => f x && decide (x ≠ u))).length + 1 = (S.filter f).length
  | [], _, _, _, hu, _ => by cases hu
  | x :: xs, f, u, hnd, hu, hfu => by
    rw [List.nodup_cons] at hnd
    by_cases hxu : x = u
    · subst hxu
      have heq_xs : xs.filter (fun y => f y && decide (y ≠ x)) = xs.filter f := by
        apply List.filter_congr
        intro y hy
        have hyx : decide (y ≠ x) = true := decide_eq_true (fun h => hnd.1 (h ▸ hy))
        simp [hyx]
      have hff : decide (x ≠ x) = false := decide_eq_false (fun h => h rfl)
      have hfl : ((x :: xs).filter (fun y => f y && decide (y ≠ x))) = xs.filter f := by
        rw [List.filter_cons]
        simp only [hfu, hff, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact heq_xs
      have hfr : ((x :: xs).filter f) = x :: xs.filter f := by
        rw [List.filter_cons]; simp [hfu]
      rw [hfl, hfr, List.length_cons]
    · have hu_xs : u ∈ xs := by
        rcases List.mem_cons.mp hu with rfl | h
        · exact absurd rfl hxu
        · exact h
      have ih := filter_ne_length_succ xs f u hnd.2 hu_xs hfu
      have hxne : decide (x ≠ u) = true := decide_eq_true hxu
      rw [List.filter_cons, List.filter_cons]
      simp only [hxne, Bool.and_true]
      cases hfx : f x
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [↓reduceIte, List.length_cons, ih]

theorem wt_le_dim {n : Nat} (p : Point n) : wt p ≤ n := by
  unfold wt
  have hsub := length_le_of_nodup_subset_here _ _
    (nodup_filter_here p (List.nodup_finRange n))
    (fun x hx => (List.mem_filter.mp hx).1)
  simpa [List.length_finRange] using hsub

theorem wt_lt_of_ne_allOnes {n : Nat} {p : Point n} (hne : p ≠ allOnes n) : wt p < n := by
  have hex : ∃ i : Fin n, p i = false := by
    by_cases h : ∃ i : Fin n, p i = false
    · exact h
    · exfalso
      apply hne
      funext i
      cases hpi : p i
      · exact False.elim (h ⟨i, hpi⟩)
      · rfl
  rcases hex with ⟨i, hi⟩
  have h1 : wt p ≤ n - 1 := by
    unfold wt
    have hsub : ∀ x ∈ (List.finRange n).filter p, x ∈ (List.finRange n).erase i := by
      intro x hx
      rw [List.mem_filter] at hx
      have hxi : x ≠ i := fun heq => by subst heq; rw [hi] at hx; cases hx.2
      exact (List.mem_erase_of_ne hxi).mpr hx.1
    have hle := length_le_of_nodup_subset_here _ _
      (nodup_filter_here p (List.nodup_finRange n)) hsub
    rw [List.length_erase_of_mem (List.mem_finRange i), List.length_finRange] at hle
    exact hle
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  omega

theorem dist_comm {n : Nat} (p q : Point n) : dist p q = dist q p := by
  unfold dist wt
  have heq : xorPoint p q = xorPoint q p := by
    funext i
    simp only [xorPoint]
    cases p i <;> cases q i <;> rfl
  rw [heq]

theorem dist_xorPoint {n : Nat} (a p q : Point n) :
    dist (xorPoint a p) (xorPoint a q) = dist p q := by
  unfold dist
  have heq : xorPoint (xorPoint a p) (xorPoint a q) = xorPoint p q := by
    funext i
    simp only [xorPoint]
    cases a i <;> cases p i <;> cases q i <;> rfl
  rw [heq]

theorem dist_zero_right {n : Nat} (p : Point n) : dist p (zeroPoint n) = wt p := by
  unfold dist
  have heq : xorPoint p (zeroPoint n) = p := by
    funext i
    simp [xorPoint, zeroPoint]
  rw [heq]

theorem dist_zero_left {n : Nat} (p : Point n) : dist (zeroPoint n) p = wt p := by
  rw [dist_comm, dist_zero_right]

theorem dist_permPoint {n : Nat} (π : CoordPerm n) (p q : Point n) :
    dist (permPoint π p) (permPoint π q) = dist p q := by
  unfold dist wt
  have heq : xorPoint (permPoint π p) (permPoint π q) = permPoint π (xorPoint p q) := rfl
  rw [heq]
  let f := xorPoint p q
  have h1 : ((List.finRange n).filter (permPoint π f)).length ≤ ((List.finRange n).filter f).length := by
    let l1 := ((List.finRange n).filter (permPoint π f)).map π.toFun
    have hl1_nd : l1.Nodup :=
      nodup_map_here π.toFun (fun x y h => by
        have := congrArg π.invFun h
        simpa [π.left_inv] using this) _ (nodup_filter_here _ (List.nodup_finRange n))
    have hsub : ∀ y ∈ l1, y ∈ (List.finRange n).filter f := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      rw [List.mem_filter] at hx ⊢
      exact ⟨List.mem_finRange _, hx.2⟩
    have hle := length_le_of_nodup_subset_here l1 _ hl1_nd hsub
    simpa [l1, List.length_map] using hle
  have h2 : ((List.finRange n).filter f).length ≤ ((List.finRange n).filter (permPoint π f)).length := by
    let l1 := ((List.finRange n).filter f).map π.invFun
    have hl1_nd : l1.Nodup :=
      nodup_map_here π.invFun (fun x y h => by
        have := congrArg π.toFun h
        simpa [π.right_inv] using this) _ (nodup_filter_here _ (List.nodup_finRange n))
    have hsub : ∀ y ∈ l1, y ∈ (List.finRange n).filter (permPoint π f) := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      rw [List.mem_filter] at hx ⊢
      exact ⟨List.mem_finRange _, by simpa [permPoint, π.right_inv] using hx.2⟩
    have hle := length_le_of_nodup_subset_here l1 _ hl1_nd hsub
    simpa [l1, List.length_map] using hle
  exact Nat.le_antisymm h1 h2

theorem wt_permPoint {n : Nat} (π : CoordPerm n) (p : Point n) : wt (permPoint π p) = wt p := by
  have h := dist_permPoint π p (zeroPoint n)
  have hz : permPoint π (zeroPoint n) = zeroPoint n := rfl
  rwa [hz, dist_zero_right, dist_zero_right] at h

private theorem testBitCount_filter_finRange (q : Nat → Bool) :
    ∀ n k : Nat, k ≤ n →
      testBitCount (toMask (fun i : Fin n => q i.val)) k =
        ((List.finRange n).filter (fun i : Fin n => decide (i.val < k) && q i.val)).length
  | n, 0, _ => by
    have hnil : (List.finRange n).filter (fun i : Fin n => decide (i.val < 0) && q i.val) = [] :=
      List.filter_eq_nil_iff.mpr (fun _ _ => by simp)
    simp only [testBitCount]
    rw [hnil]
    rfl
  | n, k + 1, hk => by
    have ih := testBitCount_filter_finRange q n k (by omega)
    rw [testBitCount, ih, testBit_toMask]
    have hkn : k < n := by omega
    simp only [hkn, ↓reduceDIte]
    have hsplit := filter_split_length (List.finRange n)
      (fun i : Fin n => decide (i.val < k + 1) && q i.val)
      (fun i : Fin n => decide (i.val = k))
    have hlt : (List.finRange n).filter
        (fun i : Fin n => (decide (i.val < k + 1) && q i.val) && !decide (i.val = k)) =
        (List.finRange n).filter (fun i : Fin n => decide (i.val < k) && q i.val) := by
      congr 1
      funext i
      by_cases hi : i.val < k <;> by_cases heq : i.val = k <;> cases hq : q i.val <;>
        simp [hi, heq, show i.val < k + 1 ↔ i.val < k ∨ i.val = k by omega] <;> omega
    have heq_f : (List.finRange n).filter
        (fun i : Fin n => (decide (i.val < k + 1) && q i.val) && decide (i.val = k)) =
        if q k then [⟨k, hkn⟩] else [] := by
      have hnd := List.nodup_finRange n
      by_cases hqk : q k = true
      · simp only [hqk, ↓reduceIte]
        have hmem : ⟨k, hkn⟩ ∈ (List.finRange n).filter
            (fun i : Fin n => (decide (i.val < k + 1) && q i.val) && decide (i.val = k)) := by
          rw [List.mem_filter]
          exact ⟨List.mem_finRange _, by simp [hqk, show k < k + 1 by omega]⟩
        have hnd_f := nodup_filter_here
          (fun i : Fin n => (decide (i.val < k + 1) && q i.val) && decide (i.val = k)) hnd
        have hall : ∀ y ∈ (List.finRange n).filter
            (fun i : Fin n => (decide (i.val < k + 1) && q i.val) && decide (i.val = k)),
            y = ⟨k, hkn⟩ := by
          intro y hy
          rw [List.mem_filter] at hy
          have hyk : y.val = k := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
            exact hy.2.2
          exact Fin.ext hyk
        cases hlist : (List.finRange n).filter
            (fun i : Fin n => (decide (i.val < k + 1) && q i.val) && decide (i.val = k)) with
        | nil => rw [hlist] at hmem; cases hmem
        | cons a rest =>
          rw [hlist] at hall hnd_f
          have ha := hall a (.head _)
          subst ha
          have hrest : rest = [] := by
            cases rest with
            | nil => rfl
            | cons b bs =>
              rw [List.nodup_cons] at hnd_f
              have hb := hall b (.tail _ (.head _))
              subst hb
              exact absurd (.head _) hnd_f.1
          rw [hrest]
      · have hqf : q k = false := Bool.eq_false_iff.mpr hqk
        simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        rw [List.filter_eq_nil_iff]
        intro y _
        by_cases hyk : y.val = k
        · simp [hyk, hqf]
        · simp [hyk]
    rw [hsplit, heq_f, hlt]
    cases hqk : q k <;> simp [Nat.add_comm]

theorem bitWeight_toMask {n : Nat} (p : Point n) : bitWeight (toMask p) = wt p := by
  have h1 := bitWeight_eq_testBitCount n (toMask p) (toMask_lt p)
  have h2 := testBitCount_filter_finRange (fun i => if h : i < n then p ⟨i, h⟩ else false) n n (Nat.le_refl n)
  have hp_eq : (fun i : Fin n => if h : i.val < n then p ⟨i.val, h⟩ else false) = p := by
    funext ⟨i, hi⟩
    simp [hi]
  have hmask_eq : toMask (fun i : Fin n => if h : i.val < n then p ⟨i.val, h⟩ else false) = toMask p :=
    congrArg toMask hp_eq
  have hflt : (List.finRange n).filter
      (fun i : Fin n => decide (i.val < n) && (if h : i.val < n then p ⟨i.val, h⟩ else false)) =
      (List.finRange n).filter p := by
    congr 1
    funext i
    simp [i.isLt]
  rw [hmask_eq, hflt] at h2
  exact h1.trans h2

theorem toMask_xorPoint {n : Nat} (p q : Point n) :
    toMask (xorPoint p q) = toMask p ^^^ toMask q := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_toMask, testBit_toMask, testBit_toMask]
  by_cases hi : i < n
  · simp [hi, xorPoint]
  · simp [hi]

theorem popcnt_toMask {n : Nat} (p : Point n) : popcnt n (toMask p) = wt p := by
  rw [popcnt_eq_bitWeight (toMask_lt p), bitWeight_toMask]

theorem popcnt_xor_toMask {n : Nat} (p q : Point n) :
    popcnt n (toMask p ^^^ toMask q) = dist p q := by
  rw [← toMask_xorPoint, popcnt_toMask]
  rfl

theorem toMask_zeroPoint (n : Nat) : toMask (zeroPoint n) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_toMask, Nat.zero_testBit]
  by_cases hi : i < n <;> simp [hi, zeroPoint]

theorem toMask_allOnes (n : Nat) : toMask (allOnes n) = (1 <<< n) - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_toMask, testBit_allOnes_sub]
  by_cases hi : i < n <;> simp [hi, allOnes]

/-- Insertion sort on a list with respect to a `Nat` key. -/
def insertByKey {α : Type} (key : α → Nat) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insertByKey key x ys

def sortByKey {α : Type} (key : α → Nat) : List α → List α
  | [] => []
  | x :: xs => insertByKey key x (sortByKey key xs)

private theorem perm_insertByKey {α : Type} (key : α → Nat) (x : α) :
    ∀ ys : List α, (insertByKey key x ys).Perm (x :: ys)
  | [] => List.Perm.refl _
  | y :: ys => by
    simp only [insertByKey]
    split
    · exact List.Perm.refl _
    · have ih := perm_insertByKey key x ys
      exact List.Perm.trans (.cons y ih) (.swap x y ys)

private theorem perm_sortByKey {α : Type} (key : α → Nat) :
    ∀ xs : List α, (sortByKey key xs).Perm xs
  | [] => List.Perm.refl _
  | x :: xs => by
    simp only [sortByKey]
    exact List.Perm.trans (perm_insertByKey key x (sortByKey key xs)) (.cons x (perm_sortByKey key xs))

private theorem mem_insertByKey {α : Type} (key : α → Nat) (x z : α) (ys : List α) :
    z ∈ insertByKey key x ys ↔ z = x ∨ z ∈ ys := by
  have hp := perm_insertByKey key x ys
  exact ⟨fun hz => List.mem_cons.mp (hp.subset hz), fun hz => hp.symm.subset (List.mem_cons.mpr hz)⟩

private theorem pairwise_insertByKey {α : Type} (key : α → Nat) (x : α) :
    ∀ ys : List α, ys.Pairwise (fun u v => key u ≤ key v) →
      (insertByKey key x ys).Pairwise (fun u v => key u ≤ key v)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, hp => by
    rw [List.pairwise_cons] at hp
    simp only [insertByKey]
    split
    next hxy =>
      rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hp⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact Nat.le_trans hxy (hp.1 z hz)
    next hxy =>
      rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, pairwise_insertByKey key x ys hp.2⟩
      rw [mem_insertByKey] at hz
      rcases hz with rfl | hz
      · omega
      · exact hp.1 z hz

private theorem pairwise_sortByKey {α : Type} (key : α → Nat) :
    ∀ xs : List α, (sortByKey key xs).Pairwise (fun u v => key u ≤ key v)
  | [] => List.Pairwise.nil
  | x :: xs => pairwise_insertByKey key x (sortByKey key xs) (pairwise_sortByKey key xs)

/-- Permutation sorting `Fin n` coordinates in non-decreasing order of `key`. -/
def permOfKey {n : Nat} (key : Fin n → Nat) : CoordPerm n :=
  let sorted := sortByKey key (List.finRange n)
  { toFun := fun i =>
      sorted[i.val]'(by
        have hperm := perm_sortByKey key (List.finRange n)
        rw [hperm.length_eq, List.length_finRange]
        exact i.isLt)
    invFun := fun j =>
      ⟨sorted.idxOf j, by
        have hperm := perm_sortByKey key (List.finRange n)
        have hmem : j ∈ sorted := hperm.mem_iff.mpr (List.mem_finRange j)
        have hlt := List.idxOf_lt_length_of_mem hmem
        rwa [hperm.length_eq, List.length_finRange] at hlt⟩
    left_inv := fun i => by
      have hperm := perm_sortByKey key (List.finRange n)
      have hnd : sorted.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
      have hi : i.val < sorted.length := by
        rw [hperm.length_eq, List.length_finRange]; exact i.isLt
      have hmem : sorted[i.val]'hi ∈ sorted := List.getElem_mem hi
      have hidx : sorted.idxOf (sorted[i.val]'hi) < sorted.length := List.idxOf_lt_length_of_mem hmem
      exact Fin.ext (getElem_inj_of_nodup_here hnd hidx hi (List.getElem_idxOf hidx))
    right_inv := fun j => by
      have hperm := perm_sortByKey key (List.finRange n)
      have hmem : j ∈ sorted := hperm.mem_iff.mpr (List.mem_finRange j)
      have hidx : sorted.idxOf j < sorted.length := List.idxOf_lt_length_of_mem hmem
      exact List.getElem_idxOf hidx }

private theorem pairwise_key_lt_iff_idx_lt {α : Type} (key : α → Nat) (k : Nat) :
    ∀ (l : List α), l.Pairwise (fun u v => key u ≤ key v) →
      ∀ (i : Nat) (hi : i < l.length),
        key (l[i]'hi) < k ↔ i < (l.filter (fun x => decide (key x < k))).length
  | [], _, i, hi => by simp at hi
  | a :: l, hp, 0, _ => by
    rw [List.pairwise_cons] at hp
    simp only [List.getElem_cons_zero, List.filter_cons]
    by_cases hak : key a < k
    · simp [hak]
    · have hnil : l.filter (fun x => decide (key x < k)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        have hax := hp.1 x hx
        exact fun h => by rw [decide_eq_true_eq] at h; omega
      simp [hak, hnil]
  | a :: l, hp, i + 1, hi => by
    rw [List.pairwise_cons] at hp
    have hi' : i < l.length := by simp at hi; omega
    have ih := pairwise_key_lt_iff_idx_lt key k l hp.2 i hi'
    simp only [List.getElem_cons_succ, List.filter_cons]
    by_cases hak : key a < k
    · simp only [decide_eq_true hak, ↓reduceIte, List.length_cons, Nat.add_lt_add_iff_right]
      exact ih
    · have hmem := hp.1 _ (List.getElem_mem hi')
      have hnil : l.filter (fun x => decide (key x < k)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        have hax := hp.1 x hx
        exact fun h => by rw [decide_eq_true_eq] at h; omega
      have hf : ¬ (key (l[i]'hi') < k) := by omega
      simp [hak, hnil, hf]

theorem permOfKey_lt_iff {n : Nat} (key : Fin n → Nat) (k : Nat) (i : Fin n) :
    key ((permOfKey key).toFun i) < k ↔
      i.val < ((List.finRange n).filter (fun j => decide (key j < k))).length := by
  let sorted := sortByKey key (List.finRange n)
  have hperm : sorted.Perm (List.finRange n) := perm_sortByKey key (List.finRange n)
  have hlen : (sorted.filter (fun j => decide (key j < k))).length =
      ((List.finRange n).filter (fun j => decide (key j < k))).length :=
    (hperm.filter (fun j => decide (key j < k))).length_eq
  rw [← hlen]
  exact pairwise_key_lt_iff_idx_lt key k sorted (pairwise_sortByKey key (List.finRange n)) i.val _

end PointWeightAndPermutation

section CanonicalRootReduction

private def key3 {n : Nat} (a b c : Point n) (i : Fin n) : Nat :=
  (if a i then 0 else 4) + (if b i then 0 else 2) + (if c i then 0 else 1)

private def listArgMin {α : Type} (score : α → Nat) : List α → Option α
  | [] => none
  | x :: xs => some (xs.foldl (fun best y => if score y < score best then y else best) x)

private theorem listArgMin_mem {α : Type} (score : α → Nat) :
    ∀ {xs : List α} {x : α}, listArgMin score xs = some x → x ∈ xs
  | [], _, h => by cases h
  | y :: ys, x, h => by
    simp only [listArgMin, Option.some.injEq] at h
    have hfold : ∀ (zs : List α) (acc : α), acc ∈ y :: ys →
        zs ⊆ y :: ys → zs.foldl (fun best z => if score z < score best then z else best) acc ∈ y :: ys := by
      intro zs
      induction zs with
      | nil => intro acc hacc _; exact hacc
      | cons z zs ih =>
        intro acc hacc hsub
        simp only [List.foldl_cons]
        apply ih
        · split
          · exact hsub (.head _)
          · exact hacc
        · exact fun w hw => hsub (.tail _ hw)
    rw [← h]
    exact hfold ys y (.head _) (fun w hw => .tail _ hw)

private theorem listArgMin_le {α : Type} (score : α → Nat) :
    ∀ {xs : List α} {x : α}, listArgMin score xs = some x → ∀ z ∈ xs, score x ≤ score z
  | [], _, h => by cases h
  | y :: ys, x, h => by
    simp only [listArgMin, Option.some.injEq] at h
    have hfold : ∀ (zs : List α) (acc : α),
        let res := zs.foldl (fun best z => if score z < score best then z else best) acc
        score res ≤ score acc ∧ ∀ z ∈ zs, score res ≤ score z := by
      intro zs
      induction zs with
      | nil => intro acc; exact ⟨Nat.le_refl _, fun _ hz => by cases hz⟩
      | cons z zs ih =>
        intro acc
        dsimp only
        rw [List.foldl_cons]
        let acc' := if score z < score acc then z else acc
        have ih' := ih acc'
        dsimp only at ih'
        have h1 : score acc' ≤ score acc := by
          dsimp only [acc']; split <;> omega
        have h2 : score acc' ≤ score z := by
          dsimp only [acc']; split <;> omega
        refine ⟨Nat.le_trans ih'.1 h1, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.le_trans ih'.1 h2
        · exact ih'.2 w hw
    have hres := hfold ys y
    rw [h] at hres
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hres.1
    · exact hres.2 z hz

private theorem listArgMin_of_ne_nil {α : Type} (score : α → Nat) {xs : List α} (hne : xs ≠ []) :
    ∃ x, listArgMin score xs = some x := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons y ys => exact ⟨_, rfl⟩

private theorem not_subset_length_gt {α : Type} [DecidableEq α] {S T : List α}
    (hnd : S.Nodup) (hlen : T.length < S.length) :
    ∃ x ∈ S, x ∉ T := by
  by_cases hex : ∃ x ∈ S, x ∉ T
  · exact hex
  · exfalso
    have hsub : ∀ x ∈ S, x ∈ T := fun x hx =>
      if h : x ∈ T then h else False.elim (hex ⟨x, hx, h⟩)
    have hle := length_le_of_nodup_subset S T hnd hsub
    omega

private theorem acute3Zero_iff_ofMask {n : Nat} {x y : Nat}
    (hx : x < 2 ^ n) (hy : y < 2 ^ n) (hne : x ≠ y) :
    acute3Zero x y = true ↔
      IsAcuteAngleZ (zeroPoint n) (ofMask n x) (ofMask n y) ∧
      IsAcuteAngleZ (ofMask n x) (zeroPoint n) (ofMask n y) ∧
      IsAcuteAngleZ (zeroPoint n) (ofMask n y) (ofMask n x) ∧
      2 ≤ dist (ofMask n x) (ofMask n y) := by
  have hzlt : 0 < 2 ^ n := Nat.two_pow_pos n
  have hof0 : ofMask n 0 = zeroPoint n := by
    funext i; simp [ofMask, zeroPoint]
  have hxy_zero : (x &&& y != 0) = true ↔ IsAcuteAngleZ (ofMask n x) (zeroPoint n) (ofMask n y) := by
    rw [← hof0, ← mask_acute_iff hx hzlt hy]
    have heq : ((x ^^^ 0) &&& (y ^^^ 0)) = x &&& y := by simp
    rw [heq, bne_iff_ne]
  have hsub_x : (x &&& y != x) = true ↔ IsAcuteAngleZ (zeroPoint n) (ofMask n x) (ofMask n y) := by
    rw [← hof0, ← mask_acute_iff hzlt hx hy, bne_iff_ne]
    constructor
    · intro hne_xy hzero
      apply hne_xy
      apply Nat.eq_of_testBit_eq
      intro i
      have hb := congrArg (fun m => m.testBit i) hzero
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at hb ⊢
      cases hxi : x.testBit i <;> cases hyi : y.testBit i <;> simp_all
    · intro hne_z hxy
      apply hne_z
      apply Nat.eq_of_testBit_eq
      intro i
      have hb := congrArg (fun m => m.testBit i) hxy
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at hb ⊢
      cases hxi : x.testBit i <;> cases hyi : y.testBit i <;> simp_all
  have hsub_y : (x &&& y != y) = true ↔ IsAcuteAngleZ (zeroPoint n) (ofMask n y) (ofMask n x) := by
    rw [← hof0, ← mask_acute_iff hzlt hy hx, bne_iff_ne]
    constructor
    · intro hne_xy hzero
      apply hne_xy
      apply Nat.eq_of_testBit_eq
      intro i
      have hb := congrArg (fun m => m.testBit i) hzero
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at hb ⊢
      cases hxi : x.testBit i <;> cases hyi : y.testBit i <;> simp_all
    · intro hne_z hxy
      apply hne_z
      apply Nat.eq_of_testBit_eq
      intro i
      have hb := congrArg (fun m => m.testBit i) hxy
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at hb ⊢
      cases hxi : x.testBit i <;> cases hyi : y.testBit i <;> simp_all
  have hdist : (((x ^^^ y) &&& ((x ^^^ y) - 1)) != 0) = true ↔ 2 ≤ dist (ofMask n x) (ofMask n y) := by
    have hxord : x ^^^ y ≠ 0 := by
      intro hz
      apply hne
      apply Nat.eq_of_testBit_eq
      intro i
      have hb := congrArg (fun m => m.testBit i) hz
      rw [Nat.testBit_xor, Nat.zero_testBit] at hb
      cases hxi : x.testBit i <;> cases hyi : y.testBit i <;> simp_all
    have hdist_eq : dist (ofMask n x) (ofMask n y) = bitWeight (x ^^^ y) := by
      have hx' : toMask (ofMask n x) = x := toMask_ofMask hx
      have hy' : toMask (ofMask n y) = y := toMask_ofMask hy
      have hmask : popcnt n (toMask (ofMask n x) ^^^ toMask (ofMask n y)) = dist (ofMask n x) (ofMask n y) :=
        popcnt_xor_toMask (ofMask n x) (ofMask n y)
      rw [hx', hy'] at hmask
      rw [← hmask, popcnt_eq_bitWeight]
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      have hp : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
      rw [Nat.testBit_xor, Nat.testBit_lt_two_pow (by omega : x < 2 ^ i),
        Nat.testBit_lt_two_pow (by omega : y < 2 ^ i)]
      rfl
    rw [hdist_eq, bne_iff_ne]
    constructor
    · intro hne_and
      have hbw_and_pos : 0 < bitWeight ((x ^^^ y) &&& ((x ^^^ y) - 1)) := by
        by_cases hz : bitWeight ((x ^^^ y) &&& ((x ^^^ y) - 1)) = 0
        · exact absurd ((bitWeight_eq_zero_iff _).mp hz) hne_and
        · omega
      have hsum := bitWeight_and_pred (x ^^^ y) (Nat.pos_of_ne_zero hxord)
      omega
    · intro h2 hz
      have hsum := bitWeight_and_pred (x ^^^ y) (Nat.pos_of_ne_zero hxord)
      rw [hz, bitWeight_zero] at hsum
      omega
  unfold acute3Zero
  simp only [Bool.and_eq_true, hxy_zero, hsub_x, hsub_y, hdist]
  exact ⟨fun ⟨⟨⟨h2, h1⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h2, h1⟩, h3⟩, h4⟩⟩

private theorem acute3Mask_iff_ofMask {n : Nat} {x y z : Nat}
    (hx : x < 2 ^ n) (hy : y < 2 ^ n) (hz : z < 2 ^ n) :
    acute3Mask x y z = true ↔
      IsAcuteAngleZ (ofMask n x) (ofMask n y) (ofMask n z) ∧
      IsAcuteAngleZ (ofMask n y) (ofMask n x) (ofMask n z) ∧
      IsAcuteAngleZ (ofMask n x) (ofMask n z) (ofMask n y) := by
  unfold acute3Mask
  simp only [Bool.and_eq_true, bne_iff_ne, mask_acute_iff hx hy hz,
    mask_acute_iff hy hx hz, mask_acute_iff hx hz hy]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

private theorem compat_iff_ofMask {n d a b c x y : Nat}
    (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hc : c < 2 ^ n)
    (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    compat n d a b c x y = true →
      x ≠ y ∧
      IsAcuteAngleZ (ofMask n x) (ofMask n a) (ofMask n y) ∧
      IsAcuteAngleZ (ofMask n a) (ofMask n x) (ofMask n y) ∧
      IsAcuteAngleZ (ofMask n a) (ofMask n y) (ofMask n x) ∧
      IsAcuteAngleZ (ofMask n x) (ofMask n b) (ofMask n y) ∧
      IsAcuteAngleZ (ofMask n b) (ofMask n x) (ofMask n y) ∧
      IsAcuteAngleZ (ofMask n b) (ofMask n y) (ofMask n x) ∧
      IsAcuteAngleZ (ofMask n x) (ofMask n c) (ofMask n y) ∧
      IsAcuteAngleZ (ofMask n c) (ofMask n x) (ofMask n y) ∧
      IsAcuteAngleZ (ofMask n c) (ofMask n y) (ofMask n x) := by
  unfold compat
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  rintro ⟨⟨⟨⟨⟨hne, _⟩, h1⟩, h2⟩, h3⟩, _⟩
  rw [acute3Mask_iff_ofMask ha hx hy] at h1
  rw [acute3Mask_iff_ofMask hb hx hy] at h2
  rw [acute3Mask_iff_ofMask hc hx hy] at h3
  exact ⟨hne, h1.2.1, h1.1, h1.2.2, h2.2.1, h2.1, h2.2.2, h3.2.1, h3.1, h3.2.2⟩

private theorem acute3Zero_of_acute_list {n : Nat} {S : List (Point n)}
    (hS : IsAcute S) (h0 : zeroPoint n ∈ S)
    (hdist : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2 ≤ dist u v)
    {p q : Point n} (hp : p ∈ S) (hq : q ∈ S)
    (hp0 : p ≠ zeroPoint n) (hq0 : q ≠ zeroPoint n) (hpq : p ≠ q) :
    acute3Zero (toMask p) (toMask q) = true := by
  have hp_lt := toMask_lt p
  have hq_lt := toMask_lt q
  have hne : toMask p ≠ toMask q := fun h =>
    hpq (by have := congrArg (ofMask n) h; rwa [ofMask_toMask, ofMask_toMask] at this)
  rw [acute3Zero_iff_ofMask hp_lt hq_lt hne, ofMask_toMask, ofMask_toMask]
  exact ⟨hS.2 (zeroPoint n) h0 p hp q hq hp0.symm hpq hq0.symm,
    hS.2 p hp (zeroPoint n) h0 q hq hp0 hq0.symm hpq,
    hS.2 (zeroPoint n) h0 q hq p hp hq0.symm hpq.symm hp0.symm,
    hdist p hp q hq hpq⟩

private theorem acute3Mask_of_acute_list {n : Nat} {S : List (Point n)}
    (hS : IsAcute S) {p q r : Point n} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) :
    acute3Mask (toMask p) (toMask q) (toMask r) = true := by
  rw [acute3Mask_iff_ofMask (toMask_lt p) (toMask_lt q) (toMask_lt r),
    ofMask_toMask, ofMask_toMask, ofMask_toMask]
  exact ⟨hS.2 p hp q hq r hr hpq hqr hpr,
    hS.2 q hq p hp r hr hpq.symm hpr hqr,
    hS.2 p hp r hr q hq hpr hqr.symm hpq⟩

private theorem bool_cases (b : Bool) : b = false ∨ b = true := by
  cases b <;> simp

private theorem filter_counts_key3 {n : Nat} (a b c : Point n) :
    let key := key3 a b c
    let cnt := fun k => ((List.finRange n).filter (fun i => decide (key i < k))).length
    let d := wt a
    let p := ((List.finRange n).filter (fun i => a i && b i)).length
    let q := ((List.finRange n).filter (fun i => !a i && b i)).length
    let r0 := ((List.finRange n).filter (fun i => a i && b i && c i)).length
    let r1 := ((List.finRange n).filter (fun i => a i && !b i && c i)).length
    let r2 := ((List.finRange n).filter (fun i => !a i && b i && c i)).length
    let r3 := ((List.finRange n).filter (fun i => !a i && !b i && c i)).length
    cnt 1 = r0 ∧ cnt 2 = p ∧ cnt 3 = p + r1 ∧ cnt 4 = d ∧
    cnt 5 = d + r2 ∧ cnt 6 = d + q ∧ cnt 7 = d + q + r3 ∧
    r0 ≤ p ∧ p ≤ d ∧ r1 ≤ d - p ∧ r2 ≤ q ∧ q ≤ n - d ∧ r3 ≤ n - d - q ∧
    wt b = p + q ∧ dist a b = d - p + q ∧ wt c = r0 + r1 + r2 + r3 := by
  dsimp only
  have f_eq : ∀ (f g : Fin n → Bool), (∀ i, f i = g i) →
      (List.finRange n).filter f = (List.finRange n).filter g := by
    intro f g hfg
    congr 1
    exact funext hfg
  have hc1 : ((List.finRange n).filter (fun i => decide (key3 a b c i < 1))).length =
      ((List.finRange n).filter (fun i => a i && b i && c i)).length := by
    rw [f_eq _ (fun i => a i && b i && c i)]
    intro i; rcases bool_cases (a i) with ha | ha <;> rcases bool_cases (b i) with hb | hb <;>
      rcases bool_cases (c i) with hc | hc <;> simp [key3, ha, hb, hc]
  have hc2 : ((List.finRange n).filter (fun i => decide (key3 a b c i < 2))).length =
      ((List.finRange n).filter (fun i => a i && b i)).length := by
    rw [f_eq _ (fun i => a i && b i)]
    intro i; rcases bool_cases (a i) with ha | ha <;> rcases bool_cases (b i) with hb | hb <;>
      rcases bool_cases (c i) with hc | hc <;> simp [key3, ha, hb, hc]
  have hc4 : ((List.finRange n).filter (fun i => decide (key3 a b c i < 4))).length = wt a := by
    unfold wt
    rw [f_eq _ a]
    intro i; rcases bool_cases (a i) with ha | ha <;> rcases bool_cases (b i) with hb | hb <;>
      rcases bool_cases (c i) with hc | hc <;> simp [key3, ha, hb, hc]
  have hs3 := filter_split_length (List.finRange n)
    (fun i => decide (key3 a b c i < 3)) (fun i => decide (key3 a b c i < 2))
  have hs3_l : (List.finRange n).filter
      (fun i => decide (key3 a b c i < 3) && decide (key3 a b c i < 2)) =
      (List.finRange n).filter (fun i => a i && b i) := by
    rw [f_eq _ (fun i => a i && b i)]
    intro i; rcases bool_cases (a i) with ha | ha <;> rcases bool_cases (b i) with hb | hb <;>
      rcases bool_cases (c i) with hc | hc <;> simp [key3, ha, hb, hc]
  have hs3_r : (List.finRange n).filter
      (fun i => decide (key3 a b c i < 3) && !decide (key3 a b c i < 2)) =
      (List.finRange n).filter (fun i => a i && !b i && c i) := by
    rw [f_eq _ (fun i => a i && !b i && c i)]
    intro i; rcases bool_cases (a i) with ha | ha <;> rcases bool_cases (b i) with hb | hb <;>
      rcases bool_cases (c i) with hc | hc <;> simp [key3, ha, hb, hc]
  have hc3 : ((List.finRange n).filter (fun i => decide (key3 a b c i < 3))).length =
      ((List.finRange n).filter (fun i => a i && b i)).length +
      ((List.finRange n).filter (fun i => a i && !b i && c i)).length := by
    rw [hs3, hs3_l, hs3_r]
  have hs5 := filter_split_length (List.finRange n)
    (fun i => decide (key3 a b c i < 5)) (fun i => decide (key3 a b c i < 4))
  have hs5_l : (List.finRange n).filter
      (fun i => decide (key3 a b c i < 5) && decide (key3 a b c i < 4)) =
      (List.finRange n).filter a := by
    rw [f_eq _ a]
    intro i; rcases bool_cases (a i) with ha | ha <;> rcases bool_cases (b i) with hb | hb <;>
      rcases bool_cases (c i) with hc | hc <;> simp [key3, ha, hb, hc]
  have hs5_r : (List.finRange n).filter
      (fun i => decide (key3 a b c i < 5) && !decide (key3 a b c i < 4)) =
      (List.finRange n).filter (fun i => !a i && b i && c i) := by
    rw [f_eq _ (fun i => !a i && b i && c i)]
    intro i; rcases bool_cases (a i) with ha | ha <;> rcases bool_cases (b i) with hb | hb <;>
      rcases bool_cases (c i) with hc | hc <;> simp [key3, ha, hb, hc]
  have hc5 : ((List.finRange n).filter (fun i => decide (key3 a b c i < 5))).length =
      wt a + ((List.finRange n).filter (fun i => !a i && b i && c i)).length := by
    unfold wt; rw [hs5, hs5_l, hs5_r]
  have hs6 := filter_split_length (List.finRange n)
    (fun i => decide (key3 a b c i < 6)) (fun i => decide (key3 a b c i < 4))
  have hs6_l : (List.finRange n).filter
      (fun i => decide (key3 a b c i < 6) && decide (key3 a b c i < 4)) =
      (List.finRange n).filter a := by
    rw [f_eq _ a]
    intro i; rcases bool_cases (a i) with ha | ha <;> rcases bool_cases (b i) with hb | hb <;>
      rcases bool_cases (c i) with hc | hc <;> simp [key3, ha, hb, hc]
  have hs6_r : (List.finRange n).filter
      (fun i => decide (key3 a b c i < 6) && !decide (key3 a b c i < 4)) =
      (List.finRange n).filter (fun i => !a i && b i) := by
    rw [f_eq _ (fun i => !a i && b i)]
    intro i; rcases bool_cases (a i) with ha | ha <;> rcases bool_cases (b i) with hb | hb <;>
      rcases bool_cases (c i) with hc | hc <;> simp [key3, ha, hb, hc]
  have hc6 : ((List.finRange n).filter (fun i => decide (key3 a b c i < 6))).length =
      wt a + ((List.finRange n).filter (fun i => !a i && b i)).length := by
    unfold wt; rw [hs6, hs6_l, hs6_r]
  have hs7 := filter_split_length (List.finRange n)
    (fun i => decide (key3 a b c i < 7)) (fun i => decide (key3 a b c i < 6))
  have hs7_l : (List.finRange n).filter
      (fun i => decide (key3 a b c i < 7) && decide (key3 a b c i < 6)) =
      (List.finRange n).filter (fun i => decide (key3 a b c i < 6)) := by
    rw [f_eq _ (fun i => decide (key3 a b c i < 6))]
    intro i; rcases bool_cases (a i) with ha | ha <;> rcases bool_cases (b i) with hb | hb <;>
      rcases bool_cases (c i) with hc | hc <;> simp [key3, ha, hb, hc]
  have hs7_r : (List.finRange n).filter
      (fun i => decide (key3 a b c i < 7) && !decide (key3 a b c i < 6)) =
      (List.finRange n).filter (fun i => !a i && !b i && c i) := by
    rw [f_eq _ (fun i => !a i && !b i && c i)]
    intro i; rcases bool_cases (a i) with ha | ha <;> rcases bool_cases (b i) with hb | hb <;>
      rcases bool_cases (c i) with hc | hc <;> simp [key3, ha, hb, hc]
  have hc7 : ((List.finRange n).filter (fun i => decide (key3 a b c i < 7))).length =
      wt a + ((List.finRange n).filter (fun i => !a i && b i)).length +
      ((List.finRange n).filter (fun i => !a i && !b i && c i)).length := by
    rw [hs7, hs7_l, hs7_r, hc6]
  have hwt_a := filter_split_length (List.finRange n) a b
  have hwt_na := filter_split_length (List.finRange n) (fun i => !a i) b
  have htot := filter_split_length (List.finRange n) (fun _ => true) a
  have htot_full : ((List.finRange n).filter (fun _ => true)).length = n := by
    rw [List.filter_eq_self.mpr (fun _ _ => rfl), List.length_finRange]
  have ha_t : ((List.finRange n).filter (fun i => true && a i)).length = wt a := rfl
  have hna_t : ((List.finRange n).filter (fun i => true && !a i)).length =
      ((List.finRange n).filter (fun i => !a i)).length := rfl
  have hwt_b := filter_split_length (List.finRange n) b a
  have hba1 : (List.finRange n).filter (fun i => b i && a i) =
      (List.finRange n).filter (fun i => a i && b i) := by
    rw [f_eq _ (fun i => a i && b i)]; intro i; cases a i <;> cases b i <;> rfl
  have hba2 : (List.finRange n).filter (fun i => b i && !a i) =
      (List.finRange n).filter (fun i => !a i && b i) := by
    rw [f_eq _ (fun i => !a i && b i)]; intro i; cases a i <;> cases b i <;> rfl
  have hdist_ab := filter_split_length (List.finRange n) (xorPoint a b) a
  have hdab1 : (List.finRange n).filter (fun i => xorPoint a b i && a i) =
      (List.finRange n).filter (fun i => a i && !b i) := by
    rw [f_eq _ (fun i => a i && !b i)]
    intro i; simp [xorPoint]; cases a i <;> cases b i <;> rfl
  have hdab2 : (List.finRange n).filter (fun i => xorPoint a b i && !a i) =
      (List.finRange n).filter (fun i => !a i && b i) := by
    rw [f_eq _ (fun i => !a i && b i)]
    intro i; simp [xorPoint]; cases a i <;> cases b i <;> rfl
  have hr0_split := filter_split_length (List.finRange n) (fun i => a i && b i) c
  have hr1_split := filter_split_length (List.finRange n) (fun i => a i && !b i) c
  have hr2_split := filter_split_length (List.finRange n) (fun i => !a i && b i) c
  have hr3_split := filter_split_length (List.finRange n) (fun i => !a i && !b i) c
  have hwt_c := filter_split_length (List.finRange n) c a
  have hwt_c1 := filter_split_length (List.finRange n) (fun i => c i && a i) b
  have hwt_c2 := filter_split_length (List.finRange n) (fun i => c i && !a i) b
  have hc_0 : (List.finRange n).filter (fun i => (c i && a i) && b i) =
      (List.finRange n).filter (fun i => a i && b i && c i) := by
    rw [f_eq _ (fun i => a i && b i && c i)]; intro i; cases a i <;> cases b i <;> cases c i <;> rfl
  have hc_1 : (List.finRange n).filter (fun i => (c i && a i) && !b i) =
      (List.finRange n).filter (fun i => a i && !b i && c i) := by
    rw [f_eq _ (fun i => a i && !b i && c i)]; intro i; cases a i <;> cases b i <;> cases c i <;> rfl
  have hc_2 : (List.finRange n).filter (fun i => (c i && !a i) && b i) =
      (List.finRange n).filter (fun i => !a i && b i && c i) := by
    rw [f_eq _ (fun i => !a i && b i && c i)]; intro i; cases a i <;> cases b i <;> cases c i <;> rfl
  have hc_3 : (List.finRange n).filter (fun i => (c i && !a i) && !b i) =
      (List.finRange n).filter (fun i => !a i && !b i && c i) := by
    rw [f_eq _ (fun i => !a i && !b i && c i)]; intro i; cases a i <;> cases b i <;> cases c i <;> rfl
  refine ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · unfold wt at hwt_a ⊢; omega
  · unfold wt at hwt_a ⊢; omega
  · omega
  · unfold wt at htot_full ha_t hna_t ⊢; omega
  · unfold wt at htot_full ha_t hna_t ⊢; omega
  · unfold wt at hwt_b ⊢; rw [hwt_b, hba1, hba2]
  · unfold dist wt; rw [hdist_ab, hdab1, hdab2]; omega
  · unfold wt at hwt_c ⊢; rw [hwt_c, hwt_c1, hwt_c2, hc_0, hc_1, hc_2, hc_3]; omega

private theorem toMask_eq_of_testBit_spec {n : Nat} (pt : Point n) (M : Nat) (Q : Nat → Bool)
    (hQ_ge : ∀ i, n ≤ i → Q i = false)
    (hM : ∀ i, M.testBit i = Q i)
    (hpt : ∀ i : Fin n, pt i = Q i.val) :
    toMask pt = M := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_toMask, hM i]
  by_cases hi : i < n
  · simp [hi, hpt ⟨i, hi⟩]
  · simp [hi, hQ_ge i (by omega)]

private theorem perm_masks_eq {n : Nat} (a b c : Point n) :
    let π := permOfKey (key3 a b c)
    let d := wt a
    let p := ((List.finRange n).filter (fun i => a i && b i)).length
    let q := ((List.finRange n).filter (fun i => !a i && b i)).length
    let r0 := ((List.finRange n).filter (fun i => a i && b i && c i)).length
    let r1 := ((List.finRange n).filter (fun i => a i && !b i && c i)).length
    let r2 := ((List.finRange n).filter (fun i => !a i && b i && c i)).length
    let r3 := ((List.finRange n).filter (fun i => !a i && !b i && c i)).length
    toMask (permPoint π a) = aMask d ∧
    toMask (permPoint π b) = bMask d p q ∧
    toMask (permPoint π c) = cMask d p q r0 r1 r2 r3 := by
  dsimp only
  have hfc := filter_counts_key3 a b c
  rcases hfc with ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hr0, hp, hr1, hr2, hq, hr3, _, _, _⟩
  dsimp only at hc1 hc2 hc3 hc4 hc5 hc6 hc7
  let d := wt a
  let p := ((List.finRange n).filter (fun j => a j && b j)).length
  let q := ((List.finRange n).filter (fun j => !a j && b j)).length
  let r0 := ((List.finRange n).filter (fun j => a j && b j && c j)).length
  let r1 := ((List.finRange n).filter (fun j => a j && !b j && c j)).length
  let r2 := ((List.finRange n).filter (fun j => !a j && b j && c j)).length
  let r3 := ((List.finRange n).filter (fun j => !a j && !b j && c j)).length
  have hda : d ≤ n := wt_le_dim a
  have ha_lt_4 : ∀ i : Fin n, a i = true ↔ key3 a b c i < 4 := by
    intro i; rcases bool_cases (a i) with ha | ha <;> rcases bool_cases (b i) with hb | hb <;>
      rcases bool_cases (c i) with hc | hc <;> simp [key3, ha, hb, hc]
  have hb_key : ∀ i : Fin n, b i = true ↔
      (key3 a b c i < 2) ∨ (¬ key3 a b c i < 4 ∧ key3 a b c i < 6) := by
    intro i; rcases bool_cases (a i) with ha | ha <;> rcases bool_cases (b i) with hb | hb <;>
      rcases bool_cases (c i) with hc | hc <;> simp [key3, ha, hb, hc]
  have hc_key : ∀ i : Fin n, c i = true ↔
      (key3 a b c i < 1) ∨ (¬ key3 a b c i < 2 ∧ key3 a b c i < 3) ∨
      (¬ key3 a b c i < 4 ∧ key3 a b c i < 5) ∨ (¬ key3 a b c i < 6 ∧ key3 a b c i < 7) := by
    intro i; rcases bool_cases (a i) with ha | ha <;> rcases bool_cases (b i) with hb | hb <;>
      rcases bool_cases (c i) with hc | hc <;> simp [key3, ha, hb, hc]
  refine ⟨?_, ?_, ?_⟩
  · apply toMask_eq_of_testBit_spec _ _ (fun i => decide (i < d))
    · intro i hi; exact decide_eq_false (by omega)
    · intro i; rw [aMask, testBit_allOnes_sub]
    · intro i
      have h1 : permPoint (permOfKey (key3 a b c)) a i = true ↔ i.val < d := by
        simp only [permPoint]
        rw [ha_lt_4, permOfKey_lt_iff (key3 a b c) 4 i]
        change i.val < _ ↔ i.val < wt a
        rw [hc4]
      cases hpv : permPoint (permOfKey (key3 a b c)) a i
      · exact (decide_eq_false (fun h => by
          have := h1.mpr h; rw [hpv] at this; cases this)).symm
      · exact (decide_eq_true (h1.mp hpv)).symm
  · apply toMask_eq_of_testBit_spec _ _ (fun i => decide (i < p) || decide (d ≤ i ∧ i < d + q))
    · intro i hi
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨by omega, by omega⟩
    · intro i
      rw [bMask, Nat.testBit_or, testBit_allOnes_sub, testBit_blockMask]
    · intro i
      have h1 : permPoint (permOfKey (key3 a b c)) b i = true ↔
          i.val < p ∨ (d ≤ i.val ∧ i.val < d + q) := by
        simp only [permPoint]
        rw [hb_key, permOfKey_lt_iff (key3 a b c) 2 i,
          permOfKey_lt_iff (key3 a b c) 4 i, permOfKey_lt_iff (key3 a b c) 6 i]
        dsimp only [p, d, q]
        rw [hc2, hc4, hc6]
        omega
      cases hpv : permPoint (permOfKey (key3 a b c)) b i
      · simp only [Bool.false_eq, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        refine ⟨?_, ?_⟩
        · intro h; have := h1.mpr (Or.inl h); rw [hpv] at this; cases this
        · intro h; have := h1.mpr (Or.inr h); rw [hpv] at this; cases this
      · simp only [Bool.true_eq, Bool.or_eq_true, decide_eq_true_eq]
        exact h1.mp hpv
  · apply toMask_eq_of_testBit_spec _ _
      (fun i => decide (i < r0) || decide (p ≤ i ∧ i < p + r1) ||
                decide (d ≤ i ∧ i < d + r2) || decide (d + q ≤ i ∧ i < d + q + r3))
    · intro i hi
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · intro i
      rw [cMask, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
        testBit_allOnes_sub, testBit_blockMask, testBit_blockMask, testBit_blockMask]
    · intro i
      have h1 : permPoint (permOfKey (key3 a b c)) c i = true ↔
          i.val < r0 ∨ (p ≤ i.val ∧ i.val < p + r1) ∨
          (d ≤ i.val ∧ i.val < d + r2) ∨ (d + q ≤ i.val ∧ i.val < d + q + r3) := by
        simp only [permPoint]
        rw [hc_key,
          permOfKey_lt_iff (key3 a b c) 1 i,
          permOfKey_lt_iff (key3 a b c) 2 i,
          permOfKey_lt_iff (key3 a b c) 3 i,
          permOfKey_lt_iff (key3 a b c) 4 i,
          permOfKey_lt_iff (key3 a b c) 5 i,
          permOfKey_lt_iff (key3 a b c) 6 i,
          permOfKey_lt_iff (key3 a b c) 7 i]
        dsimp only [r0, p, r1, d, r2, q, r3]
        rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7]
        omega
      cases hpv : permPoint (permOfKey (key3 a b c)) c i
      · simp only [Bool.false_eq, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · intro h; have := h1.mpr (Or.inl h); rw [hpv] at this; cases this
        · intro h; have := h1.mpr (Or.inr (Or.inl h)); rw [hpv] at this; cases this
        · intro h; have := h1.mpr (Or.inr (Or.inr (Or.inl h))); rw [hpv] at this; cases this
        · intro h; have := h1.mpr (Or.inr (Or.inr (Or.inr h))); rw [hpv] at this; cases this
      · simp only [Bool.true_eq, Bool.or_eq_true, decide_eq_true_eq]
        rcases h1.mp hpv with h | h | h | h
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

/-- Reduces an acute set `S` of size `>= 4` in dimension `n` to a canonical root
`(d, p, q, r0, r1, r2, r3)` together with a normalized acute set `S'` containing
`0`, `aMask d`, `bMask d p q`, `cMask d p q r0 r1 r2 r3`, and remaining elements
passing `rootPred` with pairwise `compat`. -/
theorem exists_canonical_root_with_symmetry {n : Nat} {S : List (Point n)}
    (hS : IsAcute S) (hlen : 4 ≤ S.length) :
    ∃ d p q r0 r1 r2 r3 : Nat,
      2 ≤ d ∧ d < n ∧ 1 ≤ p ∧ p ≤ d / 2 ∧ 1 ≤ q ∧ q ≤ n - d ∧
      d ≤ p + q ∧ d ≤ d - p + q ∧ p + q < n ∧
      r0 ≤ p ∧ r1 ≤ d - p ∧ r2 ≤ q ∧ r3 ≤ n - d - q ∧
      p + q ≤ r0 + r1 + r2 + r3 ∧ r0 + r1 + r2 + r3 < n ∧
      cMask d p q r0 r1 r2 r3 ≠ 0 ∧
      cMask d p q r0 r1 r2 r3 ≠ aMask d ∧
      cMask d p q r0 r1 r2 r3 ≠ bMask d p q ∧
      acute3Zero (aMask d) (cMask d p q r0 r1 r2 r3) = true ∧
      acute3Zero (bMask d p q) (cMask d p q r0 r1 r2 r3) = true ∧
      acute3Mask (aMask d) (bMask d p q) (cMask d p q r0 r1 r2 r3) = true ∧
      p + q ≤ popcnt n (cMask d p q r0 r1 r2 r3 ^^^ aMask d) ∧
      d ≤ popcnt n (cMask d p q r0 r1 r2 r3 ^^^ bMask d p q) ∧
      ∃ S' : List (Point n), IsAcute S' ∧ S'.length = S.length ∧
        (∃ (t : Point n) (π : CoordPerm n), S' = S.map (fun x => permPoint π (xorPoint t x))) ∧
        zeroPoint n ∈ S' ∧
        ofMask n (aMask d) ∈ S' ∧
        ofMask n (bMask d p q) ∈ S' ∧
        ofMask n (cMask d p q r0 r1 r2 r3) ∈ S' ∧
        (∀ x ∈ S', ∀ y ∈ S', x ≠ y → d ≤ dist x y) ∧
        (∀ x ∈ S',
          x ≠ zeroPoint n →
          x ≠ ofMask n (aMask d) →
          x ≠ ofMask n (bMask d p q) →
          x ≠ ofMask n (cMask d p q r0 r1 r2 r3) →
          rootPred n d p q r0 r1 r2 r3 (toMask x) = true) ∧
        (∀ x y : Point n, x ∈ S' → y ∈ S' → x ≠ y →
          x ≠ zeroPoint n → x ≠ ofMask n (aMask d) →
          x ≠ ofMask n (bMask d p q) → x ≠ ofMask n (cMask d p q r0 r1 r2 r3) →
          y ≠ zeroPoint n → y ≠ ofMask n (aMask d) →
          y ≠ ofMask n (bMask d p q) → y ≠ ofMask n (cMask d p q r0 r1 r2 r3) →
          compat n d (aMask d) (bMask d p q) (cMask d p q r0 r1 r2 r3) (toMask x) (toMask y) = true) := by
  have h1_pair : ∃ p0 ∈ S, ∃ q0 ∈ S, p0 ≠ q0 := by
    rcases not_subset_length_gt hS.1 (by simp; omega : ([] : List (Point n)).length < S.length) with ⟨p0, hp0, _⟩
    rcases not_subset_length_gt hS.1 (by simp; omega : [p0].length < S.length) with ⟨q0, hq0, hqn⟩
    exact ⟨p0, hp0, q0, hq0, fun heq => hqn (by simp [heq])⟩
  rcases h1_pair with ⟨p0, hp0, q0, hq0, hp0q0⟩
  let pairs := S.flatMap (fun x => (S.filter (fun y => decide (x ≠ y))).map (fun y => (x, y)))
  have hpairs_ne : pairs ≠ [] := by
    intro hnil
    have hmem : (p0, q0) ∈ pairs := by
      simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨p0, hp0, q0, ⟨hq0, hp0q0⟩, rfl⟩
    rw [hnil] at hmem
    cases hmem
  rcases listArgMin_of_ne_nil (fun pr : Point n × Point n => dist pr.1 pr.2) hpairs_ne with
    ⟨⟨u, v⟩, huv_min⟩
  have huv_mem := listArgMin_mem _ huv_min
  simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at huv_mem
  rcases huv_mem with ⟨u', hu', v', ⟨hv', huv_ne'⟩, heq_uv⟩
  cases heq_uv
  have huv_le : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist u v ≤ dist x y := by
    intro x hx y hy hxy
    have hmem : (x, y) ∈ pairs := by
      simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨x, hx, y, ⟨hy, hxy⟩, rfl⟩
    exact listArgMin_le _ huv_min (x, y) hmem
  let S1 := S.map (xorPoint u)
  have hS1 : IsAcute S1 := isAcute_map_xorPoint u hS
  have hS1_len : S1.length = S.length := by simp [S1]
  have hz1 : zeroPoint n ∈ S1 := List.mem_map.mpr ⟨u, hu', xorPoint_self u⟩
  let a1 := xorPoint u v
  have ha1_mem : a1 ∈ S1 := List.mem_map.mpr ⟨v, hv', rfl⟩
  have ha1_ne0 : a1 ≠ zeroPoint n := by
    intro heq
    have := xorPoint_inj u (heq.trans (xorPoint_self u).symm)
    exact huv_ne' this.symm
  have hS1_dist : ∀ x ∈ S1, ∀ y ∈ S1, x ≠ y → wt a1 ≤ dist x y := by
    intro x hx y hy hxy
    rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
    rcases List.mem_map.mp hy with ⟨y0, hy0, rfl⟩
    have hne : x0 ≠ y0 := fun h => hxy (by subst h; rfl)
    rw [dist_xorPoint, ← dist_zero_left a1]
    have heq_a : xorPoint u u = zeroPoint n := xorPoint_self u
    rw [← heq_a]
    change dist (xorPoint u u) (xorPoint u v) ≤ dist x0 y0
    rw [dist_xorPoint]
    exact huv_le x0 hx0 y0 hy0 hne
  let S1_rem := S1.filter (fun x => decide (x ≠ zeroPoint n) && decide (x ≠ a1))
  have hS1_rem_ne : S1_rem ≠ [] := by
    intro hnil
    rcases not_subset_length_gt hS1.1 (by simp; omega : [zeroPoint n, a1].length < S1.length) with
      ⟨w, hw, hwn⟩
    have hw_rem : w ∈ S1_rem := by
      rw [List.mem_filter]
      refine ⟨hw, ?_⟩
      have hw0 : w ≠ zeroPoint n := fun h => hwn (by simp [h])
      have hwa : w ≠ a1 := fun h => hwn (by simp [h])
      simp [hw0, hwa]
    rw [hnil] at hw_rem
    cases hw_rem
  rcases listArgMin_of_ne_nil (fun x => min (wt x) (dist a1 x)) hS1_rem_ne with ⟨b0, hb0_min⟩
  have hb0_mem_rem := listArgMin_mem _ hb0_min
  rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hb0_mem_rem
  rcases hb0_mem_rem with ⟨hb0_mem, hb0_ne0, hb0_nea⟩
  let S2 := if wt b0 ≤ dist a1 b0 then S1 else S1.map (xorPoint a1)
  let b2 := if wt b0 ≤ dist a1 b0 then b0 else xorPoint a1 b0
  have hS2 : IsAcute S2 := by
    dsimp only [S2]; split
    · exact hS1
    · exact isAcute_map_xorPoint a1 hS1
  have hS2_len : S2.length = S.length := by
    dsimp only [S2]; split <;> simp [hS1_len]
  have hz2 : zeroPoint n ∈ S2 := by
    dsimp only [S2]; split
    · exact hz1
    · exact List.mem_map.mpr ⟨a1, ha1_mem, xorPoint_self a1⟩
  have ha2 : a1 ∈ S2 := by
    dsimp only [S2]; split
    · exact ha1_mem
    · refine List.mem_map.mpr ⟨zeroPoint n, hz1, ?_⟩
      funext i; simp [xorPoint, zeroPoint]
  have hb2_mem : b2 ∈ S2 := by
    dsimp only [S2, b2]; split
    · exact hb0_mem
    · exact List.mem_map.mpr ⟨b0, hb0_mem, rfl⟩
  have hb2_ne0 : b2 ≠ zeroPoint n := by
    dsimp only [b2]; split
    · exact hb0_ne0
    · intro h
      apply hb0_nea
      exact xorPoint_inj a1 (h.trans (xorPoint_self a1).symm)
  have hb2_nea : b2 ≠ a1 := by
    dsimp only [b2]; split
    · exact hb0_nea
    · intro h
      apply hb0_ne0
      have h0 : xorPoint a1 (zeroPoint n) = a1 := by
        funext i; simp [xorPoint, zeroPoint]
      exact xorPoint_inj a1 (h.trans h0.symm)
  have hS2_dist : ∀ x ∈ S2, ∀ y ∈ S2, x ≠ y → wt a1 ≤ dist x y := by
    dsimp only [S2]; split
    · exact hS1_dist
    · intro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
      rcases List.mem_map.mp hy with ⟨y0, hy0, rfl⟩
      have hne : x0 ≠ y0 := fun h => hxy (by subst h; rfl)
      rw [dist_xorPoint]
      exact hS1_dist x0 hx0 y0 hy0 hne
  have hb2_le_dab : wt b2 ≤ dist a1 b2 := by
    dsimp only [b2]; split
    next h => exact h
    next h =>
      have h1 : wt (xorPoint a1 b0) = dist a1 b0 := rfl
      have h2 : dist a1 (xorPoint a1 b0) = wt b0 := by
        have heq : xorPoint a1 (xorPoint a1 b0) = b0 := xorPoint_invol a1 b0
        unfold dist
        rw [heq]
      rw [h1, h2]
      omega
  have hb2_min : ∀ y ∈ S2, y ≠ zeroPoint n → y ≠ a1 → wt b2 ≤ min (wt y) (dist a1 y) := by
    intro y hy hy0 hya
    by_cases hfl : wt b0 ≤ dist a1 b0
    · have hy1 : y ∈ S1 := by simp only [S2, hfl, ↓reduceIte] at hy; exact hy
      have hb2_eq : b2 = b0 := by simp [b2, hfl]
      rw [hb2_eq]
      have hmem_rem : y ∈ S1_rem := by
        rw [List.mem_filter]; simp [hy1, hy0, hya]
      have hle := listArgMin_le _ hb0_min y hmem_rem
      have hwt_min : wt b0 = min (wt b0) (dist a1 b0) := (Nat.min_eq_left hfl).symm
      rw [hwt_min]
      exact hle
    · have hy2 : y ∈ S1.map (xorPoint a1) := by simp only [S2, hfl, ↓reduceIte] at hy; exact hy
      rcases List.mem_map.mp hy2 with ⟨y0, hy0_mem, rfl⟩
      have hy0_ne0 : y0 ≠ zeroPoint n := by
        intro heq; subst heq
        apply hya
        funext i; simp [xorPoint, zeroPoint]
      have hy0_nea : y0 ≠ a1 := by
        intro heq; subst heq
        exact hy0 (xorPoint_self a1)
      have hmem_rem : y0 ∈ S1_rem := by
        rw [List.mem_filter]; simp [hy0_mem, hy0_ne0, hy0_nea]
      have hle := listArgMin_le _ hb0_min y0 hmem_rem
      have hb2_eq : b2 = xorPoint a1 b0 := by simp [b2, hfl]
      have hwb2 : wt b2 = dist a1 b0 := by rw [hb2_eq]; rfl
      have hmin_b0 : min (wt b0) (dist a1 b0) = dist a1 b0 := Nat.min_eq_right (by omega)
      have hwt_y : wt (xorPoint a1 y0) = dist a1 y0 := rfl
      have hdist_y : dist a1 (xorPoint a1 y0) = wt y0 := by
        have h0 : xorPoint a1 (xorPoint a1 y0) = y0 := xorPoint_invol a1 y0
        unfold dist
        rw [h0]
      rw [hwb2, ← hmin_b0, hwt_y, hdist_y]
      rwa [Nat.min_comm (wt y0) (dist a1 y0)] at hle
  let S2_rem := S2.filter (fun x => decide (x ≠ zeroPoint n) && decide (x ≠ a1) && decide (x ≠ b2))
  have hS2_rem_ne : S2_rem ≠ [] := by
    intro hnil
    rcases not_subset_length_gt hS2.1 (by simp; omega : [zeroPoint n, a1, b2].length < S2.length) with
      ⟨w, hw, hwn⟩
    have hw_rem : w ∈ S2_rem := by
      rw [List.mem_filter]
      refine ⟨hw, ?_⟩
      have hw0 : w ≠ zeroPoint n := fun h => hwn (by simp [h])
      have hwa : w ≠ a1 := fun h => hwn (by simp [h])
      have hwb : w ≠ b2 := fun h => hwn (by simp [h])
      simp [hw0, hwa, hwb]
    rw [hnil] at hw_rem
    cases hw_rem
  rcases listArgMin_of_ne_nil wt hS2_rem_ne with ⟨c2, hc2_min⟩
  have hc2_mem_rem := listArgMin_mem _ hc2_min
  rw [List.mem_filter, Bool.and_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at hc2_mem_rem
  rcases hc2_mem_rem with ⟨hc2_mem, ⟨hc2_ne0, hc2_nea⟩, hc2_neb⟩
  have hc2_le : ∀ x ∈ S2, x ≠ zeroPoint n → x ≠ a1 → x ≠ b2 → wt c2 ≤ wt x := by
    intro x hx hx0 hxa hxb
    have hmem : x ∈ S2_rem := by rw [List.mem_filter]; simp [hx, hx0, hxa, hxb]
    exact listArgMin_le _ hc2_min x hmem
  let π := permOfKey (key3 a1 b2 c2)
  let S' := S2.map (permPoint π)
  let a' := permPoint π a1
  let b' := permPoint π b2
  let c' := permPoint π c2
  let d := wt a1
  let p := ((List.finRange n).filter (fun i => a1 i && b2 i)).length
  let q := ((List.finRange n).filter (fun i => !a1 i && b2 i)).length
  let r0 := ((List.finRange n).filter (fun i => a1 i && b2 i && c2 i)).length
  let r1 := ((List.finRange n).filter (fun i => a1 i && !b2 i && c2 i)).length
  let r2 := ((List.finRange n).filter (fun i => !a1 i && b2 i && c2 i)).length
  let r3 := ((List.finRange n).filter (fun i => !a1 i && !b2 i && c2 i)).length
  have hfc := filter_counts_key3 a1 b2 c2
  rcases hfc with ⟨_, _, _, _, _, _, _, hr0, hp, hr1, hr2, hq, hr3, hwb_eq, hdab_eq, hwc_eq⟩
  have hpm := perm_masks_eq a1 b2 c2
  rcases hpm with ⟨hma, hmb, hmc⟩
  have hS'_action : ∃ t : Point n, S' = S.map (fun x => permPoint π (xorPoint t x)) := by
    by_cases h : wt b0 ≤ dist a1 b0
    · refine ⟨u, ?_⟩
      simp [S', S2, S1, h, List.map_map]
    · refine ⟨v, ?_⟩
      have hx : ∀ x : Point n, xorPoint a1 (xorPoint u x) = xorPoint v x := by
        intro x
        funext i
        simp only [a1, xorPoint]
        cases u i <;> cases v i <;> cases x i <;> rfl
      simp [S', S2, S1, h, List.map_map, hx]
  have hS' : IsAcute S' := isAcute_map_perm π hS2
  have hS'_len : S'.length = S.length := by simp [S', hS2_len]
  have hz' : zeroPoint n ∈ S' := by
    refine List.mem_map.mpr ⟨zeroPoint n, hz2, rfl⟩
  have ha'_mem : a' ∈ S' := List.mem_map.mpr ⟨a1, ha2, rfl⟩
  have hb'_mem : b' ∈ S' := List.mem_map.mpr ⟨b2, hb2_mem, rfl⟩
  have hc'_mem : c' ∈ S' := List.mem_map.mpr ⟨c2, hc2_mem, rfl⟩
  have hS'_len4 : 4 ≤ S'.length := by omega
  have ha'_ne0 : a' ≠ zeroPoint n := fun h => ha1_ne0 (permPoint_inj π h)
  have hb'_ne0 : b' ≠ zeroPoint n := fun h => hb2_ne0 (permPoint_inj π h)
  have hc'_ne0 : c' ≠ zeroPoint n := fun h => hc2_ne0 (permPoint_inj π h)
  have ha'_neb : a' ≠ b' := fun h => hb2_nea.symm (permPoint_inj π h)
  have ha'_nec : a' ≠ c' := fun h => hc2_nea.symm (permPoint_inj π h)
  have hb'_nec : b' ≠ c' := fun h => hc2_neb.symm (permPoint_inj π h)
  have hS'_dist : ∀ x ∈ S', ∀ y ∈ S', x ≠ y → d ≤ dist x y := by
    intro x hx y hy hxy
    rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
    rcases List.mem_map.mp hy with ⟨y0, hy0, rfl⟩
    rw [dist_permPoint]
    exact hS2_dist x0 hx0 y0 hy0 (fun h => hxy (congrArg (permPoint π) h))
  have hd_ge2 : 2 ≤ d := by
    have h2c := exists_two_diff_coords_of_isAcute hS2 (by omega : 3 ≤ S2.length) ha2 hz2 ha1_ne0
    rcases h2c with ⟨i, j, hij, hai, haj⟩
    have hi_mem : i ∈ (List.finRange n).filter a1 := by
      rw [List.mem_filter]
      refine ⟨List.mem_finRange i, ?_⟩
      cases ha_i : a1 i with
      | true => rfl
      | false => exfalso; apply hai; simpa [zeroPoint] using ha_i
    have hj_mem : j ∈ (List.finRange n).filter a1 := by
      rw [List.mem_filter]
      refine ⟨List.mem_finRange j, ?_⟩
      cases ha_j : a1 j with
      | true => rfl
      | false => exfalso; apply haj; simpa [zeroPoint] using ha_j
    have hsub := length_le_of_nodup_subset [i, j] ((List.finRange n).filter a1)
      (by simp [hij]) (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hi_mem
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hj_mem
          · cases hx)
    simpa [d, wt] using hsub
  have ha_ne1 : a1 ≠ allOnes n := fun h => by
    have hle := no_allOnes_with_zero hS2 hz2 (h ▸ ha2)
    omega
  have hb_ne1 : b2 ≠ allOnes n := fun h => by
    have hle := no_allOnes_with_zero hS2 hz2 (h ▸ hb2_mem)
    omega
  have hc_ne1 : c2 ≠ allOnes n := fun h => by
    have hle := no_allOnes_with_zero hS2 hz2 (h ▸ hc2_mem)
    omega
  have hd_lt_n : d < n := wt_lt_of_ne_allOnes ha_ne1
  have hwb_lt_n : p + q < n := by
    rw [← hwb_eq]
    exact wt_lt_of_ne_allOnes hb_ne1
  have hwc_lt_n : r0 + r1 + r2 + r3 < n := by
    rw [← hwc_eq]
    exact wt_lt_of_ne_allOnes hc_ne1
  have hp_ge1 : 1 ≤ p := by
    rcases intersecting_of_zero_mem hS2 hz2 ha2 hb2_mem ha1_ne0 hb2_ne0 hb2_nea.symm with
      ⟨i, hai, hbi⟩
    have hmem : i ∈ (List.finRange n).filter (fun j => a1 j && b2 j) :=
      List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hai, hbi]⟩
    exact List.length_pos_of_mem hmem
  have hq_ge1 : 1 ≤ q := by
    rcases antichain_of_zero_mem hS2 hz2 hb2_mem ha2 hb2_ne0 ha1_ne0 hb2_nea with
      ⟨i, hbi, hai⟩
    have hmem : i ∈ (List.finRange n).filter (fun j => !a1 j && b2 j) :=
      List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hai, hbi]⟩
    exact List.length_pos_of_mem hmem
  have hp_half : p ≤ d / 2 := by omega
  have hwb_ge_d : d ≤ p + q := by
    rw [← hwb_eq, ← dist_zero_right b2]
    exact hS2_dist b2 hb2_mem (zeroPoint n) hz2 hb2_ne0
  have hdab_ge_d : d ≤ d - p + q := by
    rw [← hdab_eq]
    exact hS2_dist a1 ha2 b2 hb2_mem hb2_nea.symm
  have hwc_ge_wb : p + q ≤ r0 + r1 + r2 + r3 := by
    rw [← hwb_eq, ← hwc_eq]
    have hm := hb2_min c2 hc2_mem hc2_ne0 hc2_nea
    exact Nat.le_trans hm (Nat.min_le_left _ _)
  have ha_of : ofMask n (aMask d) = a' := by rw [← hma, ofMask_toMask]
  have hb_of : ofMask n (bMask d p q) = b' := by rw [← hmb, ofMask_toMask]
  have hc_of : ofMask n (cMask d p q r0 r1 r2 r3) = c' := by rw [← hmc, ofMask_toMask]
  have hc_ne0_m : cMask d p q r0 r1 r2 r3 ≠ 0 := fun h => by
    apply hc'_ne0
    rw [← hc_of, h]
    funext i; simp [ofMask, zeroPoint]
  have hc_nea_m : cMask d p q r0 r1 r2 r3 ≠ aMask d := fun h => by
    apply ha'_nec
    rw [← ha_of, ← hc_of, h]
  have hc_neb_m : cMask d p q r0 r1 r2 r3 ≠ bMask d p q := fun h => by
    apply hb'_nec
    rw [← hb_of, ← hc_of, h]
  have hS'_dist2 : ∀ u ∈ S', ∀ v ∈ S', u ≠ v → 2 ≤ dist u v := fun u hu v hv huv =>
    Nat.le_trans hd_ge2 (hS'_dist u hu v hv huv)
  have ha30_ac : acute3Zero (aMask d) (cMask d p q r0 r1 r2 r3) = true := by
    rw [← hma, ← hmc]
    exact acute3Zero_of_acute_list hS' hz' hS'_dist2 ha'_mem hc'_mem ha'_ne0 hc'_ne0 ha'_nec
  have ha30_bc : acute3Zero (bMask d p q) (cMask d p q r0 r1 r2 r3) = true := by
    rw [← hmb, ← hmc]
    exact acute3Zero_of_acute_list hS' hz' hS'_dist2 hb'_mem hc'_mem hb'_ne0 hc'_ne0 hb'_nec
  have ha3m_abc : acute3Mask (aMask d) (bMask d p q) (cMask d p q r0 r1 r2 r3) = true := by
    rw [← hma, ← hmb, ← hmc]
    exact acute3Mask_of_acute_list hS' ha'_mem hb'_mem hc'_mem ha'_neb hb'_nec ha'_nec
  have hpop_ca : p + q ≤ popcnt n (cMask d p q r0 r1 r2 r3 ^^^ aMask d) := by
    rw [← hma, ← hmc, popcnt_xor_toMask]
    have hda : dist c' a' = dist a1 c2 := by
      rw [dist_comm]; exact dist_permPoint π a1 c2
    rw [hda, ← hwb_eq]
    exact Nat.le_trans (hb2_min c2 hc2_mem hc2_ne0 hc2_nea) (Nat.min_le_right _ _)
  have hpop_cb : d ≤ popcnt n (cMask d p q r0 r1 r2 r3 ^^^ bMask d p q) := by
    rw [← hmb, ← hmc, popcnt_xor_toMask]
    exact hS'_dist c' hc'_mem b' hb'_mem hb'_nec.symm
  refine ⟨d, p, q, r0, r1, r2, r3,
    hd_ge2, hd_lt_n, hp_ge1, hp_half, hq_ge1, hq,
    hwb_ge_d, hdab_ge_d, hwb_lt_n,
    hr0, hr1, hr2, hr3, hwc_ge_wb, hwc_lt_n,
    hc_ne0_m, hc_nea_m, hc_neb_m,
    ha30_ac, ha30_bc, ha3m_abc, hpop_ca, hpop_cb,
    S', hS', hS'_len, (by rcases hS'_action with ⟨t, ht⟩; exact ⟨t, π, ht⟩), hz', ha_of ▸ ha'_mem, hb_of ▸ hb'_mem, hc_of ▸ hc'_mem, hS'_dist, ?_, ?_⟩
  · intro x hx hx0 hxa hxb hxc
    rw [ha_of] at hxa
    rw [hb_of] at hxb
    rw [hc_of] at hxc
    rcases List.mem_map.mp hx with ⟨x0, hx0_mem, rfl⟩
    have hx0_ne0 : x0 ≠ zeroPoint n := fun h => hx0 (by subst h; rfl)
    have hx0_nea : x0 ≠ a1 := fun h => hxa (by subst h; rfl)
    have hx0_neb : x0 ≠ b2 := fun h => hxb (by subst h; rfl)
    have hx0_nec : x0 ≠ c2 := fun h => hxc (by subst h; rfl)
    have hx0_ne1 : x0 ≠ allOnes n := fun h => by
      have hle := no_allOnes_with_zero hS2 hz2 (h ▸ hx0_mem)
      omega
    have hx_ne1_m : toMask (permPoint π x0) ≠ (1 <<< n) - 1 := fun h => by
      apply hx0_ne1
      have hm1 : toMask (permPoint π x0) = toMask (allOnes n) := h.trans (toMask_allOnes n).symm
      have hm2 := congrArg (ofMask n) hm1
      rw [ofMask_toMask, ofMask_toMask] at hm2
      change permPoint π x0 = permPoint π (allOnes n) at hm2
      exact permPoint_inj π hm2
    have hxm0 : toMask (permPoint π x0) ≠ 0 := fun h => by
      apply hx0
      have hm1 := congrArg (ofMask n) h
      rw [ofMask_toMask] at hm1
      rw [hm1]; funext i; simp [ofMask, zeroPoint]
    have hxma : toMask (permPoint π x0) ≠ aMask d := fun h => by
      apply hxa; rw [← hma] at h
      have hm := congrArg (ofMask n) h
      rwa [ofMask_toMask, ofMask_toMask] at hm
    have hxmb : toMask (permPoint π x0) ≠ bMask d p q := fun h => by
      apply hxb; rw [← hmb] at h
      have hm := congrArg (ofMask n) h
      rwa [ofMask_toMask, ofMask_toMask] at hm
    have hxmc : toMask (permPoint π x0) ≠ cMask d p q r0 r1 r2 r3 := fun h => by
      apply hxc; rw [← hmc] at h
      have hm := congrArg (ofMask n) h
      rwa [ofMask_toMask, ofMask_toMask] at hm
    have hpop_x : r0 + r1 + r2 + r3 ≤ popcnt n (toMask (permPoint π x0)) := by
      rw [popcnt_toMask, wt_permPoint, ← hwc_eq]
      exact hc2_le x0 hx0_mem hx0_ne0 hx0_nea hx0_neb
    have hpop_xa : p + q ≤ popcnt n (toMask (permPoint π x0) ^^^ aMask d) := by
      rw [← hma, popcnt_xor_toMask, dist_permPoint, dist_comm, ← hwb_eq]
      exact Nat.le_trans (hb2_min x0 hx0_mem hx0_ne0 hx0_nea) (Nat.min_le_right _ _)
    have hpop_xb : d ≤ popcnt n (toMask (permPoint π x0) ^^^ bMask d p q) := by
      rw [← hmb, popcnt_xor_toMask]
      exact hS'_dist (permPoint π x0) hx b' hb'_mem hxb
    have hpop_xc : d ≤ popcnt n (toMask (permPoint π x0) ^^^ cMask d p q r0 r1 r2 r3) := by
      rw [← hmc, popcnt_xor_toMask]
      exact hS'_dist (permPoint π x0) hx c' hc'_mem hxc
    unfold rootPred
    dsimp only
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hxm0, hxma⟩, hxmb⟩, hxmc⟩, hx_ne1_m⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hpop_x⟩, hpop_xa⟩, hpop_xb⟩, hpop_xc⟩
    · rw [← hma]; exact acute3Zero_of_acute_list hS' hz' hS'_dist2 ha'_mem hx ha'_ne0 hx0 hxa.symm
    · rw [← hmb]; exact acute3Zero_of_acute_list hS' hz' hS'_dist2 hb'_mem hx hb'_ne0 hx0 hxb.symm
    · rw [← hmc]; exact acute3Zero_of_acute_list hS' hz' hS'_dist2 hc'_mem hx hc'_ne0 hx0 hxc.symm
    · rw [← hma, ← hmb]; exact acute3Mask_of_acute_list hS' ha'_mem hb'_mem hx ha'_neb hxb.symm hxa.symm
    · rw [← hma, ← hmc]; exact acute3Mask_of_acute_list hS' ha'_mem hc'_mem hx ha'_nec hxc.symm hxa.symm
    · rw [← hmb, ← hmc]; exact acute3Mask_of_acute_list hS' hb'_mem hc'_mem hx hb'_nec hxc.symm hxb.symm
  · intro x y hx hy hxy hx0 hxa hxb hxc hy0 hya hyb hyc
    rw [ha_of] at hxa hya
    rw [hb_of] at hxb hyb
    rw [hc_of] at hxc hyc
    have hm_ne : toMask x ≠ toMask y := fun h => hxy (by
      have hm := congrArg (ofMask n) h
      rwa [ofMask_toMask, ofMask_toMask] at hm)
    unfold compat
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨hm_ne, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact acute3Zero_of_acute_list hS' hz' hS'_dist2 hx hy hx0 hy0 hxy
    · rw [← hma]; exact acute3Mask_of_acute_list hS' ha'_mem hx hy hxa.symm hxy hya.symm
    · rw [← hmb]; exact acute3Mask_of_acute_list hS' hb'_mem hx hy hxb.symm hxy hyb.symm
    · rw [← hmc]; exact acute3Mask_of_acute_list hS' hc'_mem hx hy hxc.symm hxy hyc.symm
    · rw [popcnt_xor_toMask]
      exact hS'_dist x hx y hy hxy

/-- Canonical-root reduction retaining the original API. -/
theorem exists_canonical_root {n : Nat} {S : List (Point n)}
    (hS : IsAcute S) (hlen : 4 ≤ S.length) :
    ∃ d p q r0 r1 r2 r3 : Nat,
      2 ≤ d ∧ d < n ∧ 1 ≤ p ∧ p ≤ d / 2 ∧ 1 ≤ q ∧ q ≤ n - d ∧
      d ≤ p + q ∧ d ≤ d - p + q ∧ p + q < n ∧
      r0 ≤ p ∧ r1 ≤ d - p ∧ r2 ≤ q ∧ r3 ≤ n - d - q ∧
      p + q ≤ r0 + r1 + r2 + r3 ∧ r0 + r1 + r2 + r3 < n ∧
      cMask d p q r0 r1 r2 r3 ≠ 0 ∧
      cMask d p q r0 r1 r2 r3 ≠ aMask d ∧
      cMask d p q r0 r1 r2 r3 ≠ bMask d p q ∧
      acute3Zero (aMask d) (cMask d p q r0 r1 r2 r3) = true ∧
      acute3Zero (bMask d p q) (cMask d p q r0 r1 r2 r3) = true ∧
      acute3Mask (aMask d) (bMask d p q) (cMask d p q r0 r1 r2 r3) = true ∧
      p + q ≤ popcnt n (cMask d p q r0 r1 r2 r3 ^^^ aMask d) ∧
      d ≤ popcnt n (cMask d p q r0 r1 r2 r3 ^^^ bMask d p q) ∧
      ∃ S' : List (Point n), IsAcute S' ∧ S'.length = S.length ∧
        zeroPoint n ∈ S' ∧
        ofMask n (aMask d) ∈ S' ∧
        ofMask n (bMask d p q) ∈ S' ∧
        ofMask n (cMask d p q r0 r1 r2 r3) ∈ S' ∧
        (∀ x ∈ S', ∀ y ∈ S', x ≠ y → d ≤ dist x y) ∧
        (∀ x ∈ S',
          x ≠ zeroPoint n →
          x ≠ ofMask n (aMask d) →
          x ≠ ofMask n (bMask d p q) →
          x ≠ ofMask n (cMask d p q r0 r1 r2 r3) →
          rootPred n d p q r0 r1 r2 r3 (toMask x) = true) ∧
        (∀ x y : Point n, x ∈ S' → y ∈ S' → x ≠ y →
          x ≠ zeroPoint n → x ≠ ofMask n (aMask d) →
          x ≠ ofMask n (bMask d p q) → x ≠ ofMask n (cMask d p q r0 r1 r2 r3) →
          y ≠ zeroPoint n → y ≠ ofMask n (aMask d) →
          y ≠ ofMask n (bMask d p q) → y ≠ ofMask n (cMask d p q r0 r1 r2 r3) →
          compat n d (aMask d) (bMask d p q) (cMask d p q r0 r1 r2 r3) (toMask x) (toMask y) = true) := by
  rcases exists_canonical_root_with_symmetry hS hlen with
    ⟨d, p, q, r0, r1, r2, r3,
      hd2, hdn, hp1, hphalf, hq1, hqnd, hwb_d, hdab_d, hwb_n,
      hr0, hr1, hr2, hr3, hwc_wb, hwc_n,
      hc_ne0, hc_nea, hc_neb, ha30_ac, ha30_bc, ha3m_abc, hpop_ca, hpop_cb,
      S', hS', hS'_len, _, hz', ha', hb', hc', hdist, hpred, hcompat⟩
  exact ⟨d, p, q, r0, r1, r2, r3,
      hd2, hdn, hp1, hphalf, hq1, hqnd, hwb_d, hdab_d, hwb_n,
      hr0, hr1, hr2, hr3, hwc_wb, hwc_n,
      hc_ne0, hc_nea, hc_neb, ha30_ac, ha30_bc, ha3m_abc, hpop_ca, hpop_cb,
      S', hS', hS'_len, hz', ha', hb', hc', hdist, hpred, hcompat⟩

end CanonicalRootReduction

section CertificateSoundness

private theorem allMaskTree_spec :
    ∀ k acc : Nat,
      (allMaskTree k acc).SizeWF ∧
      (allMaskTree k acc).toList.length = 2 ^ k ∧
      ∀ x, x ∈ (allMaskTree k acc).toList ↔ acc ≤ x ∧ x < acc + 2 ^ k
  | 0, acc => by
    refine ⟨trivial, rfl, fun x => ?_⟩
    simp only [allMaskTree, BTree.toList, List.mem_singleton, Nat.pow_zero]
    omega
  | k + 1, acc => by
    have hshift : (1 <<< k) = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    have ihl := allMaskTree_spec k acc
    have ihr := allMaskTree_spec k (acc + (1 <<< k))
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    simp only [allMaskTree, BTree.SizeWF, BTree.toList, List.length_append, List.mem_append]
    refine ⟨⟨ihl.1, ihr.1, by rw [ihl.2.1, hshift]⟩, by rw [ihl.2.1, ihr.2.1, hpow], fun x => ?_⟩
    rw [ihl.2.2, ihr.2.2, hshift, hpow]
    omega

private theorem filterTreeCount_spec (p : Nat → Bool) :
    ∀ t : BTree Nat,
      (filterTreeCount p t).2.SizeWF ∧
      (filterTreeCount p t).2.toList = t.toList.filter p ∧
      (filterTreeCount p t).1 = (filterTreeCount p t).2.toList.length
  | .empty => by
    simp [filterTreeCount, BTree.SizeWF, BTree.toList]
  | .leaf x => by
    simp only [filterTreeCount, BTree.toList, List.filter_cons, List.filter_nil]
    cases hp : p x <;> simp [BTree.SizeWF, BTree.toList]
  | .node _ l r => by
    have ihl := filterTreeCount_spec p l
    have ihr := filterTreeCount_spec p r
    simp only [filterTreeCount, BTree.toList, List.filter_append]
    rcases ihl with ⟨hwf_l, hlist_l, hcnt_l⟩
    rcases ihr with ⟨hwf_r, hlist_r, hcnt_r⟩
    cases hl : (filterTreeCount p l).2 <;> rw [hl] at hwf_l hlist_l hcnt_l
    · simp only [BTree.toList] at hlist_l hcnt_l
      rw [← hlist_l, List.nil_append, ← hlist_r]
      exact ⟨hwf_r, rfl, hcnt_r⟩
    all_goals
      cases hr : (filterTreeCount p r).2 <;> rw [hr] at hwf_r hlist_r hcnt_r
      · simp only [BTree.toList] at hlist_r hcnt_r
        rw [← hlist_r, List.append_nil, ← hlist_l]
        exact ⟨hwf_l, rfl, hcnt_l⟩
      all_goals
        rw [← hlist_l, ← hlist_r]
        refine ⟨⟨hwf_l, hwf_r, hcnt_l⟩, rfl, ?_⟩
        rw [hcnt_l, hcnt_r]
        simp only [BTree.toList, List.length_append]

private theorem treeGet_eq_getElem {α : Type} (dflt : α) :
    ∀ (t : BTree α), t.SizeWF → ∀ (i : Nat) (hi : i < t.toList.length),
      treeGet dflt t i = t.toList[i]'hi
  | .empty, _, i, hi => by simp [BTree.toList] at hi
  | .leaf x, _, i, hi => by
    simp only [BTree.toList, List.length_singleton] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  | .node ll l r, ⟨hwf_l, hwf_r, hll⟩, i, hi => by
    simp only [treeGet, BTree.toList, List.length_append] at hi ⊢
    by_cases hilt : i < ll
    · simp only [hilt, ↓reduceIte]
      have hil : i < l.toList.length := by omega
      rw [treeGet_eq_getElem dflt l hwf_l i hil, List.getElem_append_left hil]
    · simp only [hilt, ↓reduceIte]
      have hir : i - ll < r.toList.length := by omega
      rw [treeGet_eq_getElem dflt r hwf_r (i - ll) hir]
      have hge : l.toList.length ≤ i := by omega
      rw [List.getElem_append_right hge]
      simp [hll]

private theorem testBit_adjAgainstTree (n d a b c pi i : Nat) :
    ∀ (t : BTree Nat), t.SizeWF → ∀ (base j : Nat),
      (adjAgainstTree n d a b c pi i base t).testBit j = true ↔
        base ≤ j ∧ j < base + t.toList.length ∧ j ≠ i ∧
          compat n d a b c pi (treeGet 0 t (j - base)) = true
  | .empty, _, base, j => by
    simp only [adjAgainstTree, Nat.zero_testBit, BTree.toList, List.length_nil, Nat.add_zero]
    constructor
    · intro h; cases h
    · omega
  | .leaf pj, _, base, j => by
    simp only [adjAgainstTree, BTree.toList, List.length_singleton, treeGet]
    by_cases hjb : j = base
    · subst hjb
      constructor
      · intro h
        by_cases hcond : (j != i && compat n d a b c pi pj) = true
        · simp only [Bool.and_eq_true, bne_iff_ne] at hcond
          exact ⟨Nat.le_refl _, by omega, hcond.1, hcond.2⟩
        · simp [hcond] at h
      · rintro ⟨_, _, hji, hcomp⟩
        have hcond : (j != i && compat n d a b c pi pj) = true := by
          simp [hji, hcomp]
        simp [hcond, Nat.shiftLeft_eq]
    · constructor
      · intro h
        by_cases hcond : (base != i && compat n d a b c pi pj) = true
        · simp only [hcond, ↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at h
          rw [decide_eq_true_eq] at h
          exact absurd h.symm hjb
        · simp [hcond] at h
      · intro h
        omega
  | .node ll l r, ⟨hwf_l, hwf_r, hll⟩, base, j => by
    simp only [adjAgainstTree, Nat.testBit_or, Bool.or_eq_true, BTree.toList, List.length_append, treeGet]
    rw [testBit_adjAgainstTree n d a b c pi i l hwf_l base j,
        testBit_adjAgainstTree n d a b c pi i r hwf_r (base + ll) j]
    constructor
    · rintro (⟨h1, h2, hne, hc⟩ | ⟨h1, h2, hne, hc⟩)
      · have hlt : j - base < ll := by omega
        exact ⟨h1, by omega, hne, by simp [hlt, hc]⟩
      · have hnlt : ¬ (j - base < ll) := by omega
        have hsub : j - base - ll = j - (base + ll) := by omega
        exact ⟨by omega, by omega, hne, by simp [hnlt, hsub, hc]⟩
    · rintro ⟨h1, h2, hne, hc⟩
      by_cases hlt : j - base < ll
      · simp only [hlt, ↓reduceIte] at hc
        exact Or.inl ⟨h1, by omega, hne, hc⟩
      · simp only [hlt, ↓reduceIte] at hc
        have hsub : j - base - ll = j - (base + ll) := by omega
        rw [hsub] at hc
        exact Or.inr ⟨by omega, by omega, hne, hc⟩

private theorem buildPaTree_toList_length (n d a b c : Nat) (fullPts : BTree Nat) :
    ∀ (t : BTree Nat) (base : Nat),
      (buildPaTree n d a b c fullPts base t).toList.length = t.toList.length
  | .empty, _ => rfl
  | .leaf _, _ => rfl
  | .node ll l r, base => by
    simp only [buildPaTree, BTree.toList, List.length_append]
    rw [buildPaTree_toList_length n d a b c fullPts l base,
      buildPaTree_toList_length n d a b c fullPts r (base + ll)]

private theorem buildPaTree_spec (n d a b c : Nat) (fullPts : BTree Nat) :
    ∀ (t : BTree Nat) (base : Nat), t.SizeWF →
      (buildPaTree n d a b c fullPts base t).SizeWF ∧
      ∀ (i : Nat) (hi : i < t.toList.length),
        (buildPaTree n d a b c fullPts base t).toList[i]'(by
          rw [buildPaTree_toList_length]; exact hi) =
          (t.toList[i]'hi, adjAgainstTree n d a b c (t.toList[i]'hi) (base + i) 0 fullPts)
  | .empty, _, _ => ⟨trivial, fun _ hi => by simp [BTree.toList] at hi⟩
  | .leaf pi, base, _ => by
    refine ⟨trivial, fun i hi => ?_⟩
    simp only [BTree.toList, List.length_singleton] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp [buildPaTree, BTree.toList]
  | .node ll l r, base, ⟨hwf_l, hwf_r, hll⟩ => by
    have ihl := buildPaTree_spec n d a b c fullPts l base hwf_l
    have ihr := buildPaTree_spec n d a b c fullPts r (base + ll) hwf_r
    have hlen_l := buildPaTree_toList_length n d a b c fullPts l base
    refine ⟨⟨ihl.1, ihr.1, by rw [hlen_l, hll]⟩, fun i hi => ?_⟩
    simp only [buildPaTree, BTree.toList, List.length_append] at hi ⊢
    by_cases hil : i < l.toList.length
    · have hil' : i < (buildPaTree n d a b c fullPts base l).toList.length := by omega
      rw [List.getElem_append_left hil', List.getElem_append_left hil]
      exact ihl.2 i hil
    · have hge : l.toList.length ≤ i := by omega
      have hge' : (buildPaTree n d a b c fullPts base l).toList.length ≤ i := by omega
      have hir : i - l.toList.length < r.toList.length := by omega
      rw [List.getElem_append_right hge', List.getElem_append_right hge]
      have hsub : i - (buildPaTree n d a b c fullPts base l).toList.length = i - l.toList.length := by
        omega
      simp only [hsub]
      rw [ihr.2 (i - l.toList.length) hir]
      have hadd : base + ll + (i - l.toList.length) = base + i := by omega
      rw [hadd]

private theorem treeGet_buildPaTree (n d a b c : Nat) (fullPts : BTree Nat)
    (hwf : fullPts.SizeWF) (i : Nat) (hi : i < fullPts.toList.length) :
    let pa := buildPaTree n d a b c fullPts 0 fullPts
    pa.SizeWF ∧
    (treeGet (0, 0) pa i).1 = treeGet 0 fullPts i ∧
    (treeGet (0, 0) pa i).2 = adjAgainstTree n d a b c (treeGet 0 fullPts i) i 0 fullPts := by
  have hsp := buildPaTree_spec n d a b c fullPts fullPts 0 hwf
  have hpa_len : (buildPaTree n d a b c fullPts 0 fullPts).toList.length = fullPts.toList.length :=
    buildPaTree_toList_length n d a b c fullPts fullPts 0
  have hi' : i < (buildPaTree n d a b c fullPts 0 fullPts).toList.length := by omega
  have hget_pa := treeGet_eq_getElem (0, 0) (buildPaTree n d a b c fullPts 0 fullPts) hsp.1 i hi'
  have hget_pts := treeGet_eq_getElem 0 fullPts hwf i hi
  have heq := hsp.2 i hi
  rw [Nat.zero_add] at heq
  rw [← hget_pa, ← hget_pts] at heq
  exact ⟨hsp.1, congrArg Prod.fst heq, congrArg Prod.snd heq⟩

private theorem adj_testBit_iff_compat (n d a b c : Nat) (ptsTree : BTree Nat) (hwf : ptsTree.SizeWF)
    {i j : Nat} (hi : i < ptsTree.toList.length) (hj : j < ptsTree.toList.length) :
    ((treeGet (0, 0) (buildPaTree n d a b c ptsTree 0 ptsTree) i).2).testBit j = true ↔
      j ≠ i ∧ compat n d a b c (treeGet 0 ptsTree i) (treeGet 0 ptsTree j) = true := by
  have hpa := treeGet_buildPaTree n d a b c ptsTree hwf i hi
  dsimp only at hpa
  rw [hpa.2.2, testBit_adjAgainstTree n d a b c (treeGet 0 ptsTree i) i ptsTree hwf 0 j]
  simp only [Nat.sub_zero]
  exact ⟨fun ⟨_, _, hne, hc⟩ => ⟨hne, hc⟩, fun ⟨hne, hc⟩ => ⟨Nat.zero_le _, by omega, hne, hc⟩⟩

private theorem acuteAll_eq_true (pt : Nat) :
    ∀ (chosen : List Nat) (q : Nat),
      acuteAll pt chosen q = true ↔ ∀ ch ∈ chosen, acute3Mask ch pt q = true
  | [], _ => by simp [acuteAll]
  | c :: cs, q => by
    simp only [acuteAll, Bool.and_eq_true, List.mem_cons]
    rw [acuteAll_eq_true pt cs q]
    exact ⟨fun ⟨hc, hcs⟩ ch hm => by rcases hm with rfl | hm; exact hc; exact hcs ch hm,
           fun h => ⟨h c (Or.inl rfl), fun ch hm => h ch (Or.inr hm)⟩⟩

private theorem checkNoAcute_sound (pa : BTree (Nat × Nat)) (chosen : List Nat) (ptU : Nat) :
    ∀ f b j : Nat, checkNoAcute pa chosen ptU f b j = true →
      ∀ t < f, b.testBit t = true → acuteAll ptU chosen (treeGet (0, 0) pa (j + t)).1 = false
  | 0, _, _, _, t, ht, _ => by omega
  | f + 1, b, j, h, t, ht, hbt => by
    cases b with
    | zero =>
      rw [Nat.zero_testBit] at hbt
      cases hbt
    | succ b' =>
      simp only [checkNoAcute] at h
      rw [testBit_zero_eq_mod2] at h
      cases t with
      | zero =>
        rw [hbt] at h
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases ha : acuteAll ptU chosen (treeGet (0, 0) pa j).1 = true
        · rw [ha] at h; cases h
        · exact Bool.eq_false_iff.mpr ha
      | succ t' =>
        have hbt' : ((b' + 1) >>> 1).testBit t' = true := by
          rw [Nat.testBit_shiftRight, Nat.add_comm 1 t']
          exact hbt
        have hsub : checkNoAcute pa chosen ptU f ((b' + 1) >>> 1) (j + 1) = true := by
          by_cases hb0 : (b' + 1).testBit 0 = true
          · rw [hb0] at h
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · cases h
            · exact h
          · have hbf : (b' + 1).testBit 0 = false := Bool.eq_false_iff.mpr hb0
            rw [hbf] at h
            simp only [Bool.not_false, ↓reduceIte] at h
            exact h
        have ih := checkNoAcute_sound pa chosen ptU f ((b' + 1) >>> 1) (j + 1) hsub t' (by omega) hbt'
        simpa [Nat.add_assoc, Nat.add_comm 1 t'] using ih

private theorem checkIndep_sound (pa : BTree (Nat × Nat)) (chosen : List Nat) (m col : Nat) :
    ∀ f i u : Nat, checkIndep pa chosen m col f i u = true →
      ∀ t < f, u.testBit t = true →
        let (ptU, adjU) := treeGet (0, 0) pa (i + t)
        ∀ j < m, adjU.testBit j = true → col.testBit j = true →
          acuteAll ptU chosen (treeGet (0, 0) pa j).1 = false
  | 0, _, _, _, t, ht, _ => by omega
  | f + 1, i, u, h, t, ht, hut => by
    cases u with
    | zero =>
      rw [Nat.zero_testBit] at hut
      cases hut
    | succ u' =>
      simp only [checkIndep] at h
      rw [testBit_zero_eq_mod2] at h
      cases t with
      | zero =>
        rw [hut] at h
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        dsimp only [Nat.add_zero]
        intro j hjm hadj hcol
        have hbad_bit : ((treeGet (0, 0) pa i).2 &&& col).testBit j = true := by
          rw [Nat.testBit_and, hadj, hcol]; rfl
        have hbad_ne0 : ((treeGet (0, 0) pa i).2 &&& col) ≠ 0 := fun hz => by
          rw [hz, Nat.zero_testBit] at hbad_bit; cases hbad_bit
        have hbeq0 : (((treeGet (0, 0) pa i).2 &&& col) == 0) = false := beq_false_of_ne hbad_ne0
        rw [hbeq0] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases chosen with
        | nil => simp at h
        | cons ch chs =>
          simp only [Bool.and_eq_true] at h
          have hna := checkNoAcute_sound pa (ch :: chs) (treeGet (0, 0) pa i).1 m
            ((treeGet (0, 0) pa i).2 &&& col) 0 h.1 j hjm hbad_bit
          simpa using hna
      | succ t' =>
        have hut' : ((u' + 1) >>> 1).testBit t' = true := by
          rw [Nat.testBit_shiftRight, Nat.add_comm 1 t']
          exact hut
        have hsub : checkIndep pa chosen m col f (i + 1) ((u' + 1) >>> 1) = true := by
          by_cases hu0 : (u' + 1).testBit 0 = true
          · rw [hu0] at h
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · exact h
            · cases chosen
              · cases h
              · simp only [Bool.and_eq_true] at h
                exact h.2
          · have huf : (u' + 1).testBit 0 = false := Bool.eq_false_iff.mpr hu0
            rw [huf] at h
            simp only [Bool.not_false, ↓reduceIte] at h
            exact h
        have ih := checkIndep_sound pa chosen m col f (i + 1) ((u' + 1) >>> 1) hsub t' (by omega) hut'
        simpa [Nat.add_assoc, Nat.add_comm 1 t'] using ih

private theorem degRem_ge (pa : BTree (Nat × Nat)) (chosen : List Nat) (ptU : Nat) :
    ∀ (f j b : Nat) (L : List Nat),
      L.Nodup →
      (∀ k ∈ L, j ≤ k ∧ k < j + f ∧ b.testBit (k - j) = true ∧
        acuteAll ptU chosen (treeGet (0, 0) pa k).1 = true) →
      L.length ≤ degRem pa chosen ptU f j b
  | 0, j, b, L, _, hL => by
    cases L with
    | nil => exact Nat.zero_le _
    | cons k _ =>
      have hk := hL k (.head _)
      omega
  | f + 1, j, 0, L, _, hL => by
    cases L with
    | nil => exact Nat.zero_le _
    | cons k _ =>
      have hk := hL k (.head _)
      rw [Nat.zero_testBit] at hk
      cases hk.2.2.1
  | f + 1, j, b + 1, L, hnd, hL => by
    simp only [degRem]
    rw [testBit_zero_eq_mod2]
    by_cases hmem : j ∈ L
    · have hj := hL j hmem
      have hb0 : (b + 1).testBit 0 = true := by simpa using hj.2.2.1
      have ha_j : acuteAll ptU chosen (treeGet (0, 0) pa j).1 = true := hj.2.2.2
      rw [hb0]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ha_j]
      let L' := L.filter (fun k => decide (k ≠ j))
      have hflen := filter_ne_length_succ L (fun _ => true) j hnd hmem rfl
      simp only [Bool.true_and, List.filter_eq_self.mpr (fun _ _ => rfl)] at hflen
      have ih := degRem_ge pa chosen ptU f (j + 1) ((b + 1) >>> 1) L' (nodup_filter_here _ hnd)
        (fun k hk => by
          rw [List.mem_filter, decide_eq_true_eq] at hk
          have hk0 := hL k hk.1
          have hsub : k - j = 1 + (k - (j + 1)) := by omega
          have hbit : ((b + 1) >>> 1).testBit (k - (j + 1)) = true := by
            rw [Nat.testBit_shiftRight, ← hsub]
            exact hk0.2.2.1
          exact ⟨by omega, by omega, hbit, hk0.2.2.2⟩)
      have hlen_eq : L'.length + 1 = L.length := hflen
      omega
    · have ih := degRem_ge pa chosen ptU f (j + 1) ((b + 1) >>> 1) L hnd
        (fun k hk => by
          have hkne : k ≠ j := fun h => hmem (h ▸ hk)
          have hk0 := hL k hk
          have hsub : k - j = 1 + (k - (j + 1)) := by omega
          have hbit : ((b + 1) >>> 1).testBit (k - (j + 1)) = true := by
            rw [Nat.testBit_shiftRight, ← hsub]
            exact hk0.2.2.1
          exact ⟨by omega, by omega, hbit, hk0.2.2.2⟩)
      cases hb0 : (b + 1).testBit 0
      · simp; exact ih
      · simp
        cases acuteAll ptU chosen (treeGet (0, 0) pa j).1 <;> simp <;> omega

private theorem filterRemAdj_lt (pa : BTree (Nat × Nat)) (chosen : List Nat) (ptV totalM : Nat) :
    ∀ (f b j acc : Nat), j + f ≤ totalM → acc < 2 ^ totalM →
      filterRemAdj pa chosen ptV f b j acc < 2 ^ totalM
  | 0, _, _, acc, _, hacc => hacc
  | _ + 1, 0, _, acc, _, hacc => hacc
  | f + 1, b + 1, j, acc, hjf, hacc => by
    simp only [filterRemAdj]
    split
    · exact filterRemAdj_lt pa chosen ptV totalM f ((b + 1) >>> 1) (j + 1) acc (by omega) hacc
    · apply filterRemAdj_lt pa chosen ptV totalM f ((b + 1) >>> 1) (j + 1) _ (by omega)
      split
      · have h1j : (1 <<< j) = 2 ^ j := by rw [Nat.shiftLeft_eq, Nat.one_mul]
        have hpow : 2 ^ j < 2 ^ totalM := Nat.pow_lt_pow_right (by omega) (by omega)
        rw [h1j]
        exact or_lt_pow2 hacc hpow
      · exact hacc

private theorem testBit_filterRemAdj (pa : BTree (Nat × Nat)) (chosen : List Nat) (ptV : Nat) :
    ∀ (f b j acc i : Nat),
      (filterRemAdj pa chosen ptV f b j acc).testBit i = true ↔
        acc.testBit i = true ∨
        (j ≤ i ∧ i < j + f ∧ b.testBit (i - j) = true ∧
          acuteAll ptV chosen (treeGet (0, 0) pa i).1 = true)
  | 0, _, j, acc, i => by
    simp [filterRemAdj]; omega
  | _ + 1, 0, j, acc, i => by
    simp [filterRemAdj, Nat.zero_testBit]
  | f + 1, b + 1, j, acc, i => by
    simp only [filterRemAdj, testBit_zero_eq_mod2]
    by_cases hb0 : (b + 1).testBit 0 = true
    · simp only [hb0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [testBit_filterRemAdj pa chosen ptV f ((b + 1) >>> 1) (j + 1) _ i]
      have h1j : (1 <<< j).testBit i = decide (i = j) := by
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
        by_cases h : j = i <;> simp [h, eq_comm]
      by_cases hij : i = j
      · subst hij
        have hnot : ¬ (i + 1 ≤ i ∧ i < i + 1 + f ∧
            ((b + 1) >>> 1).testBit (i - (i + 1)) = true ∧
            acuteAll ptV chosen (treeGet (0, 0) pa i).1 = true) := by omega
        cases ha : acuteAll ptV chosen (treeGet (0, 0) pa i).1
        · simp [hb0]
        · simp [hb0, Nat.testBit_or, h1j]
      · have hacc' : (if acuteAll ptV chosen (treeGet (0, 0) pa j).1 = true
            then acc ||| (1 <<< j) else acc).testBit i = acc.testBit i := by
          split <;> simp [Nat.testBit_or, h1j, hij]
        rw [hacc']
        by_cases hlt : j ≤ i
        · have hsub : i - j = 1 + (i - (j + 1)) := by omega
          have hbit : ((b + 1) >>> 1).testBit (i - (j + 1)) = (b + 1).testBit (i - j) := by
            rw [Nat.testBit_shiftRight, ← hsub]
          rw [hbit]
          constructor <;> rintro (h | h)
          · exact Or.inl h
          · exact Or.inr ⟨by omega, by omega, h.2.2⟩
          · exact Or.inl h
          · exact Or.inr ⟨by omega, by omega, h.2.2⟩
        · constructor <;> rintro (h | h)
          · exact Or.inl h
          · omega
          · exact Or.inl h
          · omega
    · have hbf : (b + 1).testBit 0 = false := Bool.eq_false_iff.mpr hb0
      simp only [hbf, Bool.not_false, ↓reduceIte]
      rw [testBit_filterRemAdj pa chosen ptV f ((b + 1) >>> 1) (j + 1) acc i]
      by_cases hij : i = j
      · subst hij
        have hnot1 : ¬ (i + 1 ≤ i ∧ i < i + 1 + f ∧
            ((b + 1) >>> 1).testBit (i - (i + 1)) = true ∧
            acuteAll ptV chosen (treeGet (0, 0) pa i).1 = true) := by omega
        constructor <;> rintro (h | h)
        · exact Or.inl h
        · omega
        · exact Or.inl h
        · rcases h with ⟨_, _, hb_i, _⟩
          simp only [Nat.sub_self] at hb_i
          rw [hbf] at hb_i
          cases hb_i
      · by_cases hlt : j ≤ i
        · have hsub : i - j = 1 + (i - (j + 1)) := by omega
          have hbit : ((b + 1) >>> 1).testBit (i - (j + 1)) = (b + 1).testBit (i - j) := by
            rw [Nat.testBit_shiftRight, ← hsub]
          rw [hbit]
          constructor <;> rintro (h | h)
          · exact Or.inl h
          · exact Or.inr ⟨by omega, by omega, h.2.2⟩
          · exact Or.inl h
          · exact Or.inr ⟨by omega, by omega, h.2.2⟩
        · constructor <;> rintro (h | h)
          · exact Or.inl h
          · omega
          · exact Or.inl h
          · omega

private theorem nodup_lt_length_le :
    ∀ (L : List Nat) (m : Nat), L.Nodup → (∀ x ∈ L, x < m) → L.length ≤ m := by
  intro L m hnd hlt
  let R := (List.finRange m).map Fin.val
  have hsub : ∀ x ∈ L, x ∈ R := fun x hx =>
    List.mem_map.mpr ⟨⟨x, hlt x hx⟩, List.mem_finRange _, rfl⟩
  have hle := length_le_of_nodup_subset_here L R hnd hsub
  simpa [R, List.length_map, List.length_finRange] using hle

private theorem nodup_length_le_one_of_all_eq {α : Type} :
    ∀ (L : List α), L.Nodup → (∀ x ∈ L, ∀ y ∈ L, x = y) → L.length ≤ 1
  | [], _, _ => Nat.zero_le 1
  | [_], _, _ => Nat.le_refl 1
  | a :: b :: _, hnd, hall => by
    rw [List.nodup_cons] at hnd
    have hab : a = b := hall a (.head _) b (.tail _ (.head _))
    subst hab
    exact absurd (.head _) hnd.1

private theorem checkNoCompatAgainst_sound (n d a b c col pu uIdx : Nat) :
    ∀ (t : BTree Nat) (base : Nat), t.SizeWF →
      checkNoCompatAgainst n d a b c col pu uIdx base t = true →
      ∀ k, uIdx < k → base ≤ k → k < base + t.toList.length →
        col.testBit k = true → compat n d a b c pu (treeGet 0 t (k - base)) = false
  | .empty, _, _, _, k, _, hk1, hk2, _ => by
    simp only [BTree.toList, List.length_nil, Nat.add_zero] at hk2
    omega
  | .leaf pv, base, _, h, k, huk, hk1, hk2, hcol => by
    simp only [BTree.toList, List.length_singleton] at hk2
    have hkb : k = base := by omega
    subst hkb
    simp only [checkNoCompatAgainst] at h
    have hnot : ¬ (k ≤ uIdx) := by omega
    simp only [hnot, ↓reduceIte, shiftBit_zero_eq, hcol, Bool.not_true, Bool.false_eq_true] at h
    simp only [treeGet, Bool.not_eq_true'] at h ⊢
    exact h
  | .node ll l r, base, ⟨hwf_l, hwf_r, hll⟩, h, k, huk, hk1, hk2, hcol => by
    simp only [BTree.toList, List.length_append] at hk2
    simp only [checkNoCompatAgainst, treeGet] at h ⊢
    by_cases hskip : base + ll ≤ uIdx + 1
    · simp only [hskip, ↓reduceIte] at h
      have hge_l : ¬ (k - base < ll) := by omega
      simp only [hge_l, ↓reduceIte]
      have hsub : k - base - ll = k - (base + ll) := by omega
      rw [hsub]
      exact checkNoCompatAgainst_sound n d a b c col pu uIdx r (base + ll) hwf_r h
        k huk (by omega) (by omega) hcol
    · simp only [hskip, ↓reduceIte, Bool.and_eq_true] at h
      by_cases hkl : k - base < ll
      · simp only [hkl, ↓reduceIte]
        exact checkNoCompatAgainst_sound n d a b c col pu uIdx l base hwf_l h.1
          k huk hk1 (by omega) hcol
      · simp only [hkl, ↓reduceIte]
        have hsub : k - base - ll = k - (base + ll) := by omega
        rw [hsub]
        exact checkNoCompatAgainst_sound n d a b c col pu uIdx r (base + ll) hwf_r h.2
          k huk (by omega) (by omega) hcol

private theorem checkColTreeDirect_sound (n d a b c col : Nat) (fullPts : BTree Nat)
    (hwf_full : fullPts.SizeWF) :
    ∀ (t : BTree Nat) (base : Nat), t.SizeWF →
      (∀ i, i < t.toList.length → treeGet 0 t i = treeGet 0 fullPts (base + i)) →
      checkColTreeDirect n d a b c col fullPts base t = true →
      ∀ uIdx vIdx, base ≤ uIdx → uIdx < base + t.toList.length →
        uIdx < vIdx → vIdx < fullPts.toList.length →
        col.testBit uIdx = true → col.testBit vIdx = true →
        compat n d a b c (treeGet 0 fullPts uIdx) (treeGet 0 fullPts vIdx) = false
  | .empty, _, _, _, _, uIdx, _, hu1, hu2, _, _, _, _ => by
    simp only [BTree.toList, List.length_nil, Nat.add_zero] at hu2
    omega
  | .leaf pu, base, _, hget, h, uIdx, vIdx, hu1, hu2, huv, hv, hcu, hcv => by
    simp only [BTree.toList, List.length_singleton] at hu2
    have hub : uIdx = base := by omega
    subst hub
    simp only [checkColTreeDirect, shiftBit_zero_eq, hcu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have hpu := hget 0 (by simp [BTree.toList])
    simp only [treeGet, Nat.add_zero] at hpu
    rw [← hpu]
    have hc := checkNoCompatAgainst_sound n d a b c col pu uIdx fullPts 0 hwf_full h
      vIdx huv (Nat.zero_le _) (by omega) hcv
    simpa [Nat.sub_zero] using hc
  | .node ll l r, base, ⟨hwf_l, hwf_r, hll⟩, hget, h, uIdx, vIdx, hu1, hu2, huv, hv, hcu, hcv => by
    simp only [BTree.toList, List.length_append] at hu2
    simp only [checkColTreeDirect, Bool.and_eq_true] at h
    by_cases hul : uIdx < base + l.toList.length
    · refine checkColTreeDirect_sound n d a b c col fullPts hwf_full l base hwf_l ?_ h.1
        uIdx vIdx hu1 hul huv hv hcu hcv
      intro i hi
      have h1 := hget i (by simp [BTree.toList, List.length_append]; omega)
      simp only [treeGet, show i < ll by omega, ↓reduceIte] at h1
      exact h1
    · refine checkColTreeDirect_sound n d a b c col fullPts hwf_full r (base + ll) hwf_r ?_ h.2
        uIdx vIdx (by omega) (by omega) huv hv hcu hcv
      intro i hi
      have h1 := hget (ll + i) (by simp [BTree.toList, List.length_append]; omega)
      simp only [treeGet, show ¬ (ll + i < ll) by omega, ↓reduceIte, Nat.add_sub_cancel_left] at h1
      rwa [Nat.add_assoc]

private theorem checkColsCoverDirect_sound (n d a b c : Nat) (ptsTree : BTree Nat) (hwf : ptsTree.SizeWF) :
    ∀ (cols : List Nat) (need' rem u : Nat),
      checkColsCoverDirect n d a b c ptsTree need' rem u cols = true →
      ∀ (K : List Nat), K.Nodup →
        (∀ i ∈ K, i < ptsTree.toList.length ∧ rem.testBit i = true ∧ u.testBit i = false) →
        (∀ i ∈ K, ∀ j ∈ K, i ≠ j → compat n d a b c (treeGet 0 ptsTree i) (treeGet 0 ptsTree j) = true) →
        K.length ≤ need'
  | [], _, _, _, h, K, _, hK, _ => by
    simp only [checkColsCoverDirect, beq_iff_eq] at h
    cases K with
    | nil => exact Nat.zero_le _
    | cons i _ =>
      have hi := hK i (.head _)
      have hbi := congrArg (fun m => m.testBit i) h
      rw [Nat.testBit_and, hi.2.1, hi.2.2] at hbi
      cases hbi
  | col :: cols, 0, _, _, h, _, _, _, _ => by
    simp [checkColsCoverDirect] at h
  | col :: cols, need'' + 1, rem, u, h, K, hnd, hK, hcompat => by
    simp only [checkColsCoverDirect, Bool.and_eq_true] at h
    let K_in := K.filter (fun i => col.testBit i)
    let K_out := K.filter (fun i => !col.testBit i)
    have hsplit := filter_split_length K (fun _ => true) (fun i => col.testBit i)
    simp only [Bool.true_and, List.filter_eq_self.mpr (fun _ _ => rfl)] at hsplit
    have hin_le : K_in.length ≤ 1 := by
      apply nodup_length_le_one_of_all_eq K_in (nodup_filter_here _ hnd)
      intro i hi j hj
      rw [List.mem_filter] at hi hj
      by_cases hne : i = j
      · exact hne
      · rcases Nat.lt_trichotomy i j with hij | heq_ij | hji
        · have hc := checkColTreeDirect_sound n d a b c col ptsTree hwf ptsTree 0 hwf
            (fun _ _ => by simp) h.1 i j (Nat.zero_le _) (by simpa using (hK i hi.1).1) hij
            (hK j hj.1).1 hi.2 hj.2
          have hct := hcompat i hi.1 j hj.1 hne
          rw [hc] at hct
          cases hct
        · exact absurd heq_ij hne
        · have hc := checkColTreeDirect_sound n d a b c col ptsTree hwf ptsTree 0 hwf
            (fun _ _ => by simp) h.1 j i (Nat.zero_le _) (by simpa using (hK j hj.1).1) hji
            (hK i hi.1).1 hj.2 hi.2
          have hct := hcompat j hj.1 i hi.1 (fun h => hne h.symm)
          rw [hc] at hct
          cases hct
    have hout_le := checkColsCoverDirect_sound n d a b c ptsTree hwf cols need'' rem (u ||| col) h.2
      K_out (nodup_filter_here _ hnd)
      (fun i hi => by
        rw [List.mem_filter] at hi
        have hi0 := hK i hi.1
        have hcf : col.testBit i = false := by cases hc : col.testBit i <;> simp_all
        refine ⟨hi0.1, hi0.2.1, ?_⟩
        rw [Nat.testBit_or, hi0.2.2, hcf]; rfl)
      (fun i hi j hj hij =>
        hcompat i (List.mem_filter.mp hi).1 j (List.mem_filter.mp hj).1 hij)
    dsimp only [K_in] at hin_le
    dsimp only [K_out] at hout_le
    omega

private theorem checkColsCover_sound (pa : BTree (Nat × Nat)) (chosen : List Nat) (totalM : Nat) :
    ∀ (cols : List Nat) (need' rem u : Nat),
      checkColsCover pa chosen totalM need' rem u cols = true →
      ∀ (K : List Nat), K.Nodup →
        (∀ i ∈ K, i < totalM ∧ rem.testBit i = true ∧ u.testBit i = false) →
        (∀ i ∈ K, ∀ j ∈ K, i ≠ j →
          ((treeGet (0, 0) pa i).2).testBit j = true ∧
          acuteAll (treeGet (0, 0) pa i).1 chosen (treeGet (0, 0) pa j).1 = true) →
        K.length ≤ need'
  | [], _, _, _, h, K, _, hK, _ => by
    simp only [checkColsCover, beq_iff_eq] at h
    cases K with
    | nil => exact Nat.zero_le _
    | cons i _ =>
      have hi := hK i (.head _)
      have hbi := congrArg (fun m => m.testBit i) h
      rw [Nat.testBit_and, hi.2.1, hi.2.2] at hbi
      cases hbi
  | col :: cols, 0, _, _, h, _, _, _, _ => by
    simp [checkColsCover] at h
  | col :: cols, need'' + 1, rem, u, h, K, hnd, hK, hadj => by
    simp only [checkColsCover, Bool.and_eq_true] at h
    let K_in := K.filter (fun i => col.testBit i)
    let K_out := K.filter (fun i => !col.testBit i)
    have hsplit := filter_split_length K (fun _ => true) (fun i => col.testBit i)
    simp only [Bool.true_and, List.filter_eq_self.mpr (fun _ _ => rfl)] at hsplit
    have hin_le : K_in.length ≤ 1 := by
      apply nodup_length_le_one_of_all_eq K_in (nodup_filter_here _ hnd)
      intro i hi j hj
      rw [List.mem_filter] at hi hj
      by_cases hne : i = j
      · exact hne
      · have hi0 := hK i hi.1
        have hj0 := hK j hj.1
        have hna := checkIndep_sound pa chosen totalM col totalM 0 col h.1 i hi0.1 hi.2
        rw [Nat.zero_add] at hna
        have hadj_ij := hadj i hi.1 j hj.1 hne
        have hf := hna j hj0.1 hadj_ij.1 hj.2
        rw [hf] at hadj_ij
        cases hadj_ij.2
    have hout_le := checkColsCover_sound pa chosen totalM cols need'' rem (u ||| col) h.2
      K_out (nodup_filter_here _ hnd)
      (fun i hi => by
        rw [List.mem_filter] at hi
        have hi0 := hK i hi.1
        have hcf : col.testBit i = false := by cases hc : col.testBit i <;> simp_all
        refine ⟨hi0.1, hi0.2.1, ?_⟩
        rw [Nat.testBit_or, hi0.2.2, hcf]; rfl)
      (fun i hi j hj hij =>
        hadj i (List.mem_filter.mp hi).1 j (List.mem_filter.mp hj).1 hij)
    dsimp only [K_in] at hin_le
    dsimp only [K_out] at hout_le
    omega

private theorem bool_ite_true_right {c t : Bool} (h : (if c = true then t else false) = true) :
    t = true := by
  cases c <;> simp_all

private theorem checkCert_sound (n d a b c : Nat) (ptsTree : BTree Nat) (hwf : ptsTree.SizeWF)
    (totalM : Nat) (hlen : ptsTree.toList.length = totalM) :
    ∀ (cert : Cert) (chosen : List Nat) (m need rem : Nat) (KIdxs : List Nat),
      checkCert (buildPaTree n d a b c ptsTree 0 ptsTree) totalM chosen m need rem cert = true →
      KIdxs.Nodup →
      need ≤ KIdxs.length →
      rem < 2 ^ totalM →
      bitWeight rem ≤ m →
      (∀ i ∈ KIdxs, rem.testBit i = true) →
      (∀ i ∈ KIdxs, ∀ j ∈ KIdxs, i ≠ j →
        compat n d a b c (treeGet 0 ptsTree i) (treeGet 0 ptsTree j) = true) →
      (∀ i ∈ KIdxs, ∀ j ∈ KIdxs, ∀ k ∈ KIdxs, i ≠ j → j ≠ k → i ≠ k →
        acute3Mask (treeGet 0 ptsTree i) (treeGet 0 ptsTree j) (treeGet 0 ptsTree k) = true) →
      (∀ ch ∈ chosen, ∀ i ∈ KIdxs, ∀ j ∈ KIdxs, i ≠ j →
        acute3Mask ch (treeGet 0 ptsTree i) (treeGet 0 ptsTree j) = true) →
      False
  | .S, _, m, need, rem, KIdxs, h, hnd, hneed, _, hbw, hrem_mem, _, _, _ => by
    simp only [checkCert, Nat.blt_eq] at h
    have hk := nodup_length_le_bitWeight KIdxs rem hnd hrem_mem
    omega
  | .P v sub, chosen, m, need, rem, KIdxs, h, hnd, hneed, hrem_lt, hbw, hrem_mem,
      hcompat, hacute3, hchosen => by
    simp only [checkCert] at h
    have hv_bit : rem.testBit v = true := by
      by_cases h0 : ((rem >>> v) &&& 1 == 0) = true
      · rw [h0] at h; simp at h
      · rw [shiftBit_zero_eq] at h0
        cases htv : rem.testBit v
        · simp [htv] at h0
        · rfl
    have hbeq0 : (((rem >>> v) &&& 1) == 0) = false := by
      rw [shiftBit_zero_eq, hv_bit]; rfl
    rw [hbeq0] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hv_lt : v < totalM := testBit_of_lt_pow2 hrem_lt hv_bit
    have hbw_clr : bitWeight (clearBit rem v) ≤ m - 1 := by
      have hc := bitWeight_clearBit hv_bit
      omega
    have hrem_clr_lt : clearBit rem v < 2 ^ totalM := clearBit_lt_pow2 hrem_lt
    by_cases hv_mem : v ∈ KIdxs
    · let pa := buildPaTree n d a b c ptsTree 0 ptsTree
      have hpa := treeGet_buildPaTree n d a b c ptsTree hwf v (by omega)
      dsimp only at hpa
      let K' := KIdxs.filter (fun k => decide (k ≠ v))
      have hflen := filter_ne_length_succ KIdxs (fun _ => true) v hnd hv_mem rfl
      simp only [Bool.true_and, List.filter_eq_self.mpr (fun _ _ => rfl)] at hflen
      have hK'_adj : ∀ k ∈ K', k < totalM ∧
          ((treeGet (0, 0) pa v).2 &&& rem).testBit k = true ∧
          acuteAll (treeGet (0, 0) pa v).1 chosen (treeGet (0, 0) pa k).1 = true := by
        intro k hk
        rw [List.mem_filter, decide_eq_true_eq] at hk
        have hk_rem : rem.testBit k = true := hrem_mem k hk.1
        have hk_lt : k < totalM := testBit_of_lt_pow2 hrem_lt hk_rem
        have hadj_vk : ((treeGet (0, 0) pa v).2).testBit k = true :=
          (adj_testBit_iff_compat n d a b c ptsTree hwf (by omega) (by omega)).mpr
            ⟨hk.2, hcompat v hv_mem k hk.1 hk.2.symm⟩
        have hpa_k := treeGet_buildPaTree n d a b c ptsTree hwf k (by omega)
        dsimp only at hpa_k
        have hac : acuteAll (treeGet (0, 0) pa v).1 chosen (treeGet (0, 0) pa k).1 = true := by
          rw [hpa.2.1, hpa_k.2.1, acuteAll_eq_true]
          intro ch hch
          exact hchosen ch hch v hv_mem k hk.1 hk.2.symm
        exact ⟨hk_lt, by rw [Nat.testBit_and, hadj_vk, hk_rem]; rfl, hac⟩
      have hK'_lt_need : K'.length < need - 1 := by
        cases chosen with
        | nil =>
          dsimp only at h
          split at h
          next hlow =>
            have hlt_bw := (popcntLt_eq_true _ _).mp hlow
            have hle := nodup_length_le_bitWeight K' ((treeGet (0, 0) pa v).2 &&& rem)
              (nodup_filter_here _ hnd) (fun k hk => (hK'_adj k hk).2.1)
            dsimp only [pa] at hle
            omega
          next => cases h
        | cons ch chs =>
          dsimp only at h
          split at h
          next hlow =>
            rw [Nat.blt_eq] at hlow
            have hle := degRem_ge pa (ch :: chs) (treeGet (0, 0) pa v).1 totalM 0
              ((treeGet (0, 0) pa v).2 &&& rem) K' (nodup_filter_here _ hnd)
              (fun k hk => by
                have hk0 := hK'_adj k hk
                exact ⟨Nat.zero_le _, by omega, by simpa using hk0.2.1, hk0.2.2⟩)
            dsimp only [pa] at hle
            omega
          next => cases h
      dsimp only [K'] at hK'_lt_need
      omega
    · have hsub : checkCert (buildPaTree n d a b c ptsTree 0 ptsTree) totalM chosen
          (m - 1) need (clearBit rem v) sub = true :=
        bool_ite_true_right h
      exact checkCert_sound n d a b c ptsTree hwf totalM hlen sub chosen (m - 1) need (clearBit rem v)
        KIdxs hsub hnd hneed hrem_clr_lt hbw_clr
        (fun i hi => by
          have hiv : i ≠ v := fun heq => hv_mem (heq ▸ hi)
          simp [testBit_clearBit, hiv, hrem_mem i hi])
        hcompat hacute3 hchosen
  | .C cols, chosen, m, need, rem, KIdxs, h, hnd, hneed, hrem_lt, _, hrem_mem,
      hcompat, _, hchosen => by
    cases need with
    | zero => simp [checkCert] at h
    | succ need' =>
      simp only [checkCert] at h
      have hle := checkColsCover_sound (buildPaTree n d a b c ptsTree 0 ptsTree) chosen totalM
        cols need' rem 0 h KIdxs hnd
        (fun i hi => ⟨testBit_of_lt_pow2 hrem_lt (hrem_mem i hi), hrem_mem i hi, Nat.zero_testBit i⟩)
        (fun i hi j hj hij => by
          have hi_lt : i < totalM := testBit_of_lt_pow2 hrem_lt (hrem_mem i hi)
          have hj_lt : j < totalM := testBit_of_lt_pow2 hrem_lt (hrem_mem j hj)
          have hadj : ((buildPaTree n d a b c ptsTree 0 ptsTree |> fun pa => treeGet (0, 0) pa i).2).testBit j = true :=
            (adj_testBit_iff_compat n d a b c ptsTree hwf (by omega) (by omega)).mpr
              ⟨hij.symm, hcompat i hi j hj hij⟩
          have hpai := treeGet_buildPaTree n d a b c ptsTree hwf i (by omega)
          have hpaj := treeGet_buildPaTree n d a b c ptsTree hwf j (by omega)
          dsimp only at hpai hpaj
          refine ⟨hadj, ?_⟩
          rw [hpai.2.1, hpaj.2.1, acuteAll_eq_true]
          intro ch hch
          exact hchosen ch hch i hi j hj hij)
      omega
  | .B v wo wi, chosen, m, need, rem, KIdxs, h, hnd, hneed, hrem_lt, hbw, hrem_mem,
      hcompat, hacute3, hchosen => by
    simp only [checkCert] at h
    have hv_bit : rem.testBit v = true := by
      by_cases h0 : ((rem >>> v) &&& 1 == 0) = true
      · rw [h0] at h; simp at h
      · rw [shiftBit_zero_eq] at h0
        cases htv : rem.testBit v
        · simp [htv] at h0
        · rfl
    have hbeq0 : (((rem >>> v) &&& 1) == 0) = false := by
      rw [shiftBit_zero_eq, hv_bit]; rfl
    rw [hbeq0] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    have hv_lt : v < totalM := testBit_of_lt_pow2 hrem_lt hv_bit
    have hbw_clr : bitWeight (clearBit rem v) ≤ m - 1 := by
      have hc := bitWeight_clearBit hv_bit
      omega
    have hrem_clr_lt : clearBit rem v < 2 ^ totalM := clearBit_lt_pow2 hrem_lt
    by_cases hv_mem : v ∈ KIdxs
    · let pa := buildPaTree n d a b c ptsTree 0 ptsTree
      have hpa := treeGet_buildPaTree n d a b c ptsTree hwf v (by omega)
      dsimp only at hpa
      let remWo := clearBit rem v
      let remWi := filterRemAdj pa chosen (treeGet (0, 0) pa v).1 totalM
        ((treeGet (0, 0) pa v).2 &&& remWo) 0 0
      let KWi := KIdxs.filter (fun k => decide (k ≠ v))
      have hflen := filter_ne_length_succ KIdxs (fun _ => true) v hnd hv_mem rfl
      simp only [Bool.true_and, List.filter_eq_self.mpr (fun _ _ => rfl)] at hflen
      have hremWi_lt : remWi < 2 ^ totalM :=
        filterRemAdj_lt pa chosen (treeGet (0, 0) pa v).1 totalM totalM
          ((treeGet (0, 0) pa v).2 &&& remWo) 0 0 (by omega) (Nat.two_pow_pos _)
      have hmWi : bitWeight remWi ≤ popcntAux totalM remWi 0 := by
        rw [popcntAux_eq totalM remWi 0 (bitWeight_le_of_lt_pow2 hremWi_lt), Nat.zero_add]
        exact Nat.le_refl _
      have hKWi_rem : ∀ k ∈ KWi, remWi.testBit k = true := by
        intro k hk
        rw [List.mem_filter, decide_eq_true_eq] at hk
        have hk_rem : rem.testBit k = true := hrem_mem k hk.1
        have hk_lt : k < totalM := testBit_of_lt_pow2 hrem_lt hk_rem
        have hk_wo : remWo.testBit k = true := by
          simp [remWo, testBit_clearBit, hk.2, hk_rem]
        have hk_adj : ((treeGet (0, 0) pa v).2).testBit k = true :=
          (adj_testBit_iff_compat n d a b c ptsTree hwf (by omega) (by omega)).mpr
            ⟨hk.2, hcompat v hv_mem k hk.1 hk.2.symm⟩
        have hpa_k := treeGet_buildPaTree n d a b c ptsTree hwf k (by omega)
        dsimp only at hpa_k
        have hk_ac : acuteAll (treeGet (0, 0) pa v).1 chosen (treeGet (0, 0) pa k).1 = true := by
          rw [hpa.2.1, hpa_k.2.1, acuteAll_eq_true]
          intro ch hch
          exact hchosen ch hch v hv_mem k hk.1 hk.2.symm
        rw [testBit_filterRemAdj]
        refine Or.inr ⟨Nat.zero_le _, by omega, ?_, hk_ac⟩
        rw [Nat.sub_zero, Nat.testBit_and, hk_adj, hk_wo]; rfl
      have hKWi_chosen : ∀ ch ∈ (treeGet (0, 0) pa v).1 :: chosen,
          ∀ i ∈ KWi, ∀ j ∈ KWi, i ≠ j →
            acute3Mask ch (treeGet 0 ptsTree i) (treeGet 0 ptsTree j) = true := by
        intro ch hch i hi j hj hij
        rw [List.mem_filter, decide_eq_true_eq] at hi hj
        rcases List.mem_cons.mp hch with rfl | hch'
        · rw [hpa.2.1]
          exact hacute3 v hv_mem i hi.1 j hj.1 hi.2.symm hij hj.2.symm
        · exact hchosen ch hch' i hi.1 j hj.1 hij
      exact checkCert_sound n d a b c ptsTree hwf totalM hlen wi
        ((treeGet (0, 0) pa v).1 :: chosen) (popcntAux totalM remWi 0) (need - 1) remWi KWi
        h.2 (nodup_filter_here _ hnd) (by dsimp only [KWi]; omega) hremWi_lt hmWi hKWi_rem
        (fun i hi j hj hij =>
          hcompat i (List.mem_filter.mp hi).1 j (List.mem_filter.mp hj).1 hij)
        (fun i hi j hj k hk hij hjk hik =>
          hacute3 i (List.mem_filter.mp hi).1 j (List.mem_filter.mp hj).1
            k (List.mem_filter.mp hk).1 hij hjk hik)
        hKWi_chosen
    · exact checkCert_sound n d a b c ptsTree hwf totalM hlen wo chosen (m - 1) need (clearBit rem v)
        KIdxs h.1 hnd hneed hrem_clr_lt hbw_clr
        (fun i hi => by
          have hiv : i ≠ v := fun heq => hv_mem (heq ▸ hi)
          simp [testBit_clearBit, hiv, hrem_mem i hi])
        hcompat hacute3 hchosen

private theorem checkRootFast_sound (n need d p q r0 r1 r2 r3 : Nat) (allPts : BTree Nat)
    (cert : Cert)
    (hcheck : checkRootFast n need d p q r0 r1 r2 r3 allPts cert = true)
    (KIdxs : List Nat) (hnd : KIdxs.Nodup) (hneed : need ≤ KIdxs.length) :
    let ptsTree := (filterTreeCount (rootPred n d p q r0 r1 r2 r3) allPts).2
    (ptsTree.SizeWF →
      (∀ i ∈ KIdxs, i < ptsTree.toList.length) →
      (∀ i ∈ KIdxs, ∀ j ∈ KIdxs, i ≠ j →
        compat n d (aMask d) (bMask d p q) (cMask d p q r0 r1 r2 r3)
          (treeGet 0 ptsTree i) (treeGet 0 ptsTree j) = true) →
      (∀ i ∈ KIdxs, ∀ j ∈ KIdxs, ∀ k ∈ KIdxs, i ≠ j → j ≠ k → i ≠ k →
        acute3Mask (treeGet 0 ptsTree i) (treeGet 0 ptsTree j) (treeGet 0 ptsTree k) = true) →
      False) := by
  intro ptsTree hwf hmem hcompat hacute3
  have hspec := filterTreeCount_spec (rootPred n d p q r0 r1 r2 r3) allPts
  let m := (filterTreeCount (rootPred n d p q r0 r1 r2 r3) allPts).1
  have hm_eq : m = ptsTree.toList.length := hspec.2.2
  have hallMask_lt : (1 <<< m) - 1 < 2 ^ m := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hp : 0 < 2 ^ m := Nat.two_pow_pos m
    omega
  have hallMask_bw : bitWeight ((1 <<< m) - 1) ≤ m := bitWeight_le_of_lt_pow2 hallMask_lt
  have hmem_bit : ∀ i ∈ KIdxs, ((1 <<< m) - 1).testBit i = true := by
    intro i hi
    rw [testBit_allOnes_sub, decide_eq_true_eq]
    exact hm_eq ▸ hmem i hi
  cases cert with
  | S =>
    simp only [checkRootFast, Nat.blt_eq] at hcheck
    have hle := nodup_lt_length_le KIdxs m hnd (fun i hi => hm_eq ▸ hmem i hi)
    omega
  | C cols =>
    cases need with
    | zero => simp [checkRootFast] at hcheck
    | succ need' =>
      simp only [checkRootFast] at hcheck
      have hle := checkColsCoverDirect_sound n d (aMask d) (bMask d p q) (cMask d p q r0 r1 r2 r3)
        ptsTree hwf cols need' ((1 <<< m) - 1) 0 hcheck KIdxs hnd
        (fun i hi => ⟨hmem i hi, hmem_bit i hi, Nat.zero_testBit i⟩)
        hcompat
      omega
  | P v sub =>
    simp only [checkRootFast] at hcheck
    exact checkCert_sound n d (aMask d) (bMask d p q) (cMask d p q r0 r1 r2 r3)
      ptsTree hwf m hm_eq.symm (.P v sub) [] m need ((1 <<< m) - 1) KIdxs hcheck
      hnd hneed hallMask_lt hallMask_bw hmem_bit hcompat hacute3 (fun _ hch => by cases hch)
  | B v wo wi =>
    simp only [checkRootFast] at hcheck
    exact checkCert_sound n d (aMask d) (bMask d p q) (cMask d p q r0 r1 r2 r3)
      ptsTree hwf m hm_eq.symm (.B v wo wi) [] m need ((1 <<< m) - 1) KIdxs hcheck
      hnd hneed hallMask_lt hallMask_bw hmem_bit hcompat hacute3 (fun _ hch => by cases hch)

private theorem forState_some_at {σ : Type} (bound : Nat) (f : Nat → σ → Option σ) :
    ∀ rem s s_end, forState bound f rem s = some s_end →
      ∀ k, bound - rem ≤ k → k < bound → ∃ st st', f k st = some st'
  | 0, _, _, _, k, hk1, hk2 => by omega
  | rem + 1, s, s_end, h, k, hk1, hk2 => by
    simp only [forState] at h
    cases hf : f (bound - 1 - rem) s with
    | none => rw [hf] at h; cases h
    | some s' =>
      rw [hf] at h
      by_cases hkeq : k = bound - 1 - rem
      · subst hkeq
        exact ⟨s, s', hf⟩
      · exact forState_some_at bound f rem s' s_end h k (by omega) hk2

private theorem checkAllRoots_sound (n need : Nat) (certs : BTree Cert) (numRoots : Nat)
    (hcheck : checkAllRoots n need (allMaskTree n 0) certs numRoots = true) :
    ∀ S : List (Point n), IsAcute S → S.length < 4 + need := by
  intro S hS
  apply Nat.lt_of_not_le
  intro h4_add
  have h4 : 4 ≤ S.length := by omega
  rcases exists_canonical_root hS h4 with
    ⟨d, p, q, r0, r1, r2, r3,
      hd2, hdn, hp1, hphalf, hq1, hqnd, hwb_d, hdab_d, hwb_n,
      hr0, hr1, hr2, hr3, hwc_wb, hwc_n,
      hc_ne0, hc_nea, hc_neb, ha30_ac, ha30_bc, ha3m_abc, hpop_ca, hpop_cb,
      S', hS', hS'_len, hz', ha', hb', hc', _, hpred, hcompat_S'⟩
  unfold checkAllRoots at hcheck
  rw [beq_iff_eq] at hcheck
  rcases forState_some_at n _ n 0 numRoots hcheck d (by omega) hdn with ⟨st1, st1', hst1⟩
  dsimp only at hst1
  simp only [show ¬ (d < 2) by omega, ↓reduceIte] at hst1
  rcases forState_some_at (d / 2 + 1) _ (d / 2 + 1) st1 st1' hst1 p (by omega) (by omega) with
    ⟨st2, st2', hst2⟩
  simp only [show ¬ (p < 1) by omega, ↓reduceIte] at hst2
  rcases forState_some_at (n - d + 1) _ (n - d + 1) st2 st2' hst2 q (by omega) (by omega) with
    ⟨st3, st3', hst3⟩
  simp only [show ¬ (q < 1) by omega, ↓reduceIte] at hst3
  have hskip_q : (p + q < d || d - p + q < d || p + q ≥ n) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  simp only [hskip_q, Bool.false_eq_true, ↓reduceIte] at hst3
  rcases forState_some_at (p + 1) _ (p + 1) st3 st3' hst3 r0 (by omega) (by omega) with
    ⟨st4, st4', hst4⟩
  rcases forState_some_at (d - p + 1) _ (d - p + 1) st4 st4' hst4 r1 (by omega) (by omega) with
    ⟨st5, st5', hst5⟩
  rcases forState_some_at (q + 1) _ (q + 1) st5 st5' hst5 r2 (by omega) (by omega) with
    ⟨st6, st6', hst6⟩
  rcases forState_some_at (n - d - q + 1) _ (n - d - q + 1) st6 st6' hst6 r3 (by omega)
      (by omega) with ⟨st7, st7', hst7⟩
  have hskip_c1 : (r0 + r1 + r2 + r3 < p + q || r0 + r1 + r2 + r3 ≥ n) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨by omega, by omega⟩
  have hskip_c2 : (cMask d p q r0 r1 r2 r3 == 0 || cMask d p q r0 r1 r2 r3 == aMask d ||
      cMask d p q r0 r1 r2 r3 == bMask d p q) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨hc_ne0, hc_nea⟩, hc_neb⟩
  have hskip_c3 : (!(acute3Zero (aMask d) (cMask d p q r0 r1 r2 r3) &&
      acute3Zero (bMask d p q) (cMask d p q r0 r1 r2 r3) &&
      acute3Mask (aMask d) (bMask d p q) (cMask d p q r0 r1 r2 r3))) = false := by
    simp [ha30_ac, ha30_bc, ha3m_abc]
  have hskip_c4 : (popcnt n (cMask d p q r0 r1 r2 r3 ^^^ aMask d) < p + q ||
      popcnt n (cMask d p q r0 r1 r2 r3 ^^^ bMask d p q) < d) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨by omega, by omega⟩
  simp only [hskip_c1, hskip_c2, hskip_c3, hskip_c4, Bool.false_eq_true, ↓reduceIte] at hst7
  have hroot_fast : checkRootFast n need d p q r0 r1 r2 r3 (allMaskTree n 0)
      (treeGet .S certs st7) = true := by
    split at hst7
    next hr => exact hr
    next => cases hst7
  let pt0 := zeroPoint n
  let ptA := ofMask n (aMask d)
  let ptB := ofMask n (bMask d p q)
  let ptC := ofMask n (cMask d p q r0 r1 r2 r3)
  have ha_lt : aMask d < 2 ^ n := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [aMask, testBit_allOnes_sub, decide_eq_false_iff_not]
    omega
  have hb_lt : bMask d p q < 2 ^ n := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [bMask, Nat.testBit_or, testBit_allOnes_sub, testBit_blockMask]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨by omega, by omega⟩
  have hc_lt : cMask d p q r0 r1 r2 r3 < 2 ^ n := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [cMask, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
      testBit_allOnes_sub, testBit_blockMask, testBit_blockMask, testBit_blockMask]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  have h0_lt : 0 < 2 ^ n := Nat.two_pow_pos n
  have h0_of : ofMask n 0 = pt0 := by
    funext i; simp [pt0, ofMask, zeroPoint]
  have ha_ne0 : ptA ≠ pt0 := fun h => by
    have hm := congrArg toMask h
    rw [← h0_of, toMask_ofMask ha_lt, toMask_ofMask h0_lt] at hm
    have hb0 := congrArg (fun m => m.testBit 0) hm
    rw [aMask, testBit_allOnes_sub, Nat.zero_testBit] at hb0
    simp [show 0 < d by omega] at hb0
  have hb_ne0 : ptB ≠ pt0 := fun h => by
    have hm := congrArg toMask h
    rw [← h0_of, toMask_ofMask hb_lt, toMask_ofMask h0_lt] at hm
    have hbd := congrArg (fun m => m.testBit d) hm
    rw [bMask, Nat.testBit_or, testBit_allOnes_sub, testBit_blockMask, Nat.zero_testBit] at hbd
    simp [show d ≤ d ∧ d < d + q by omega] at hbd
  have hb_nea : ptB ≠ ptA := fun h => by
    have hm := congrArg toMask h
    rw [toMask_ofMask hb_lt, toMask_ofMask ha_lt] at hm
    have hbd := congrArg (fun m => m.testBit d) hm
    rw [bMask, aMask, Nat.testBit_or, testBit_allOnes_sub, testBit_blockMask,
      testBit_allOnes_sub] at hbd
    simp [show d ≤ d ∧ d < d + q by omega] at hbd
  have hc_ne0_p : ptC ≠ pt0 := fun h => hc_ne0 (by
    have hm := congrArg toMask h
    rwa [← h0_of, toMask_ofMask hc_lt, toMask_ofMask h0_lt] at hm)
  have hc_nea_p : ptC ≠ ptA := fun h => hc_nea (by
    have hm := congrArg toMask h
    rwa [toMask_ofMask hc_lt, toMask_ofMask ha_lt] at hm)
  have hc_neb_p : ptC ≠ ptB := fun h => hc_neb (by
    have hm := congrArg toMask h
    rwa [toMask_ofMask hc_lt, toMask_ofMask hb_lt] at hm)
  let R1 := S'.filter (fun x => decide (x ≠ pt0))
  let R2 := S'.filter (fun x => decide (x ≠ pt0) && decide (x ≠ ptA))
  let R3 := S'.filter (fun x => decide (x ≠ pt0) && decide (x ≠ ptA) && decide (x ≠ ptB))
  let R_pts := S'.filter (fun x =>
    decide (x ≠ pt0) && decide (x ≠ ptA) && decide (x ≠ ptB) && decide (x ≠ ptC))
  have hlen1 : R1.length + 1 = S'.length := by
    have hf := filter_ne_length_succ S' (fun _ => true) pt0 hS'.1 hz' rfl
    simpa [R1, List.filter_eq_self.mpr (fun _ _ => rfl)] using hf
  have hlen2 : R2.length + 1 = R1.length := by
    have hf := filter_ne_length_succ S' (fun x => decide (x ≠ pt0)) ptA hS'.1 ha'
      (decide_eq_true ha_ne0)
    simpa [R2, R1] using hf
  have hlen3 : R3.length + 1 = R2.length := by
    have hf := filter_ne_length_succ S' (fun x => decide (x ≠ pt0) && decide (x ≠ ptA)) ptB
      hS'.1 hb' (by simp [hb_ne0, hb_nea])
    simpa [R3, R2] using hf
  have hlen4 : R_pts.length + 1 = R3.length := by
    have hf := filter_ne_length_succ S'
      (fun x => decide (x ≠ pt0) && decide (x ≠ ptA) && decide (x ≠ ptB)) ptC
      hS'.1 hc' (by simp [hc_ne0_p, hc_nea_p, hc_neb_p])
    simpa [R_pts, R3] using hf
  have hneed_R : need ≤ R_pts.length := by omega
  have hR_mem : ∀ x ∈ R_pts, x ∈ S' ∧ x ≠ pt0 ∧ x ≠ ptA ∧ x ≠ ptB ∧ x ≠ ptC := by
    intro x hx
    simp only [R_pts, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hx
    exact ⟨hx.1, hx.2.1.1.1, hx.2.1.1.2, hx.2.1.2, hx.2.2⟩
  have hpts_spec := filterTreeCount_spec (rootPred n d p q r0 r1 r2 r3) (allMaskTree n 0)
  let ptsTree := (filterTreeCount (rootPred n d p q r0 r1 r2 r3) (allMaskTree n 0)).2
  have hall_spec := allMaskTree_spec n 0
  have htoMask_mem : ∀ x ∈ R_pts, toMask x ∈ ptsTree.toList := by
    intro x hx
    rcases hR_mem x hx with ⟨hxS, hx0, hxa, hxb, hxc⟩
    rw [hpts_spec.2.1, List.mem_filter]
    refine ⟨(hall_spec.2.2 (toMask x)).mpr ⟨Nat.zero_le _, ?_⟩, hpred x hxS hx0 hxa hxb hxc⟩
    simpa [Nat.zero_add] using toMask_lt x
  let KIdxs := R_pts.map (fun x => ptsTree.toList.idxOf (toMask x))
  have hK_nd : KIdxs.Nodup := by
    apply nodup_map_of_mem_inj_here _ R_pts (nodup_filter_here _ hS'.1)
    intro x hx y hy hidx
    have hmx : ptsTree.toList.idxOf (toMask x) < ptsTree.toList.length :=
      List.idxOf_lt_length_of_mem (htoMask_mem x hx)
    have hmy : ptsTree.toList.idxOf (toMask y) < ptsTree.toList.length :=
      List.idxOf_lt_length_of_mem (htoMask_mem y hy)
    have hx_eq := List.getElem_idxOf hmx
    have hy_eq := List.getElem_idxOf hmy
    have hm_eq : toMask x = toMask y := by
      rw [← hx_eq, ← hy_eq]
      simp [hidx]
    have hof := congrArg (ofMask n) hm_eq
    rwa [ofMask_toMask, ofMask_toMask] at hof
  have hK_get : ∀ i ∈ KIdxs, ∃ x ∈ R_pts,
      i < ptsTree.toList.length ∧ treeGet 0 ptsTree i = toMask x := by
    intro i hi
    rcases List.mem_map.mp hi with ⟨x, hx, rfl⟩
    have hlt : ptsTree.toList.idxOf (toMask x) < ptsTree.toList.length :=
      List.idxOf_lt_length_of_mem (htoMask_mem x hx)
    refine ⟨x, hx, hlt, ?_⟩
    rw [treeGet_eq_getElem 0 ptsTree hpts_spec.1 _ hlt]
    exact List.getElem_idxOf hlt
  have hK_inj_x : ∀ {x y : Point n}, x ∈ R_pts → y ∈ R_pts →
      ptsTree.toList.idxOf (toMask x) ≠ ptsTree.toList.idxOf (toMask y) → x ≠ y := by
    intro x y _ _ hne heq
    apply hne
    rw [heq]
  exact checkRootFast_sound n need d p q r0 r1 r2 r3 (allMaskTree n 0)
    (treeGet .S certs st7) hroot_fast KIdxs hK_nd (by simpa [KIdxs, List.length_map] using hneed_R)
    hpts_spec.1
    (fun i hi => by
      rcases hK_get i hi with ⟨_, _, hlt, _⟩
      exact hlt)
    (fun i hi j hj hij => by
      rcases List.mem_map.mp hi with ⟨x, hx, rfl⟩
      rcases List.mem_map.mp hj with ⟨y, hy, rfl⟩
      have hxy : x ≠ y := hK_inj_x hx hy hij
      rcases hR_mem x hx with ⟨hxS, hx0, hxa, hxb, hxc⟩
      rcases hR_mem y hy with ⟨hyS, hy0, hya, hyb, hyc⟩
      have hxlt : ptsTree.toList.idxOf (toMask x) < ptsTree.toList.length :=
        List.idxOf_lt_length_of_mem (htoMask_mem x hx)
      have hylt : ptsTree.toList.idxOf (toMask y) < ptsTree.toList.length :=
        List.idxOf_lt_length_of_mem (htoMask_mem y hy)
      rw [treeGet_eq_getElem 0 ptsTree hpts_spec.1 _ hxlt, List.getElem_idxOf hxlt,
        treeGet_eq_getElem 0 ptsTree hpts_spec.1 _ hylt, List.getElem_idxOf hylt]
      exact hcompat_S' x y hxS hyS hxy hx0 hxa hxb hxc hy0 hya hyb hyc)
    (fun i hi j hj k hk hij hjk hik => by
      rcases List.mem_map.mp hi with ⟨x, hx, rfl⟩
      rcases List.mem_map.mp hj with ⟨y, hy, rfl⟩
      rcases List.mem_map.mp hk with ⟨z, hz, rfl⟩
      have hxy : x ≠ y := hK_inj_x hx hy hij
      have hyz : y ≠ z := hK_inj_x hy hz hjk
      have hxz : x ≠ z := hK_inj_x hx hz hik
      have hxlt : ptsTree.toList.idxOf (toMask x) < ptsTree.toList.length :=
        List.idxOf_lt_length_of_mem (htoMask_mem x hx)
      have hylt : ptsTree.toList.idxOf (toMask y) < ptsTree.toList.length :=
        List.idxOf_lt_length_of_mem (htoMask_mem y hy)
      have hzlt : ptsTree.toList.idxOf (toMask z) < ptsTree.toList.length :=
        List.idxOf_lt_length_of_mem (htoMask_mem z hz)
      rw [treeGet_eq_getElem 0 ptsTree hpts_spec.1 _ hxlt, List.getElem_idxOf hxlt,
        treeGet_eq_getElem 0 ptsTree hpts_spec.1 _ hylt, List.getElem_idxOf hylt,
        treeGet_eq_getElem 0 ptsTree hpts_spec.1 _ hzlt, List.getElem_idxOf hzlt]
      exact acute3Mask_of_acute_list hS' (hR_mem x hx).1 (hR_mem y hy).1 (hR_mem z hz).1 hxy hyz hxz)

end CertificateSoundness

section ExactTheorems

theorem acuteUpperBound_4 : AcuteUpperBound 4 5 := fun S hS => by
  have h := checkAllRoots_sound 4 2 certs4Tree certs4Count verify4 S hS
  omega

theorem acuteUpperBound_5 : AcuteUpperBound 5 6 := fun S hS => by
  have h := checkAllRoots_sound 5 3 certs5Tree certs5Count verify5 S hS
  omega

theorem acuteUpperBound_6 : AcuteUpperBound 6 8 := fun S hS => by
  have h := checkAllRoots_sound 6 5 certs6Tree certs6Count verify6 S hS
  omega

theorem acuteUpperBound_7 : AcuteUpperBound 7 9 := fun S hS => by
  have h := checkAllRoots_sound 7 6 certs7Tree certs7Count verify7 S hS
  omega

theorem exact_a_4 : HasAcuteSet 4 5 ∧ AcuteUpperBound 4 5 := ⟨hasAcuteSet_4_5, acuteUpperBound_4⟩
theorem exact_a_5 : HasAcuteSet 5 6 ∧ AcuteUpperBound 5 6 := ⟨hasAcuteSet_5_6, acuteUpperBound_5⟩
theorem exact_a_6 : HasAcuteSet 6 8 ∧ AcuteUpperBound 6 8 := ⟨hasAcuteSet_6_8, acuteUpperBound_6⟩
theorem exact_a_7 : HasAcuteSet 7 9 ∧ AcuteUpperBound 7 9 := ⟨hasAcuteSet_7_9, acuteUpperBound_7⟩

theorem not_hasAcuteSet_of_gt {n u k : Nat} (hub : AcuteUpperBound n u) (hgt : u < k) :
    ¬ HasAcuteSet n k := by
  rintro ⟨S, hS, hlen⟩
  have hle := hub S hS
  omega

theorem not_hasAcuteSet_0_2 : ¬ HasAcuteSet 0 2 := not_hasAcuteSet_of_gt acuteUpperBound_0 (by decide)
theorem not_hasAcuteSet_1_3 : ¬ HasAcuteSet 1 3 := not_hasAcuteSet_of_gt acuteUpperBound_1 (by decide)
theorem not_hasAcuteSet_2_3 : ¬ HasAcuteSet 2 3 := not_hasAcuteSet_of_gt acuteUpperBound_2 (by decide)
theorem not_hasAcuteSet_3_5 : ¬ HasAcuteSet 3 5 := not_hasAcuteSet_of_gt acuteUpperBound_3 (by decide)
theorem not_hasAcuteSet_4_6 : ¬ HasAcuteSet 4 6 := not_hasAcuteSet_of_gt acuteUpperBound_4 (by decide)
theorem not_hasAcuteSet_5_7 : ¬ HasAcuteSet 5 7 := not_hasAcuteSet_of_gt acuteUpperBound_5 (by decide)
theorem not_hasAcuteSet_6_9 : ¬ HasAcuteSet 6 9 := not_hasAcuteSet_of_gt acuteUpperBound_6 (by decide)
theorem not_hasAcuteSet_7_10 : ¬ HasAcuteSet 7 10 := not_hasAcuteSet_of_gt acuteUpperBound_7 (by decide)

end ExactTheorems

section BinarySplitSoundness

private theorem halfPow_eq : ∀ d : Nat, halfPow d = 2 ^ d
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | d + 9 => by simp [halfPow, Nat.shiftLeft_eq]

private theorem halfPow_succ (d : Nat) : halfPow (d + 1) = halfPow d + halfPow d := by
  rw [halfPow_eq, halfPow_eq, Nat.pow_succ]
  omega

private theorem lowMask_eq : ∀ d : Nat, lowMask d = 2 ^ (2 ^ d) - 1
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | 5 => by decide
  | 6 => by decide
  | 7 => by decide
  | 8 => by decide
  | d + 9 => by
    simp only [lowMask, halfPow_eq, Nat.shiftLeft_eq, Nat.one_mul]

private theorem testBit_lowMask (d t : Nat) :
    (lowMask d).testBit t = decide (t < halfPow d) := by
  rw [lowMask_eq, halfPow_eq]
  have h : 2 ^ (2 ^ d) - 1 = (1 <<< (2 ^ d)) - 1 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [h, testBit_allOnes_sub]

private theorem testBit_and_lowMask (b d t : Nat) :
    (b &&& lowMask d).testBit t = (b.testBit t && decide (t < halfPow d)) := by
  rw [Nat.testBit_and, testBit_lowMask]

private theorem testBit_shift_halfPow (b d k : Nat) :
    (b >>> halfPow d).testBit k = b.testBit (k + halfPow d) := by
  rw [Nat.testBit_shiftRight, Nat.add_comm]

private theorem checkNoAcuteF_sound (pa : BTree (Nat × Nat)) (chosen : List Nat) (ptU : Nat) :
    ∀ d b j : Nat, checkNoAcuteF pa chosen ptU d b j = true →
      ∀ t < halfPow d, b.testBit t = true →
        acuteAll ptU chosen (treeGet (0, 0) pa (j + t)).1 = false
  | 0, b, j, h, t, ht, hbt => by
    have ht0 : t = 0 := by rw [halfPow_eq, Nat.pow_zero] at ht; omega
    subst ht0
    simp only [Nat.add_zero]
    simp only [checkNoAcuteF, testBit_zero_eq_mod2, hbt, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] at h
    simpa [Bool.not_eq_true'] using h
  | d + 1, b, j, h, t, ht, hbt => by
    rw [halfPow_succ] at ht
    by_cases hb0 : b = 0
    · subst hb0
      rw [Nat.zero_testBit] at hbt
      cases hbt
    · have hbeq0 : (b == 0) = false := beq_false_of_ne hb0
      simp only [checkNoAcuteF, hbeq0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      by_cases htl : t < halfPow d
      · have hlo_bit : (b &&& lowMask d).testBit t = true := by
          rw [testBit_and_lowMask, hbt, decide_eq_true htl]; rfl
        have hlo_ne0 : (b &&& lowMask d) ≠ 0 := fun hz => by
          rw [hz, Nat.zero_testBit] at hlo_bit; cases hlo_bit
        have hlo_beq : ((b &&& lowMask d) == 0) = false := beq_false_of_ne hlo_ne0
        have h1 := h.1
        rw [hlo_beq] at h1
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        exact checkNoAcuteF_sound pa chosen ptU d (b &&& lowMask d) j h1 t htl hlo_bit
      · let t' := t - halfPow d
        have ht'_lt : t' < halfPow d := by omega
        have hhi_bit : (b >>> halfPow d).testBit t' = true := by
          rw [testBit_shift_halfPow]
          have heq : t' + halfPow d = t := by dsimp only [t']; omega
          rwa [heq]
        have hhi_ne0 : (b >>> halfPow d) ≠ 0 := fun hz => by
          rw [hz, Nat.zero_testBit] at hhi_bit; cases hhi_bit
        have hhi_beq : ((b >>> halfPow d) == 0) = false := beq_false_of_ne hhi_ne0
        have h2 := h.2
        rw [hhi_beq] at h2
        simp only [Bool.false_eq_true, ↓reduceIte] at h2
        have ih := checkNoAcuteF_sound pa chosen ptU d (b >>> halfPow d)
          (j + halfPow d) h2 t' ht'_lt hhi_bit
        have heq : j + halfPow d + t' = j + t := by dsimp only [t']; omega
        rwa [heq] at ih

private theorem checkIndepF_sound (pa : BTree (Nat × Nat)) (chosen : List Nat)
    (m dBit col : Nat) (htot : m ≤ halfPow dBit) :
    ∀ d i u : Nat, checkIndepF pa chosen dBit col d i u = true →
      ∀ t < halfPow d, u.testBit t = true →
        let (ptU, adjU) := treeGet (0, 0) pa (i + t)
        ∀ j < m, adjU.testBit j = true → col.testBit j = true →
          acuteAll ptU chosen (treeGet (0, 0) pa j).1 = false
  | 0, i, u, h, t, ht, hut => by
    have ht0 : t = 0 := by rw [halfPow_eq, Nat.pow_zero] at ht; omega
    subst ht0
    simp only [Nat.add_zero]
    simp only [checkIndepF, testBit_zero_eq_mod2, hut, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] at h
    intro j hjm hadj hcol
    have hbad_bit : ((treeGet (0, 0) pa i).2 &&& col).testBit j = true := by
      rw [Nat.testBit_and, hadj, hcol]; rfl
    have hbad_ne0 : ((treeGet (0, 0) pa i).2 &&& col) ≠ 0 := fun hz => by
      rw [hz, Nat.zero_testBit] at hbad_bit; cases hbad_bit
    have hbeq0 : (((treeGet (0, 0) pa i).2 &&& col) == 0) = false := beq_false_of_ne hbad_ne0
    rw [hbeq0] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases chosen with
    | nil => simp at h
    | cons ch chs =>
      have hna := checkNoAcuteF_sound pa (ch :: chs) (treeGet (0, 0) pa i).1 dBit
        ((treeGet (0, 0) pa i).2 &&& col) 0 h j (by omega) hbad_bit
      simpa using hna
  | d + 1, i, u, h, t, ht, hut => by
    rw [halfPow_succ] at ht
    by_cases hu0 : u = 0
    · subst hu0
      rw [Nat.zero_testBit] at hut
      cases hut
    · have hubeq0 : (u == 0) = false := beq_false_of_ne hu0
      simp only [checkIndepF, hubeq0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      by_cases htl : t < halfPow d
      · have hlo_bit : (u &&& lowMask d).testBit t = true := by
          rw [testBit_and_lowMask, hut, decide_eq_true htl]; rfl
        have hlo_ne0 : (u &&& lowMask d) ≠ 0 := fun hz => by
          rw [hz, Nat.zero_testBit] at hlo_bit; cases hlo_bit
        have hlo_beq : ((u &&& lowMask d) == 0) = false := beq_false_of_ne hlo_ne0
        have h1 := h.1
        rw [hlo_beq] at h1
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        exact checkIndepF_sound pa chosen m dBit col htot d i (u &&& lowMask d) h1 t htl hlo_bit
      · let t' := t - halfPow d
        have ht'_lt : t' < halfPow d := by omega
        have hhi_bit : (u >>> halfPow d).testBit t' = true := by
          rw [testBit_shift_halfPow]
          have heq : t' + halfPow d = t := by dsimp only [t']; omega
          rwa [heq]
        have hhi_ne0 : (u >>> halfPow d) ≠ 0 := fun hz => by
          rw [hz, Nat.zero_testBit] at hhi_bit; cases hhi_bit
        have hhi_beq : ((u >>> halfPow d) == 0) = false := beq_false_of_ne hhi_ne0
        have h2 := h.2
        rw [hhi_beq] at h2
        simp only [Bool.false_eq_true, ↓reduceIte] at h2
        have ih := checkIndepF_sound pa chosen m dBit col htot d (i + halfPow d)
          (u >>> halfPow d) h2 t' ht'_lt hhi_bit
        have heq : i + halfPow d + t' = i + t := by dsimp only [t']; omega
        rwa [heq] at ih

private theorem checkColsCoverF_sound (pa : BTree (Nat × Nat)) (chosen : List Nat)
    (totalM dBit : Nat) (htot : totalM ≤ halfPow dBit) :
    ∀ (cols : List Nat) (need' rem u : Nat),
      checkColsCoverF pa chosen dBit need' rem u cols = true →
      ∀ (K : List Nat), K.Nodup →
        (∀ i ∈ K, i < totalM ∧ rem.testBit i = true ∧ u.testBit i = false) →
        (∀ i ∈ K, ∀ j ∈ K, i ≠ j →
          ((treeGet (0, 0) pa i).2).testBit j = true ∧
          acuteAll (treeGet (0, 0) pa i).1 chosen (treeGet (0, 0) pa j).1 = true) →
        K.length ≤ need'
  | [], _, _, _, h, K, _, hK, _ => by
    simp only [checkColsCoverF, beq_iff_eq] at h
    cases K with
    | nil => exact Nat.zero_le _
    | cons i _ =>
      have hi := hK i (.head _)
      have hbi := congrArg (fun m => m.testBit i) h
      rw [Nat.testBit_and, hi.2.1, hi.2.2] at hbi
      cases hbi
  | col :: cols, 0, _, _, h, _, _, _, _ => by
    simp [checkColsCoverF] at h
  | col :: cols, need'' + 1, rem, u, h, K, hnd, hK, hadj => by
    simp only [checkColsCoverF, Bool.and_eq_true] at h
    let K_in := K.filter (fun i => col.testBit i)
    let K_out := K.filter (fun i => !col.testBit i)
    have hsplit := filter_split_length K (fun _ => true) (fun i => col.testBit i)
    simp only [Bool.true_and, List.filter_eq_self.mpr (fun _ _ => rfl)] at hsplit
    have hin_le : K_in.length ≤ 1 := by
      apply nodup_length_le_one_of_all_eq K_in (nodup_filter_here _ hnd)
      intro i hi j hj
      rw [List.mem_filter] at hi hj
      by_cases hne : i = j
      · exact hne
      · have hi0 := hK i hi.1
        have hj0 := hK j hj.1
        have hna := checkIndepF_sound pa chosen totalM dBit col htot dBit 0 col h.1
          i (by omega) hi.2
        rw [Nat.zero_add] at hna
        have hadj_ij := hadj i hi.1 j hj.1 hne
        have hf := hna j hj0.1 hadj_ij.1 hj.2
        rw [hf] at hadj_ij
        cases hadj_ij.2
    have hout_le := checkColsCoverF_sound pa chosen totalM dBit htot cols need'' rem (u ||| col) h.2
      K_out (nodup_filter_here _ hnd)
      (fun i hi => by
        rw [List.mem_filter] at hi
        have hi0 := hK i hi.1
        have hcf : col.testBit i = false := by cases hc : col.testBit i <;> simp_all
        refine ⟨hi0.1, hi0.2.1, ?_⟩
        rw [Nat.testBit_or, hi0.2.2, hcf]; rfl)
      (fun i hi j hj hij =>
        hadj i (List.mem_filter.mp hi).1 j (List.mem_filter.mp hj).1 hij)
    dsimp only [K_in] at hin_le
    dsimp only [K_out] at hout_le
    omega

private theorem filterRemAdjF_lt (pa : BTree (Nat × Nat)) (chosen : List Nat) (ptV totalM : Nat) :
    ∀ (d b j : Nat), (∀ t, b.testBit t = true → j + t < totalM) →
      filterRemAdjF pa chosen ptV d b j < 2 ^ totalM
  | 0, b, j, hbd => by
    simp only [filterRemAdjF, testBit_zero_eq_mod2]
    by_cases hb0 : b.testBit 0 = true
    · simp only [hb0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hj_lt : j < totalM := by simpa using hbd 0 hb0
      split
      · rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by omega) hj_lt
      · exact Nat.two_pow_pos totalM
    · have hbf : b.testBit 0 = false := Bool.eq_false_iff.mpr hb0
      simp only [hbf, Bool.not_false, ↓reduceIte]
      exact Nat.two_pow_pos totalM
  | d + 1, b, j, hbd => by
    simp only [filterRemAdjF]
    by_cases hb0 : b = 0
    · subst hb0
      simp [Nat.two_pow_pos totalM]
    · have hbeq0 : (b == 0) = false := beq_false_of_ne hb0
      rw [hbeq0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply or_lt_pow2
      · split
        · exact Nat.two_pow_pos totalM
        · apply filterRemAdjF_lt
          intro t ht
          rw [testBit_and_lowMask, Bool.and_eq_true] at ht
          exact hbd t ht.1
      · split
        · exact Nat.two_pow_pos totalM
        · apply filterRemAdjF_lt
          intro t ht
          rw [testBit_shift_halfPow] at ht
          have := hbd (t + halfPow d) ht
          omega

private theorem testBit_filterRemAdjF (pa : BTree (Nat × Nat)) (chosen : List Nat) (ptV : Nat) :
    ∀ (d b j i : Nat),
      (filterRemAdjF pa chosen ptV d b j).testBit i = true ↔
        j ≤ i ∧ i < j + halfPow d ∧ b.testBit (i - j) = true ∧
        acuteAll ptV chosen (treeGet (0, 0) pa i).1 = true
  | 0, b, j, i => by
    simp only [filterRemAdjF, testBit_zero_eq_mod2]
    have hp0 : halfPow 0 = 1 := halfPow_eq 0
    by_cases hij : i = j
    · subst hij
      simp only [Nat.sub_self, hp0]
      cases hb0 : b.testBit 0
      · simp [Nat.zero_testBit]
      · cases ha : acuteAll ptV chosen (treeGet (0, 0) pa i).1
        · simp [Nat.zero_testBit]
        · simp [Nat.shiftLeft_eq, Nat.one_mul]
    · constructor
      · intro h
        cases hb0 : b.testBit 0
        · simp [hb0, Nat.zero_testBit] at h
        · simp only [hb0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h
            exact absurd h.symm hij
          · simp [Nat.zero_testBit] at h
      · intro h
        rw [hp0] at h
        omega
  | d + 1, 0, j, i => by
    simp [filterRemAdjF, Nat.zero_testBit]
  | d + 1, b, j, i => by
    by_cases hb0 : b = 0
    · subst hb0
      simp [filterRemAdjF, Nat.zero_testBit]
    · have hbeq0 : (b == 0) = false := beq_false_of_ne hb0
      simp only [filterRemAdjF, hbeq0, Bool.false_eq_true, ↓reduceIte,
        Nat.testBit_or, Bool.or_eq_true]
      have hlo_iff :
          (if (b &&& lowMask d) == 0 then 0
            else filterRemAdjF pa chosen ptV d (b &&& lowMask d) j).testBit i = true ↔
          j ≤ i ∧ i < j + halfPow d ∧ b.testBit (i - j) = true ∧
          acuteAll ptV chosen (treeGet (0, 0) pa i).1 = true := by
        by_cases hlo : (b &&& lowMask d) == 0
        · simp only [hlo, ↓reduceIte, Nat.zero_testBit]
          have hlo_z : b &&& lowMask d = 0 := beq_iff_eq.mp hlo
          constructor
          · intro h; cases h
          · rintro ⟨h1, h2, h3, _⟩
            have hbit : (b &&& lowMask d).testBit (i - j) = true := by
              rw [testBit_and_lowMask, h3, decide_eq_true (by omega)]; rfl
            rw [hlo_z, Nat.zero_testBit] at hbit
            cases hbit
        · simp only [hlo, Bool.false_eq_true, ↓reduceIte]
          rw [testBit_filterRemAdjF pa chosen ptV d (b &&& lowMask d) j i, testBit_and_lowMask]
          constructor
          · rintro ⟨h1, h2, h3, h4⟩
            rw [Bool.and_eq_true] at h3
            exact ⟨h1, h2, h3.1, h4⟩
          · rintro ⟨h1, h2, h3, h4⟩
            exact ⟨h1, h2, by rw [h3, decide_eq_true (by omega)]; rfl, h4⟩
      have hhi_iff :
          (if (b >>> halfPow d) == 0 then 0
            else filterRemAdjF pa chosen ptV d (b >>> halfPow d) (j + halfPow d)).testBit i = true ↔
          j + halfPow d ≤ i ∧ i < j + halfPow d + halfPow d ∧ b.testBit (i - j) = true ∧
          acuteAll ptV chosen (treeGet (0, 0) pa i).1 = true := by
        by_cases hhi : (b >>> halfPow d) == 0
        · simp only [hhi, ↓reduceIte, Nat.zero_testBit]
          have hhi_z : b >>> halfPow d = 0 := beq_iff_eq.mp hhi
          constructor
          · intro h; cases h
          · rintro ⟨h1, h2, h3, _⟩
            have hbit : (b >>> halfPow d).testBit (i - (j + halfPow d)) = true := by
              rw [testBit_shift_halfPow]
              have heq : i - (j + halfPow d) + halfPow d = i - j := by omega
              rwa [heq]
            rw [hhi_z, Nat.zero_testBit] at hbit
            cases hbit
        · simp only [hhi, Bool.false_eq_true, ↓reduceIte]
          rw [testBit_filterRemAdjF pa chosen ptV d (b >>> halfPow d) (j + halfPow d) i,
            testBit_shift_halfPow]
          constructor
          · rintro ⟨h1, h2, h3, h4⟩
            have heq : i - (j + halfPow d) + halfPow d = i - j := by omega
            rw [heq] at h3
            exact ⟨h1, by omega, h3, h4⟩
          · rintro ⟨h1, h2, h3, h4⟩
            have heq : i - (j + halfPow d) + halfPow d = i - j := by omega
            exact ⟨h1, by omega, by rwa [heq], h4⟩
      rw [hlo_iff, hhi_iff, halfPow_succ d]
      constructor
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
        · exact ⟨h1, by omega, h3, h4⟩
        · exact ⟨by omega, by omega, h3, h4⟩
      · rintro ⟨h1, h2, h3, h4⟩
        by_cases hlt : i < j + halfPow d
        · exact Or.inl ⟨h1, hlt, h3, h4⟩
        · exact Or.inr ⟨by omega, by omega, h3, h4⟩

private theorem degRemF_ge (pa : BTree (Nat × Nat)) (chosen : List Nat) (ptU : Nat) :
    ∀ (d j b : Nat) (L : List Nat),
      L.Nodup →
      (∀ k ∈ L, j ≤ k ∧ k < j + halfPow d ∧ b.testBit (k - j) = true ∧
        acuteAll ptU chosen (treeGet (0, 0) pa k).1 = true) →
      L.length ≤ degRemF pa chosen ptU d j b
  | 0, j, b, L, hnd, hL => by
    cases L with
    | nil => exact Nat.zero_le _
    | cons k rest =>
      have hk := hL k (.head _)
      have hp0 : halfPow 0 = 1 := halfPow_eq 0
      have hkj : k = j := by rw [hp0] at hk; omega
      subst hkj
      have hb0 : b.testBit 0 = true := by simpa using hk.2.2.1
      have hac : acuteAll ptU chosen (treeGet (0, 0) pa k).1 = true := hk.2.2.2
      have hall : ∀ x ∈ k :: rest, ∀ y ∈ k :: rest, x = y := by
        intro x hx y hy
        have hx0 := hL x hx
        have hy0 := hL y hy
        rw [hp0] at hx0 hy0
        omega
      have hle1 := nodup_length_le_one_of_all_eq (k :: rest) hnd hall
      simp only [degRemF, testBit_zero_eq_mod2, hb0, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hac]
      exact hle1
  | d + 1, j, b, L, hnd, hL => by
    by_cases hb0 : b = 0
    · subst hb0
      cases L with
      | nil => exact Nat.zero_le _
      | cons k _ =>
        have hk := hL k (.head _)
        rw [Nat.zero_testBit] at hk
        cases hk.2.2.1
    · have hbeq0 : (b == 0) = false := beq_false_of_ne hb0
      simp only [degRemF, hbeq0, Bool.false_eq_true, ↓reduceIte]
      let L_lo := L.filter (fun k => decide (k < j + halfPow d))
      let L_hi := L.filter (fun k => !decide (k < j + halfPow d))
      have hsplit := filter_split_length L (fun _ => true) (fun k => decide (k < j + halfPow d))
      simp only [Bool.true_and, List.filter_eq_self.mpr (fun _ _ => rfl)] at hsplit
      have hlo_le : L_lo.length ≤
          if (b &&& lowMask d) == 0 then 0 else degRemF pa chosen ptU d j (b &&& lowMask d) := by
        by_cases hlo : (b &&& lowMask d) == 0
        · simp only [hlo, ↓reduceIte]
          have hlo_z : b &&& lowMask d = 0 := beq_iff_eq.mp hlo
          have hnil : L_lo = [] := by
            rw [List.filter_eq_nil_iff]
            intro k hk hdec
            rw [decide_eq_true_eq] at hdec
            have hk0 := hL k hk
            have hbit : (b &&& lowMask d).testBit (k - j) = true := by
              rw [testBit_and_lowMask, hk0.2.2.1, decide_eq_true (by omega)]; rfl
            rw [hlo_z, Nat.zero_testBit] at hbit
            cases hbit
          rw [hnil]; exact Nat.le_refl 0
        · simp only [hlo, Bool.false_eq_true, ↓reduceIte]
          apply degRemF_ge pa chosen ptU d j (b &&& lowMask d) L_lo (nodup_filter_here _ hnd)
          intro k hk
          rw [List.mem_filter, decide_eq_true_eq] at hk
          have hk0 := hL k hk.1
          refine ⟨hk0.1, hk.2, ?_, hk0.2.2.2⟩
          rw [testBit_and_lowMask, hk0.2.2.1, decide_eq_true (by omega)]; rfl
      have hhi_le : L_hi.length ≤
          if (b >>> halfPow d) == 0 then 0
          else degRemF pa chosen ptU d (j + halfPow d) (b >>> halfPow d) := by
        by_cases hhi : (b >>> halfPow d) == 0
        · simp only [hhi, ↓reduceIte]
          have hhi_z : b >>> halfPow d = 0 := beq_iff_eq.mp hhi
          have hnil : L_hi = [] := by
            rw [List.filter_eq_nil_iff]
            intro k hk hdec
            have hkge : ¬ (k < j + halfPow d) := by
              cases h : decide (k < j + halfPow d)
              · exact of_decide_eq_false h
              · rw [h] at hdec; cases hdec
            have hk0 := hL k hk
            rw [halfPow_succ d] at hk0
            have hbit : (b >>> halfPow d).testBit (k - (j + halfPow d)) = true := by
              rw [testBit_shift_halfPow]
              have heq : k - (j + halfPow d) + halfPow d = k - j := by omega
              rw [heq]
              exact hk0.2.2.1
            rw [hhi_z, Nat.zero_testBit] at hbit
            cases hbit
          rw [hnil]; exact Nat.le_refl 0
        · simp only [hhi, Bool.false_eq_true, ↓reduceIte]
          apply degRemF_ge pa chosen ptU d (j + halfPow d) (b >>> halfPow d) L_hi
            (nodup_filter_here _ hnd)
          intro k hk
          rw [List.mem_filter] at hk
          have hkge : ¬ (k < j + halfPow d) := by
            cases h : decide (k < j + halfPow d)
            · exact of_decide_eq_false h
            · simp [h] at hk
          have hk0 := hL k hk.1
          rw [halfPow_succ d] at hk0
          have heq : k - (j + halfPow d) + halfPow d = k - j := by omega
          refine ⟨by omega, by omega, ?_, hk0.2.2.2⟩
          rw [testBit_shift_halfPow, heq]
          exact hk0.2.2.1
      dsimp only [L_lo, L_hi] at hlo_le hhi_le
      omega

private theorem checkCertF_sound (n d a b c : Nat) (ptsTree : BTree Nat) (hwf : ptsTree.SizeWF)
    (totalM dBit : Nat) (hlen : ptsTree.toList.length = totalM) (htot : totalM ≤ halfPow dBit) :
    ∀ (cert : Cert) (chosen : List Nat) (m need rem : Nat) (KIdxs : List Nat),
      checkCertF (buildPaTree n d a b c ptsTree 0 ptsTree) totalM dBit chosen m need rem cert = true →
      KIdxs.Nodup →
      need ≤ KIdxs.length →
      rem < 2 ^ totalM →
      bitWeight rem ≤ m →
      (∀ i ∈ KIdxs, rem.testBit i = true) →
      (∀ i ∈ KIdxs, ∀ j ∈ KIdxs, i ≠ j →
        compat n d a b c (treeGet 0 ptsTree i) (treeGet 0 ptsTree j) = true) →
      (∀ i ∈ KIdxs, ∀ j ∈ KIdxs, ∀ k ∈ KIdxs, i ≠ j → j ≠ k → i ≠ k →
        acute3Mask (treeGet 0 ptsTree i) (treeGet 0 ptsTree j) (treeGet 0 ptsTree k) = true) →
      (∀ ch ∈ chosen, ∀ i ∈ KIdxs, ∀ j ∈ KIdxs, i ≠ j →
        acute3Mask ch (treeGet 0 ptsTree i) (treeGet 0 ptsTree j) = true) →
      False
  | .S, _, m, need, rem, KIdxs, h, hnd, hneed, _, hbw, hrem_mem, _, _, _ => by
    simp only [checkCertF, Nat.blt_eq] at h
    have hk := nodup_length_le_bitWeight KIdxs rem hnd hrem_mem
    omega
  | .P v sub, chosen, m, need, rem, KIdxs, h, hnd, hneed, hrem_lt, hbw, hrem_mem,
      hcompat, hacute3, hchosen => by
    simp only [checkCertF] at h
    have hv_bit : rem.testBit v = true := by
      by_cases h0 : ((rem >>> v) &&& 1 == 0) = true
      · rw [h0] at h; simp at h
      · rw [shiftBit_zero_eq] at h0
        cases htv : rem.testBit v
        · simp [htv] at h0
        · rfl
    have hbeq0 : (((rem >>> v) &&& 1) == 0) = false := by
      rw [shiftBit_zero_eq, hv_bit]; rfl
    rw [hbeq0] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hv_lt : v < totalM := testBit_of_lt_pow2 hrem_lt hv_bit
    have hbw_clr : bitWeight (clearBit rem v) ≤ m - 1 := by
      have hc := bitWeight_clearBit hv_bit
      omega
    have hrem_clr_lt : clearBit rem v < 2 ^ totalM := clearBit_lt_pow2 hrem_lt
    by_cases hv_mem : v ∈ KIdxs
    · let pa := buildPaTree n d a b c ptsTree 0 ptsTree
      have hpa := treeGet_buildPaTree n d a b c ptsTree hwf v (by omega)
      dsimp only at hpa
      let K' := KIdxs.filter (fun k => decide (k ≠ v))
      have hflen := filter_ne_length_succ KIdxs (fun _ => true) v hnd hv_mem rfl
      simp only [Bool.true_and, List.filter_eq_self.mpr (fun _ _ => rfl)] at hflen
      have hK'_adj : ∀ k ∈ K', k < totalM ∧
          ((treeGet (0, 0) pa v).2 &&& rem).testBit k = true ∧
          acuteAll (treeGet (0, 0) pa v).1 chosen (treeGet (0, 0) pa k).1 = true := by
        intro k hk
        rw [List.mem_filter, decide_eq_true_eq] at hk
        have hk_rem : rem.testBit k = true := hrem_mem k hk.1
        have hk_lt : k < totalM := testBit_of_lt_pow2 hrem_lt hk_rem
        have hadj_vk : ((treeGet (0, 0) pa v).2).testBit k = true :=
          (adj_testBit_iff_compat n d a b c ptsTree hwf (by omega) (by omega)).mpr
            ⟨hk.2, hcompat v hv_mem k hk.1 hk.2.symm⟩
        have hpa_k := treeGet_buildPaTree n d a b c ptsTree hwf k (by omega)
        dsimp only at hpa_k
        have hac : acuteAll (treeGet (0, 0) pa v).1 chosen (treeGet (0, 0) pa k).1 = true := by
          rw [hpa.2.1, hpa_k.2.1, acuteAll_eq_true]
          intro ch hch
          exact hchosen ch hch v hv_mem k hk.1 hk.2.symm
        exact ⟨hk_lt, by rw [Nat.testBit_and, hadj_vk, hk_rem]; rfl, hac⟩
      have hK'_lt_need : K'.length < need - 1 := by
        cases chosen with
        | nil =>
          dsimp only at h
          split at h
          next hlow =>
            have hlt_bw := (popcntLt_eq_true _ _).mp hlow
            have hle := nodup_length_le_bitWeight K' ((treeGet (0, 0) pa v).2 &&& rem)
              (nodup_filter_here _ hnd) (fun k hk => (hK'_adj k hk).2.1)
            dsimp only [pa] at hle
            omega
          next => cases h
        | cons ch chs =>
          dsimp only at h
          split at h
          next hlow =>
            rw [Nat.blt_eq] at hlow
            have hle := degRemF_ge pa (ch :: chs) (treeGet (0, 0) pa v).1 dBit 0
              ((treeGet (0, 0) pa v).2 &&& rem) K' (nodup_filter_here _ hnd)
              (fun k hk => by
                have hk0 := hK'_adj k hk
                exact ⟨Nat.zero_le _, by omega, by simpa using hk0.2.1, hk0.2.2⟩)
            dsimp only [pa] at hle
            omega
          next => cases h
      dsimp only [K'] at hK'_lt_need
      omega
    · have hsub : checkCertF (buildPaTree n d a b c ptsTree 0 ptsTree) totalM dBit chosen
          (m - 1) need (clearBit rem v) sub = true :=
        bool_ite_true_right h
      exact checkCertF_sound n d a b c ptsTree hwf totalM dBit hlen htot sub chosen
        (m - 1) need (clearBit rem v) KIdxs hsub hnd hneed hrem_clr_lt hbw_clr
        (fun i hi => by
          have hiv : i ≠ v := fun heq => hv_mem (heq ▸ hi)
          simp [testBit_clearBit, hiv, hrem_mem i hi])
        hcompat hacute3 hchosen
  | .C cols, chosen, m, need, rem, KIdxs, h, hnd, hneed, hrem_lt, _, hrem_mem,
      hcompat, _, hchosen => by
    cases need with
    | zero => simp [checkCertF] at h
    | succ need' =>
      simp only [checkCertF] at h
      have hle := checkColsCoverF_sound (buildPaTree n d a b c ptsTree 0 ptsTree) chosen totalM dBit
        htot cols need' rem 0 h KIdxs hnd
        (fun i hi => ⟨testBit_of_lt_pow2 hrem_lt (hrem_mem i hi), hrem_mem i hi, Nat.zero_testBit i⟩)
        (fun i hi j hj hij => by
          have hi_lt : i < totalM := testBit_of_lt_pow2 hrem_lt (hrem_mem i hi)
          have hj_lt : j < totalM := testBit_of_lt_pow2 hrem_lt (hrem_mem j hj)
          have hadj : ((buildPaTree n d a b c ptsTree 0 ptsTree |> fun pa => treeGet (0, 0) pa i).2).testBit j = true :=
            (adj_testBit_iff_compat n d a b c ptsTree hwf (by omega) (by omega)).mpr
              ⟨hij.symm, hcompat i hi j hj hij⟩
          have hpai := treeGet_buildPaTree n d a b c ptsTree hwf i (by omega)
          have hpaj := treeGet_buildPaTree n d a b c ptsTree hwf j (by omega)
          dsimp only at hpai hpaj
          refine ⟨hadj, ?_⟩
          rw [hpai.2.1, hpaj.2.1, acuteAll_eq_true]
          intro ch hch
          exact hchosen ch hch i hi j hj hij)
      omega
  | .B v wo wi, chosen, m, need, rem, KIdxs, h, hnd, hneed, hrem_lt, hbw, hrem_mem,
      hcompat, hacute3, hchosen => by
    simp only [checkCertF] at h
    have hv_bit : rem.testBit v = true := by
      by_cases h0 : ((rem >>> v) &&& 1 == 0) = true
      · rw [h0] at h; simp at h
      · rw [shiftBit_zero_eq] at h0
        cases htv : rem.testBit v
        · simp [htv] at h0
        · rfl
    have hbeq0 : (((rem >>> v) &&& 1) == 0) = false := by
      rw [shiftBit_zero_eq, hv_bit]; rfl
    rw [hbeq0] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    have hv_lt : v < totalM := testBit_of_lt_pow2 hrem_lt hv_bit
    have hbw_clr : bitWeight (clearBit rem v) ≤ m - 1 := by
      have hc := bitWeight_clearBit hv_bit
      omega
    have hrem_clr_lt : clearBit rem v < 2 ^ totalM := clearBit_lt_pow2 hrem_lt
    by_cases hv_mem : v ∈ KIdxs
    · let pa := buildPaTree n d a b c ptsTree 0 ptsTree
      have hpa := treeGet_buildPaTree n d a b c ptsTree hwf v (by omega)
      dsimp only at hpa
      let remWo := clearBit rem v
      let remWi := filterRemAdjF pa chosen (treeGet (0, 0) pa v).1 dBit
        ((treeGet (0, 0) pa v).2 &&& remWo) 0
      let KWi := KIdxs.filter (fun k => decide (k ≠ v))
      have hflen := filter_ne_length_succ KIdxs (fun _ => true) v hnd hv_mem rfl
      simp only [Bool.true_and, List.filter_eq_self.mpr (fun _ _ => rfl)] at hflen
      have hremWi_lt : remWi < 2 ^ totalM :=
        filterRemAdjF_lt pa chosen (treeGet (0, 0) pa v).1 totalM dBit
          ((treeGet (0, 0) pa v).2 &&& remWo) 0 (fun t ht => by
            rw [Nat.testBit_and, Bool.and_eq_true] at ht
            rw [Nat.zero_add]
            exact testBit_of_lt_pow2 hrem_clr_lt ht.2)
      have hmWi : bitWeight remWi ≤ popcntAux totalM remWi 0 := by
        rw [popcntAux_eq totalM remWi 0 (bitWeight_le_of_lt_pow2 hremWi_lt), Nat.zero_add]
        exact Nat.le_refl _
      have hKWi_rem : ∀ k ∈ KWi, remWi.testBit k = true := by
        intro k hk
        rw [List.mem_filter, decide_eq_true_eq] at hk
        have hk_rem : rem.testBit k = true := hrem_mem k hk.1
        have hk_lt : k < totalM := testBit_of_lt_pow2 hrem_lt hk_rem
        have hk_wo : remWo.testBit k = true := by
          simp [remWo, testBit_clearBit, hk.2, hk_rem]
        have hk_adj : ((treeGet (0, 0) pa v).2).testBit k = true :=
          (adj_testBit_iff_compat n d a b c ptsTree hwf (by omega) (by omega)).mpr
            ⟨hk.2, hcompat v hv_mem k hk.1 hk.2.symm⟩
        have hpa_k := treeGet_buildPaTree n d a b c ptsTree hwf k (by omega)
        dsimp only at hpa_k
        have hk_ac : acuteAll (treeGet (0, 0) pa v).1 chosen (treeGet (0, 0) pa k).1 = true := by
          rw [hpa.2.1, hpa_k.2.1, acuteAll_eq_true]
          intro ch hch
          exact hchosen ch hch v hv_mem k hk.1 hk.2.symm
        rw [testBit_filterRemAdjF]
        refine ⟨Nat.zero_le _, by omega, ?_, hk_ac⟩
        rw [Nat.sub_zero, Nat.testBit_and, hk_adj, hk_wo]; rfl
      have hKWi_chosen : ∀ ch ∈ (treeGet (0, 0) pa v).1 :: chosen,
          ∀ i ∈ KWi, ∀ j ∈ KWi, i ≠ j →
            acute3Mask ch (treeGet 0 ptsTree i) (treeGet 0 ptsTree j) = true := by
        intro ch hch i hi j hj hij
        rw [List.mem_filter, decide_eq_true_eq] at hi hj
        rcases List.mem_cons.mp hch with rfl | hch'
        · rw [hpa.2.1]
          exact hacute3 v hv_mem i hi.1 j hj.1 hi.2.symm hij hj.2.symm
        · exact hchosen ch hch' i hi.1 j hj.1 hij
      exact checkCertF_sound n d a b c ptsTree hwf totalM dBit hlen htot wi
        ((treeGet (0, 0) pa v).1 :: chosen) (popcntAux totalM remWi 0) (need - 1) remWi KWi
        h.2 (nodup_filter_here _ hnd) (by dsimp only [KWi]; omega) hremWi_lt hmWi hKWi_rem
        (fun i hi j hj hij =>
          hcompat i (List.mem_filter.mp hi).1 j (List.mem_filter.mp hj).1 hij)
        (fun i hi j hj k hk hij hjk hik =>
          hacute3 i (List.mem_filter.mp hi).1 j (List.mem_filter.mp hj).1
            k (List.mem_filter.mp hk).1 hij hjk hik)
        hKWi_chosen
    · exact checkCertF_sound n d a b c ptsTree hwf totalM dBit hlen htot wo chosen
        (m - 1) need (clearBit rem v) KIdxs h.1 hnd hneed hrem_clr_lt hbw_clr
        (fun i hi => by
          have hiv : i ≠ v := fun heq => hv_mem (heq ▸ hi)
          simp [testBit_clearBit, hiv, hrem_mem i hi])
        hcompat hacute3 hchosen

private theorem checkRootF_sound (n need dBit d p q r0 r1 r2 r3 : Nat) (allPts : BTree Nat)
    (cert : Cert)
    (hcheck : checkRootF n need dBit allPts (d, p, q, r0, r1, r2, r3) cert = true)
    (KIdxs : List Nat) (hnd : KIdxs.Nodup) (hneed : need ≤ KIdxs.length) :
    let ptsTree := (filterTreeCount (rootPred n d p q r0 r1 r2 r3) allPts).2
    (ptsTree.SizeWF →
      (∀ i ∈ KIdxs, i < ptsTree.toList.length) →
      (∀ i ∈ KIdxs, ∀ j ∈ KIdxs, i ≠ j →
        compat n d (aMask d) (bMask d p q) (cMask d p q r0 r1 r2 r3)
          (treeGet 0 ptsTree i) (treeGet 0 ptsTree j) = true) →
      (∀ i ∈ KIdxs, ∀ j ∈ KIdxs, ∀ k ∈ KIdxs, i ≠ j → j ≠ k → i ≠ k →
        acute3Mask (treeGet 0 ptsTree i) (treeGet 0 ptsTree j) (treeGet 0 ptsTree k) = true) →
      False) := by
  intro ptsTree hwf hmem hcompat hacute3
  have hspec := filterTreeCount_spec (rootPred n d p q r0 r1 r2 r3) allPts
  let m := (filterTreeCount (rootPred n d p q r0 r1 r2 r3) allPts).1
  have hm_eq : m = ptsTree.toList.length := hspec.2.2
  simp only [checkRootF] at hcheck
  have htot : m ≤ halfPow dBit := by
    by_cases hle : m ≤ halfPow dBit
    · exact hle
    · have hnot : (!(decide (m ≤ halfPow dBit))) = true := by simp [hle]
      rw [hnot] at hcheck
      simp at hcheck
  have hnot_m : (!(decide (m ≤ halfPow dBit))) = false := by simp [htot]
  rw [hnot_m] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  have hallMask_lt : (1 <<< m) - 1 < 2 ^ m := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hp : 0 < 2 ^ m := Nat.two_pow_pos m
    omega
  have hallMask_bw : bitWeight ((1 <<< m) - 1) ≤ m := bitWeight_le_of_lt_pow2 hallMask_lt
  have hmem_bit : ∀ i ∈ KIdxs, ((1 <<< m) - 1).testBit i = true := by
    intro i hi
    rw [testBit_allOnes_sub, decide_eq_true_eq]
    exact hm_eq ▸ hmem i hi
  cases cert with
  | S =>
    simp only [Nat.blt_eq] at hcheck
    have hle := nodup_lt_length_le KIdxs m hnd (fun i hi => hm_eq ▸ hmem i hi)
    omega
  | C cols =>
    cases need with
    | zero => simp at hcheck
    | succ need' =>
      have hle := checkColsCoverDirect_sound n d (aMask d) (bMask d p q) (cMask d p q r0 r1 r2 r3)
        ptsTree hwf cols need' ((1 <<< m) - 1) 0 hcheck KIdxs hnd
        (fun i hi => ⟨hmem i hi, hmem_bit i hi, Nat.zero_testBit i⟩)
        hcompat
      omega
  | P v sub =>
    exact checkCertF_sound n d (aMask d) (bMask d p q) (cMask d p q r0 r1 r2 r3)
      ptsTree hwf m dBit hm_eq.symm htot (.P v sub) [] m need ((1 <<< m) - 1) KIdxs hcheck
      hnd hneed hallMask_lt hallMask_bw hmem_bit hcompat hacute3 (fun _ hch => by cases hch)
  | B v wo wi =>
    exact checkCertF_sound n d (aMask d) (bMask d p q) (cMask d p q r0 r1 r2 r3)
      ptsTree hwf m dBit hm_eq.symm htot (.B v wo wi) [] m need ((1 <<< m) - 1) KIdxs hcheck
      hnd hneed hallMask_lt hallMask_bw hmem_bit hcompat hacute3 (fun _ hch => by cases hch)

private theorem mem_enumRoots_of_canonical {n d p q r0 r1 r2 r3 : Nat}
    (hd2 : 2 ≤ d) (hdn : d < n) (hp1 : 1 ≤ p) (hphalf : p ≤ d / 2)
    (hq1 : 1 ≤ q) (hqnd : q ≤ n - d)
    (hwb_d : d ≤ p + q) (hdab_d : d ≤ d - p + q) (hwb_n : p + q < n)
    (hr0 : r0 ≤ p) (hr1 : r1 ≤ d - p) (hr2 : r2 ≤ q) (hr3 : r3 ≤ n - d - q)
    (hwc_wb : p + q ≤ r0 + r1 + r2 + r3) (hwc_n : r0 + r1 + r2 + r3 < n)
    (hc_ne0 : cMask d p q r0 r1 r2 r3 ≠ 0)
    (hc_nea : cMask d p q r0 r1 r2 r3 ≠ aMask d)
    (hc_neb : cMask d p q r0 r1 r2 r3 ≠ bMask d p q)
    (ha30_ac : acute3Zero (aMask d) (cMask d p q r0 r1 r2 r3) = true)
    (ha30_bc : acute3Zero (bMask d p q) (cMask d p q r0 r1 r2 r3) = true)
    (ha3m_abc : acute3Mask (aMask d) (bMask d p q) (cMask d p q r0 r1 r2 r3) = true)
    (hpop_ca : p + q ≤ popcnt n (cMask d p q r0 r1 r2 r3 ^^^ aMask d))
    (hpop_cb : d ≤ popcnt n (cMask d p q r0 r1 r2 r3 ^^^ bMask d p q)) :
    (d, p, q, r0, r1, r2, r3) ∈ enumRoots n := by
  unfold enumRoots
  rw [List.mem_flatMap]
  refine ⟨d, List.mem_range.mpr hdn, ?_⟩
  simp only [show ¬ (d < 2) by omega, ↓reduceIte, List.mem_flatMap]
  refine ⟨p, List.mem_range.mpr (by omega), ?_⟩
  simp only [show ¬ (p < 1) by omega, ↓reduceIte, List.mem_flatMap]
  refine ⟨q, List.mem_range.mpr (by omega), ?_⟩
  have hskip_q : (q < 1 || p + q < d || d - p + q < d || p + q ≥ n) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  simp only [hskip_q, Bool.false_eq_true, ↓reduceIte]
  rw [List.mem_flatMap]
  refine ⟨r0, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_flatMap]
  refine ⟨r1, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_flatMap]
  refine ⟨r2, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_flatMap]
  refine ⟨r3, List.mem_range.mpr (by omega), ?_⟩
  have hskip_c1 : (r0 + r1 + r2 + r3 < p + q || r0 + r1 + r2 + r3 ≥ n) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨by omega, by omega⟩
  have hskip_c2 : (cMask d p q r0 r1 r2 r3 == 0 || cMask d p q r0 r1 r2 r3 == aMask d ||
      cMask d p q r0 r1 r2 r3 == bMask d p q) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨hc_ne0, hc_nea⟩, hc_neb⟩
  have hskip_c3 : (!(acute3Zero (aMask d) (cMask d p q r0 r1 r2 r3) &&
      acute3Zero (bMask d p q) (cMask d p q r0 r1 r2 r3) &&
      acute3Mask (aMask d) (bMask d p q) (cMask d p q r0 r1 r2 r3))) = false := by
    simp [ha30_ac, ha30_bc, ha3m_abc]
  have hskip_c4 : (popcnt n (cMask d p q r0 r1 r2 r3 ^^^ aMask d) < p + q ||
      popcnt n (cMask d p q r0 r1 r2 r3 ^^^ bMask d p q) < d) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨by omega, by omega⟩
  simp only [hskip_c1, hskip_c2, hskip_c3, hskip_c4, Bool.false_eq_true, ↓reduceIte,
    List.mem_singleton]

theorem checkRootEntriesF_append (n need dBit : Nat) (allPts : BTree Nat)
    (e1 e2 : List RootEntry) :
    checkRootEntriesF n need dBit allPts (e1 ++ e2) =
      (checkRootEntriesF n need dBit allPts e1 && checkRootEntriesF n need dBit allPts e2) := by
  simp [checkRootEntriesF, List.all_append]

private theorem canonical_pts_ne {n d p q r0 r1 r2 r3 : Nat}
    (hd2 : 2 ≤ d) (hdn : d < n) (hphalf : p ≤ d / 2)
    (hq1 : 1 ≤ q) (hqnd : q ≤ n - d)
    (hr0 : r0 ≤ p) (hr1 : r1 ≤ d - p) (hr2 : r2 ≤ q) (hr3 : r3 ≤ n - d - q)
    (hc_ne0 : cMask d p q r0 r1 r2 r3 ≠ 0)
    (hc_nea : cMask d p q r0 r1 r2 r3 ≠ aMask d)
    (hc_neb : cMask d p q r0 r1 r2 r3 ≠ bMask d p q) :
    let pt0 := zeroPoint n
    let ptA := ofMask n (aMask d)
    let ptB := ofMask n (bMask d p q)
    let ptC := ofMask n (cMask d p q r0 r1 r2 r3)
    ptA ≠ pt0 ∧ ptB ≠ pt0 ∧ ptB ≠ ptA ∧ ptC ≠ pt0 ∧ ptC ≠ ptA ∧ ptC ≠ ptB := by
  have ha_lt : aMask d < 2 ^ n := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [aMask, testBit_allOnes_sub, decide_eq_false_iff_not]
    omega
  have hb_lt : bMask d p q < 2 ^ n := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [bMask, Nat.testBit_or, testBit_allOnes_sub, testBit_blockMask]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨by omega, by omega⟩
  have hc_lt : cMask d p q r0 r1 r2 r3 < 2 ^ n := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [cMask, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
      testBit_allOnes_sub, testBit_blockMask, testBit_blockMask, testBit_blockMask]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  have h0_lt : 0 < 2 ^ n := Nat.two_pow_pos n
  have h0_of : ofMask n 0 = zeroPoint n := by
    funext i; simp [ofMask, zeroPoint]
  have ha_ne0 : ofMask n (aMask d) ≠ zeroPoint n := fun h => by
    have hm := congrArg toMask h
    rw [← h0_of, toMask_ofMask ha_lt, toMask_ofMask h0_lt] at hm
    have hb0 := congrArg (fun m => m.testBit 0) hm
    rw [aMask, testBit_allOnes_sub, Nat.zero_testBit] at hb0
    simp [show 0 < d by omega] at hb0
  have hb_ne0 : ofMask n (bMask d p q) ≠ zeroPoint n := fun h => by
    have hm := congrArg toMask h
    rw [← h0_of, toMask_ofMask hb_lt, toMask_ofMask h0_lt] at hm
    have hbd := congrArg (fun m => m.testBit d) hm
    rw [bMask, Nat.testBit_or, testBit_allOnes_sub, testBit_blockMask, Nat.zero_testBit] at hbd
    simp [show d ≤ d ∧ d < d + q by omega] at hbd
  have hb_nea : ofMask n (bMask d p q) ≠ ofMask n (aMask d) := fun h => by
    have hm := congrArg toMask h
    rw [toMask_ofMask hb_lt, toMask_ofMask ha_lt] at hm
    have hbd := congrArg (fun m => m.testBit d) hm
    rw [bMask, aMask, Nat.testBit_or, testBit_allOnes_sub, testBit_blockMask,
      testBit_allOnes_sub] at hbd
    simp [show d ≤ d ∧ d < d + q by omega] at hbd
  have hc_ne0_p : ofMask n (cMask d p q r0 r1 r2 r3) ≠ zeroPoint n := fun h => hc_ne0 (by
    have hm := congrArg toMask h
    rwa [← h0_of, toMask_ofMask hc_lt, toMask_ofMask h0_lt] at hm)
  have hc_nea_p : ofMask n (cMask d p q r0 r1 r2 r3) ≠ ofMask n (aMask d) := fun h => hc_nea (by
    have hm := congrArg toMask h
    rwa [toMask_ofMask hc_lt, toMask_ofMask ha_lt] at hm)
  have hc_neb_p : ofMask n (cMask d p q r0 r1 r2 r3) ≠ ofMask n (bMask d p q) := fun h => hc_neb (by
    have hm := congrArg toMask h
    rwa [toMask_ofMask hc_lt, toMask_ofMask hb_lt] at hm)
  exact ⟨ha_ne0, hb_ne0, hb_nea, hc_ne0_p, hc_nea_p, hc_neb_p⟩

private theorem checkRootF_canonical_contra {n need dBit d p q r0 r1 r2 r3 : Nat}
    (cert : Cert)
    (hroot_f : checkRootF n need dBit (allMaskTree n 0) (d, p, q, r0, r1, r2, r3) cert = true)
    (hd2 : 2 ≤ d) (hdn : d < n) (hphalf : p ≤ d / 2) (hq1 : 1 ≤ q) (hqnd : q ≤ n - d)
    (hr0 : r0 ≤ p) (hr1 : r1 ≤ d - p) (hr2 : r2 ≤ q) (hr3 : r3 ≤ n - d - q)
    (hc_ne0 : cMask d p q r0 r1 r2 r3 ≠ 0)
    (hc_nea : cMask d p q r0 r1 r2 r3 ≠ aMask d)
    (hc_neb : cMask d p q r0 r1 r2 r3 ≠ bMask d p q)
    {S' : List (Point n)} (hS' : IsAcute S') (hS'_len : 4 + need ≤ S'.length)
    (hz' : zeroPoint n ∈ S') (ha' : ofMask n (aMask d) ∈ S')
    (hb' : ofMask n (bMask d p q) ∈ S') (hc' : ofMask n (cMask d p q r0 r1 r2 r3) ∈ S')
    (hpred : ∀ x ∈ S', x ≠ zeroPoint n → x ≠ ofMask n (aMask d) → x ≠ ofMask n (bMask d p q) →
      x ≠ ofMask n (cMask d p q r0 r1 r2 r3) → rootPred n d p q r0 r1 r2 r3 (toMask x) = true)
    (hcompat_S' : ∀ x y : Point n, x ∈ S' → y ∈ S' → x ≠ y →
      x ≠ zeroPoint n → x ≠ ofMask n (aMask d) → x ≠ ofMask n (bMask d p q) →
      x ≠ ofMask n (cMask d p q r0 r1 r2 r3) →
      y ≠ zeroPoint n → y ≠ ofMask n (aMask d) → y ≠ ofMask n (bMask d p q) →
      y ≠ ofMask n (cMask d p q r0 r1 r2 r3) →
      compat n d (aMask d) (bMask d p q) (cMask d p q r0 r1 r2 r3) (toMask x) (toMask y) = true) :
    False := by
  let pt0 := zeroPoint n
  let ptA := ofMask n (aMask d)
  let ptB := ofMask n (bMask d p q)
  let ptC := ofMask n (cMask d p q r0 r1 r2 r3)
  rcases canonical_pts_ne hd2 hdn hphalf hq1 hqnd hr0 hr1 hr2 hr3 hc_ne0 hc_nea hc_neb with
    ⟨ha_ne0, hb_ne0, hb_nea, hc_ne0_p, hc_nea_p, hc_neb_p⟩
  let R1 := S'.filter (fun x => decide (x ≠ pt0))
  let R2 := S'.filter (fun x => decide (x ≠ pt0) && decide (x ≠ ptA))
  let R3 := S'.filter (fun x => decide (x ≠ pt0) && decide (x ≠ ptA) && decide (x ≠ ptB))
  let R_pts := S'.filter (fun x =>
    decide (x ≠ pt0) && decide (x ≠ ptA) && decide (x ≠ ptB) && decide (x ≠ ptC))
  have hlen1 : R1.length + 1 = S'.length := by
    have hf := filter_ne_length_succ S' (fun _ => true) pt0 hS'.1 hz' rfl
    simpa [R1, List.filter_eq_self.mpr (fun _ _ => rfl)] using hf
  have hlen2 : R2.length + 1 = R1.length := by
    have hf := filter_ne_length_succ S' (fun x => decide (x ≠ pt0)) ptA hS'.1 ha'
      (decide_eq_true ha_ne0)
    simpa [R2, R1] using hf
  have hlen3 : R3.length + 1 = R2.length := by
    have hpB : (decide (ptB ≠ pt0) && decide (ptB ≠ ptA)) = true := by
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨hb_ne0, hb_nea⟩
    have hf := filter_ne_length_succ S' (fun x => decide (x ≠ pt0) && decide (x ≠ ptA)) ptB
      hS'.1 hb' hpB
    simpa [R3, R2] using hf
  have hlen4 : R_pts.length + 1 = R3.length := by
    have hpC : (decide (ptC ≠ pt0) && decide (ptC ≠ ptA) && decide (ptC ≠ ptB)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hc_ne0_p, hc_nea_p⟩, hc_neb_p⟩
    have hf := filter_ne_length_succ S'
      (fun x => decide (x ≠ pt0) && decide (x ≠ ptA) && decide (x ≠ ptB)) ptC
      hS'.1 hc' hpC
    simpa [R_pts, R3] using hf
  have hneed_R : need ≤ R_pts.length := by omega
  have hR_mem : ∀ x ∈ R_pts, x ∈ S' ∧ x ≠ pt0 ∧ x ≠ ptA ∧ x ≠ ptB ∧ x ≠ ptC := by
    intro x hx
    simp only [R_pts, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hx
    exact ⟨hx.1, hx.2.1.1.1, hx.2.1.1.2, hx.2.1.2, hx.2.2⟩
  have hpts_spec := filterTreeCount_spec (rootPred n d p q r0 r1 r2 r3) (allMaskTree n 0)
  let ptsTree := (filterTreeCount (rootPred n d p q r0 r1 r2 r3) (allMaskTree n 0)).2
  have hall_spec := allMaskTree_spec n 0
  have htoMask_mem : ∀ x ∈ R_pts, toMask x ∈ ptsTree.toList := by
    intro x hx
    rcases hR_mem x hx with ⟨hxS, hx0, hxa, hxb, hxc⟩
    rw [hpts_spec.2.1, List.mem_filter]
    refine ⟨(hall_spec.2.2 (toMask x)).mpr ⟨Nat.zero_le _, ?_⟩, hpred x hxS hx0 hxa hxb hxc⟩
    simpa [Nat.zero_add] using toMask_lt x
  let KIdxs := R_pts.map (fun x => ptsTree.toList.idxOf (toMask x))
  have hK_nd : KIdxs.Nodup := by
    apply nodup_map_of_mem_inj_here _ R_pts (nodup_filter_here _ hS'.1)
    intro x hx y hy hidx
    have hmx : ptsTree.toList.idxOf (toMask x) < ptsTree.toList.length :=
      List.idxOf_lt_length_of_mem (htoMask_mem x hx)
    have hmy : ptsTree.toList.idxOf (toMask y) < ptsTree.toList.length :=
      List.idxOf_lt_length_of_mem (htoMask_mem y hy)
    have hx_eq := List.getElem_idxOf hmx
    have hy_eq := List.getElem_idxOf hmy
    have hm_eq : toMask x = toMask y := by
      rw [← hx_eq, ← hy_eq]
      simp [hidx]
    have hof := congrArg (ofMask n) hm_eq
    rwa [ofMask_toMask, ofMask_toMask] at hof
  have hK_get : ∀ i ∈ KIdxs, ∃ x ∈ R_pts,
      i < ptsTree.toList.length ∧ treeGet 0 ptsTree i = toMask x := by
    intro i hi
    rcases List.mem_map.mp hi with ⟨x, hx, rfl⟩
    have hlt : ptsTree.toList.idxOf (toMask x) < ptsTree.toList.length :=
      List.idxOf_lt_length_of_mem (htoMask_mem x hx)
    refine ⟨x, hx, hlt, ?_⟩
    rw [treeGet_eq_getElem 0 ptsTree hpts_spec.1 _ hlt]
    exact List.getElem_idxOf hlt
  have hK_inj_x : ∀ {x y : Point n}, x ∈ R_pts → y ∈ R_pts →
      ptsTree.toList.idxOf (toMask x) ≠ ptsTree.toList.idxOf (toMask y) → x ≠ y := by
    intro x y _ _ hne heq
    apply hne
    rw [heq]
  exact checkRootF_sound n need dBit d p q r0 r1 r2 r3 (allMaskTree n 0)
    cert hroot_f KIdxs hK_nd (by simpa [KIdxs, List.length_map] using hneed_R)
    hpts_spec.1
    (fun i hi => by
      rcases hK_get i hi with ⟨_, _, hlt, _⟩
      exact hlt)
    (fun i hi j hj hij => by
      rcases List.mem_map.mp hi with ⟨x, hx, rfl⟩
      rcases List.mem_map.mp hj with ⟨y, hy, rfl⟩
      have hxy : x ≠ y := hK_inj_x hx hy hij
      rcases hR_mem x hx with ⟨hxS, hx0, hxa, hxb, hxc⟩
      rcases hR_mem y hy with ⟨hyS, hy0, hya, hyb, hyc⟩
      have hxlt : ptsTree.toList.idxOf (toMask x) < ptsTree.toList.length :=
        List.idxOf_lt_length_of_mem (htoMask_mem x hx)
      have hylt : ptsTree.toList.idxOf (toMask y) < ptsTree.toList.length :=
        List.idxOf_lt_length_of_mem (htoMask_mem y hy)
      rw [treeGet_eq_getElem 0 ptsTree hpts_spec.1 _ hxlt, List.getElem_idxOf hxlt,
        treeGet_eq_getElem 0 ptsTree hpts_spec.1 _ hylt, List.getElem_idxOf hylt]
      exact hcompat_S' x y hxS hyS hxy hx0 hxa hxb hxc hy0 hya hyb hyc)
    (fun i hi j hj k hk hij hjk hik => by
      rcases List.mem_map.mp hi with ⟨x, hx, rfl⟩
      rcases List.mem_map.mp hj with ⟨y, hy, rfl⟩
      rcases List.mem_map.mp hk with ⟨z, hz, rfl⟩
      have hxy : x ≠ y := hK_inj_x hx hy hij
      have hyz : y ≠ z := hK_inj_x hy hz hjk
      have hxz : x ≠ z := hK_inj_x hx hz hik
      have hxlt : ptsTree.toList.idxOf (toMask x) < ptsTree.toList.length :=
        List.idxOf_lt_length_of_mem (htoMask_mem x hx)
      have hylt : ptsTree.toList.idxOf (toMask y) < ptsTree.toList.length :=
        List.idxOf_lt_length_of_mem (htoMask_mem y hy)
      have hzlt : ptsTree.toList.idxOf (toMask z) < ptsTree.toList.length :=
        List.idxOf_lt_length_of_mem (htoMask_mem z hz)
      rw [treeGet_eq_getElem 0 ptsTree hpts_spec.1 _ hxlt, List.getElem_idxOf hxlt,
        treeGet_eq_getElem 0 ptsTree hpts_spec.1 _ hylt, List.getElem_idxOf hylt,
        treeGet_eq_getElem 0 ptsTree hpts_spec.1 _ hzlt, List.getElem_idxOf hzlt]
      exact acute3Mask_of_acute_list hS' (hR_mem x hx).1 (hR_mem y hy).1 (hR_mem z hz).1 hxy hyz hxz)

private theorem entries_mem_of_elem_fst (entries : List RootEntry)
    (rt : RootTuple) (h : (entries.map Prod.fst).elem rt = true) :
    ∃ cert, (rt, cert) ∈ entries := by
  have hm : rt ∈ entries.map Prod.fst := List.mem_of_elem_eq_true h
  rcases List.mem_map.mp hm with ⟨⟨rt', cert⟩, hentry, hfst⟩
  dsimp only at hfst
  subst hfst
  exact ⟨cert, hentry⟩

private theorem checkRootF_of_entries_mem (n need dBit : Nat) (entries : List RootEntry)
    (hverify : checkRootEntriesF n need dBit (allMaskTree n 0) entries = true)
    (rt : RootTuple) (cert : Cert) (hentry : (rt, cert) ∈ entries) :
    checkRootF n need dBit (allMaskTree n 0) rt cert = true :=
  List.all_eq_true.mp hverify (rt, cert) hentry

private theorem checkRootEntriesF_sound (n need dBit : Nat) (entries : List RootEntry)
    (hverify : checkRootEntriesF n need dBit (allMaskTree n 0) entries = true)
    (hcover : (enumRoots n).all (fun rt => (entries.map Prod.fst).elem rt) = true) :
    ∀ S : List (Point n), IsAcute S → S.length < 4 + need := by
  intro S hS
  apply Nat.lt_of_not_le
  intro h4_add
  have h4 : 4 ≤ S.length := by omega
  rcases exists_canonical_root hS h4 with
    ⟨d, p, q, r0, r1, r2, r3,
      hd2, hdn, hp1, hphalf, hq1, hqnd, hwb_d, hdab_d, hwb_n,
      hr0, hr1, hr2, hr3, hwc_wb, hwc_n,
      hc_ne0, hc_nea, hc_neb, ha30_ac, ha30_bc, ha3m_abc, hpop_ca, hpop_cb,
      S', hS', hS'_len, hz', ha', hb', hc', _, hpred, hcompat_S'⟩
  have hrt_enum : (d, p, q, r0, r1, r2, r3) ∈ enumRoots n :=
    mem_enumRoots_of_canonical hd2 hdn hp1 hphalf hq1 hqnd hwb_d hdab_d hwb_n
      hr0 hr1 hr2 hr3 hwc_wb hwc_n hc_ne0 hc_nea hc_neb ha30_ac ha30_bc ha3m_abc hpop_ca hpop_cb
  have helem : (entries.map Prod.fst).elem (d, p, q, r0, r1, r2, r3) = true :=
    List.all_eq_true.mp hcover _ hrt_enum
  rcases entries_mem_of_elem_fst entries (d, p, q, r0, r1, r2, r3) helem with ⟨cert, hentry⟩
  have hroot_f : checkRootF n need dBit (allMaskTree n 0) (d, p, q, r0, r1, r2, r3) cert = true :=
    checkRootF_of_entries_mem n need dBit entries hverify (d, p, q, r0, r1, r2, r3) cert hentry
  exact checkRootF_canonical_contra cert hroot_f hd2 hdn hphalf hq1 hqnd hr0 hr1 hr2 hr3
    hc_ne0 hc_nea hc_neb hS' (by omega) hz' ha' hb' hc' hpred hcompat_S'

end BinarySplitSoundness

section Exact8

def allBins8 : List RootEntry :=
  bin8_0 ++ bin8_1 ++ bin8_2 ++ bin8_3 ++ bin8_4 ++ bin8_5 ++
  bin8_6 ++ bin8_7 ++ bin8_8 ++ bin8_9 ++ bin8_10 ++ bin8_11 ++
  bin8_12 ++ bin8_13 ++ bin8_14 ++ bin8_15 ++ bin8_16 ++ bin8_17 ++
  bin8_18 ++ bin8_19 ++ bin8_20 ++ bin8_21 ++ bin8_22 ++ bin8_23

theorem verify8_all : checkRootEntriesF 8 7 7 allPts8 allBins8 = true := by
  unfold allBins8
  simp only [checkRootEntriesF_append,
    verify8_0, verify8_1, verify8_2, verify8_3, verify8_4, verify8_5,
    verify8_6, verify8_7, verify8_8, verify8_9, verify8_10, verify8_11,
    verify8_12, verify8_13, verify8_14, verify8_15, verify8_16, verify8_17,
    verify8_18, verify8_19, verify8_20, verify8_21, verify8_22, verify8_23,
    Bool.and_self]

theorem verify8_cover :
    (enumRoots 8).all (fun rt => (allBins8.map Prod.fst).elem rt) = true := by decide

theorem acuteUpperBound_8 : AcuteUpperBound 8 10 := fun S hS => by
  have h := checkRootEntriesF_sound 8 7 7 allBins8 verify8_all verify8_cover S hS
  omega

theorem exact_a_8 : HasAcuteSet 8 10 ∧ AcuteUpperBound 8 10 :=
  ⟨hasAcuteSet_8_10, acuteUpperBound_8⟩

theorem not_hasAcuteSet_8_11 : ¬ HasAcuteSet 8 11 :=
  not_hasAcuteSet_of_gt acuteUpperBound_8 (by decide)

end Exact8

end CubicAcuteSets

end
