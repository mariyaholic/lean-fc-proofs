module

/-!
# Cubic Acute Sets: Basic Definitions and Equivalence Theorems

Defines `Point n := Fin n → Bool`, integer coordinate vectors and inner products in `ℤ^n`,
the Boolean sandwich predicate, and `IsAcute` for duplicate-free lists of points in `{0, 1}^n`.
Proves equivalence between `IsAcute`, non-zero (strictly positive) inner products `(P - Q) · (R - Q)`,
impossibility of the Boolean sandwich `P ∩ R ⊆ Q ⊆ P ∪ R`, a decidable triple checker `isAcuteB`,
and the bitmask correspondence `ofMask` / `toMask`.
-/

@[expose] public section

namespace CubicAcuteSets

/-- A vertex of the `n`-dimensional unit hypercube `{0, 1}^n`. -/
abbrev Point (n : Nat) := Fin n → Bool

section PointHelpers

/-- Structural check of a Boolean predicate over `0, 1, ..., k - 1`. -/
def allBelowB (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => allBelowB f k && f k

theorem allBelowB_eq_true (f : Nat → Bool) :
    ∀ k, allBelowB f k = true ↔ ∀ i, i < k → f i = true
  | 0 => by
    constructor
    · intro _ i hi
      omega
    · intro _
      rfl
  | k + 1 => by
    simp only [allBelowB, Bool.and_eq_true, allBelowB_eq_true f k]
    constructor
    · rintro ⟨hk, fk⟩ i hi
      by_cases hlt : i < k
      · exact hk i hlt
      · have heq : i = k := by omega
        subst heq
        exact fk
    · intro h
      exact ⟨fun i hi => h i (by omega), h k (Nat.lt_succ_self k)⟩

def pointEqB {n : Nat} (p q : Point n) : Bool :=
  allBelowB (fun i => if h : i < n then p ⟨i, h⟩ == q ⟨i, h⟩ else true) n

theorem pointEqB_eq_true {n : Nat} (p q : Point n) :
    pointEqB p q = true ↔ p = q := by
  unfold pointEqB
  rw [allBelowB_eq_true]
  constructor
  · intro h
    funext ⟨i, hi⟩
    have := h i hi
    simp [hi] at this
    exact this
  · intro h i hi
    subst h
    simp [hi]

instance instDecidableEqPoint (n : Nat) : DecidableEq (Point n) := fun p q =>
  if h : pointEqB p q = true then
    isTrue ((pointEqB_eq_true p q).mp h)
  else
    isFalse (fun heq => h ((pointEqB_eq_true p q).mpr heq))

end PointHelpers

section IntegerInnerProduct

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

theorem sumIntBelow_nonneg (f : Nat → Int) :
    ∀ k, (∀ i, i < k → 0 ≤ f i) → 0 ≤ sumIntBelow f k
  | 0, _ => Int.le_refl 0
  | k + 1, h => by
    exact Int.add_nonneg (sumIntBelow_nonneg f k (fun i hi => h i (by omega)))
      (h k (Nat.lt_succ_self k))

theorem sumIntBelow_eq_zero_iff (f : Nat → Int) :
    ∀ k, (∀ i, i < k → 0 ≤ f i) → (sumIntBelow f k = 0 ↔ ∀ i, i < k → f i = 0)
  | 0, _ => by
    constructor
    · intro _ i hi
      omega
    · intro _
      rfl
  | k + 1, hnonneg => by
    change sumIntBelow f k + f k = 0 ↔ _
    have hsum : 0 ≤ sumIntBelow f k :=
      sumIntBelow_nonneg f k (fun i hi => hnonneg i (by omega))
    have hk : 0 ≤ f k := hnonneg k (Nat.lt_succ_self k)
    have ih := sumIntBelow_eq_zero_iff f k (fun i hi => hnonneg i (by omega))
    constructor
    · intro hsum0 i hi
      have h1 : sumIntBelow f k = 0 := by omega
      have h2 : f k = 0 := by omega
      by_cases hlt : i < k
      · exact ih.mp h1 i hlt
      · have heq : i = k := by omega
        subst heq
        exact h2
    · intro hall
      have h1 : sumIntBelow f k = 0 := ih.mpr (fun i hi => hall i (by omega))
      have h2 : f k = 0 := hall k (Nat.lt_succ_self k)
      omega

theorem diffZ_mul_nonneg {n : Nat} (p q r : Point n) (i : Fin n) :
    0 ≤ diffZ p q i * diffZ r q i := by
  simp only [diffZ, toIntVec]
  cases p i <;> cases q i <;> cases r i <;> decide

theorem diffZ_mul_eq_zero_iff {n : Nat} (p q r : Point n) (i : Fin n) :
    diffZ p q i * diffZ r q i = 0 ↔ ¬ (p i = r i ∧ q i ≠ p i) := by
  simp only [diffZ, toIntVec]
  cases p i <;> cases q i <;> cases r i <;> decide

theorem diffZ_mul_pos_iff {n : Nat} (p q r : Point n) (i : Fin n) :
    0 < diffZ p q i * diffZ r q i ↔ p i = r i ∧ q i ≠ p i := by
  simp only [diffZ, toIntVec]
  cases p i <;> cases q i <;> cases r i <;> decide

/-- Inner product `(p - q) · (r - q)` in `ℤ^n` is always non-negative for Boolean points. -/
theorem dotZ_diffZ_nonneg {n : Nat} (p q r : Point n) :
    0 ≤ dotZ (diffZ p q) (diffZ r q) := by
  unfold dotZ
  apply sumIntBelow_nonneg
  intro i hi
  simp only [hi, ↓reduceDIte]
  exact diffZ_mul_nonneg p q r ⟨i, hi⟩

/-- `p, q, r` form a right angle at `q` in `ℤ^n`. -/
def IsRightAngleZ {n : Nat} (p q r : Point n) : Prop :=
  dotZ (diffZ p q) (diffZ r q) = 0

/-- `p, q, r` form an acute angle at `q` in `ℤ^n`. -/
def IsAcuteAngleZ {n : Nat} (p q r : Point n) : Prop :=
  0 < dotZ (diffZ p q) (diffZ r q)

/-- Boolean sandwich condition `p ∩ r ⊆ q ⊆ p ∪ r`. -/
def IsSandwiched {n : Nat} (p q r : Point n) : Prop :=
  ∀ i : Fin n, ((p i && r i) = true → q i = true) ∧ (q i = true → (p i || r i) = true)

theorem isAcuteAngleZ_iff_not_rightAngleZ {n : Nat} (p q r : Point n) :
    IsAcuteAngleZ p q r ↔ ¬ IsRightAngleZ p q r := by
  have h := dotZ_diffZ_nonneg p q r
  unfold IsAcuteAngleZ IsRightAngleZ
  omega

theorem isRightAngleZ_iff_forall_coord {n : Nat} (p q r : Point n) :
    IsRightAngleZ p q r ↔ ∀ i : Fin n, ¬ (p i = r i ∧ q i ≠ p i) := by
  unfold IsRightAngleZ dotZ
  rw [sumIntBelow_eq_zero_iff]
  · constructor
    · intro h ⟨i, hi⟩
      have := h i hi
      simp only [hi, ↓reduceDIte] at this
      exact (diffZ_mul_eq_zero_iff p q r ⟨i, hi⟩).mp this
    · intro h i hi
      simp only [hi, ↓reduceDIte]
      exact (diffZ_mul_eq_zero_iff p q r ⟨i, hi⟩).mpr (h ⟨i, hi⟩)
  · intro i hi
    simp only [hi, ↓reduceDIte]
    exact diffZ_mul_nonneg p q r ⟨i, hi⟩

theorem isRightAngleZ_iff_isSandwiched {n : Nat} (p q r : Point n) :
    IsRightAngleZ p q r ↔ IsSandwiched p q r := by
  rw [isRightAngleZ_iff_forall_coord]
  unfold IsSandwiched
  constructor
  · intro h i
    have hi := h i
    cases hp : p i <;> cases hq : q i <;> cases hr : r i <;> simp_all
  · intro h i
    have hi := h i
    cases hp : p i <;> cases hq : q i <;> cases hr : r i <;> simp_all

theorem isAcuteAngleZ_iff_exists_coord {n : Nat} (p q r : Point n) :
    IsAcuteAngleZ p q r ↔ ∃ i : Fin n, p i = r i ∧ q i ≠ p i := by
  rw [isAcuteAngleZ_iff_not_rightAngleZ, isRightAngleZ_iff_forall_coord]
  constructor
  · intro h
    by_cases hex : ∃ i : Fin n, p i = r i ∧ q i ≠ p i
    · exact hex
    · exfalso
      apply h
      intro i hbad
      exact hex ⟨i, hbad⟩
  · rintro ⟨i, hi⟩ hforall
    exact hforall i hi

theorem isAcuteAngleZ_symm {n : Nat} {p q r : Point n} :
    IsAcuteAngleZ p q r → IsAcuteAngleZ r q p := by
  rw [isAcuteAngleZ_iff_exists_coord, isAcuteAngleZ_iff_exists_coord]
  rintro ⟨i, hpr, hqp⟩
  exact ⟨i, hpr.symm, fun h => hqp (h.trans hpr.symm)⟩

end IntegerInnerProduct

section AcuteSet

/-- A duplicate-free list of vertices in `{0, 1}^n` where every three distinct vertices determine
    only acute angles (equivalently, no right angle and no Boolean sandwich). -/
def IsAcute {n : Nat} (S : List (Point n)) : Prop :=
  S.Nodup ∧
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → q ≠ r → p ≠ r → IsAcuteAngleZ p q r

theorem isAcute_iff_no_rightAngleZ {n : Nat} (S : List (Point n)) :
    IsAcute S ↔
      S.Nodup ∧ ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → q ≠ r → p ≠ r →
        dotZ (diffZ p q) (diffZ r q) ≠ 0 := by
  unfold IsAcute
  constructor
  · rintro ⟨hnd, h⟩
    refine ⟨hnd, fun p hp q hq r hr hpq hqr hpr => ?_⟩
    exact (isAcuteAngleZ_iff_not_rightAngleZ p q r).mp (h p hp q hq r hr hpq hqr hpr)
  · rintro ⟨hnd, h⟩
    refine ⟨hnd, fun p hp q hq r hr hpq hqr hpr => ?_⟩
    exact (isAcuteAngleZ_iff_not_rightAngleZ p q r).mpr (h p hp q hq r hr hpq hqr hpr)

theorem isAcute_iff_no_sandwich {n : Nat} (S : List (Point n)) :
    IsAcute S ↔
      S.Nodup ∧ ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → q ≠ r → p ≠ r →
        ¬ IsSandwiched p q r := by
  rw [isAcute_iff_no_rightAngleZ]
  constructor
  · rintro ⟨hnd, h⟩
    refine ⟨hnd, fun p hp q hq r hr hpq hqr hpr hs => ?_⟩
    exact (h p hp q hq r hr hpq hqr hpr) ((isRightAngleZ_iff_isSandwiched p q r).mpr hs)
  · rintro ⟨hnd, h⟩
    refine ⟨hnd, fun p hp q hq r hr hpq hqr hpr hrz => ?_⟩
    exact (h p hp q hq r hr hpq hqr hpr) ((isRightAngleZ_iff_isSandwiched p q r).mp hrz)

theorem isAcute_iff_exists_coord {n : Nat} (S : List (Point n)) :
    IsAcute S ↔
      S.Nodup ∧ ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → q ≠ r → p ≠ r →
        ∃ i : Fin n, p i = r i ∧ q i ≠ p i := by
  unfold IsAcute
  constructor
  · rintro ⟨hnd, h⟩
    refine ⟨hnd, fun p hp q hq r hr hpq hqr hpr => ?_⟩
    exact (isAcuteAngleZ_iff_exists_coord p q r).mp (h p hp q hq r hr hpq hqr hpr)
  · rintro ⟨hnd, h⟩
    refine ⟨hnd, fun p hp q hq r hr hpq hqr hpr => ?_⟩
    exact (isAcuteAngleZ_iff_exists_coord p q r).mpr (h p hp q hq r hr hpq hqr hpr)

theorem isAcute_subset {n : Nat} {S T : List (Point n)}
    (hT : IsAcute T) (hnd : S.Nodup) (hsub : ∀ p ∈ S, p ∈ T) : IsAcute S :=
  ⟨hnd, fun p hp q hq r hr => hT.2 p (hsub p hp) q (hsub q hq) r (hsub r hr)⟩

theorem isAcute_cons_iff {n : Nat} {a : Point n} {S : List (Point n)} :
    IsAcute (a :: S) ↔
      a ∉ S ∧ IsAcute S ∧
      ∀ b ∈ S, ∀ c ∈ S, b ≠ c →
        IsAcuteAngleZ a b c ∧ IsAcuteAngleZ b a c ∧ IsAcuteAngleZ a c b := by
  constructor
  · intro ⟨hnd, h⟩
    rw [List.nodup_cons] at hnd
    refine ⟨hnd.1, ⟨hnd.2, fun p hp q hq r hr => h p (.tail _ hp) q (.tail _ hq) r (.tail _ hr)⟩, ?_⟩
    intro b hb c hc hbc
    have hab : a ≠ b := fun heq => hnd.1 (heq ▸ hb)
    have hac : a ≠ c := fun heq => hnd.1 (heq ▸ hc)
    exact ⟨
      h a (.head _) b (.tail _ hb) c (.tail _ hc) hab hbc hac,
      h b (.tail _ hb) a (.head _) c (.tail _ hc) hab.symm hac hbc,
      h a (.head _) c (.tail _ hc) b (.tail _ hb) hac hbc.symm hab⟩
  · rintro ⟨ha, ⟨hnd, hS⟩, hcross⟩
    refine ⟨List.nodup_cons.mpr ⟨ha, hnd⟩, ?_⟩
    intro p hp q hq r hr hpq hqr hpr
    rcases List.mem_cons.mp hp with hp_eq | hp
    · rw [hp_eq]
      rcases List.mem_cons.mp hq with hq_eq | hq
      · exact absurd (hp_eq.trans hq_eq.symm) hpq
      · rcases List.mem_cons.mp hr with hr_eq | hr
        · exact absurd (hp_eq.trans hr_eq.symm) hpr
        · exact (hcross q hq r hr hqr).1
    · rcases List.mem_cons.mp hq with hq_eq | hq
      · rw [hq_eq]
        rcases List.mem_cons.mp hr with hr_eq | hr
        · exact absurd (hq_eq.trans hr_eq.symm) hqr
        · exact (hcross p hp r hr hpr).2.1
      · rcases List.mem_cons.mp hr with hr_eq | hr
        · rw [hr_eq]
          exact isAcuteAngleZ_symm (hcross p hp q hq hpq).2.2
        · exact hS p hp q hq r hr hpq hqr hpr

end AcuteSet

section DecidableChecker

/-- Boolean witness check for `IsAcuteAngleZ p q r`. -/
def acuteAngleB {n : Nat} (p q r : Point n) : Bool :=
  !allBelowB (fun i => if h : i < n then !(p ⟨i, h⟩ == r ⟨i, h⟩ && q ⟨i, h⟩ != p ⟨i, h⟩) else true) n

theorem acuteAngleB_eq_true {n : Nat} (p q r : Point n) :
    acuteAngleB p q r = true ↔ IsAcuteAngleZ p q r := by
  rw [isAcuteAngleZ_iff_exists_coord]
  unfold acuteAngleB
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, allBelowB_eq_true]
  constructor
  · intro h
    by_cases hex : ∃ i : Fin n, p i = r i ∧ q i ≠ p i
    · exact hex
    · exfalso
      apply h
      intro i hi
      simp only [hi, ↓reduceDIte, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
        bne_eq_false_iff_eq]
      by_cases heq : p ⟨i, hi⟩ = r ⟨i, hi⟩
      · right
        by_cases hqp : q ⟨i, hi⟩ = p ⟨i, hi⟩
        · exact hqp
        · exact absurd ⟨⟨i, hi⟩, heq, hqp⟩ hex
      · exact Or.inl heq
  · rintro ⟨⟨i, hi⟩, hpr, hqp⟩ hforall
    have hfi := hforall i hi
    simp only [hi, ↓reduceDIte, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
      bne_eq_false_iff_eq] at hfi
    rcases hfi with hne | heq
    · exact hne hpr
    · exact hqp heq

def memPointB {n : Nat} (p : Point n) : List (Point n) → Bool
  | [] => false
  | x :: xs => pointEqB p x || memPointB p xs

theorem memPointB_eq_true {n : Nat} (p : Point n) :
    ∀ xs : List (Point n), memPointB p xs = true ↔ p ∈ xs
  | [] => by simp [memPointB]
  | x :: xs => by
    simp [memPointB, Bool.or_eq_true, pointEqB_eq_true, memPointB_eq_true p xs]

def checkTriplesWithB {n : Nat} (a b : Point n) : List (Point n) → Bool
  | [] => true
  | c :: cs =>
    acuteAngleB a b c && acuteAngleB b a c && acuteAngleB a c b && checkTriplesWithB a b cs

theorem checkTriplesWithB_eq_true {n : Nat} (a b : Point n) :
    ∀ cs : List (Point n),
      checkTriplesWithB a b cs = true ↔
        ∀ c ∈ cs, IsAcuteAngleZ a b c ∧ IsAcuteAngleZ b a c ∧ IsAcuteAngleZ a c b
  | [] => by simp [checkTriplesWithB]
  | c :: cs => by
    simp only [checkTriplesWithB, Bool.and_eq_true, acuteAngleB_eq_true, checkTriplesWithB_eq_true a b cs]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, hrest⟩ x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨h1, h2, h3⟩
      · exact hrest x hx
    · intro h
      have hc := h c (.head _)
      exact ⟨⟨⟨hc.1, hc.2.1⟩, hc.2.2⟩, fun x hx => h x (.tail _ hx)⟩

def checkPairsWithB {n : Nat} (a : Point n) : List (Point n) → Bool
  | [] => true
  | b :: bs => checkTriplesWithB a b bs && checkPairsWithB a bs

theorem checkPairsWithB_eq_true {n : Nat} (a : Point n) :
    ∀ bs : List (Point n), bs.Nodup →
      (checkPairsWithB a bs = true ↔
        ∀ b ∈ bs, ∀ c ∈ bs, b ≠ c →
          IsAcuteAngleZ a b c ∧ IsAcuteAngleZ b a c ∧ IsAcuteAngleZ a c b) := by
  intro bs
  induction bs with
  | nil =>
    intro _
    simp [checkPairsWithB]
  | cons b bs ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    simp only [checkPairsWithB, Bool.and_eq_true, checkTriplesWithB_eq_true, ih hnd.2]
    constructor
    · rintro ⟨htrip, hrest⟩ x hx y hy hxy
      rcases List.mem_cons.mp hx with hx_eq | hx
      · rw [hx_eq]
        rcases List.mem_cons.mp hy with hy_eq | hy
        · exact absurd (hx_eq.trans hy_eq.symm) hxy
        · exact htrip y hy
      · rcases List.mem_cons.mp hy with hy_eq | hy
        · rw [hy_eq]
          have h := htrip x hx
          exact ⟨h.2.2, isAcuteAngleZ_symm h.2.1, h.1⟩
        · exact hrest x hx y hy hxy
    · intro h
      refine ⟨fun c hc => ?_, fun x hx y hy hxy => h x (.tail _ hx) y (.tail _ hy) hxy⟩
      have hbc : b ≠ c := fun heq => hnd.1 (heq ▸ hc)
      exact h b (.head _) c (.tail _ hc) hbc

/-- Decidable Boolean check for `IsAcute`. -/
def isAcuteB {n : Nat} : List (Point n) → Bool
  | [] => true
  | a :: rest => !memPointB a rest && checkPairsWithB a rest && isAcuteB rest

theorem isAcuteB_iff {n : Nat} :
    ∀ S : List (Point n), isAcuteB S = true ↔ IsAcute S
  | [] => by
    simp [isAcuteB, IsAcute]
  | a :: rest => by
    simp only [isAcuteB, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      isAcuteB_iff rest, isAcute_cons_iff]
    have hmem : memPointB a rest ≠ true ↔ a ∉ rest := by
      rw [ne_eq, memPointB_eq_true]
    rw [hmem]
    constructor
    · rintro ⟨⟨ha, hpairs⟩, hrest⟩
      refine ⟨ha, hrest, ?_⟩
      exact (checkPairsWithB_eq_true a rest hrest.1).mp hpairs
    · rintro ⟨ha, hrest, hcross⟩
      exact ⟨⟨ha, (checkPairsWithB_eq_true a rest hrest.1).mpr hcross⟩, hrest⟩

instance instDecidableIsAcute {n : Nat} (S : List (Point n)) : Decidable (IsAcute S) :=
  if h : isAcuteB S = true then
    isTrue ((isAcuteB_iff S).mp h)
  else
    isFalse (fun hs => h ((isAcuteB_iff S).mpr hs))

end DecidableChecker

section BitmaskCorrespondence

/-- Decode a `Nat` bitmask into `Point n` (`fun i => x.testBit i`). -/
def ofMask (n : Nat) (x : Nat) : Point n :=
  fun i => x.testBit i.val

/-- Encode `Point n` as a `Nat` bitmask `< 2 ^ n`. -/
def toMaskAux {n : Nat} (p : Point n) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    toMaskAux p k + if h : k < n then (if p ⟨k, h⟩ then 2 ^ k else 0) else 0

def toMask {n : Nat} (p : Point n) : Nat :=
  toMaskAux p n

private theorem testBit_add_pow2 {a k j : Nat} (ha : a < 2 ^ k) :
    (a + 2 ^ k).testBit j = if j == k then true else a.testBit j := by
  by_cases hjk : j < k
  · have hne : (j == k) = false := beq_false_of_ne (Nat.ne_of_lt hjk)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hmod : (a + 2 ^ k) % 2 ^ k = a := by
      rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt ha]
    have h1 := Nat.testBit_mod_two_pow (a + 2 ^ k) k j
    rw [hmod] at h1
    simp only [hjk, decide_true, Bool.true_and] at h1
    have h2 := Nat.testBit_mod_two_pow a k j
    rw [Nat.mod_eq_of_lt ha] at h2
    simp only [hjk, decide_true, Bool.true_and] at h2
    exact h1.symm
  · by_cases heq : j = k
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte]
      have hdiv : (a + 2 ^ j) / 2 ^ j = 1 := by
        rw [Nat.add_comm]
        have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
        have h1 : (2 ^ j + a) / 2 ^ j = (2 ^ j * 1 + a) / 2 ^ j := by rw [Nat.mul_one]
        rw [h1, Nat.mul_add_div hpos, Nat.div_eq_of_lt ha]
      have h := Nat.testBit_div_two_pow (n := j) (a + 2 ^ j) 0
      simp only [Nat.zero_add] at h
      rw [← h, hdiv]
      rfl
    · have hgt : k + 1 ≤ j := by omega
      have hne : (j == k) = false := beq_false_of_ne heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hpow : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hgt
      have hlt1 : a + 2 ^ k < 2 ^ j := by
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
        omega
      have hlt2 : a < 2 ^ j := by omega
      rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

private theorem testBit_toMaskAux {n : Nat} (p : Point n) :
    ∀ k i, (toMaskAux p k).testBit i =
      if i < k then (if hn : i < n then p ⟨i, hn⟩ else false) else false
  | 0, i => by simp [toMaskAux]
  | k + 1, i => by
    have ih := testBit_toMaskAux p k
    have hklt : toMaskAux p k < 2 ^ k := by
      apply Nat.lt_pow_two_of_testBit
      intro j hj
      rw [ih j]
      have : ¬ (j < k) := by omega
      simp [this]
    by_cases hkn : k < n
    · by_cases hpk : p ⟨k, hkn⟩ = true
      · have heq : toMaskAux p (k + 1) = toMaskAux p k + 2 ^ k := by
          simp [toMaskAux, hkn, hpk]
        rw [heq, testBit_add_pow2 hklt, ih i]
        by_cases hik : i = k
        · subst hik
          simp [hkn, hpk]
        · have hne : (i == k) = false := beq_false_of_ne hik
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : i < k
          · have hlt1 : i < k + 1 := by omega
            simp [hlt, hlt1]
          · have hnot1 : ¬ (i < k + 1) := by omega
            simp [hlt, hnot1]
      · have hpfalse : p ⟨k, hkn⟩ = false := Bool.eq_false_iff.mpr hpk
        have heq : toMaskAux p (k + 1) = toMaskAux p k := by
          simp [toMaskAux, hkn, hpfalse]
        rw [heq, ih i]
        by_cases hik : i = k
        · subst hik
          simp [hkn, hpfalse]
        · by_cases hlt : i < k
          · have hlt1 : i < k + 1 := by omega
            simp [hlt, hlt1]
          · have hnot1 : ¬ (i < k + 1) := by omega
            simp [hlt, hnot1]
    · have heq : toMaskAux p (k + 1) = toMaskAux p k := by
        simp [toMaskAux, hkn]
      rw [heq, ih i]
      by_cases hik : i = k
      · subst hik
        simp [hkn]
      · by_cases hlt : i < k
        · have hlt1 : i < k + 1 := by omega
          simp [hlt, hlt1]
        · have hnot1 : ¬ (i < k + 1) := by omega
          simp [hlt, hnot1]

theorem toMask_lt {n : Nat} (p : Point n) : toMask p < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  unfold toMask
  rw [testBit_toMaskAux]
  have hnot : ¬ (i < n) := by omega
  simp [hnot]

theorem testBit_toMask {n : Nat} (p : Point n) (i : Nat) :
    (toMask p).testBit i = if h : i < n then p ⟨i, h⟩ else false := by
  unfold toMask
  rw [testBit_toMaskAux]
  by_cases hi : i < n <;> simp [hi]

theorem ofMask_toMask {n : Nat} (p : Point n) : ofMask n (toMask p) = p := by
  funext ⟨i, hi⟩
  simp [ofMask, testBit_toMask, hi]

theorem toMask_ofMask {n : Nat} {x : Nat} (hx : x < 2 ^ n) :
    toMask (ofMask n x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_toMask]
  by_cases hi : i < n
  · simp [ofMask, hi]
  · simp only [hi, ↓reduceDIte]
    have hge : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    exact (Nat.testBit_lt_two_pow (by omega : x < 2 ^ i)).symm

theorem ofMask_inj {n : Nat} {x y : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (heq : ofMask n x = ofMask n y) : x = y := by
  have := congrArg toMask heq
  rwa [toMask_ofMask hx, toMask_ofMask hy] at this

theorem ofMask_ne_of_ne {n : Nat} {x y : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (hne : x ≠ y) : ofMask n x ≠ ofMask n y :=
  fun heq => hne (ofMask_inj hx hy heq)

theorem mask_acute_iff {n : Nat} {x y z : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n) (hz : z < 2 ^ n) :
    ((x ^^^ y) &&& (z ^^^ y)) ≠ 0 ↔ IsAcuteAngleZ (ofMask n x) (ofMask n y) (ofMask n z) := by
  rw [isAcuteAngleZ_iff_exists_coord]
  constructor
  · intro hne
    by_cases hex : ∃ i : Fin n, ofMask n x i = ofMask n z i ∧ ofMask n y i ≠ ofMask n x i
    · exact hex
    · exfalso
      apply hne
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor, Nat.zero_testBit]
      by_cases hi : i < n
      · cases hxi : x.testBit i <;> cases hyi : y.testBit i <;> cases hzi : z.testBit i
        all_goals first | rfl | (exfalso; apply hex; exact ⟨⟨i, hi⟩, by simp [ofMask, hxi, hzi], by simp [ofMask, hxi, hyi]⟩)
      · have hle : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.testBit_lt_two_pow (by omega : x < 2 ^ i),
            Nat.testBit_lt_two_pow (by omega : y < 2 ^ i),
            Nat.testBit_lt_two_pow (by omega : z < 2 ^ i)]
        rfl
  · rintro ⟨⟨i, _hi⟩, hxz, hyx⟩ hzero
    have htb := congrArg (fun m => m.testBit i) hzero
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor, Nat.zero_testBit] at htb
    simp only [ofMask] at hxz hyx
    rw [hxz] at hyx
    cases hzi : z.testBit i <;> cases hyi : y.testBit i
    · exact hyx (hyi.trans hzi.symm)
    · rw [hxz, hzi, hyi] at htb; cases htb
    · rw [hxz, hzi, hyi] at htb; cases htb
    · exact hyx (hyi.trans hzi.symm)

def maskAcuteTripleB (x y z : Nat) : Bool :=
  ((x ^^^ y) &&& (z ^^^ y) != 0) &&
  ((y ^^^ x) &&& (z ^^^ x) != 0) &&
  ((x ^^^ z) &&& (y ^^^ z) != 0)

def checkMaskTriples (a b : Nat) : List Nat → Bool
  | [] => true
  | c :: cs => maskAcuteTripleB a b c && checkMaskTriples a b cs

def checkMaskPairs (a : Nat) : List Nat → Bool
  | [] => true
  | b :: bs => (a != b) && checkMaskTriples a b bs && checkMaskPairs a bs

def isAcuteMaskCore : List Nat → Bool
  | [] => true
  | a :: rest => checkMaskPairs a rest && isAcuteMaskCore rest

def allLtPow2 (n : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (x < 2 ^ n) && allLtPow2 n xs

/-- Decidable Boolean check for bitmask-encoded point sets in `{0, 1}^n`. -/
def isAcuteMaskB (n : Nat) (xs : List Nat) : Bool :=
  allLtPow2 n xs && isAcuteMaskCore xs

theorem allLtPow2_eq_true (n : Nat) :
    ∀ xs, allLtPow2 n xs = true ↔ ∀ x ∈ xs, x < 2 ^ n
  | [] => by simp [allLtPow2]
  | x :: xs => by
    simp [allLtPow2, Bool.and_eq_true, allLtPow2_eq_true n xs]

private theorem checkMaskTriples_eq_true {n : Nat} (a b : Nat) (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    ∀ cs : List Nat, (∀ c ∈ cs, c < 2 ^ n) →
      (checkMaskTriples a b cs = true ↔
        ∀ c ∈ cs,
          IsAcuteAngleZ (ofMask n a) (ofMask n b) (ofMask n c) ∧
          IsAcuteAngleZ (ofMask n b) (ofMask n a) (ofMask n c) ∧
          IsAcuteAngleZ (ofMask n a) (ofMask n c) (ofMask n b))
  | [], _ => by simp [checkMaskTriples]
  | c :: cs, hcs => by
    have hc : c < 2 ^ n := hcs c (.head _)
    have ih := checkMaskTriples_eq_true a b ha hb cs (fun x hx => hcs x (.tail _ hx))
    simp only [checkMaskTriples, maskAcuteTripleB, Bool.and_eq_true, bne_iff_ne,
      mask_acute_iff ha hb hc, mask_acute_iff hb ha hc, mask_acute_iff ha hc hb, ih]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, hrest⟩ x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨h1, h2, h3⟩
      · exact hrest x hx
    · intro h
      have hc' := h c (.head _)
      exact ⟨⟨⟨hc'.1, hc'.2.1⟩, hc'.2.2⟩, fun x hx => h x (.tail _ hx)⟩

private theorem checkMaskPairs_eq_true {n : Nat} (a : Nat) (ha : a < 2 ^ n) :
    ∀ bs : List Nat, (∀ b ∈ bs, b < 2 ^ n) → bs.Nodup →
      (checkMaskPairs a bs = true ↔
        a ∉ bs ∧
        ∀ b ∈ bs, ∀ c ∈ bs, b ≠ c →
          IsAcuteAngleZ (ofMask n a) (ofMask n b) (ofMask n c) ∧
          IsAcuteAngleZ (ofMask n b) (ofMask n a) (ofMask n c) ∧
          IsAcuteAngleZ (ofMask n a) (ofMask n c) (ofMask n b))
  | [], _, _ => by simp [checkMaskPairs]
  | b :: bs, hbs, hnd => by
    rw [List.nodup_cons] at hnd
    have hb : b < 2 ^ n := hbs b (.head _)
    have hbs' : ∀ x ∈ bs, x < 2 ^ n := fun x hx => hbs x (.tail _ hx)
    have ih := checkMaskPairs_eq_true a ha bs hbs' hnd.2
    simp only [checkMaskPairs, Bool.and_eq_true, bne_iff_ne,
      checkMaskTriples_eq_true a b ha hb bs hbs', ih]
    constructor
    · rintro ⟨⟨hab, htrip⟩, ⟨hanin, hrest⟩⟩
      refine ⟨fun hin => ?_, ?_⟩
      · rcases List.mem_cons.mp hin with hin_eq | hin
        · exact hab hin_eq
        · exact hanin hin
      · intro x hx y hy hxy
        rcases List.mem_cons.mp hx with hx_eq | hx
        · rw [hx_eq]
          rcases List.mem_cons.mp hy with hy_eq | hy
          · rw [hx_eq, hy_eq] at hxy; exact absurd rfl hxy
          · exact htrip y hy
        · rcases List.mem_cons.mp hy with hy_eq | hy
          · rw [hy_eq]
            have h := htrip x hx
            exact ⟨h.2.2, isAcuteAngleZ_symm h.2.1, h.1⟩
          · exact hrest x hx y hy hxy
    · rintro ⟨hanin, h⟩
      refine ⟨⟨fun heq => hanin (heq ▸ .head _), fun c hc => ?_⟩,
        ⟨fun hc => hanin (.tail _ hc), fun x hx y hy hxy => h x (.tail _ hx) y (.tail _ hy) hxy⟩⟩
      have hbc : b ≠ c := fun heq => hnd.1 (heq ▸ hc)
      exact h b (.head _) c (.tail _ hc) hbc

private theorem nodup_map_ofMask {n : Nat} :
    ∀ xs : List Nat, (∀ x ∈ xs, x < 2 ^ n) →
      (xs.Nodup ↔ (xs.map (ofMask n)).Nodup)
  | [], _ => by simp
  | x :: xs, hxs => by
    have hx : x < 2 ^ n := hxs x (.head _)
    have hxs' : ∀ y ∈ xs, y < 2 ^ n := fun y hy => hxs y (.tail _ hy)
    rw [List.map_cons, List.nodup_cons, List.nodup_cons, nodup_map_ofMask xs hxs']
    constructor
    · rintro ⟨hxnin, hnd⟩
      refine ⟨fun hin => ?_, hnd⟩
      rcases List.mem_map.mp hin with ⟨y, hy, heq⟩
      have hxy := ofMask_inj (hxs' y hy) hx heq
      subst hxy
      exact hxnin hy
    · rintro ⟨hmnin, hnd⟩
      refine ⟨fun hin => hmnin (List.mem_map.mpr ⟨x, hin, rfl⟩), hnd⟩

private theorem isAcuteMaskCore_eq_true {n : Nat} :
    ∀ xs : List Nat, (∀ x ∈ xs, x < 2 ^ n) →
      (isAcuteMaskCore xs = true ↔ IsAcute (xs.map (ofMask n)))
  | [], _ => by simp [isAcuteMaskCore, IsAcute]
  | a :: xs, hxs => by
    have ha : a < 2 ^ n := hxs a (.head _)
    have hxs' : ∀ x ∈ xs, x < 2 ^ n := fun x hx => hxs x (.tail _ hx)
    rw [isAcuteMaskCore, Bool.and_eq_true, isAcuteMaskCore_eq_true xs hxs', List.map_cons,
      isAcute_cons_iff]
    constructor
    · rintro ⟨hpairs, hrest⟩
      have hnd_xs : xs.Nodup := (nodup_map_ofMask xs hxs').mpr hrest.1
      have hp := (checkMaskPairs_eq_true a ha xs hxs' hnd_xs).mp hpairs
      refine ⟨?_, hrest, ?_⟩
      · intro hin
        rcases List.mem_map.mp hin with ⟨y, hy, heq⟩
        have hya := ofMask_inj (hxs' y hy) ha heq
        subst hya
        exact hp.1 hy
      · intro p hp_mem q hq_mem hpq
        rcases List.mem_map.mp hp_mem with ⟨u, hu, rfl⟩
        rcases List.mem_map.mp hq_mem with ⟨v, hv, rfl⟩
        have huv : u ≠ v := fun heq => hpq (by subst heq; rfl)
        exact hp.2 u hu v hv huv
    · rintro ⟨hanin, hrest, hcross⟩
      have hnd_xs : xs.Nodup := (nodup_map_ofMask xs hxs').mpr hrest.1
      refine ⟨(checkMaskPairs_eq_true a ha xs hxs' hnd_xs).mpr ⟨?_, ?_⟩, hrest⟩
      · intro hin
        exact hanin (List.mem_map.mpr ⟨a, hin, rfl⟩)
      · intro u hu v hv huv
        have hne : ofMask n u ≠ ofMask n v :=
          ofMask_ne_of_ne (hxs' u hu) (hxs' v hv) huv
        exact hcross (ofMask n u) (List.mem_map.mpr ⟨u, hu, rfl⟩)
          (ofMask n v) (List.mem_map.mpr ⟨v, hv, rfl⟩) hne

theorem isAcuteMaskB_iff (n : Nat) (xs : List Nat) :
    isAcuteMaskB n xs = true ↔ (∀ x ∈ xs, x < 2 ^ n) ∧ IsAcute (xs.map (ofMask n)) := by
  unfold isAcuteMaskB
  rw [Bool.and_eq_true, allLtPow2_eq_true]
  constructor
  · rintro ⟨hlt, hcore⟩
    exact ⟨hlt, (isAcuteMaskCore_eq_true xs hlt).mp hcore⟩
  · rintro ⟨hlt, hacute⟩
    exact ⟨hlt, (isAcuteMaskCore_eq_true xs hlt).mpr hacute⟩

/-- Refutation check: the three corners `00, 01, 10` in `{0, 1}^2` form a right angle at `00`. -/
theorem not_isAcute_rightAngle2 : ¬ IsAcute ([0, 1, 2].map (ofMask 2)) := by
  intro h
  have hlt : ∀ x ∈ ([0, 1, 2] : List Nat), x < 2 ^ 2 := by decide
  have htrue : isAcuteMaskB 2 [0, 1, 2] = true := (isAcuteMaskB_iff 2 [0, 1, 2]).mpr ⟨hlt, h⟩
  have hfalse : isAcuteMaskB 2 [0, 1, 2] = false := by decide
  rw [htrue] at hfalse
  cases hfalse

/-- Refutation check: duplicate vertices in `{0, 1}^1` are rejected by `IsAcute`. -/
theorem not_isAcute_duplicate1 : ¬ IsAcute ([0, 0].map (ofMask 1)) := by
  intro h
  have hlt : ∀ x ∈ ([0, 0] : List Nat), x < 2 ^ 1 := by decide
  have htrue : isAcuteMaskB 1 [0, 0] = true := (isAcuteMaskB_iff 1 [0, 0]).mpr ⟨hlt, h⟩
  have hfalse : isAcuteMaskB 1 [0, 0] = false := by decide
  rw [htrue] at hfalse
  cases hfalse

end BitmaskCorrespondence

end CubicAcuteSets

end
