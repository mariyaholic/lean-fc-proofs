module

public import CubicAcuteSets.Basic

/-!
# Cubic Acute Sets: Symmetries, Upper Bounds, and Composition Constructions

Formalizes symmetries (`xorPoint`, coordinate permutations), the general `2 ^ n` and `2 ^ (n - 1)`
upper bounds, Hamming distance `>= 2` and antichain properties with `0`, monotonicity `a(n + 1) >= a(n)`,
Bevan's `a(n + 2) >= a(n) + 1`, `a(k + 2m) >= a(k) * a(m)` (when `|A| <= |B|`), `a(3k) >= a(k)^2`,
`a(k + 2m + 3n) >= a(k) * a(m) * a(n)` (when `|A| <= |B| <= |C|`), and Harangi's Theorem 3.14 (`s = 2`).
-/

@[expose] public section

namespace CubicAcuteSets

section PointOps

/-- The all-false origin point in `{0, 1}^n`. -/
def zeroPoint (n : Nat) : Point n := fun _ => false

/-- The all-true point in `{0, 1}^n`. -/
def allOnes (n : Nat) : Point n := fun _ => true

/-- Coordinate-wise XOR reflection across `a`. -/
def xorPoint {n : Nat} (a p : Point n) : Point n :=
  fun i => a i != p i

/-- Cast a point across equal dimensions. -/
def castPoint {d1 d2 : Nat} (h : d1 = d2) (p : Point d1) : Point d2 :=
  fun i => p ⟨i.val, h ▸ i.isLt⟩

/-- Concatenate a `k1`-bit point and a `k2`-bit point into `k1 + k2` dimensions. -/
def appendPoint {k1 k2 : Nat} (p : Point k1) (q : Point k2) : Point (k1 + k2) :=
  fun i => if h : i.val < k1 then p ⟨i.val, h⟩ else q ⟨i.val - k1, by omega⟩

/-- Append one `false` coordinate at index `n`. -/
def padZero {n : Nat} (p : Point n) : Point (n + 1) :=
  fun i => if h : i.val < n then p ⟨i.val, h⟩ else false

/-- Append two constant Boolean coordinates at indices `n` and `n + 1`. -/
def padTwo {n : Nat} (b0 b1 : Bool) (p : Point n) : Point (n + 2) :=
  fun i =>
    if h : i.val < n then p ⟨i.val, h⟩
    else if i.val = n then b0
    else b1

/-- Drop the last coordinate in dimension `n + 1`. -/
def dropLast {n : Nat} (p : Point (n + 1)) : Point n :=
  fun i => p ⟨i.val, by omega⟩

/-- A permutation of `Fin n` given by forward and inverse maps. -/
structure CoordPerm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

/-- Permute coordinates of `p` via `π`. -/
def permPoint {n : Nat} (π : CoordPerm n) (p : Point n) : Point n :=
  fun i => p (π.toFun i)

/-- Safe list indexing returning `zeroPoint k` out of bounds. -/
def idxPoint {k : Nat} (A : List (Point k)) (i : Nat) : Point k :=
  (A[i]?).getD (zeroPoint k)

theorem idxPoint_eq {k : Nat} (A : List (Point k)) {i : Nat} (hi : i < A.length) :
    idxPoint A i = A[i]'hi := by
  simp [idxPoint, List.getElem?_eq_getElem hi]

private theorem getElem_inj_of_nodup {α : Type} :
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
    exact congrArg Nat.succ (getElem_inj_of_nodup hnd.2 (by simp at hi; omega) (by simp at hj; omega) heq)

theorem idxPoint_inj {k : Nat} {A : List (Point k)} (hnd : A.Nodup)
    {i j : Nat} (hi : i < A.length) (hj : j < A.length)
    (heq : idxPoint A i = idxPoint A j) : i = j := by
  rw [idxPoint_eq A hi, idxPoint_eq A hj] at heq
  exact getElem_inj_of_nodup hnd hi hj heq

theorem idxPoint_mem {k : Nat} {A : List (Point k)} {i : Nat} (hi : i < A.length) :
    idxPoint A i ∈ A := by
  rw [idxPoint_eq A hi]
  exact List.getElem_mem hi

theorem xorPoint_invol {n : Nat} (a p : Point n) :
    xorPoint a (xorPoint a p) = p := by
  funext i
  simp [xorPoint]

theorem xorPoint_inj {n : Nat} (a : Point n) {p q : Point n}
    (h : xorPoint a p = xorPoint a q) : p = q := by
  have := congrArg (xorPoint a) h
  rwa [xorPoint_invol, xorPoint_invol] at this

theorem xorPoint_self {n : Nat} (a : Point n) :
    xorPoint a a = zeroPoint n := by
  funext i
  simp [xorPoint, zeroPoint]

theorem isAcuteAngleZ_xorPoint {n : Nat} (a p q r : Point n) :
    IsAcuteAngleZ (xorPoint a p) (xorPoint a q) (xorPoint a r) ↔ IsAcuteAngleZ p q r := by
  rw [isAcuteAngleZ_iff_exists_coord, isAcuteAngleZ_iff_exists_coord]
  constructor <;> rintro ⟨i, hpr, hqp⟩
  · refine ⟨i, ?_, ?_⟩
    · simp only [xorPoint] at hpr
      cases ha : a i <;> cases hp : p i <;> cases hr : r i <;> simp_all
    · intro heq
      apply hqp
      simp [xorPoint, heq]
  · refine ⟨i, ?_, ?_⟩
    · simp [xorPoint, hpr]
    · simp only [xorPoint, ne_eq]
      cases ha : a i <;> cases hp : p i <;> cases hq : q i <;> simp_all

theorem castPoint_inj {d1 d2 : Nat} (h : d1 = d2) {p q : Point d1}
    (heq : castPoint h p = castPoint h q) : p = q := by
  funext ⟨i, hi⟩
  have := congrFun heq ⟨i, h ▸ hi⟩
  simpa [castPoint] using this

theorem isAcuteAngleZ_castPoint {d1 d2 : Nat} (h : d1 = d2) {p q r : Point d1} :
    IsAcuteAngleZ p q r → IsAcuteAngleZ (castPoint h p) (castPoint h q) (castPoint h r) := by
  rw [isAcuteAngleZ_iff_exists_coord, isAcuteAngleZ_iff_exists_coord]
  rintro ⟨⟨i, hi⟩, hpr, hqp⟩
  exact ⟨⟨i, h ▸ hi⟩, hpr, hqp⟩

theorem appendPoint_inj {k1 k2 : Nat} {p1 p2 : Point k1} {q1 q2 : Point k2}
    (h : appendPoint p1 q1 = appendPoint p2 q2) : p1 = p2 ∧ q1 = q2 := by
  constructor
  · funext ⟨i, hi⟩
    have := congrFun h ⟨i, by omega⟩
    simpa [appendPoint, hi] using this
  · funext ⟨i, hi⟩
    have := congrFun h ⟨k1 + i, by omega⟩
    have hnot : ¬ (k1 + i < k1) := by omega
    simpa [appendPoint, hnot] using this

theorem appendPoint_ne_left {k1 k2 : Nat} {p1 p2 : Point k1} (q1 q2 : Point k2)
    (hp : p1 ≠ p2) : appendPoint p1 q1 ≠ appendPoint p2 q2 :=
  fun h => hp (appendPoint_inj h).1

theorem appendPoint_ne_right {k1 k2 : Nat} (p1 p2 : Point k1) {q1 q2 : Point k2}
    (hq : q1 ≠ q2) : appendPoint p1 q1 ≠ appendPoint p2 q2 :=
  fun h => hq (appendPoint_inj h).2

theorem isAcuteAngleZ_append_left {k1 k2 : Nat} {p1 p2 p3 : Point k1}
    (q1 q2 q3 : Point k2) (h : IsAcuteAngleZ p1 p2 p3) :
    IsAcuteAngleZ (appendPoint p1 q1) (appendPoint p2 q2) (appendPoint p3 q3) := by
  rw [isAcuteAngleZ_iff_exists_coord] at h ⊢
  rcases h with ⟨⟨i, hi⟩, h13, h21⟩
  exact ⟨⟨i, by omega⟩, by simpa [appendPoint, hi] using h13, by simpa [appendPoint, hi] using h21⟩

theorem isAcuteAngleZ_append_right {k1 k2 : Nat} (p1 p2 p3 : Point k1)
    {q1 q2 q3 : Point k2} (h : IsAcuteAngleZ q1 q2 q3) :
    IsAcuteAngleZ (appendPoint p1 q1) (appendPoint p2 q2) (appendPoint p3 q3) := by
  rw [isAcuteAngleZ_iff_exists_coord] at h ⊢
  rcases h with ⟨⟨i, hi⟩, h13, h21⟩
  have hnot : ¬ (k1 + i < k1) := by omega
  exact ⟨⟨k1 + i, by omega⟩,
    by simpa [appendPoint, hnot] using h13,
    by simpa [appendPoint, hnot] using h21⟩

theorem isAcuteAngleZ_refl_ends {n : Nat} {p q : Point n} (hpq : p ≠ q) :
    IsAcuteAngleZ p q p := by
  rw [isAcuteAngleZ_iff_exists_coord]
  by_cases hex : ∃ i : Fin n, q i ≠ p i
  · rcases hex with ⟨i, hi⟩
    exact ⟨i, rfl, hi⟩
  · exfalso
    apply hpq
    funext i
    by_cases heq : q i = p i
    · exact heq.symm
    · exact False.elim (hex ⟨i, heq⟩)

theorem padZero_inj {n : Nat} {p q : Point n} (h : padZero p = padZero q) : p = q := by
  funext ⟨i, hi⟩
  have := congrFun h ⟨i, by omega⟩
  simpa [padZero, hi] using this

theorem isAcuteAngleZ_padZero {n : Nat} {p q r : Point n} (h : IsAcuteAngleZ p q r) :
    IsAcuteAngleZ (padZero p) (padZero q) (padZero r) := by
  rw [isAcuteAngleZ_iff_exists_coord] at h ⊢
  rcases h with ⟨⟨i, hi⟩, hpr, hqp⟩
  exact ⟨⟨i, by omega⟩, by simpa [padZero, hi] using hpr, by simpa [padZero, hi] using hqp⟩

theorem padTwo_inj {n : Nat} {b0 b1 : Bool} {p q : Point n}
    (h : padTwo b0 b1 p = padTwo b0 b1 q) : p = q := by
  funext ⟨i, hi⟩
  have := congrFun h ⟨i, by omega⟩
  simpa [padTwo, hi] using this

theorem isAcuteAngleZ_padTwo {n : Nat} (b0 b1 c0 c1 d0 d1 : Bool) {p q r : Point n}
    (h : IsAcuteAngleZ p q r) :
    IsAcuteAngleZ (padTwo b0 b1 p) (padTwo c0 c1 q) (padTwo d0 d1 r) := by
  rw [isAcuteAngleZ_iff_exists_coord] at h ⊢
  rcases h with ⟨⟨i, hi⟩, hpr, hqp⟩
  exact ⟨⟨i, by omega⟩, by simpa [padTwo, hi] using hpr, by simpa [padTwo, hi] using hqp⟩

theorem permPoint_inj {n : Nat} (π : CoordPerm n) {p q : Point n}
    (h : permPoint π p = permPoint π q) : p = q := by
  funext i
  have := congrFun h (π.invFun i)
  simpa [permPoint, π.right_inv] using this

theorem isAcuteAngleZ_permPoint {n : Nat} (π : CoordPerm n) {p q r : Point n}
    (h : IsAcuteAngleZ p q r) :
    IsAcuteAngleZ (permPoint π p) (permPoint π q) (permPoint π r) := by
  rw [isAcuteAngleZ_iff_exists_coord] at h ⊢
  rcases h with ⟨i, hpr, hqp⟩
  exact ⟨π.invFun i, by simpa [permPoint, π.right_inv] using hpr,
    by simpa [permPoint, π.right_inv] using hqp⟩

private theorem nodup_map_of_inj {α β : Type} (f : α → β)
    (hinj : ∀ x y, f x = f y → x = y) :
    ∀ l : List α, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj f hinj l hnd.2⟩
    intro hin
    rcases List.mem_map.mp hin with ⟨y, hy, heq⟩
    have hya := hinj y a heq
    subst hya
    exact hnd.1 hy

private theorem nodup_map_of_mem_inj {α β : Type} (f : α → β) :
    ∀ S : List α, S.Nodup → (∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) → (S.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: rest, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_mem_inj f rest hnd.2
      (fun x hx y hy => hinj x (.tail _ hx) y (.tail _ hy))⟩
    intro hin
    rcases List.mem_map.mp hin with ⟨q, hq, hfeq⟩
    have hqa := hinj q (.tail _ hq) a (.head _) hfeq
    subst hqa
    exact hnd.1 hq

theorem isAcute_map_of_inj_preserves {n m : Nat} (f : Point n → Point m)
    (hinj : ∀ x y, f x = f y → x = y)
    (hpres : ∀ p q r, IsAcuteAngleZ p q r → IsAcuteAngleZ (f p) (f q) (f r))
    {S : List (Point n)} (hS : IsAcute S) : IsAcute (S.map f) := by
  refine ⟨nodup_map_of_inj f hinj S hS.1, ?_⟩
  intro fp hfp fq hfq fr hfr hfpq hfqr hfpr
  rcases List.mem_map.mp hfp with ⟨p, hp, rfl⟩
  rcases List.mem_map.mp hfq with ⟨q, hq, rfl⟩
  rcases List.mem_map.mp hfr with ⟨r, hr, rfl⟩
  exact hpres p q r (hS.2 p hp q hq r hr
    (fun h => hfpq (congrArg f h))
    (fun h => hfqr (congrArg f h))
    (fun h => hfpr (congrArg f h)))

theorem isAcute_castPoint {d1 d2 : Nat} (h : d1 = d2) {S : List (Point d1)} (hS : IsAcute S) :
    IsAcute (S.map (castPoint h)) :=
  isAcute_map_of_inj_preserves (castPoint h) (fun _ _ heq => castPoint_inj h heq)
    (fun _ _ _ ha => isAcuteAngleZ_castPoint h ha) hS

end PointOps

section SymmetriesAndUpperBounds

/-- Existence of an acute set of cardinality `k` in dimension `n`. -/
def HasAcuteSet (n k : Nat) : Prop :=
  ∃ S : List (Point n), IsAcute S ∧ S.length = k

/-- Existence of an acute set containing `zeroPoint n` of cardinality `k` in dimension `n`. -/
def HasAcuteZeroSet (n k : Nat) : Prop :=
  ∃ S : List (Point n), IsAcute S ∧ zeroPoint n ∈ S ∧ S.length = k

/-- Upper bound predicate: every acute set in `{0, 1}^n` has size at most `u`. -/
def AcuteUpperBound (n u : Nat) : Prop :=
  ∀ S : List (Point n), IsAcute S → S.length ≤ u

/-- Pigeonhole principle on duplicate-free lists. -/
theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l1, l2, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (.head _)
    have hsub' : ∀ x ∈ l1, x ∈ l2.erase a := by
      intro x hx
      have hxa : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hsub x (.tail _ hx))
    have ih := length_le_of_nodup_subset l1 (l2.erase a) hnd.2 hsub'
    have hlen : (l2.erase a).length + 1 = l2.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l2.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

/-- General `2^n` cardinality bound for any duplicate-free list in `{0, 1}^n`. -/
theorem nodup_point_length_le_pow2 {n : Nat} (S : List (Point n)) (hnd : S.Nodup) :
    S.length ≤ 2 ^ n := by
  have hnd_masks : (S.map toMask).Nodup :=
    nodup_map_of_inj toMask (fun x y h => by
      have := congrArg (ofMask n) h
      rwa [ofMask_toMask, ofMask_toMask] at this) S hnd
  have hsub : ∀ x ∈ S.map toMask, x ∈ List.range (2 ^ n) := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
    exact List.mem_range.mpr (toMask_lt p)
  have hle := length_le_of_nodup_subset (S.map toMask) (List.range (2 ^ n)) hnd_masks hsub
  simpa [List.length_map, List.length_range] using hle

/-- Every acute set in `{0, 1}^n` has cardinality at most `2^n`. -/
theorem isAcute_length_le_pow2 {n : Nat} {S : List (Point n)} (hS : IsAcute S) :
    S.length ≤ 2 ^ n :=
  nodup_point_length_le_pow2 S hS.1

theorem isAcute_map_xorPoint {n : Nat} (a : Point n) {S : List (Point n)} (hS : IsAcute S) :
    IsAcute (S.map (xorPoint a)) :=
  isAcute_map_of_inj_preserves (xorPoint a) (fun _ _ h => xorPoint_inj a h)
    (fun p q r h => (isAcuteAngleZ_xorPoint a p q r).mpr h) hS

theorem isAcute_map_perm {n : Nat} (π : CoordPerm n) {S : List (Point n)} (hS : IsAcute S) :
    IsAcute (S.map (permPoint π)) :=
  isAcute_map_of_inj_preserves (permPoint π) (fun _ _ h => permPoint_inj π h)
    (fun _ _ _ h => isAcuteAngleZ_permPoint π h) hS

/-- Any non-empty acute set can be XOR-translated to contain `zeroPoint n`. -/
theorem exists_isAcute_zero_mem {n : Nat} {S : List (Point n)}
    (hS : IsAcute S) (hne : S ≠ []) :
    ∃ T : List (Point n), IsAcute T ∧ zeroPoint n ∈ T ∧ T.length = S.length := by
  cases S with
  | nil => exact absurd rfl hne
  | cons a rest =>
    refine ⟨(a :: rest).map (xorPoint a), isAcute_map_xorPoint a hS, ?_, by simp⟩
    rw [List.mem_map]
    exact ⟨a, .head _, xorPoint_self a⟩

theorem hasAcuteSet_iff_zero_mem {n k : Nat} (hk : 0 < k) :
    HasAcuteSet n k ↔ HasAcuteZeroSet n k := by
  constructor
  · rintro ⟨S, hS, hlen⟩
    have hne : S ≠ [] := fun h => by subst h; simp at hlen; omega
    rcases exists_isAcute_zero_mem hS hne with ⟨T, hT, hzero, hTlen⟩
    exact ⟨T, hT, hzero, hTlen.trans hlen⟩
  · rintro ⟨T, hT, _, hlen⟩
    exact ⟨T, hT, hlen⟩

private theorem exists_third_mem {α : Type} [DecidableEq α] {S : List α} (hnd : S.Nodup)
    (hlen : 3 ≤ S.length) (p q : α) : ∃ r ∈ S, r ≠ p ∧ r ≠ q := by
  by_cases hex : ∃ r ∈ S, r ≠ p ∧ r ≠ q
  · exact hex
  · exfalso
    have hsub : ∀ r ∈ S, r ∈ [p, q] := by
      intro r hr
      by_cases hrp : r = p
      · simp [hrp]
      · by_cases hrq : r = q
        · simp [hrq]
        · exact False.elim (hex ⟨r, hr, hrp, hrq⟩)
    have hle := length_le_of_nodup_subset S [p, q] hnd hsub
    simp at hle
    omega

/-- In an acute set of size at least 3, any two distinct points differ in at least 2 coordinates. -/
theorem exists_two_diff_coords_of_isAcute {n : Nat} {S : List (Point n)}
    (hS : IsAcute S) (hlen : 3 ≤ S.length)
    {p q : Point n} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) :
    ∃ i j : Fin n, i ≠ j ∧ p i ≠ q i ∧ p j ≠ q j := by
  have h1 : ∃ i : Fin n, p i ≠ q i := by
    by_cases hex : ∃ i : Fin n, p i ≠ q i
    · exact hex
    · exfalso
      apply hpq
      funext i
      by_cases hi : p i = q i
      · exact hi
      · exact False.elim (hex ⟨i, hi⟩)
  rcases h1 with ⟨i, hi⟩
  by_cases h2 : ∃ j : Fin n, j ≠ i ∧ p j ≠ q j
  · rcases h2 with ⟨j, hji, hj⟩
    exact ⟨i, j, hji.symm, hi, hj⟩
  · exfalso
    have honly : ∀ j : Fin n, j ≠ i → p j = q j := by
      intro j hji
      by_cases hpeq : p j = q j
      · exact hpeq
      · exact False.elim (h2 ⟨j, hji, hpeq⟩)
    rcases exists_third_mem hS.1 hlen p q with ⟨r, hr, hrp, hrq⟩
    by_cases hrip : r i = p i
    · have hangle := hS.2 q hq p hp r hr hpq.symm hrp.symm hrq.symm
      rw [isAcuteAngleZ_iff_exists_coord] at hangle
      rcases hangle with ⟨j, hqr, hpq_j⟩
      by_cases hji : j = i
      · subst hji
        exact hi (hrip.symm.trans hqr.symm)
      · exact hpq_j (honly j hji)
    · have hriq : r i = q i := by
        cases hp_i : p i <;> cases hq_i : q i <;> cases hr_i : r i <;> simp_all
      have hangle := hS.2 p hp q hq r hr hpq hrq.symm hrp.symm
      rw [isAcuteAngleZ_iff_exists_coord] at hangle
      rcases hangle with ⟨j, hpr, hqp_j⟩
      by_cases hji : j = i
      · subst hji
        exact hi (hpr.trans hriq)
      · exact hqp_j (honly j hji).symm

/-- For every `n >= 2`, an acute set in `{0, 1}^n` has cardinality at most `2^(n - 1)`. -/
theorem isAcute_length_le_pow2_pred :
    ∀ {n : Nat} {S : List (Point n)}, 2 ≤ n → IsAcute S → S.length ≤ 2 ^ (n - 1)
  | 0, _, hn, _ => by omega
  | 1, _, hn, _ => by omega
  | m + 2, S, _, hS => by
    have hm : m + 2 - 1 = m + 1 := by omega
    rw [hm]
    by_cases hle2 : S.length ≤ 2
    · have hp : 2 ≤ 2 ^ (m + 1) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have hlen3 : 3 ≤ S.length := by omega
      have hinj_drop : ∀ p ∈ S, ∀ q ∈ S, dropLast p = dropLast q → p = q := by
        intro p hp q hq hdeq
        by_cases hpq : p = q
        · exact hpq
        · exfalso
          rcases exists_two_diff_coords_of_isAcute hS hlen3 hp hq hpq with
            ⟨i, j, hij, hpi, hpj⟩
          by_cases hi : i.val < m + 1
          · have hi_eq := congrFun hdeq ⟨i.val, hi⟩
            exact hpi (by simpa [dropLast] using hi_eq)
          · have hj_lt : j.val < m + 1 := by
              have := i.isLt
              have := j.isLt
              have hne : i.val ≠ j.val := fun heq => hij (Fin.ext heq)
              omega
            have hj_eq := congrFun hdeq ⟨j.val, hj_lt⟩
            exact hpj (by simpa [dropLast] using hj_eq)
      have hnd_drop : (S.map dropLast).Nodup :=
        nodup_map_of_mem_inj dropLast S hS.1 hinj_drop
      have hle := nodup_point_length_le_pow2 (S.map dropLast) hnd_drop
      simpa [List.length_map] using hle

/-- If `zeroPoint n ∈ S`, every two distinct nonzero points of `S` are incomparable as subsets. -/
theorem antichain_of_zero_mem {n : Nat} {S : List (Point n)}
    (hS : IsAcute S) (h0 : zeroPoint n ∈ S)
    {p q : Point n} (hp : p ∈ S) (hq : q ∈ S)
    (hp0 : p ≠ zeroPoint n) (hq0 : q ≠ zeroPoint n) (hpq : p ≠ q) :
    ∃ i : Fin n, p i = true ∧ q i = false := by
  have hangle := hS.2 (zeroPoint n) h0 p hp q hq hp0.symm hpq hq0.symm
  rw [isAcuteAngleZ_iff_exists_coord] at hangle
  rcases hangle with ⟨i, h0q, hp0_i⟩
  have hqi_false : q i = false := by simpa [zeroPoint] using h0q.symm
  have hpi_true : p i = true := by
    cases hpi : p i with
    | false => exact False.elim (hp0_i (by simp [zeroPoint, hpi]))
    | true => rfl
  exact ⟨i, hpi_true, hqi_false⟩

/-- If `zeroPoint n ∈ S`, any two distinct nonzero points of `S` share at least one true coordinate. -/
theorem intersecting_of_zero_mem {n : Nat} {S : List (Point n)}
    (hS : IsAcute S) (h0 : zeroPoint n ∈ S)
    {p q : Point n} (hp : p ∈ S) (hq : q ∈ S)
    (hp0 : p ≠ zeroPoint n) (hq0 : q ≠ zeroPoint n) (hpq : p ≠ q) :
    ∃ i : Fin n, p i = true ∧ q i = true := by
  have hangle := hS.2 p hp (zeroPoint n) h0 q hq hp0 hq0.symm hpq
  rw [isAcuteAngleZ_iff_exists_coord] at hangle
  rcases hangle with ⟨i, hpq_i, h0p_i⟩
  have hpi_true : p i = true := by
    cases hpi : p i with
    | false => exact False.elim (h0p_i (by simp [zeroPoint, hpi]))
    | true => rfl
  exact ⟨i, hpi_true, hpq_i ▸ hpi_true⟩

/-- No acute set contains both `zeroPoint n`, `allOnes n`, and a third point. -/
theorem no_allOnes_with_zero {n : Nat} {S : List (Point n)}
    (hS : IsAcute S) (h0 : zeroPoint n ∈ S) (h1 : allOnes n ∈ S) :
    S.length ≤ 2 := by
  by_cases hle : S.length ≤ 2
  · exact hle
  · exfalso
    have hgt : 3 ≤ S.length := by omega
    have h01 : zeroPoint n ≠ allOnes n := by
      intro heq
      have hn0 : n = 0 := by
        by_cases hz : n = 0
        · exact hz
        · have hne := congrFun heq ⟨0, by omega⟩
          simp [zeroPoint, allOnes] at hne
      subst hn0
      have hle0 := isAcute_length_le_pow2 hS
      omega
    rcases exists_third_mem hS.1 hgt (zeroPoint n) (allOnes n) with ⟨r, hr, hr0, hr1⟩
    have hbad := hS.2 (zeroPoint n) h0 r hr (allOnes n) h1 hr0.symm hr1 h01
    rw [isAcuteAngleZ_iff_exists_coord] at hbad
    rcases hbad with ⟨i, h01_i, _⟩
    simp [zeroPoint, allOnes] at h01_i

end SymmetriesAndUpperBounds

section MonotonicityAndBevanAddTwo

/-- Embedding into `{0, 1}^{n + 1}` preserves acuteness and cardinality. -/
def liftPadZero {n : Nat} (S : List (Point n)) : List (Point (n + 1)) :=
  S.map padZero

theorem isAcute_liftPadZero {n : Nat} {S : List (Point n)} (hS : IsAcute S) :
    IsAcute (liftPadZero S) :=
  isAcute_map_of_inj_preserves padZero (fun _ _ h => padZero_inj h)
    (fun _ _ _ h => isAcuteAngleZ_padZero h) hS

@[simp] theorem liftPadZero_length {n : Nat} (S : List (Point n)) :
    (liftPadZero S).length = S.length :=
  List.length_map _

theorem hasAcuteSet_mono {n k : Nat} : HasAcuteSet n k → HasAcuteSet (n + 1) k
  | ⟨S, hS, hlen⟩ => ⟨liftPadZero S, isAcute_liftPadZero hS, by simp [hlen]⟩

theorem hasAcuteSet_mono_le : ∀ {n1 n2 k : Nat}, n1 ≤ n2 → HasAcuteSet n1 k → HasAcuteSet n2 k
  | n1, 0, _, hle, h => by
    have heq : n1 = 0 := by omega
    subst heq
    exact h
  | n1, n2 + 1, k, hle, h => by
    by_cases heq : n1 = n2 + 1
    · subst heq; exact h
    · exact hasAcuteSet_mono (hasAcuteSet_mono_le (by omega) h)

theorem hasAcuteSet_anti_card {n k1 k2 : Nat} (hle : k1 ≤ k2) :
    HasAcuteSet n k2 → HasAcuteSet n k1
  | ⟨S, hS, hlen⟩ => by
    refine ⟨S.take k1, isAcute_subset hS (hS.1.sublist (List.take_sublist k1 S)) ?_, ?_⟩
    · exact fun x hx => List.mem_of_mem_take hx
    · simp [List.length_take, hlen, Nat.min_eq_left hle]

/-- Bevan's Theorem 4.1: split `a` into `(a, 1, 0)` and `(a, 0, 1)` and pad the remaining points by `(0, 0)`. -/
def bevanAddTwo {n : Nat} : List (Point n) → List (Point (n + 2))
  | [] => []
  | a :: rest => padTwo true false a :: padTwo false true a :: rest.map (padTwo false false)

theorem bevanAddTwo_length {n : Nat} {S : List (Point n)} (hne : S ≠ []) :
    (bevanAddTwo S).length = S.length + 1 := by
  cases S with
  | nil => exact absurd rfl hne
  | cons a rest => simp [bevanAddTwo]

private theorem padTwo_last_coords {n : Nat} (b0 b1 : Bool) (p : Point n) :
    padTwo b0 b1 p ⟨n, by omega⟩ = b0 ∧ padTwo b0 b1 p ⟨n + 1, by omega⟩ = b1 := by
  have hnot1 : ¬ (n < n) := by omega
  have hnot2 : ¬ (n + 1 < n) := by omega
  simp [padTwo, hnot1, hnot2]

private theorem padTwo_prefix_ne {n : Nat} {a p : Point n} (hap : a ≠ p) (b0 b1 c0 c1 : Bool) :
    ∃ i : Fin n, a i ≠ p i ∧ padTwo b0 b1 a ⟨i.val, by omega⟩ = a i ∧
      padTwo c0 c1 p ⟨i.val, by omega⟩ = p i := by
  by_cases hex : ∃ i : Fin n, a i ≠ p i
  · rcases hex with ⟨⟨i, hi⟩, hne⟩
    exact ⟨⟨i, hi⟩, hne, by simp [padTwo, hi], by simp [padTwo, hi]⟩
  · exfalso
    apply hap
    funext i
    by_cases heq : a i = p i
    · exact heq
    · exact False.elim (hex ⟨i, heq⟩)

private theorem isAcute_bevanAddTwo_cons {n : Nat} {a : Point n} {rest : List (Point n)}
    (hS : IsAcute (a :: rest)) : IsAcute (bevanAddTwo (a :: rest)) := by
  have hnd := hS.1
  rw [List.nodup_cons] at hnd
  have hnd_a : a ∉ rest := hnd.1
  have hnd_rest : rest.Nodup := hnd.2
  have hrest_acute : IsAcute rest :=
    ⟨hnd_rest, fun p hp q hq r hr => hS.2 p (.tail _ hp) q (.tail _ hq) r (.tail _ hr)⟩
  let a10 := padTwo true false a
  let a01 := padTwo false true a
  let tail := rest.map (padTwo false false)
  have htail_acute : IsAcute tail :=
    isAcute_map_of_inj_preserves (padTwo false false) (fun _ _ h => padTwo_inj h)
      (fun _ _ _ h => isAcuteAngleZ_padTwo false false false false false false h) hrest_acute
  have h10_01 : a10 ≠ a01 := by
    intro heq
    have := congrFun heq ⟨n, by omega⟩
    simp [a10, a01, padTwo] at this
  have ha10_nin : a10 ∉ tail := by
    intro hin
    rcases List.mem_map.mp hin with ⟨p, _, heq⟩
    have := congrFun heq ⟨n, by omega⟩
    simp [a10, padTwo] at this
  have ha01_nin : a01 ∉ tail := by
    intro hin
    rcases List.mem_map.mp hin with ⟨p, _, heq⟩
    have := congrFun heq ⟨n + 1, by omega⟩
    have hnot : ¬ (n + 1 < n) := by omega
    simp [a01, padTwo, hnot] at this
  have htri_a_p : ∀ p ∈ rest,
      let ap := padTwo false false p
      IsAcuteAngleZ a10 a01 ap ∧ IsAcuteAngleZ a01 a10 ap ∧ IsAcuteAngleZ a10 ap a01 := by
    intro p hp ap
    have hap : a ≠ p := fun heq => hnd_a (heq ▸ hp)
    have hnot : ¬ (n + 1 < n) := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [isAcuteAngleZ_iff_exists_coord]
      refine ⟨⟨n + 1, by omega⟩, ?_, ?_⟩ <;> simp [a10, a01, ap, padTwo, hnot]
    · rw [isAcuteAngleZ_iff_exists_coord]
      refine ⟨⟨n, by omega⟩, ?_, ?_⟩ <;> simp [a10, a01, ap, padTwo]
    · rcases padTwo_prefix_ne hap true false false false with ⟨⟨i, hi⟩, hne, ha10i, hpi⟩
      rw [isAcuteAngleZ_iff_exists_coord]
      exact ⟨⟨i, by omega⟩, by simp [a10, a01, padTwo, hi], by simp [a10, ap, padTwo, hi]; exact Ne.symm hne⟩
  have htail_acute2 : IsAcute (a01 :: tail) := by
    rw [isAcute_cons_iff]
    refine ⟨ha01_nin, htail_acute, ?_⟩
    intro x hx y hy hxy
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
    have hpq : p ≠ q := fun heq => hxy (by subst heq; rfl)
    have hap : a ≠ p := fun heq => hnd_a (heq ▸ hp)
    have haq : a ≠ q := fun heq => hnd_a (heq ▸ hq)
    exact ⟨
      isAcuteAngleZ_padTwo false true false false false false (hS.2 a (.head _) p (.tail _ hp) q (.tail _ hq) hap hpq haq),
      isAcuteAngleZ_padTwo false false false true false false (hS.2 p (.tail _ hp) a (.head _) q (.tail _ hq) hap.symm haq hpq),
      isAcuteAngleZ_padTwo false true false false false false (hS.2 a (.head _) q (.tail _ hq) p (.tail _ hp) haq hpq.symm hap)⟩
  change IsAcute (a10 :: a01 :: tail)
  rw [isAcute_cons_iff]
  refine ⟨by simp [List.mem_cons, h10_01, ha10_nin], htail_acute2, ?_⟩
  intro x hx y hy hxy
  rcases List.mem_cons.mp hx with rfl | hx_tail
  · rcases List.mem_cons.mp hy with hy_eq | hy_tail
    · exact absurd hy_eq.symm hxy
    · rcases List.mem_map.mp hy_tail with ⟨p, hp, rfl⟩
      have h := htri_a_p p hp
      exact ⟨h.1, h.2.1, h.2.2⟩
  · rcases List.mem_cons.mp hy with rfl | hy_tail
    · rcases List.mem_map.mp hx_tail with ⟨p, hp, rfl⟩
      have h := htri_a_p p hp
      exact ⟨h.2.2, isAcuteAngleZ_symm h.2.1, h.1⟩
    · rcases List.mem_map.mp hx_tail with ⟨p, hp, rfl⟩
      rcases List.mem_map.mp hy_tail with ⟨q, hq, rfl⟩
      have hpq : p ≠ q := fun heq => hxy (by subst heq; rfl)
      have hap : a ≠ p := fun heq => hnd_a (heq ▸ hp)
      have haq : a ≠ q := fun heq => hnd_a (heq ▸ hq)
      exact ⟨
        isAcuteAngleZ_padTwo true false false false false false (hS.2 a (.head _) p (.tail _ hp) q (.tail _ hq) hap hpq haq),
        isAcuteAngleZ_padTwo false false true false false false (hS.2 p (.tail _ hp) a (.head _) q (.tail _ hq) hap.symm haq hpq),
        isAcuteAngleZ_padTwo true false false false false false (hS.2 a (.head _) q (.tail _ hq) p (.tail _ hp) haq hpq.symm hap)⟩

theorem isAcute_bevanAddTwo {n : Nat} {S : List (Point n)} (hS : IsAcute S) :
    IsAcute (bevanAddTwo S) := by
  cases S with
  | nil => simp [bevanAddTwo, IsAcute]
  | cons a rest => exact isAcute_bevanAddTwo_cons hS

theorem hasAcuteSet_bevan_add_two {n k : Nat} (hk : 0 < k) :
    HasAcuteSet n k → HasAcuteSet (n + 2) (k + 1)
  | ⟨S, hS, hlen⟩ => by
    have hne : S ≠ [] := fun h => by subst h; simp at hlen; omega
    exact ⟨bevanAddTwo S, isAcute_bevanAddTwo hS, by rw [bevanAddTwo_length hne, hlen]⟩

end MonotonicityAndBevanAddTwo

section HarangiAndBevanProducts

private theorem isAcuteAngleZ_block {k : Nat} {A : List (Point k)} (hA : IsAcute A)
    {u1 u2 u3 : Nat} (hu1 : u1 < A.length) (hu2 : u2 < A.length) (hu3 : u3 < A.length)
    (hne : ¬ (u1 = u2 ∨ u2 = u3)) :
    IsAcuteAngleZ (idxPoint A u1) (idxPoint A u2) (idxPoint A u3) := by
  have h12 : u1 ≠ u2 := fun h => hne (Or.inl h)
  have h23 : u2 ≠ u3 := fun h => hne (Or.inr h)
  by_cases h13 : u1 = u3
  · rw [h13]
    refine isAcuteAngleZ_refl_ends (fun heq => h23 ?_)
    exact idxPoint_inj hA.1 hu2 hu3 heq.symm
  · refine hA.2 _ (idxPoint_mem hu1) _ (idxPoint_mem hu2) _ (idxPoint_mem hu3) ?_ ?_ ?_
    · exact fun heq => h12 (idxPoint_inj hA.1 hu1 hu2 heq)
    · exact fun heq => h23 (idxPoint_inj hA.1 hu2 hu3 heq)
    · exact fun heq => h13 (idxPoint_inj hA.1 hu1 hu3 heq)

def blockTriplePoint {k1 k2 k3 : Nat}
    (A : List (Point k1)) (B : List (Point k2)) (C : List (Point k3))
    (t : Nat × Nat × Nat) : Point (k1 + (k2 + k3)) :=
  appendPoint (idxPoint A t.1) (appendPoint (idxPoint B t.2.1) (idxPoint C t.2.2))

private theorem blockTriplePoint_inj {k1 k2 k3 : Nat}
    {A : List (Point k1)} {B : List (Point k2)} {C : List (Point k3)}
    (hA : A.Nodup) (hB : B.Nodup) (hC : C.Nodup)
    {t1 t2 : Nat × Nat × Nat}
    (hb1 : t1.1 < A.length ∧ t1.2.1 < B.length ∧ t1.2.2 < C.length)
    (hb2 : t2.1 < A.length ∧ t2.2.1 < B.length ∧ t2.2.2 < C.length)
    (heq : blockTriplePoint A B C t1 = blockTriplePoint A B C t2) : t1 = t2 := by
  have ⟨h1, h23⟩ := appendPoint_inj heq
  have ⟨h2, h3⟩ := appendPoint_inj h23
  have e1 := idxPoint_inj hA hb1.1 hb2.1 h1
  have e2 := idxPoint_inj hB hb1.2.1 hb2.2.1 h2
  have e3 := idxPoint_inj hC hb1.2.2 hb2.2.2 h3
  rcases t1 with ⟨x1, y1, z1⟩
  rcases t2 with ⟨x2, y2, z2⟩
  dsimp only at e1 e2 e3
  subst e1; subst e2; subst e3
  rfl

private theorem isAcuteAngleZ_three_blocks
    {k1 k2 k3 : Nat} {A : List (Point k1)} {B : List (Point k2)} {C : List (Point k3)}
    (hA : IsAcute A) (hB : IsAcute B) (hC : IsAcute C)
    {t1 t2 t3 : Nat × Nat × Nat}
    (hb1 : t1.1 < A.length ∧ t1.2.1 < B.length ∧ t1.2.2 < C.length)
    (hb2 : t2.1 < A.length ∧ t2.2.1 < B.length ∧ t2.2.2 < C.length)
    (hb3 : t3.1 < A.length ∧ t3.2.1 < B.length ∧ t3.2.2 < C.length)
    (hnot : ¬ ((t1.1 = t2.1 ∨ t2.1 = t3.1) ∧
               (t1.2.1 = t2.2.1 ∨ t2.2.1 = t3.2.1) ∧
               (t1.2.2 = t2.2.2 ∨ t2.2.2 = t3.2.2))) :
    IsAcuteAngleZ (blockTriplePoint A B C t1) (blockTriplePoint A B C t2) (blockTriplePoint A B C t3) := by
  by_cases h1 : t1.1 = t2.1 ∨ t2.1 = t3.1
  · by_cases h2 : t1.2.1 = t2.2.1 ∨ t2.2.1 = t3.2.1
    · have h3 : ¬ (t1.2.2 = t2.2.2 ∨ t2.2.2 = t3.2.2) := fun hc => hnot ⟨h1, h2, hc⟩
      exact isAcuteAngleZ_append_right _ _ _
        (isAcuteAngleZ_append_right _ _ _ (isAcuteAngleZ_block hC hb1.2.2 hb2.2.2 hb3.2.2 h3))
    · exact isAcuteAngleZ_append_right _ _ _
        (isAcuteAngleZ_append_left _ _ _ (isAcuteAngleZ_block hB hb1.2.1 hb2.2.1 hb3.2.1 h2))
  · exact isAcuteAngleZ_append_left _ _ _ (isAcuteAngleZ_block hA hb1.1 hb2.1 hb3.1 h1)

def allPairs : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | u + 1, v => allPairs u v ++ (List.range v).map (fun y => (u, y))

def addThird : List (Nat × Nat) → Nat → List (Nat × Nat × Nat)
  | [], _ => []
  | (x, y) :: ps, w => (List.range w).map (fun z => (x, y, z)) ++ addThird ps w

def allTriples (u v w : Nat) : List (Nat × Nat × Nat) :=
  addThird (allPairs u v) w

private theorem mem_allPairs {x y : Nat} :
    ∀ u v : Nat, (x, y) ∈ allPairs u v ↔ x < u ∧ y < v
  | 0, v => by simp [allPairs]
  | u + 1, v => by
    simp only [allPairs, List.mem_append, List.mem_map, List.mem_range, mem_allPairs u v]
    constructor
    · rintro (⟨hx, hy⟩ | ⟨y', hy', heq⟩)
      · exact ⟨by omega, hy⟩
      · cases heq; exact ⟨by omega, hy'⟩
    · rintro ⟨hx, hy⟩
      by_cases hlt : x < u
      · exact Or.inl ⟨hlt, hy⟩
      · have heq : x = u := by omega
        subst heq
        exact Or.inr ⟨y, hy, rfl⟩

private theorem allPairs_length : ∀ u v : Nat, (allPairs u v).length = u * v
  | 0, _ => by simp [allPairs]
  | u + 1, v => by
    simp only [allPairs, List.length_append, List.length_map, List.length_range, allPairs_length u v]
    rw [Nat.add_mul, Nat.one_mul]

private theorem nodup_append_disjoint {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hdisj : ∀ a ∈ l1, a ∉ l2) : (l1 ++ l2).Nodup := by
  rw [List.nodup_append]
  refine ⟨h1, h2, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩

private theorem allPairs_nodup : ∀ u v : Nat, (allPairs u v).Nodup
  | 0, _ => by simp [allPairs]
  | u + 1, v => by
    simp only [allPairs]
    refine nodup_append_disjoint (allPairs_nodup u v)
      (nodup_map_of_inj (fun y => (u, y)) (fun _ _ h => by cases h; rfl) _ List.nodup_range) ?_
    intro ⟨x, y⟩ hx hin
    rw [mem_allPairs] at hx
    rcases List.mem_map.mp hin with ⟨y', _, heq⟩
    cases heq
    omega

private theorem mem_addThird {x y z : Nat} :
    ∀ (ps : List (Nat × Nat)) (w : Nat),
      (x, y, z) ∈ addThird ps w ↔ (x, y) ∈ ps ∧ z < w
  | [], _ => by simp [addThird]
  | (a, b) :: ps, w => by
    simp only [addThird, List.mem_append, List.mem_map, List.mem_range, mem_addThird ps w,
      List.mem_cons]
    constructor
    · rintro (⟨z', hz', heq⟩ | ⟨hmem, hz⟩)
      · cases heq; exact ⟨Or.inl rfl, hz'⟩
      · exact ⟨Or.inr hmem, hz⟩
    · rintro ⟨(heq | hmem), hz⟩
      · cases heq; exact Or.inl ⟨z, hz, rfl⟩
      · exact Or.inr ⟨hmem, hz⟩

private theorem addThird_length :
    ∀ (ps : List (Nat × Nat)) (w : Nat), (addThird ps w).length = ps.length * w
  | [], _ => by simp [addThird]
  | _ :: ps, w => by
    simp only [addThird, List.length_append, List.length_map, List.length_range,
      List.length_cons, addThird_length ps w]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm w]

private theorem addThird_nodup :
    ∀ (ps : List (Nat × Nat)) (w : Nat), ps.Nodup → (addThird ps w).Nodup
  | [], _, _ => by simp [addThird]
  | (a, b) :: ps, w, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [addThird]
    refine nodup_append_disjoint
      (nodup_map_of_inj (fun z => (a, b, z)) (fun _ _ h => by cases h; rfl) _ List.nodup_range)
      (addThird_nodup ps w hnd.2) ?_
    intro ⟨x, y, z⟩ hx hin
    rcases List.mem_map.mp hx with ⟨z', _, heq⟩
    cases heq
    rw [mem_addThird] at hin
    exact hnd.1 hin.1

private theorem mem_allTriples {u v w x y z : Nat} :
    (x, y, z) ∈ allTriples u v w ↔ x < u ∧ y < v ∧ z < w := by
  unfold allTriples
  rw [mem_addThird, mem_allPairs, and_assoc]

private theorem allTriples_length (u v w : Nat) :
    (allTriples u v w).length = u * v * w := by
  unfold allTriples
  rw [addThird_length, allPairs_length]

private theorem allTriples_nodup (u v w : Nat) : (allTriples u v w).Nodup :=
  addThird_nodup _ _ (allPairs_nodup u v)

private theorem nodup_filter {α : Type} (p : α → Bool) {xs : List α} (h : xs.Nodup) :
    (xs.filter p).Nodup :=
  h.sublist (List.filter_sublist)

/-- Harangi's Theorem 3.14 (`s = 2`) index triples modulo `N`. -/
def harangiS2Idx (u v w N t : Nat) : List (Nat × Nat × Nat) :=
  (allTriples u v w).filter (fun (x, y, z) => (x + y + z) % N == t)

/-- Harangi's Theorem 3.14 (`s = 2`) acute set construction in dimension `k1 + k2 + k3`. -/
def harangiS2Set {k1 k2 k3 : Nat}
    (A : List (Point k1)) (B : List (Point k2)) (C : List (Point k3))
    (N t : Nat) : List (Point (k1 + (k2 + k3))) :=
  (harangiS2Idx A.length B.length C.length N t).map (blockTriplePoint A B C)

private theorem mod_add_left_cancel {a b c N : Nat} (hb : b < N) (hc : c < N)
    (h : (a + b) % N = (a + c) % N) : b = c := by
  rw [Nat.add_mod a b N, Nat.add_mod a c N, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc] at h
  have ha : a % N < N := Nat.mod_lt a (by omega)
  have mod_ge : ∀ x, N ≤ x → x < N + N → x % N = x - N := fun x hle hlt => by
    have hsub : (x - N) % N = x - N := Nat.mod_eq_of_lt (by omega)
    have h1 : (x - N + N * 1) % N = (x - N) % N := Nat.add_mul_mod_self_left (x - N) N 1
    have h2 : x - N + N * 1 = x := by omega
    rw [h2] at h1
    exact h1.trans hsub
  by_cases h1 : a % N + b < N <;> by_cases h2 : a % N + c < N
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
    omega
  · rw [Nat.mod_eq_of_lt h1, mod_ge (a % N + c) (by omega) (by omega)] at h
    omega
  · rw [mod_ge (a % N + b) (by omega) (by omega), Nat.mod_eq_of_lt h2] at h
    omega
  · rw [mod_ge (a % N + b) (by omega) (by omega), mod_ge (a % N + c) (by omega) (by omega)] at h
    omega

private theorem mod_sum2_eq_implies {u1 u2 v1 v2 N : Nat}
    (hu1 : u1 < N) (hu2 : u2 < N) (hv1 : v1 < N) (hv2 : v2 < N)
    (hm : (u1 + v1) % N = (u2 + v2) % N) :
    (u1 = u2 → v1 = v2) ∧ (v1 = v2 → u1 = u2) := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · subst e
    exact mod_add_left_cancel hv1 hv2 hm
  · subst e
    rw [Nat.add_comm u1 v1, Nat.add_comm u2 v1] at hm
    exact mod_add_left_cancel hu1 hu2 hm

private theorem mod_sum_eq_implies {x1 x2 y1 y2 z1 z2 N : Nat}
    (hx1 : x1 < N) (hx2 : x2 < N)
    (hy1 : y1 < N) (hy2 : y2 < N)
    (hz1 : z1 < N) (hz2 : z2 < N)
    (hsum : (x1 + y1 + z1) % N = (x2 + y2 + z2) % N) :
    (x1 = x2 → y1 = y2 → z1 = z2) ∧
    (x1 = x2 → z1 = z2 → y1 = y2) ∧
    (y1 = y2 → z1 = z2 → x1 = x2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hx hy
    subst hx; subst hy
    exact mod_add_left_cancel hz1 hz2 hsum
  · intro hx hz
    subst hx; subst hz
    have hcomm : (x1 + z1 + y1) % N = (x1 + z1 + y2) % N := by
      have h1 : x1 + y1 + z1 = x1 + z1 + y1 := by omega
      have h2 : x1 + y2 + z1 = x1 + z1 + y2 := by omega
      rwa [← h1, ← h2]
    exact mod_add_left_cancel hy1 hy2 hcomm
  · intro hy hz
    subst hy; subst hz
    have hcomm : (y1 + z1 + x1) % N = (y1 + z1 + x2) % N := by
      have h1 : x1 + y1 + z1 = y1 + z1 + x1 := by omega
      have h2 : x2 + y1 + z1 = y1 + z1 + x2 := by omega
      rwa [← h1, ← h2]
    exact mod_add_left_cancel hx1 hx2 hcomm

theorem isAcute_harangiS2Set {k1 k2 k3 : Nat}
    {A : List (Point k1)} {B : List (Point k2)} {C : List (Point k3)}
    (hA : IsAcute A) (hB : IsAcute B) (hC : IsAcute C)
    {N : Nat} (hAN : A.length ≤ N) (hBN : B.length ≤ N) (hCN : C.length ≤ N)
    (t : Nat) :
    IsAcute (harangiS2Set A B C N t) := by
  unfold harangiS2Set
  have hmem_bd : ∀ tr ∈ harangiS2Idx A.length B.length C.length N t,
      tr.1 < A.length ∧ tr.2.1 < B.length ∧ tr.2.2 < C.length := by
    intro ⟨x, y, z⟩ htr
    simp only [harangiS2Idx, List.mem_filter, mem_allTriples] at htr
    exact htr.1
  have hmem_mod : ∀ tr ∈ harangiS2Idx A.length B.length C.length N t,
      (tr.1 + tr.2.1 + tr.2.2) % N = t := by
    intro ⟨x, y, z⟩ htr
    simp only [harangiS2Idx, List.mem_filter, beq_iff_eq] at htr
    exact htr.2
  refine ⟨nodup_map_of_mem_inj (blockTriplePoint A B C)
    (harangiS2Idx A.length B.length C.length N t)
    (nodup_filter _ (allTriples_nodup _ _ _))
    (fun t1 ht1 t2 ht2 heq => blockTriplePoint_inj hA.1 hB.1 hC.1 (hmem_bd t1 ht1) (hmem_bd t2 ht2) heq), ?_⟩
  intro p hp q hq r hr hpq hqr hpr
  rcases List.mem_map.mp hp with ⟨t1, ht1, rfl⟩
  rcases List.mem_map.mp hq with ⟨t2, ht2, rfl⟩
  rcases List.mem_map.mp hr with ⟨t3, ht3, rfl⟩
  have hb1 := hmem_bd t1 ht1
  have hb2 := hmem_bd t2 ht2
  have hb3 := hmem_bd t3 ht3
  have hm1 := hmem_mod t1 ht1
  have hm2 := hmem_mod t2 ht2
  have hm3 := hmem_mod t3 ht3
  have ht12 : t1 ≠ t2 := fun h => hpq (by subst h; rfl)
  have ht23 : t2 ≠ t3 := fun h => hqr (by subst h; rfl)
  refine isAcuteAngleZ_three_blocks hA hB hC hb1 hb2 hb3 ?_
  rintro ⟨hx, hy, hz⟩
  rcases mod_sum_eq_implies (by omega : t1.1 < N) (by omega) (by omega : t1.2.1 < N) (by omega)
    (by omega : t1.2.2 < N) (by omega) (hm1.trans hm2.symm) with ⟨c12_z, c12_y, c12_x⟩
  rcases mod_sum_eq_implies (by omega : t2.1 < N) (by omega) (by omega : t2.2.1 < N) (by omega)
    (by omega : t2.2.2 < N) (by omega) (hm2.trans hm3.symm) with ⟨c23_z, c23_y, c23_x⟩
  have mk_eq12 : t1.1 = t2.1 → t1.2.1 = t2.2.1 → t1.2.2 = t2.2.2 → False := by
    intro e1 e2 e3
    apply ht12
    rcases t1 with ⟨x1, y1, z1⟩; rcases t2 with ⟨x2, y2, z2⟩
    dsimp only at e1 e2 e3; subst e1; subst e2; subst e3; rfl
  have mk_eq23 : t2.1 = t3.1 → t2.2.1 = t3.2.1 → t2.2.2 = t3.2.2 → False := by
    intro e1 e2 e3
    apply ht23
    rcases t2 with ⟨x2, y2, z2⟩; rcases t3 with ⟨x3, y3, z3⟩
    dsimp only at e1 e2 e3; subst e1; subst e2; subst e3; rfl
  rcases hx with hx12 | hx23 <;> rcases hy with hy12 | hy23 <;> rcases hz with hz12 | hz23
  · exact mk_eq12 hx12 hy12 hz12
  · exact mk_eq12 hx12 hy12 (c12_z hx12 hy12)
  · exact mk_eq12 hx12 (c12_y hx12 hz12) hz12
  · exact mk_eq23 (c23_x hy23 hz23) hy23 hz23
  · exact mk_eq12 (c12_x hy12 hz12) hy12 hz12
  · exact mk_eq23 hx23 (c23_y hx23 hz23) hz23
  · exact mk_eq23 hx23 hy23 (c23_z hx23 hy23)
  · exact mk_eq23 hx23 hy23 hz23

private theorem sum_range_indicator {N r : Nat} (hr : r < N) :
    ((List.range N).map (fun t => if r == t then 1 else 0)).sum = 1 := by
  have hgen : ∀ k, ((List.range k).map (fun t => if r == t then 1 else 0)).sum =
      if r < k then 1 else 0 := by
    intro k
    induction k with
    | zero => rw [List.range_zero]; rfl
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton, List.sum_singleton]
      by_cases hk : r = k
      · subst hk; simp
      · have hlt : r < k + 1 ↔ r < k := by omega
        have hne : (r == k) = false := beq_false_of_ne hk
        simp [hlt, hne]
  rw [hgen N]
  simp [hr]

private theorem sum_map_add (l : List Nat) (f g : Nat → Nat) :
    (l.map (fun t => f t + g t)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; omega

private theorem sum_filter_buckets {α : Type} (key : α → Nat) (N : Nat) (hN : 0 < N) :
    ∀ xs : List α,
      ((List.range N).map (fun t => (xs.filter (fun x => key x % N == t)).length)).sum = xs.length
  | [] => by
    have hz : ∀ l : List Nat, (l.map (fun _ => 0)).sum = 0 := by
      intro l; induction l <;> simp [*]
    simp [hz]
  | x :: xs => by
    have ih := sum_filter_buckets key N hN xs
    have hsplit : ∀ t, ((x :: xs).filter (fun y => key y % N == t)).length =
        (if key x % N == t then 1 else 0) + (xs.filter (fun y => key y % N == t)).length := by
      intro t
      simp only [List.filter_cons]
      cases (key x % N == t) <;> simp [Nat.add_comm]
    have heq : (List.range N).map (fun t => ((x :: xs).filter (fun y => key y % N == t)).length) =
        (List.range N).map (fun t =>
          (if key x % N == t then 1 else 0) + (xs.filter (fun y => key y % N == t)).length) :=
      List.map_congr_left (fun t _ => hsplit t)
    rw [heq, sum_map_add, sum_range_indicator (Nat.mod_lt (key x) hN), ih, Nat.add_comm, List.length_cons]

private theorem sum_map_lt_of_forall_lt (f : Nat → Nat) (bound : Nat) :
    ∀ l : List Nat, l ≠ [] → (∀ t ∈ l, f t < bound) → (l.map f).sum < l.length * bound
  | [], hne, _ => absurd rfl hne
  | [a], _, hlt => by
    simp [hlt a (.head _)]
  | a :: b :: l, _, hlt => by
    have ih := sum_map_lt_of_forall_lt f bound (b :: l) (by simp) (fun t ht => hlt t (.tail _ ht))
    have ha := hlt a (.head _)
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    have hlen : (a :: b :: l).length = (b :: l).length + 1 := rfl
    rw [hlen, Nat.add_mul, Nat.one_mul]
    omega

private theorem sum_map_mul (c : Nat) (f : Nat → Nat) :
    ∀ l : List Nat, (l.map (fun t => c * f t)).sum = c * (l.map f).sum
  | [] => by simp
  | a :: l => by simp [sum_map_mul c f l, Nat.mul_add]

theorem exists_harangiS2_card_ge {k1 k2 k3 : Nat}
    {A : List (Point k1)} {B : List (Point k2)} {C : List (Point k3)}
    (hA : IsAcute A) (hB : IsAcute B) (hC : IsAcute C)
    {N : Nat} (hN : 0 < N) (hAN : A.length ≤ N) (hBN : B.length ≤ N) (hCN : C.length ≤ N) :
    ∃ t < N, IsAcute (harangiS2Set A B C N t) ∧
      A.length * B.length * C.length ≤ N * (harangiS2Set A B C N t).length := by
  let score : Nat → Nat := fun t => (harangiS2Idx A.length B.length C.length N t).length
  have hsum : ((List.range N).map score).sum = A.length * B.length * C.length := by
    dsimp only [score, harangiS2Idx]
    rw [sum_filter_buckets (fun (x, y, z) => x + y + z) N hN (allTriples A.length B.length C.length)]
    exact allTriples_length A.length B.length C.length
  by_cases hex : ∃ t ∈ List.range N, A.length * B.length * C.length ≤ N * score t
  · rcases hex with ⟨t, ht, hcard⟩
    rw [List.mem_range] at ht
    refine ⟨t, ht, isAcute_harangiS2Set hA hB hC hAN hBN hCN t, ?_⟩
    simpa [harangiS2Set, score] using hcard
  · exfalso
    have hlt : ∀ t ∈ List.range N, N * score t < A.length * B.length * C.length := by
      intro t ht
      by_cases hle : A.length * B.length * C.length ≤ N * score t
      · exact False.elim (hex ⟨t, ht, hle⟩)
      · omega
    have hne : List.range N ≠ [] := by
      intro heq
      have := congrArg List.length heq
      simp at this
      omega
    have hlt_sum := sum_map_lt_of_forall_lt (fun t => N * score t) (A.length * B.length * C.length)
      (List.range N) hne hlt
    rw [sum_map_mul, List.length_range, hsum] at hlt_sum
    exact Nat.lt_irrefl _ hlt_sum

/-- Computable selector picking the largest Harangi `s = 2` residue class modulo `N`. -/
def harangiS2Best {k1 k2 k3 : Nat}
    (A : List (Point k1)) (B : List (Point k2)) (C : List (Point k3))
    (N : Nat) : List (Point (k1 + (k2 + k3))) :=
  let bestT := (List.range N).foldl
    (fun best t =>
      if (harangiS2Idx A.length B.length C.length N best).length ≤
         (harangiS2Idx A.length B.length C.length N t).length then t else best)
    0
  harangiS2Set A B C N bestT

private theorem foldl_max_ge (f : Nat → Nat) :
    ∀ (xs : List Nat) (init : Nat),
      f init ≤ f (xs.foldl (fun best t => if f best ≤ f t then t else best) init) ∧
      ∀ x ∈ xs, f x ≤ f (xs.foldl (fun best t => if f best ≤ f t then t else best) init)
  | [], init => ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | a :: xs, init => by
    simp only [List.foldl_cons]
    let next := if f init ≤ f a then a else init
    have hrec := foldl_max_ge f xs next
    have hinit : f init ≤ f next := by
      dsimp only [next]
      split
      next h => exact h
      next => exact Nat.le_refl _
    have ha : f a ≤ f next := by
      dsimp only [next]
      split
      next => exact Nat.le_refl _
      next h => omega
    refine ⟨Nat.le_trans hinit hrec.1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_trans ha hrec.1
    · exact hrec.2 x hx

theorem harangiS2Best_spec {k1 k2 k3 : Nat}
    {A : List (Point k1)} {B : List (Point k2)} {C : List (Point k3)}
    (hA : IsAcute A) (hB : IsAcute B) (hC : IsAcute C)
    {N : Nat} (hN : 0 < N) (hAN : A.length ≤ N) (hBN : B.length ≤ N) (hCN : C.length ≤ N) :
    IsAcute (harangiS2Best A B C N) ∧
      A.length * B.length * C.length ≤ N * (harangiS2Best A B C N).length := by
  rcases exists_harangiS2_card_ge hA hB hC hN hAN hBN hCN with ⟨t0, ht0, _, hcard0⟩
  unfold harangiS2Best
  let f : Nat → Nat := fun t => (harangiS2Idx A.length B.length C.length N t).length
  let bestT := (List.range N).foldl (fun best t => if f best ≤ f t then t else best) 0
  have hmax := (foldl_max_ge f (List.range N) 0).2 t0 (List.mem_range.mpr ht0)
  refine ⟨isAcute_harangiS2Set hA hB hC hAN hBN hCN bestT, ?_⟩
  simp only [harangiS2Set, List.length_map] at hcard0 ⊢
  have hmul : N * f t0 ≤ N * f bestT := Nat.mul_le_mul_left N hmax
  exact Nat.le_trans hcard0 hmul

theorem hasAcuteSet_harangi_s2 {k1 k2 k3 a b c N : Nat}
    (hN : 0 < N) (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N)
    (h1 : HasAcuteSet k1 a) (h2 : HasAcuteSet k2 b) (h3 : HasAcuteSet k3 c) :
    HasAcuteSet (k1 + (k2 + k3)) ((a * b * c + N - 1) / N) := by
  rcases h1 with ⟨A, hA, rfl⟩
  rcases h2 with ⟨B, hB, rfl⟩
  rcases h3 with ⟨C, hC, rfl⟩
  have ⟨hacute, hmul⟩ := harangiS2Best_spec hA hB hC hN ha hb hc
  have hdiv : (A.length * B.length * C.length + N - 1) / N ≤ (harangiS2Best A B C N).length := by
    have : A.length * B.length * C.length + N - 1 < N * ((harangiS2Best A B C N).length + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    exact Nat.div_lt_of_lt_mul this |> Nat.lt_succ_iff.mp
  exact hasAcuteSet_anti_card hdiv ⟨harangiS2Best A B C N, hacute, rfl⟩

/-- Bevan product construction in dimension `k + 2 * m` for `|A| <= |B|`. -/
def bevanProd {k m : Nat} (A : List (Point k)) (B : List (Point m)) :
    List (Point (k + 2 * m)) :=
  (allPairs A.length B.length).map fun (i, j) =>
    castPoint (by omega : k + (m + m) = k + 2 * m)
      (blockTriplePoint A B B (i, j, (i + j) % B.length))

theorem isAcute_bevanProd {k m : Nat}
    {A : List (Point k)} {B : List (Point m)}
    (hA : IsAcute A) (hB : IsAcute B) (hAB : A.length ≤ B.length) :
    IsAcute (bevanProd A B) ∧ (bevanProd A B).length = A.length * B.length := by
  unfold bevanProd
  have hlen : ((allPairs A.length B.length).map fun (i, j) =>
      castPoint (by omega : k + (m + m) = k + 2 * m)
        (blockTriplePoint A B B (i, j, (i + j) % B.length))).length = A.length * B.length := by
    rw [List.length_map, allPairs_length]
  let raw : List (Point (k + (m + m))) :=
    (allPairs A.length B.length).map fun (i, j) => blockTriplePoint A B B (i, j, (i + j) % B.length)
  have hraw : IsAcute raw := by
    have hmap_inj : ∀ p1 ∈ allPairs A.length B.length, ∀ p2 ∈ allPairs A.length B.length,
        blockTriplePoint A B B (p1.1, p1.2, (p1.1 + p1.2) % B.length) =
        blockTriplePoint A B B (p2.1, p2.2, (p2.1 + p2.2) % B.length) → p1 = p2 := by
      intro ⟨i1, j1⟩ hp1 ⟨i2, j2⟩ hp2 heq
      rw [mem_allPairs] at hp1 hp2
      have hb1 : i1 < A.length ∧ j1 < B.length ∧ (i1 + j1) % B.length < B.length :=
        ⟨hp1.1, hp1.2, Nat.mod_lt _ (by omega)⟩
      have hb2 : i2 < A.length ∧ j2 < B.length ∧ (i2 + j2) % B.length < B.length :=
        ⟨hp2.1, hp2.2, Nat.mod_lt _ (by omega)⟩
      have hteq := blockTriplePoint_inj hA.1 hB.1 hB.1 hb1 hb2 heq
      cases hteq
      rfl
    refine ⟨nodup_map_of_mem_inj _ _ (allPairs_nodup _ _) hmap_inj, ?_⟩
    intro p hp q hq r hr hpq hqr hpr
    rcases List.mem_map.mp hp with ⟨⟨i1, j1⟩, hp1, rfl⟩
    rcases List.mem_map.mp hq with ⟨⟨i2, j2⟩, hp2, rfl⟩
    rcases List.mem_map.mp hr with ⟨⟨i3, j3⟩, hp3, rfl⟩
    rw [mem_allPairs] at hp1 hp2 hp3
    have hBpos : 0 < B.length := by omega
    have h12 : (i1, j1) ≠ (i2, j2) := fun h => hpq (by cases h; rfl)
    have h23 : (i2, j2) ≠ (i3, j3) := fun h => hqr (by cases h; rfl)
    refine isAcuteAngleZ_three_blocks hA hB hB
      ⟨hp1.1, hp1.2, Nat.mod_lt _ hBpos⟩
      ⟨hp2.1, hp2.2, Nat.mod_lt _ hBpos⟩
      ⟨hp3.1, hp3.2, Nat.mod_lt _ hBpos⟩ ?_
    rintro ⟨hi, hj, hs⟩
    rcases hi with hi12 | hi23 <;> rcases hj with hj12 | hj23
    · exact h12 (by subst hi12; subst hj12; rfl)
    · rcases hs with hs12 | hs23
      · have := (mod_sum2_eq_implies (by omega) (by omega) hp1.2 hp2.2 hs12).1 hi12
        exact h12 (by subst hi12; subst this; rfl)
      · have := (mod_sum2_eq_implies (by omega) (by omega) hp2.2 hp3.2 hs23).2 hj23
        exact h23 (by subst this; subst hj23; rfl)
    · rcases hs with hs12 | hs23
      · have := (mod_sum2_eq_implies (by omega) (by omega) hp1.2 hp2.2 hs12).2 hj12
        exact h12 (by subst this; subst hj12; rfl)
      · have := (mod_sum2_eq_implies (by omega) (by omega) hp2.2 hp3.2 hs23).1 hi23
        exact h23 (by subst hi23; subst this; rfl)
    · exact h23 (by subst hi23; subst hj23; rfl)
  have hcast : IsAcute (raw.map (castPoint (by omega : k + (m + m) = k + 2 * m))) :=
    isAcute_castPoint _ hraw
  have heq_list : raw.map (castPoint (by omega : k + (m + m) = k + 2 * m)) =
      (allPairs A.length B.length).map (fun (i, j) =>
        castPoint (by omega : k + (m + m) = k + 2 * m)
          (blockTriplePoint A B B (i, j, (i + j) % B.length))) := by
    dsimp only [raw]
    rw [List.map_map]
    rfl
  exact ⟨heq_list ▸ hcast, hlen⟩

theorem hasAcuteSet_bevan_mul {k m a b : Nat} (hab : a ≤ b) :
    HasAcuteSet k a → HasAcuteSet m b → HasAcuteSet (k + 2 * m) (a * b)
  | ⟨A, hA, hAlen⟩, ⟨B, hB, hBlen⟩ => by
    subst hAlen
    subst hBlen
    let ⟨hacute, hlen⟩ := isAcute_bevanProd hA hB hab
    exact ⟨bevanProd A B, hacute, hlen⟩

theorem hasAcuteSet_bevan_sq {k s : Nat} (h : HasAcuteSet k s) :
    HasAcuteSet (3 * k) (s * s) := by
  have hcast : HasAcuteSet (k + 2 * k) (s * s) := hasAcuteSet_bevan_mul (Nat.le_refl s) h h
  rcases hcast with ⟨S, hS, hlen⟩
  refine ⟨S.map (castPoint (by omega : k + 2 * k = 3 * k)), isAcute_castPoint _ hS, ?_⟩
  simpa using hlen

/-- Bevan triple product construction in dimension `k + 2 * m + 3 * n` for `|A| <= |B| <= |C|`. -/
def bevanTriple {k m n : Nat} (A : List (Point k)) (B : List (Point m)) (C : List (Point n)) :
    List (Point (k + 2 * m + 3 * n)) :=
  (allTriples A.length B.length C.length).map fun (i, j, r) =>
    castPoint (by omega : (k + (m + m)) + (n + (n + n)) = k + 2 * m + 3 * n)
      (appendPoint
        (blockTriplePoint A B B (i, j, (i + j) % B.length))
        (blockTriplePoint C C C (r, (r + i) % C.length, (r + j) % C.length)))

theorem isAcute_bevanTriple {k m n : Nat}
    {A : List (Point k)} {B : List (Point m)} {C : List (Point n)}
    (hA : IsAcute A) (hB : IsAcute B) (hC : IsAcute C)
    (hAB : A.length ≤ B.length) (hBC : B.length ≤ C.length) :
    IsAcute (bevanTriple A B C) ∧ (bevanTriple A B C).length = A.length * B.length * C.length := by
  let fRaw : Nat × Nat × Nat → Point ((k + (m + m)) + (n + (n + n))) := fun (i, j, r) =>
    appendPoint
      (blockTriplePoint A B B (i, j, (i + j) % B.length))
      (blockTriplePoint C C C (r, (r + i) % C.length, (r + j) % C.length))
  have hinj_raw : ∀ t1 ∈ allTriples A.length B.length C.length,
      ∀ t2 ∈ allTriples A.length B.length C.length, fRaw t1 = fRaw t2 → t1 = t2 := by
    intro ⟨i1, j1, r1⟩ ht1 ⟨i2, j2, r2⟩ ht2 heq
    rw [mem_allTriples] at ht1 ht2
    have hBpos : 0 < B.length := by omega
    have hCpos : 0 < C.length := by omega
    have ⟨hab, hccc⟩ := appendPoint_inj heq
    have h12 := blockTriplePoint_inj hA.1 hB.1 hB.1
      ⟨ht1.1, ht1.2.1, Nat.mod_lt _ hBpos⟩ ⟨ht2.1, ht2.2.1, Nat.mod_lt _ hBpos⟩ hab
    have hr := blockTriplePoint_inj hC.1 hC.1 hC.1
      ⟨ht1.2.2, Nat.mod_lt _ hCpos, Nat.mod_lt _ hCpos⟩
      ⟨ht2.2.2, Nat.mod_lt _ hCpos, Nat.mod_lt _ hCpos⟩ hccc
    cases h12
    cases hr
    rfl
  let raw : List (Point ((k + (m + m)) + (n + (n + n)))) :=
    (allTriples A.length B.length C.length).map fRaw
  have hraw : IsAcute raw := by
    refine ⟨nodup_map_of_mem_inj fRaw _ (allTriples_nodup _ _ _) hinj_raw, ?_⟩
    intro p hp q hq r hr hpq hqr hpr
    rcases List.mem_map.mp hp with ⟨⟨i1, j1, r1⟩, ht1, rfl⟩
    rcases List.mem_map.mp hq with ⟨⟨i2, j2, r2⟩, ht2, rfl⟩
    rcases List.mem_map.mp hr with ⟨⟨i3, j3, r3⟩, ht3, rfl⟩
    rw [mem_allTriples] at ht1 ht2 ht3
    have hBpos : 0 < B.length := by omega
    have hCpos : 0 < C.length := by omega
    have h12 : (i1, j1, r1) ≠ (i2, j2, r2) := fun h => hpq (by cases h; rfl)
    have h23 : (i2, j2, r2) ≠ (i3, j3, r3) := fun h => hqr (by cases h; rfl)
    by_cases hij : ¬ ((i1, j1) = (i2, j2) ∨ (i2, j2) = (i3, j3))
    · apply isAcuteAngleZ_append_left
      refine isAcuteAngleZ_three_blocks hA hB hB
        ⟨ht1.1, ht1.2.1, Nat.mod_lt _ hBpos⟩
        ⟨ht2.1, ht2.2.1, Nat.mod_lt _ hBpos⟩
        ⟨ht3.1, ht3.2.1, Nat.mod_lt _ hBpos⟩ ?_
      rintro ⟨hi, hj, hs⟩
      rcases hi with hi12 | hi23 <;> rcases hj with hj12 | hj23
      · exact hij (Or.inl (by subst hi12; subst hj12; rfl))
      · rcases hs with hs12 | hs23
        · have := (mod_sum2_eq_implies (by omega) (by omega) ht1.2.1 ht2.2.1 hs12).1 hi12
          exact hij (Or.inl (by subst hi12; subst this; rfl))
        · have := (mod_sum2_eq_implies (by omega) (by omega) ht2.2.1 ht3.2.1 hs23).2 hj23
          exact hij (Or.inr (by subst this; subst hj23; rfl))
      · rcases hs with hs12 | hs23
        · have := (mod_sum2_eq_implies (by omega) (by omega) ht1.2.1 ht2.2.1 hs12).2 hj12
          exact hij (Or.inl (by subst this; subst hj12; rfl))
        · have := (mod_sum2_eq_implies (by omega) (by omega) ht2.2.1 ht3.2.1 hs23).1 hi23
          exact hij (Or.inr (by subst hi23; subst this; rfl))
      · exact hij (Or.inr (by subst hi23; subst hj23; rfl))
    · apply isAcuteAngleZ_append_right
      refine isAcuteAngleZ_three_blocks hC hC hC
        ⟨ht1.2.2, Nat.mod_lt _ hCpos, Nat.mod_lt _ hCpos⟩
        ⟨ht2.2.2, Nat.mod_lt _ hCpos, Nat.mod_lt _ hCpos⟩
        ⟨ht3.2.2, Nat.mod_lt _ hCpos, Nat.mod_lt _ hCpos⟩ ?_
      rintro ⟨hr_eq, hu_eq, hv_eq⟩
      have hpair : (i1, j1) = (i2, j2) ∨ (i2, j2) = (i3, j3) := by
        by_cases hc : (i1, j1) = (i2, j2) ∨ (i2, j2) = (i3, j3)
        · exact hc
        · exact absurd hc hij
      rcases hpair with heq12 | heq23
      · cases heq12
        have hr12 : r1 ≠ r2 := fun h => h12 (by subst h; rfl)
        have hr23 : r2 = r3 := by
          rcases hr_eq with h | h
          · exact absurd h hr12
          · exact h
        subst hr23
        have hi23 : i1 = i3 := by
          rcases hu_eq with hu | hu
          · have := (mod_sum2_eq_implies ht1.2.2 ht2.2.2 (by omega) (by omega) hu).2 rfl
            exact absurd this hr12
          · exact (mod_sum2_eq_implies ht2.2.2 ht3.2.2 (by omega) (by omega) hu).1 rfl
        have hj23 : j1 = j3 := by
          rcases hv_eq with hv | hv
          · have := (mod_sum2_eq_implies ht1.2.2 ht2.2.2 (by omega) (by omega) hv).2 rfl
            exact absurd this hr12
          · exact (mod_sum2_eq_implies ht2.2.2 ht3.2.2 (by omega) (by omega) hv).1 rfl
        exact h23 (by subst hi23; subst hj23; rfl)
      · cases heq23
        have hr23 : r2 ≠ r3 := fun h => h23 (by subst h; rfl)
        have hr12 : r1 = r2 := by
          rcases hr_eq with h | h
          · exact h
          · exact absurd h hr23
        subst hr12
        have hi12 : i1 = i2 := by
          rcases hu_eq with hu | hu
          · exact (mod_sum2_eq_implies ht1.2.2 ht2.2.2 (by omega) (by omega) hu).1 rfl
          · have := (mod_sum2_eq_implies ht2.2.2 ht3.2.2 (by omega) (by omega) hu).2 rfl
            exact absurd this hr23
        have hj12 : j1 = j2 := by
          rcases hv_eq with hv | hv
          · exact (mod_sum2_eq_implies ht1.2.2 ht2.2.2 (by omega) (by omega) hv).1 rfl
          · have := (mod_sum2_eq_implies ht2.2.2 ht3.2.2 (by omega) (by omega) hv).2 rfl
            exact absurd this hr23
        exact h12 (by subst hi12; subst hj12; rfl)
  have hcast : IsAcute (raw.map (castPoint (by omega : (k + (m + m)) + (n + (n + n)) = k + 2 * m + 3 * n))) :=
    isAcute_castPoint _ hraw
  have heq_list :
      raw.map (castPoint (by omega : (k + (m + m)) + (n + (n + n)) = k + 2 * m + 3 * n)) =
        bevanTriple A B C := by
    dsimp only [raw, bevanTriple, fRaw]
    rw [List.map_map]
    rfl
  refine ⟨heq_list ▸ hcast, ?_⟩
  simp [bevanTriple, List.length_map, allTriples_length]

theorem hasAcuteSet_bevan_triple {k m n a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    HasAcuteSet k a → HasAcuteSet m b → HasAcuteSet n c →
    HasAcuteSet (k + 2 * m + 3 * n) (a * b * c)
  | ⟨A, hA, hAlen⟩, ⟨B, hB, hBlen⟩, ⟨C, hC, hClen⟩ => by
    subst hAlen; subst hBlen; subst hClen
    let ⟨hacute, hlen⟩ := isAcute_bevanTriple hA hB hC hab hbc
    exact ⟨bevanTriple A B C, hacute, hlen⟩

end HarangiAndBevanProducts

end CubicAcuteSets

end
