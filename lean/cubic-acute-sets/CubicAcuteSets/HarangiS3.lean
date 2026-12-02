module

public import CubicAcuteSets.Basic
public import CubicAcuteSets.Structure

/-!
# Cubic Acute Sets: Harangi's Theorem 3.14 (`s = 3`, 5-Block MDS Construction)

Formalizes the zero-dependency 5-block (`s = 3`) case of Harangi (2011),
*SIAM J. Discrete Math.* 25(3), Theorem 3.14 for primes `p >= 5`. Using the
`2 x 5` Vandermonde parity-check matrix `[[1, 1, 1, 1, 1], [0, 1, 2, 3, 4]]`
modulo `p`, any two distinct 5-tuples lying in the same syndrome fiber `(u, v)`
differ in at least `3` blocks, so every three distinct tuples share an acute
coordinate block and form an acute set of size at least `ceil(a1 * a2 * a3 * a4 * a5 / p^2)`
in dimension `k1 + k2 + k3 + k4 + k5`.
-/

@[expose] public section

namespace CubicAcuteSets

section Primality

/-- Elementary primality predicate on natural numbers: `2 <= p` with only trivial divisors. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Bounded trial-division helper for `isPrimeB`. -/
def noDivFrom (p d : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    if p < d * d then true
    else if p % d == 0 then false
    else noDivFrom p (d + 1) fuel

/-- Executable primality check via trial division up to `sqrt p`. -/
def isPrimeB (p : Nat) : Bool :=
  if p < 2 then false else noDivFrom p 2 p

private theorem noDivFrom_sound (p : Nat) :
    ∀ (d fuel : Nat), 2 ≤ d → p < d + fuel →
      noDivFrom p d fuel = true →
      ∀ k : Nat, d ≤ k → k * k ≤ p → p % k ≠ 0
  | d, 0, _, hlt, _, k, hk, hk2 => by
    have h2k : 2 ≤ k := by omega
    have hkk : k ≤ k * k := Nat.le_mul_self k
    omega
  | d, fuel + 1, hd, hlt, hres, k, hk, hk2 => by
    unfold noDivFrom at hres
    split at hres
    · rename_i hdd
      have hkk : d * d ≤ k * k := Nat.mul_le_mul hk hk
      omega
    · split at hres
      · cases hres
      · rename_i _ hmod
        by_cases hkeq : k = d
        · subst hkeq
          simpa [beq_iff_eq] using hmod
        · exact noDivFrom_sound p (d + 1) fuel (by omega) (by omega) hres k (by omega) hk2

private theorem sq_le_or_of_mul_eq {d q p : Nat} (hmul : d * q = p) :
    d * d ≤ p ∨ q * q ≤ p := by
  by_cases hd : d * d ≤ p
  · exact Or.inl hd
  · by_cases hq : q * q ≤ p
    · exact Or.inr hq
    · exfalso
      have hd1 : p + 1 ≤ d * d := by omega
      have hq1 : p + 1 ≤ q * q := by omega
      have hmul2 : (p + 1) * (p + 1) ≤ (d * d) * (q * q) := Nat.mul_le_mul hd1 hq1
      have hdq : (d * d) * (q * q) = p * p := by
        calc (d * d) * (q * q) = (d * q) * (d * q) := by ac_rfl
          _ = p * p := by rw [hmul]
      rw [hdq, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hmul2
      omega

theorem isPrimeB_sound {p : Nat} (h : isPrimeB p = true) : IsPrime p := by
  unfold isPrimeB at h
  split at h
  · cases h
  · rename_i hge2
    have hp2 : 2 ≤ p := by omega
    refine ⟨hp2, ?_⟩
    intro d hdvd
    rcases hdvd with ⟨q, hpq⟩
    have hdmul : d * q = p := hpq.symm
    have hd0 : d ≠ 0 := fun hd0 => by subst hd0; simp at hdmul; omega
    have hq0 : q ≠ 0 := fun hq0 => by subst hq0; simp at hdmul; omega
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hq1 : q = 1
      · subst hq1; simp only [Nat.mul_one] at hdmul; exact Or.inr hdmul
      · exfalso
        have hnodiv := noDivFrom_sound p 2 p (Nat.le_refl 2) (by omega) h
        rcases sq_le_or_of_mul_eq hdmul with hdsq | hqsq
        · exact hnodiv d (by omega) hdsq (Nat.mod_eq_zero_of_dvd ⟨q, hpq⟩)
        · have hqd : q * d = p := by rw [Nat.mul_comm]; exact hdmul
          exact hnodiv q (by omega) hqsq (Nat.mod_eq_zero_of_dvd ⟨d, hqd.symm⟩)

private theorem prime_mod_mul_aux {p b : Nat} (hp : IsPrime p) (hb0 : 0 < b) (hb : b < p) :
    ∀ m a : Nat, a ≤ m → 0 < a → a < p → (a * b) % p = 0 → False
  | 0, _, ha0, hapos, _, _ => by omega
  | m + 1, a, ham, hapos, hap, hab => by
    by_cases ha1 : a = 1
    · subst ha1
      rw [Nat.one_mul, Nat.mod_eq_of_lt hb] at hab
      omega
    · have ha2 : 2 ≤ a := by omega
      let q := p / a
      let r := p % a
      have hr_lt : r < a := Nat.mod_lt p hapos
      have hr_ne0 : r ≠ 0 := by
        intro hr0
        have hdvd : a ∣ p := Nat.dvd_of_mod_eq_zero hr0
        rcases hp.2 a hdvd with h1 | hp'
        · omega
        · omega
      have hr_pos : 0 < r := by omega
      have hdiv_mod : a * q + r = p := by
        dsimp only [q, r]
        exact Nat.div_add_mod p a
      have hdvd_ab : p ∣ a * b := Nat.dvd_of_mod_eq_zero hab
      rcases hdvd_ab with ⟨k, hk⟩
      have heq_mul : p * (k * q) + r * b = p * b := by
        calc p * (k * q) + r * b = (p * k) * q + r * b := by ac_rfl
          _ = (a * b) * q + r * b := by rw [← hk]
          _ = (a * q) * b + r * b := by ac_rfl
          _ = (a * q + r) * b := by rw [Nat.add_mul]
          _ = p * b := by rw [hdiv_mod]
      have hle_kq : k * q ≤ b := by
        have hle_mul : p * (k * q) ≤ p * b := by omega
        exact Nat.le_of_mul_le_mul_left hle_mul (by omega)
      have hrb_eq : r * b = p * (b - k * q) := by
        rw [Nat.mul_sub_left_distrib]
        omega
      have hrb_mod : (r * b) % p = 0 := by
        rw [hrb_eq, Nat.mul_mod_right]
      exact prime_mod_mul_aux hp hb0 hb m r (by omega) hr_pos (by omega) hrb_mod

theorem prime_mod_mul_eq_zero {p : Nat} (hp : IsPrime p) {a b : Nat}
    (ha : a < p) (hb : b < p) (hab : (a * b) % p = 0) : a = 0 ∨ b = 0 := by
  by_cases ha0 : a = 0
  · exact Or.inl ha0
  · by_cases hb0 : b = 0
    · exact Or.inr hb0
    · exact False.elim (prime_mod_mul_aux hp (by omega) hb a a (Nat.le_refl a) (by omega) ha hab)

end Primality

section Block5AndQuints

abbrev Quint := Nat × Nat × Nat × Nat × Nat

def block5Point {k1 k2 k3 k4 k5 : Nat}
    (A1 : List (Point k1)) (A2 : List (Point k2)) (A3 : List (Point k3))
    (A4 : List (Point k4)) (A5 : List (Point k5))
    (q : Quint) : Point (k1 + k2 + k3 + k4 + k5) :=
  appendPoint
    (appendPoint
      (appendPoint (appendPoint (idxPoint A1 q.1) (idxPoint A2 q.2.1)) (idxPoint A3 q.2.2.1))
      (idxPoint A4 q.2.2.2.1))
    (idxPoint A5 q.2.2.2.2)

private theorem block5Point_inj {k1 k2 k3 k4 k5 : Nat}
    {A1 : List (Point k1)} {A2 : List (Point k2)} {A3 : List (Point k3)}
    {A4 : List (Point k4)} {A5 : List (Point k5)}
    (h1 : A1.Nodup) (h2 : A2.Nodup) (h3 : A3.Nodup) (h4 : A4.Nodup) (h5 : A5.Nodup)
    {q1 q2 : Quint}
    (hb1 : q1.1 < A1.length ∧ q1.2.1 < A2.length ∧ q1.2.2.1 < A3.length ∧
           q1.2.2.2.1 < A4.length ∧ q1.2.2.2.2 < A5.length)
    (hb2 : q2.1 < A1.length ∧ q2.2.1 < A2.length ∧ q2.2.2.1 < A3.length ∧
           q2.2.2.2.1 < A4.length ∧ q2.2.2.2.2 < A5.length)
    (heq : block5Point A1 A2 A3 A4 A5 q1 = block5Point A1 A2 A3 A4 A5 q2) :
    q1 = q2 := by
  have ⟨p1234, p5⟩ := appendPoint_inj heq
  have ⟨p123, p4⟩ := appendPoint_inj p1234
  have ⟨p12, p3⟩ := appendPoint_inj p123
  have ⟨p1, p2⟩ := appendPoint_inj p12
  have e1 := idxPoint_inj h1 hb1.1 hb2.1 p1
  have e2 := idxPoint_inj h2 hb1.2.1 hb2.2.1 p2
  have e3 := idxPoint_inj h3 hb1.2.2.1 hb2.2.2.1 p3
  have e4 := idxPoint_inj h4 hb1.2.2.2.1 hb2.2.2.2.1 p4
  have e5 := idxPoint_inj h5 hb1.2.2.2.2 hb2.2.2.2.2 p5
  rcases q1 with ⟨a1, a2, a3, a4, a5⟩
  rcases q2 with ⟨b1, b2, b3, b4, b5⟩
  dsimp only at e1 e2 e3 e4 e5
  subst e1; subst e2; subst e3; subst e4; subst e5
  rfl

private theorem isAcuteAngleZ_block5 {k : Nat} {A : List (Point k)} (hA : IsAcute A)
    {u1 u2 u3 : Nat} (hu1 : u1 < A.length) (hu2 : u2 < A.length) (hu3 : u3 < A.length)
    (hne : u1 ≠ u2 ∧ u2 ≠ u3) :
    IsAcuteAngleZ (idxPoint A u1) (idxPoint A u2) (idxPoint A u3) := by
  by_cases h13 : u1 = u3
  · rw [h13]
    refine isAcuteAngleZ_refl_ends (fun heq => hne.2 ?_)
    exact idxPoint_inj hA.1 hu2 hu3 heq.symm
  · refine hA.2 _ (idxPoint_mem hu1) _ (idxPoint_mem hu2) _ (idxPoint_mem hu3) ?_ ?_ ?_
    · exact fun heq => hne.1 (idxPoint_inj hA.1 hu1 hu2 heq)
    · exact fun heq => hne.2 (idxPoint_inj hA.1 hu2 hu3 heq)
    · exact fun heq => h13 (idxPoint_inj hA.1 hu1 hu3 heq)

private theorem isAcuteAngleZ_five_blocks {k1 k2 k3 k4 k5 : Nat}
    {A1 : List (Point k1)} {A2 : List (Point k2)} {A3 : List (Point k3)}
    {A4 : List (Point k4)} {A5 : List (Point k5)}
    (h1 : IsAcute A1) (h2 : IsAcute A2) (h3 : IsAcute A3) (h4 : IsAcute A4) (h5 : IsAcute A5)
    {q1 q2 q3 : Quint}
    (hb1 : q1.1 < A1.length ∧ q1.2.1 < A2.length ∧ q1.2.2.1 < A3.length ∧
           q1.2.2.2.1 < A4.length ∧ q1.2.2.2.2 < A5.length)
    (hb2 : q2.1 < A1.length ∧ q2.2.1 < A2.length ∧ q2.2.2.1 < A3.length ∧
           q2.2.2.2.1 < A4.length ∧ q2.2.2.2.2 < A5.length)
    (hb3 : q3.1 < A1.length ∧ q3.2.1 < A2.length ∧ q3.2.2.1 < A3.length ∧
           q3.2.2.2.1 < A4.length ∧ q3.2.2.2.2 < A5.length)
    (hgood : (q1.1 ≠ q2.1 ∧ q2.1 ≠ q3.1) ∨
             (q1.2.1 ≠ q2.2.1 ∧ q2.2.1 ≠ q3.2.1) ∨
             (q1.2.2.1 ≠ q2.2.2.1 ∧ q2.2.2.1 ≠ q3.2.2.1) ∨
             (q1.2.2.2.1 ≠ q2.2.2.2.1 ∧ q2.2.2.2.1 ≠ q3.2.2.2.1) ∨
             (q1.2.2.2.2 ≠ q2.2.2.2.2 ∧ q2.2.2.2.2 ≠ q3.2.2.2.2)) :
    IsAcuteAngleZ (block5Point A1 A2 A3 A4 A5 q1)
      (block5Point A1 A2 A3 A4 A5 q2) (block5Point A1 A2 A3 A4 A5 q3) := by
  unfold block5Point
  rcases hgood with hc1 | hc2 | hc3 | hc4 | hc5
  · exact isAcuteAngleZ_append_left _ _ _
      (isAcuteAngleZ_append_left _ _ _
        (isAcuteAngleZ_append_left _ _ _
          (isAcuteAngleZ_append_left _ _ _ (isAcuteAngleZ_block5 h1 hb1.1 hb2.1 hb3.1 hc1))))
  · exact isAcuteAngleZ_append_left _ _ _
      (isAcuteAngleZ_append_left _ _ _
        (isAcuteAngleZ_append_left _ _ _
          (isAcuteAngleZ_append_right _ _ _ (isAcuteAngleZ_block5 h2 hb1.2.1 hb2.2.1 hb3.2.1 hc2))))
  · exact isAcuteAngleZ_append_left _ _ _
      (isAcuteAngleZ_append_left _ _ _
        (isAcuteAngleZ_append_right _ _ _ (isAcuteAngleZ_block5 h3 hb1.2.2.1 hb2.2.2.1 hb3.2.2.1 hc3)))
  · exact isAcuteAngleZ_append_left _ _ _
      (isAcuteAngleZ_append_right _ _ _ (isAcuteAngleZ_block5 h4 hb1.2.2.2.1 hb2.2.2.2.1 hb3.2.2.2.1 hc4))
  · exact isAcuteAngleZ_append_right _ _ _
      (isAcuteAngleZ_block5 h5 hb1.2.2.2.2 hb2.2.2.2.2 hb3.2.2.2.2 hc5)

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

private theorem nodup_append_disjoint_here {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hdisj : ∀ a ∈ l1, a ∉ l2) : (l1 ++ l2).Nodup := by
  rw [List.nodup_append]
  refine ⟨h1, h2, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩

private theorem nodup_map_of_inj_here {α β : Type} (f : α → β)
    (hinj : ∀ x y, f x = f y → x = y) :
    ∀ l : List α, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj_here f hinj l hnd.2⟩
    intro hin
    rcases List.mem_map.mp hin with ⟨y, hy, heq⟩
    have hya := hinj y a heq
    subst hya
    exact hnd.1 hy

def allPairs5 : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | u + 1, v => allPairs5 u v ++ (List.range v).map (fun y => (u, y))

private theorem mem_allPairs5 {x y : Nat} :
    ∀ u v : Nat, (x, y) ∈ allPairs5 u v ↔ x < u ∧ y < v
  | 0, v => by simp [allPairs5]
  | u + 1, v => by
    simp only [allPairs5, List.mem_append, List.mem_map, List.mem_range, mem_allPairs5 u v]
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

private theorem allPairs5_length : ∀ u v : Nat, (allPairs5 u v).length = u * v
  | 0, _ => by simp [allPairs5]
  | u + 1, v => by
    simp only [allPairs5, List.length_append, List.length_map, List.length_range, allPairs5_length u v]
    rw [Nat.add_mul, Nat.one_mul]

private theorem allPairs5_nodup : ∀ u v : Nat, (allPairs5 u v).Nodup
  | 0, _ => by simp [allPairs5]
  | u + 1, v => by
    simp only [allPairs5]
    refine nodup_append_disjoint_here (allPairs5_nodup u v)
      (nodup_map_of_inj_here (fun y => (u, y)) (fun _ _ h => by cases h; rfl) _ List.nodup_range) ?_
    intro ⟨x, y⟩ hx hin
    rw [mem_allPairs5] at hx
    rcases List.mem_map.mp hin with ⟨y', _, heq⟩
    cases heq
    omega

def extendRight {α : Type} : List α → Nat → List (α × Nat)
  | [], _ => []
  | a :: as, w => (List.range w).map (fun y => (a, y)) ++ extendRight as w

private theorem mem_extendRight {α : Type} {a : α} {y : Nat} :
    ∀ (as : List α) (w : Nat), (a, y) ∈ extendRight as w ↔ a ∈ as ∧ y < w
  | [], _ => by simp [extendRight]
  | x :: as, w => by
    simp only [extendRight, List.mem_append, List.mem_map, List.mem_range, mem_extendRight as w,
      List.mem_cons]
    constructor
    · rintro (⟨y', hy', heq⟩ | ⟨hm, hy⟩)
      · cases heq; exact ⟨Or.inl rfl, hy'⟩
      · exact ⟨Or.inr hm, hy⟩
    · rintro ⟨(heq | hm), hy⟩
      · cases heq; exact Or.inl ⟨y, hy, rfl⟩
      · exact Or.inr ⟨hm, hy⟩

private theorem extendRight_length {α : Type} :
    ∀ (as : List α) (w : Nat), (extendRight as w).length = as.length * w
  | [], _ => by simp [extendRight]
  | _ :: as, w => by
    simp only [extendRight, List.length_append, List.length_map, List.length_range,
      List.length_cons, extendRight_length as w]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm w]

private theorem extendRight_nodup {α : Type} :
    ∀ (as : List α) (w : Nat), as.Nodup → (extendRight as w).Nodup
  | [], _, _ => by simp [extendRight]
  | a :: as, w, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [extendRight]
    refine nodup_append_disjoint_here
      (nodup_map_of_inj_here (fun y => (a, y)) (fun _ _ h => by cases h; rfl) _ List.nodup_range)
      (extendRight_nodup as w hnd.2) ?_
    intro ⟨x, y⟩ hx hin
    rcases List.mem_map.mp hx with ⟨y', _, heq⟩
    cases heq
    rw [mem_extendRight] at hin
    exact hnd.1 hin.1

def allQuints (a1 a2 a3 a4 a5 : Nat) : List Quint :=
  (extendRight (extendRight (extendRight (allPairs5 a1 a2) a3) a4) a5).map
    (fun ((((x1, x2), x3), x4), x5) => (x1, x2, x3, x4, x5))

private theorem mem_allQuints {a1 a2 a3 a4 a5 x1 x2 x3 x4 x5 : Nat} :
    (x1, x2, x3, x4, x5) ∈ allQuints a1 a2 a3 a4 a5 ↔
      x1 < a1 ∧ x2 < a2 ∧ x3 < a3 ∧ x4 < a4 ∧ x5 < a5 := by
  unfold allQuints
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨⟨⟨⟨y1, y2⟩, y3⟩, y4⟩, y5⟩, hy, heq⟩
    cases heq
    rw [mem_extendRight, mem_extendRight, mem_extendRight, mem_allPairs5] at hy
    exact ⟨hy.1.1.1.1, hy.1.1.1.2, hy.1.1.2, hy.1.2, hy.2⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨((((x1, x2), x3), x4), x5), ?_, rfl⟩
    rw [mem_extendRight, mem_extendRight, mem_extendRight, mem_allPairs5]
    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩

private theorem allQuints_length (a1 a2 a3 a4 a5 : Nat) :
    (allQuints a1 a2 a3 a4 a5).length = a1 * a2 * a3 * a4 * a5 := by
  unfold allQuints
  rw [List.length_map, extendRight_length, extendRight_length, extendRight_length, allPairs5_length]

private theorem allQuints_nodup (a1 a2 a3 a4 a5 : Nat) :
    (allQuints a1 a2 a3 a4 a5).Nodup := by
  unfold allQuints
  apply nodup_map_of_inj_here
  · intro ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ ⟨⟨⟨⟨a', b'⟩, c'⟩, d'⟩, e'⟩ h
    cases h
    rfl
  · exact extendRight_nodup _ _ (extendRight_nodup _ _ (extendRight_nodup _ _ (allPairs5_nodup _ _)))

end Block5AndQuints

section Vandermonde2x5

/-- First MDS syndrome: sum of all five block indices modulo `p`. -/
def syn1 (q : Quint) (p : Nat) : Nat :=
  (q.1 + q.2.1 + q.2.2.1 + q.2.2.2.1 + q.2.2.2.2) % p

/-- Second MDS syndrome: Vandermonde weighted sum `0*i1 + 1*i2 + 2*i3 + 3*i4 + 4*i5` modulo `p`. -/
def syn2 (q : Quint) (p : Nat) : Nat :=
  (q.2.1 + 2 * q.2.2.1 + 3 * q.2.2.2.1 + 4 * q.2.2.2.2) % p

private theorem mod_add_left_cancel_here {a b c N : Nat} (hb : b < N) (hc : c < N)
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
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, mod_ge (a % N + c) (by omega) (by omega)] at h; omega
  · rw [mod_ge (a % N + b) (by omega) (by omega), Nat.mod_eq_of_lt h2] at h; omega
  · rw [mod_ge (a % N + b) (by omega) (by omega), mod_ge (a % N + c) (by omega) (by omega)] at h
    omega

private theorem mod_add_cancel_right_gen {a b r p : Nat} (hp : 0 < p)
    (h : (a + r) % p = (b + r) % p) : a % p = b % p := by
  rw [Nat.add_comm a r, Nat.add_comm b r] at h
  have h' : (r + a % p) % p = (r + b % p) % p := by
    calc (r + a % p) % p
        = (r % p + (a % p) % p) % p := Nat.add_mod r (a % p) p
      _ = (r % p + a % p) % p := by rw [Nat.mod_mod]
      _ = (r + a) % p := (Nat.add_mod r a p).symm
      _ = (r + b) % p := h
      _ = (r % p + b % p) % p := Nat.add_mod r b p
      _ = (r % p + (b % p) % p) % p := by rw [Nat.mod_mod]
      _ = (r + b % p) % p := (Nat.add_mod r (b % p) p).symm
  exact mod_add_left_cancel_here (Nat.mod_lt a hp) (Nat.mod_lt b hp) h'

private theorem mod_eq_imp_mul_left_eq {u v c p : Nat} (h : u % p = v % p) :
    (c * u) % p = (c * v) % p := by
  rw [Nat.mul_mod c u p, h, ← Nat.mul_mod c v p]

private theorem vandermonde2_with_rest {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    {b c xb xc yb yc rest1 rest2 : Nat} (hbc : b < c) (hc4 : c ≤ 4)
    (hxb : xb < p) (hxc : xc < p) (hyb : yb < p) (hyc : yc < p)
    (hs1 : (xb + xc + rest1) % p = (yb + yc + rest1) % p)
    (hs2 : (b * xb + c * xc + rest2) % p = (b * yb + c * yc + rest2) % p) :
    xb = yb ∧ xc = yc := by
  have hp0 : 0 < p := by omega
  have hs1' : (xb + xc) % p = (yb + yc) % p := mod_add_cancel_right_gen hp0 hs1
  have hs2' : (b * xb + c * xc) % p = (b * yb + c * yc) % p := mod_add_cancel_right_gen hp0 hs2
  have hb_mul : (b * (xb + xc)) % p = (b * (yb + yc)) % p := mod_eq_imp_mul_left_eq hs1'
  have hc_split : c = b + (c - b) := by omega
  have lhs_eq : b * xb + c * xc = b * (xb + xc) + (c - b) * xc := by
    have h1 : c * xc = (b + (c - b)) * xc := by rw [← hc_split]
    rw [h1, Nat.add_mul, Nat.mul_add]
    omega
  have rhs_eq : b * yb + c * yc = b * (yb + yc) + (c - b) * yc := by
    have h1 : c * yc = (b + (c - b)) * yc := by rw [← hc_split]
    rw [h1, Nat.add_mul, Nat.mul_add]
    omega
  rw [lhs_eq, rhs_eq] at hs2'
  have hdiff_mod : ((c - b) * xc) % p = ((c - b) * yc) % p := by
    rw [Nat.add_comm (b * (xb + xc)), Nat.add_comm (b * (yb + yc))] at hs2'
    have h1 : ((c - b) * xc + b * (xb + xc) % p) % p = ((c - b) * yc + b * (xb + xc) % p) % p := by
      calc ((c - b) * xc + b * (xb + xc) % p) % p
          = (((c - b) * xc) % p + (b * (xb + xc) % p) % p) % p := Nat.add_mod _ _ p
        _ = (((c - b) * xc) % p + (b * (xb + xc)) % p) % p := by rw [Nat.mod_mod]
        _ = ((c - b) * xc + b * (xb + xc)) % p := (Nat.add_mod _ _ p).symm
        _ = ((c - b) * yc + b * (yb + yc)) % p := hs2'
        _ = (((c - b) * yc) % p + (b * (yb + yc)) % p) % p := Nat.add_mod _ _ p
        _ = (((c - b) * yc) % p + (b * (xb + xc)) % p) % p := by rw [hb_mul]
        _ = (((c - b) * yc) % p + (b * (xb + xc) % p) % p) % p := by rw [Nat.mod_mod]
        _ = ((c - b) * yc + b * (xb + xc) % p) % p := (Nat.add_mod _ _ p).symm
    exact mod_add_cancel_right_gen hp0 h1
  have hxc_yc : xc = yc := by
    by_cases hle : yc ≤ xc
    · have hmul_sub : (c - b) * xc = (c - b) * (xc - yc) + (c - b) * yc := by
        rw [← Nat.mul_add]
        have heq : xc - yc + yc = xc := by omega
        rw [heq]
      rw [hmul_sub] at hdiff_mod
      have hdiff' : ((c - b) * (xc - yc) + (c - b) * yc) % p = (0 + (c - b) * yc) % p := by
        rw [Nat.zero_add]
        exact hdiff_mod
      have hz := mod_add_cancel_right_gen hp0 hdiff'
      rw [Nat.zero_mod] at hz
      have hcb_lt : c - b < p := by omega
      have hxy_lt : xc - yc < p := by omega
      rcases prime_mod_mul_eq_zero hp hcb_lt hxy_lt hz with hcb0 | hxy0
      · omega
      · omega
    · have hle' : xc ≤ yc := by omega
      have hmul_sub : (c - b) * yc = (c - b) * (yc - xc) + (c - b) * xc := by
        rw [← Nat.mul_add]
        have heq : yc - xc + xc = yc := by omega
        rw [heq]
      rw [hmul_sub] at hdiff_mod
      have hdiff' : ((c - b) * (yc - xc) + (c - b) * xc) % p = (0 + (c - b) * xc) % p := by
        rw [Nat.zero_add]
        exact hdiff_mod.symm
      have hz := mod_add_cancel_right_gen hp0 hdiff'
      rw [Nat.zero_mod] at hz
      have hcb_lt : c - b < p := by omega
      have hxy_lt : yc - xc < p := by omega
      rcases prime_mod_mul_eq_zero hp hcb_lt hxy_lt hz with hcb0 | hxy0
      · omega
      · omega
  subst hxc_yc
  have hxb_mod : xb % p = yb % p := mod_add_cancel_right_gen hp0 hs1'
  rw [Nat.mod_eq_of_lt hxb, Nat.mod_eq_of_lt hyb] at hxb_mod
  exact ⟨hxb_mod, rfl⟩

private theorem vandermonde_2x5_of_three_eq {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    {x1 x2 x3 x4 x5 y1 y2 y3 y4 y5 : Nat}
    (hx1 : x1 < p) (hx2 : x2 < p) (hx3 : x3 < p) (hx4 : x4 < p) (hx5 : x5 < p)
    (hy1 : y1 < p) (hy2 : y2 < p) (hy3 : y3 < p) (hy4 : y4 < p) (hy5 : y5 < p)
    (hs1 : (x1 + x2 + x3 + x4 + x5) % p = (y1 + y2 + y3 + y4 + y5) % p)
    (hs2 : (x2 + 2 * x3 + 3 * x4 + 4 * x5) % p = (y2 + 2 * y3 + 3 * y4 + 4 * y5) % p)
    (heq3 : (x3 = y3 ∧ x4 = y4 ∧ x5 = y5) ∨
            (x2 = y2 ∧ x4 = y4 ∧ x5 = y5) ∨
            (x2 = y2 ∧ x3 = y3 ∧ x5 = y5) ∨
            (x2 = y2 ∧ x3 = y3 ∧ x4 = y4) ∨
            (x1 = y1 ∧ x4 = y4 ∧ x5 = y5) ∨
            (x1 = y1 ∧ x3 = y3 ∧ x5 = y5) ∨
            (x1 = y1 ∧ x3 = y3 ∧ x4 = y4) ∨
            (x1 = y1 ∧ x2 = y2 ∧ x5 = y5) ∨
            (x1 = y1 ∧ x2 = y2 ∧ x4 = y4) ∨
            (x1 = y1 ∧ x2 = y2 ∧ x3 = y3)) :
    (x1, x2, x3, x4, x5) = (y1, y2, y3, y4, y5) := by
  rcases heq3 with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have ⟨a, b⟩ := vandermonde2_with_rest hp hp5 (b := 0) (c := 1) (by omega) (by omega)
      hx1 hx2 hy1 hy2
      (by simpa [Nat.add_assoc] using hs1)
      (by
        have l1 : 0 * x1 + 1 * x2 + (2 * x3 + 3 * x4 + 4 * x5) = x2 + 2 * x3 + 3 * x4 + 4 * x5 := by omega
        have l2 : 0 * y1 + 1 * y2 + (2 * x3 + 3 * x4 + 4 * x5) = y2 + 2 * x3 + 3 * x4 + 4 * x5 := by omega
        rw [l1, l2]; exact hs2)
    subst a; subst b; rfl
  · have ⟨a, b⟩ := vandermonde2_with_rest hp hp5 (b := 0) (c := 2) (by omega) (by omega)
      hx1 hx3 hy1 hy3
      (by
        have l1 : x1 + x3 + (x2 + x4 + x5) = x1 + x2 + x3 + x4 + x5 := by omega
        have l2 : y1 + y3 + (x2 + x4 + x5) = y1 + x2 + y3 + x4 + x5 := by omega
        rw [l1, l2]; exact hs1)
      (by
        have l1 : 0 * x1 + 2 * x3 + (x2 + 3 * x4 + 4 * x5) = x2 + 2 * x3 + 3 * x4 + 4 * x5 := by omega
        have l2 : 0 * y1 + 2 * y3 + (x2 + 3 * x4 + 4 * x5) = x2 + 2 * y3 + 3 * x4 + 4 * x5 := by omega
        rw [l1, l2]; exact hs2)
    subst a; subst b; rfl
  · have ⟨a, b⟩ := vandermonde2_with_rest hp hp5 (b := 0) (c := 3) (by omega) (by omega)
      hx1 hx4 hy1 hy4
      (by
        have l1 : x1 + x4 + (x2 + x3 + x5) = x1 + x2 + x3 + x4 + x5 := by omega
        have l2 : y1 + y4 + (x2 + x3 + x5) = y1 + x2 + x3 + y4 + x5 := by omega
        rw [l1, l2]; exact hs1)
      (by
        have l1 : 0 * x1 + 3 * x4 + (x2 + 2 * x3 + 4 * x5) = x2 + 2 * x3 + 3 * x4 + 4 * x5 := by omega
        have l2 : 0 * y1 + 3 * y4 + (x2 + 2 * x3 + 4 * x5) = x2 + 2 * x3 + 3 * y4 + 4 * x5 := by omega
        rw [l1, l2]; exact hs2)
    subst a; subst b; rfl
  · have ⟨a, b⟩ := vandermonde2_with_rest hp hp5 (b := 0) (c := 4) (by omega) (by omega)
      hx1 hx5 hy1 hy5
      (by
        have l1 : x1 + x5 + (x2 + x3 + x4) = x1 + x2 + x3 + x4 + x5 := by omega
        have l2 : y1 + y5 + (x2 + x3 + x4) = y1 + x2 + x3 + x4 + y5 := by omega
        rw [l1, l2]; exact hs1)
      (by
        have l1 : 0 * x1 + 4 * x5 + (x2 + 2 * x3 + 3 * x4) = x2 + 2 * x3 + 3 * x4 + 4 * x5 := by omega
        have l2 : 0 * y1 + 4 * y5 + (x2 + 2 * x3 + 3 * x4) = x2 + 2 * x3 + 3 * x4 + 4 * y5 := by omega
        rw [l1, l2]; exact hs2)
    subst a; subst b; rfl
  · have ⟨a, b⟩ := vandermonde2_with_rest hp hp5 (b := 1) (c := 2) (by omega) (by omega)
      hx2 hx3 hy2 hy3
      (by
        have l1 : x2 + x3 + (x1 + x4 + x5) = x1 + x2 + x3 + x4 + x5 := by omega
        have l2 : y2 + y3 + (x1 + x4 + x5) = x1 + y2 + y3 + x4 + x5 := by omega
        rw [l1, l2]; exact hs1)
      (by
        have l1 : 1 * x2 + 2 * x3 + (3 * x4 + 4 * x5) = x2 + 2 * x3 + 3 * x4 + 4 * x5 := by omega
        have l2 : 1 * y2 + 2 * y3 + (3 * x4 + 4 * x5) = y2 + 2 * y3 + 3 * x4 + 4 * x5 := by omega
        rw [l1, l2]; exact hs2)
    subst a; subst b; rfl
  · have ⟨a, b⟩ := vandermonde2_with_rest hp hp5 (b := 1) (c := 3) (by omega) (by omega)
      hx2 hx4 hy2 hy4
      (by
        have l1 : x2 + x4 + (x1 + x3 + x5) = x1 + x2 + x3 + x4 + x5 := by omega
        have l2 : y2 + y4 + (x1 + x3 + x5) = x1 + y2 + x3 + y4 + x5 := by omega
        rw [l1, l2]; exact hs1)
      (by
        have l1 : 1 * x2 + 3 * x4 + (2 * x3 + 4 * x5) = x2 + 2 * x3 + 3 * x4 + 4 * x5 := by omega
        have l2 : 1 * y2 + 3 * y4 + (2 * x3 + 4 * x5) = y2 + 2 * x3 + 3 * y4 + 4 * x5 := by omega
        rw [l1, l2]; exact hs2)
    subst a; subst b; rfl
  · have ⟨a, b⟩ := vandermonde2_with_rest hp hp5 (b := 1) (c := 4) (by omega) (by omega)
      hx2 hx5 hy2 hy5
      (by
        have l1 : x2 + x5 + (x1 + x3 + x4) = x1 + x2 + x3 + x4 + x5 := by omega
        have l2 : y2 + y5 + (x1 + x3 + x4) = x1 + y2 + x3 + x4 + y5 := by omega
        rw [l1, l2]; exact hs1)
      (by
        have l1 : 1 * x2 + 4 * x5 + (2 * x3 + 3 * x4) = x2 + 2 * x3 + 3 * x4 + 4 * x5 := by omega
        have l2 : 1 * y2 + 4 * y5 + (2 * x3 + 3 * x4) = y2 + 2 * x3 + 3 * x4 + 4 * y5 := by omega
        rw [l1, l2]; exact hs2)
    subst a; subst b; rfl
  · have ⟨a, b⟩ := vandermonde2_with_rest hp hp5 (b := 2) (c := 3) (by omega) (by omega)
      hx3 hx4 hy3 hy4
      (by
        have l1 : x3 + x4 + (x1 + x2 + x5) = x1 + x2 + x3 + x4 + x5 := by omega
        have l2 : y3 + y4 + (x1 + x2 + x5) = x1 + x2 + y3 + y4 + x5 := by omega
        rw [l1, l2]; exact hs1)
      (by
        have l1 : 2 * x3 + 3 * x4 + (x2 + 4 * x5) = x2 + 2 * x3 + 3 * x4 + 4 * x5 := by omega
        have l2 : 2 * y3 + 3 * y4 + (x2 + 4 * x5) = x2 + 2 * y3 + 3 * y4 + 4 * x5 := by omega
        rw [l1, l2]; exact hs2)
    subst a; subst b; rfl
  · have ⟨a, b⟩ := vandermonde2_with_rest hp hp5 (b := 2) (c := 4) (by omega) (by omega)
      hx3 hx5 hy3 hy5
      (by
        have l1 : x3 + x5 + (x1 + x2 + x4) = x1 + x2 + x3 + x4 + x5 := by omega
        have l2 : y3 + y5 + (x1 + x2 + x4) = x1 + x2 + y3 + x4 + y5 := by omega
        rw [l1, l2]; exact hs1)
      (by
        have l1 : 2 * x3 + 4 * x5 + (x2 + 3 * x4) = x2 + 2 * x3 + 3 * x4 + 4 * x5 := by omega
        have l2 : 2 * y3 + 4 * y5 + (x2 + 3 * x4) = x2 + 2 * y3 + 3 * x4 + 4 * y5 := by omega
        rw [l1, l2]; exact hs2)
    subst a; subst b; rfl
  · have ⟨a, b⟩ := vandermonde2_with_rest hp hp5 (b := 3) (c := 4) (by omega) (by omega)
      hx4 hx5 hy4 hy5
      (by
        have l1 : x4 + x5 + (x1 + x2 + x3) = x1 + x2 + x3 + x4 + x5 := by omega
        have l2 : y4 + y5 + (x1 + x2 + x3) = x1 + x2 + x3 + y4 + y5 := by omega
        rw [l1, l2]; exact hs1)
      (by
        have l1 : 3 * x4 + 4 * x5 + (x2 + 2 * x3) = x2 + 2 * x3 + 3 * x4 + 4 * x5 := by omega
        have l2 : 3 * y4 + 4 * y5 + (x2 + 2 * x3) = x2 + 2 * x3 + 3 * y4 + 4 * y5 := by omega
        rw [l1, l2]; exact hs2)
    subst a; subst b; rfl

private def hasThreeB (a1 a2 a3 a4 a5 : Bool) : Bool :=
  (a3 && a4 && a5) || (a2 && a4 && a5) || (a2 && a3 && a5) || (a2 && a3 && a4) ||
  (a1 && a4 && a5) || (a1 && a3 && a5) || (a1 && a3 && a4) ||
  (a1 && a2 && a5) || (a1 && a2 && a4) || (a1 && a2 && a3)

private theorem hasThreeB_or {a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : Bool}
    (h1 : a1 = true ∨ b1 = true) (h2 : a2 = true ∨ b2 = true) (h3 : a3 = true ∨ b3 = true)
    (h4 : a4 = true ∨ b4 = true) (h5 : a5 = true ∨ b5 = true) :
    hasThreeB a1 a2 a3 a4 a5 = true ∨ hasThreeB b1 b2 b3 b4 b5 = true := by
  cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;>
    simp_all [hasThreeB]

private theorem three_of_five_of_hasThreeB {x1 x2 x3 x4 x5 y1 y2 y3 y4 y5 : Nat}
    (h : hasThreeB (x1 == y1) (x2 == y2) (x3 == y3) (x4 == y4) (x5 == y5) = true) :
    (x3 = y3 ∧ x4 = y4 ∧ x5 = y5) ∨
    (x2 = y2 ∧ x4 = y4 ∧ x5 = y5) ∨
    (x2 = y2 ∧ x3 = y3 ∧ x5 = y5) ∨
    (x2 = y2 ∧ x3 = y3 ∧ x4 = y4) ∨
    (x1 = y1 ∧ x4 = y4 ∧ x5 = y5) ∨
    (x1 = y1 ∧ x3 = y3 ∧ x5 = y5) ∨
    (x1 = y1 ∧ x3 = y3 ∧ x4 = y4) ∨
    (x1 = y1 ∧ x2 = y2 ∧ x5 = y5) ∨
    (x1 = y1 ∧ x2 = y2 ∧ x4 = y4) ∨
    (x1 = y1 ∧ x2 = y2 ∧ x3 = y3) := by
  simpa [hasThreeB, and_assoc, or_assoc] using h

private theorem exists_good_block_of_distinct_fiber {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    {q1 q2 q3 : Quint}
    (hb1 : q1.1 < p ∧ q1.2.1 < p ∧ q1.2.2.1 < p ∧ q1.2.2.2.1 < p ∧ q1.2.2.2.2 < p)
    (hb2 : q2.1 < p ∧ q2.2.1 < p ∧ q2.2.2.1 < p ∧ q2.2.2.2.1 < p ∧ q2.2.2.2.2 < p)
    (hb3 : q3.1 < p ∧ q3.2.1 < p ∧ q3.2.2.1 < p ∧ q3.2.2.2.1 < p ∧ q3.2.2.2.2 < p)
    (h12 : q1 ≠ q2) (h23 : q2 ≠ q3)
    (hs1_12 : syn1 q1 p = syn1 q2 p) (hs2_12 : syn2 q1 p = syn2 q2 p)
    (hs1_23 : syn1 q2 p = syn1 q3 p) (hs2_23 : syn2 q2 p = syn2 q3 p) :
    (q1.1 ≠ q2.1 ∧ q2.1 ≠ q3.1) ∨
    (q1.2.1 ≠ q2.2.1 ∧ q2.2.1 ≠ q3.2.1) ∨
    (q1.2.2.1 ≠ q2.2.2.1 ∧ q2.2.2.1 ≠ q3.2.2.1) ∨
    (q1.2.2.2.1 ≠ q2.2.2.2.1 ∧ q2.2.2.2.1 ≠ q3.2.2.2.1) ∨
    (q1.2.2.2.2 ≠ q2.2.2.2.2 ∧ q2.2.2.2.2 ≠ q3.2.2.2.2) := by
  by_cases hgood :
      (q1.1 ≠ q2.1 ∧ q2.1 ≠ q3.1) ∨
      (q1.2.1 ≠ q2.2.1 ∧ q2.2.1 ≠ q3.2.1) ∨
      (q1.2.2.1 ≠ q2.2.2.1 ∧ q2.2.2.1 ≠ q3.2.2.1) ∨
      (q1.2.2.2.1 ≠ q2.2.2.2.1 ∧ q2.2.2.2.1 ≠ q3.2.2.2.1) ∨
      (q1.2.2.2.2 ≠ q2.2.2.2.2 ∧ q2.2.2.2.2 ≠ q3.2.2.2.2)
  · exact hgood
  · exfalso
    have e1 : (q1.1 == q2.1) = true ∨ (q2.1 == q3.1) = true := by
      by_cases h : q1.1 = q2.1
      · exact Or.inl (beq_iff_eq.mpr h)
      · exact Or.inr (beq_iff_eq.mpr (Classical.byContradiction fun h' => hgood (Or.inl ⟨h, h'⟩)))
    have e2 : (q1.2.1 == q2.2.1) = true ∨ (q2.2.1 == q3.2.1) = true := by
      by_cases h : q1.2.1 = q2.2.1
      · exact Or.inl (beq_iff_eq.mpr h)
      · exact Or.inr (beq_iff_eq.mpr (Classical.byContradiction fun h' => hgood (Or.inr (Or.inl ⟨h, h'⟩))))
    have e3 : (q1.2.2.1 == q2.2.2.1) = true ∨ (q2.2.2.1 == q3.2.2.1) = true := by
      by_cases h : q1.2.2.1 = q2.2.2.1
      · exact Or.inl (beq_iff_eq.mpr h)
      · exact Or.inr (beq_iff_eq.mpr (Classical.byContradiction fun h' => hgood (Or.inr (Or.inr (Or.inl ⟨h, h'⟩)))))
    have e4 : (q1.2.2.2.1 == q2.2.2.2.1) = true ∨ (q2.2.2.2.1 == q3.2.2.2.1) = true := by
      by_cases h : q1.2.2.2.1 = q2.2.2.2.1
      · exact Or.inl (beq_iff_eq.mpr h)
      · exact Or.inr (beq_iff_eq.mpr (Classical.byContradiction fun h' => hgood (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h'⟩))))))
    have e5 : (q1.2.2.2.2 == q2.2.2.2.2) = true ∨ (q2.2.2.2.2 == q3.2.2.2.2) = true := by
      by_cases h : q1.2.2.2.2 = q2.2.2.2.2
      · exact Or.inl (beq_iff_eq.mpr h)
      · exact Or.inr (beq_iff_eq.mpr (Classical.byContradiction fun h' => hgood (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, h'⟩))))))
    rcases hasThreeB_or e1 e2 e3 e4 e5 with hleft | hright
    · exact h12 (vandermonde_2x5_of_three_eq hp hp5 hb1.1 hb1.2.1 hb1.2.2.1 hb1.2.2.2.1 hb1.2.2.2.2
        hb2.1 hb2.2.1 hb2.2.2.1 hb2.2.2.2.1 hb2.2.2.2.2 hs1_12 hs2_12 (three_of_five_of_hasThreeB hleft))
    · exact h23 (vandermonde_2x5_of_three_eq hp hp5 hb2.1 hb2.2.1 hb2.2.2.1 hb2.2.2.2.1 hb2.2.2.2.2
        hb3.1 hb3.2.1 hb3.2.2.1 hb3.2.2.2.1 hb3.2.2.2.2 hs1_23 hs2_23 (three_of_five_of_hasThreeB hright))

end Vandermonde2x5

section HarangiS3Construction

/-- Harangi's Theorem 3.14 (`s = 3`) index quintuples in syndrome fiber `(u, v)` modulo `p`. -/
def harangiS3Idx (a1 a2 a3 a4 a5 p u v : Nat) : List Quint :=
  (allQuints a1 a2 a3 a4 a5).filter (fun q => (syn1 q p == u) && (syn2 q p == v))

/-- Harangi's Theorem 3.14 (`s = 3`) acute set in dimension `k1 + k2 + k3 + k4 + k5`. -/
def harangiS3Set {k1 k2 k3 k4 k5 : Nat}
    (A1 : List (Point k1)) (A2 : List (Point k2)) (A3 : List (Point k3))
    (A4 : List (Point k4)) (A5 : List (Point k5))
    (p u v : Nat) : List (Point (k1 + k2 + k3 + k4 + k5)) :=
  (harangiS3Idx A1.length A2.length A3.length A4.length A5.length p u v).map
    (block5Point A1 A2 A3 A4 A5)

private theorem nodup_filter_here {α : Type} (p : α → Bool) {xs : List α} (h : xs.Nodup) :
    (xs.filter p).Nodup :=
  h.sublist List.filter_sublist

theorem isAcute_harangiS3Set {k1 k2 k3 k4 k5 : Nat}
    {A1 : List (Point k1)} {A2 : List (Point k2)} {A3 : List (Point k3)}
    {A4 : List (Point k4)} {A5 : List (Point k5)}
    (h1 : IsAcute A1) (h2 : IsAcute A2) (h3 : IsAcute A3) (h4 : IsAcute A4) (h5 : IsAcute A5)
    {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    (hl1 : A1.length ≤ p) (hl2 : A2.length ≤ p) (hl3 : A3.length ≤ p)
    (hl4 : A4.length ≤ p) (hl5 : A5.length ≤ p)
    (u v : Nat) :
    IsAcute (harangiS3Set A1 A2 A3 A4 A5 p u v) := by
  unfold harangiS3Set
  have hmem_bd : ∀ q ∈ harangiS3Idx A1.length A2.length A3.length A4.length A5.length p u v,
      q.1 < A1.length ∧ q.2.1 < A2.length ∧ q.2.2.1 < A3.length ∧
      q.2.2.2.1 < A4.length ∧ q.2.2.2.2 < A5.length := by
    intro ⟨a, b, c, d, e⟩ hq
    simp only [harangiS3Idx, List.mem_filter, mem_allQuints] at hq
    exact hq.1
  have hmem_syn : ∀ q ∈ harangiS3Idx A1.length A2.length A3.length A4.length A5.length p u v,
      syn1 q p = u ∧ syn2 q p = v := by
    intro q hq
    simp only [harangiS3Idx, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hq
    exact hq.2
  refine ⟨nodup_map_of_mem_inj_here (block5Point A1 A2 A3 A4 A5)
    (harangiS3Idx A1.length A2.length A3.length A4.length A5.length p u v)
    (nodup_filter_here _ (allQuints_nodup _ _ _ _ _))
    (fun q1 hq1 q2 hq2 heq => block5Point_inj h1.1 h2.1 h3.1 h4.1 h5.1 (hmem_bd q1 hq1) (hmem_bd q2 hq2) heq), ?_⟩
  intro x hx y hy z hz hxy hyz _
  rcases List.mem_map.mp hx with ⟨q1, hq1, rfl⟩
  rcases List.mem_map.mp hy with ⟨q2, hq2, rfl⟩
  rcases List.mem_map.mp hz with ⟨q3, hq3, rfl⟩
  have hb1 := hmem_bd q1 hq1
  have hb2 := hmem_bd q2 hq2
  have hb3 := hmem_bd q3 hq3
  have hs1 := hmem_syn q1 hq1
  have hs2 := hmem_syn q2 hq2
  have hs3 := hmem_syn q3 hq3
  have hq12 : q1 ≠ q2 := fun h => hxy (by subst h; rfl)
  have hq23 : q2 ≠ q3 := fun h => hyz (by subst h; rfl)
  have hbp1 : q1.1 < p ∧ q1.2.1 < p ∧ q1.2.2.1 < p ∧ q1.2.2.2.1 < p ∧ q1.2.2.2.2 < p :=
    ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hbp2 : q2.1 < p ∧ q2.2.1 < p ∧ q2.2.2.1 < p ∧ q2.2.2.2.1 < p ∧ q2.2.2.2.2 < p :=
    ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hbp3 : q3.1 < p ∧ q3.2.1 < p ∧ q3.2.2.1 < p ∧ q3.2.2.2.1 < p ∧ q3.2.2.2.2 < p :=
    ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hgood := exists_good_block_of_distinct_fiber hp hp5 hbp1 hbp2 hbp3 hq12 hq23
    (hs1.1.trans hs2.1.symm) (hs1.2.trans hs2.2.symm)
    (hs2.1.trans hs3.1.symm) (hs2.2.trans hs3.2.symm)
  exact isAcuteAngleZ_five_blocks h1 h2 h3 h4 h5 hb1 hb2 hb3 hgood

private theorem sum_allPairs5_indicator {p u v : Nat} (hu : u < p) (hv : v < p) :
    ((allPairs5 p p).map (fun pr : Nat × Nat => if u == pr.1 && v == pr.2 then 1 else 0)).sum = 1 := by
  have hgen : ∀ a b : Nat,
      ((allPairs5 a b).map (fun pr : Nat × Nat => if u == pr.1 && v == pr.2 then 1 else 0)).sum =
        if u < a ∧ v < b then 1 else 0 := by
    intro a b
    induction a with
    | zero => simp [allPairs5]
    | succ a ih =>
      simp only [allPairs5, List.map_append, List.sum_append, ih, List.map_map, Function.comp_def]
      have hrow : ∀ c : Nat,
          ((List.range c).map (fun y => if u == a && v == y then 1 else 0)).sum =
            if u = a ∧ v < c then 1 else 0 := by
        intro c
        induction c with
        | zero => simp
        | succ c ihc =>
          rw [List.range_succ, List.map_append, List.sum_append, ihc, List.map_singleton, List.sum_singleton]
          by_cases hc : u = a ∧ v = c
          · rcases hc with ⟨rfl, rfl⟩
            have hnot : ¬ (v < v) := by omega
            simp [hnot]
          · have heq : (u == a && v == c) = false := by
              cases h1 : (u == a) <;> cases h2 : (v == c) <;> simp_all
            have hiff : (u = a ∧ v < c + 1) ↔ (u = a ∧ v < c) := by omega
            simp [heq, hiff]
      rw [hrow b]
      by_cases h3 : v < b
      · by_cases h1 : u < a
        · have ha1 : u < a + 1 := by omega
          have hne : ¬ (u = a) := by omega
          simp [h1, ha1, hne, h3]
        · by_cases h2 : u = a
          · subst h2; simp [h1, h3]
          · have hna1 : ¬ (u < a + 1) := by omega
            simp [h1, h2, hna1, h3]
      · simp [h3]
  rw [hgen p p]
  simp [hu, hv]

private theorem sum_map_add_here {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun t => f t + g t)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; omega

private theorem sum_filter_pair_buckets {α : Type} (k1 k2 : α → Nat) (p : Nat) (hp : 0 < p) :
    ∀ xs : List α,
      ((allPairs5 p p).map (fun pr : Nat × Nat =>
        (xs.filter (fun x => k1 x % p == pr.1 && k2 x % p == pr.2)).length)).sum = xs.length
  | [] => by
    have hz : ∀ l : List (Nat × Nat), (l.map (fun _ => 0)).sum = 0 := by
      intro l; induction l <;> simp [*]
    simp [hz]
  | x :: xs => by
    have ih := sum_filter_pair_buckets k1 k2 p hp xs
    have hsplit : ∀ pr : Nat × Nat,
        ((x :: xs).filter (fun y => k1 y % p == pr.1 && k2 y % p == pr.2)).length =
          (if k1 x % p == pr.1 && k2 x % p == pr.2 then 1 else 0) +
          (xs.filter (fun y => k1 y % p == pr.1 && k2 y % p == pr.2)).length := by
      intro ⟨u, v⟩
      simp only [List.filter_cons]
      cases (k1 x % p == u && k2 x % p == v) <;> simp [Nat.add_comm]
    have heq : (allPairs5 p p).map (fun pr : Nat × Nat =>
          ((x :: xs).filter (fun y => k1 y % p == pr.1 && k2 y % p == pr.2)).length) =
        (allPairs5 p p).map (fun pr : Nat × Nat =>
          (if k1 x % p == pr.1 && k2 x % p == pr.2 then 1 else 0) +
          (xs.filter (fun y => k1 y % p == pr.1 && k2 y % p == pr.2)).length) :=
      List.map_congr_left (fun pr _ => hsplit pr)
    rw [heq, sum_map_add_here,
        sum_allPairs5_indicator (Nat.mod_lt (k1 x) hp) (Nat.mod_lt (k2 x) hp),
        ih, Nat.add_comm, List.length_cons]

private theorem sum_map_lt_of_forall_lt_pair {α : Type} (f : α → Nat) (bound : Nat) :
    ∀ l : List α, l ≠ [] → (∀ t ∈ l, f t < bound) → (l.map f).sum < l.length * bound
  | [], hne, _ => absurd rfl hne
  | [a], _, hlt => by simp [hlt a (.head _)]
  | a :: b :: l, _, hlt => by
    have ih := sum_map_lt_of_forall_lt_pair f bound (b :: l) (by simp) (fun t ht => hlt t (.tail _ ht))
    have ha := hlt a (.head _)
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    have hlen : (a :: b :: l).length = (b :: l).length + 1 := rfl
    rw [hlen, Nat.add_mul, Nat.one_mul]
    omega

private theorem sum_map_mul_pair {α : Type} (c : Nat) (f : α → Nat) :
    ∀ l : List α, (l.map (fun t => c * f t)).sum = c * (l.map f).sum
  | [] => by simp
  | a :: l => by simp [sum_map_mul_pair c f l, Nat.mul_add]

theorem exists_harangiS3_card_ge {k1 k2 k3 k4 k5 : Nat}
    {A1 : List (Point k1)} {A2 : List (Point k2)} {A3 : List (Point k3)}
    {A4 : List (Point k4)} {A5 : List (Point k5)}
    (h1 : IsAcute A1) (h2 : IsAcute A2) (h3 : IsAcute A3) (h4 : IsAcute A4) (h5 : IsAcute A5)
    {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    (hl1 : A1.length ≤ p) (hl2 : A2.length ≤ p) (hl3 : A3.length ≤ p)
    (hl4 : A4.length ≤ p) (hl5 : A5.length ≤ p) :
    ∃ u < p, ∃ v < p, IsAcute (harangiS3Set A1 A2 A3 A4 A5 p u v) ∧
      A1.length * A2.length * A3.length * A4.length * A5.length ≤
        p * p * (harangiS3Set A1 A2 A3 A4 A5 p u v).length := by
  let a1 := A1.length; let a2 := A2.length; let a3 := A3.length; let a4 := A4.length; let a5 := A5.length
  let score : Nat × Nat → Nat := fun pr => (harangiS3Idx a1 a2 a3 a4 a5 p pr.1 pr.2).length
  have hp0 : 0 < p := by omega
  have hsum : ((allPairs5 p p).map score).sum = a1 * a2 * a3 * a4 * a5 := by
    have hs := sum_filter_pair_buckets (fun q : Quint => q.1 + q.2.1 + q.2.2.1 + q.2.2.2.1 + q.2.2.2.2)
      (fun q : Quint => q.2.1 + 2 * q.2.2.1 + 3 * q.2.2.2.1 + 4 * q.2.2.2.2) p hp0
      (allQuints a1 a2 a3 a4 a5)
    have hscore_eq : ∀ u v : Nat,
        ((allQuints a1 a2 a3 a4 a5).filter (fun q =>
          (q.1 + q.2.1 + q.2.2.1 + q.2.2.2.1 + q.2.2.2.2) % p == u &&
          (q.2.1 + 2 * q.2.2.1 + 3 * q.2.2.2.1 + 4 * q.2.2.2.2) % p == v)).length =
          score (u, v) :=
      fun _ _ => rfl
    have hmap : (allPairs5 p p).map score =
        (allPairs5 p p).map (fun pr : Nat × Nat =>
          ((allQuints a1 a2 a3 a4 a5).filter (fun q =>
            (q.1 + q.2.1 + q.2.2.1 + q.2.2.2.1 + q.2.2.2.2) % p == pr.1 &&
            (q.2.1 + 2 * q.2.2.1 + 3 * q.2.2.2.1 + 4 * q.2.2.2.2) % p == pr.2)).length) :=
      List.map_congr_left (fun ⟨u, v⟩ _ => (hscore_eq u v).symm)
    rw [hmap, hs, allQuints_length]
  by_cases hex : ∃ pr ∈ allPairs5 p p, a1 * a2 * a3 * a4 * a5 ≤ p * p * score pr
  · rcases hex with ⟨⟨u, v⟩, hpr, hcard⟩
    rw [mem_allPairs5] at hpr
    refine ⟨u, hpr.1, v, hpr.2, isAcute_harangiS3Set h1 h2 h3 h4 h5 hp hp5 hl1 hl2 hl3 hl4 hl5 u v, ?_⟩
    simpa [harangiS3Set, score] using hcard
  · exfalso
    have hlt : ∀ pr ∈ allPairs5 p p, p * p * score pr < a1 * a2 * a3 * a4 * a5 := by
      intro pr hpr
      by_cases hle : a1 * a2 * a3 * a4 * a5 ≤ p * p * score pr
      · exact False.elim (hex ⟨pr, hpr, hle⟩)
      · omega
    have hne : allPairs5 p p ≠ [] := by
      intro heq
      have hlen := congrArg List.length heq
      rw [allPairs5_length, List.length_nil] at hlen
      exact (Nat.ne_of_gt (Nat.mul_pos hp0 hp0)) hlen
    have hlt_sum := sum_map_lt_of_forall_lt_pair (fun pr => p * p * score pr)
      (a1 * a2 * a3 * a4 * a5) (allPairs5 p p) hne hlt
    rw [sum_map_mul_pair, allPairs5_length, hsum] at hlt_sum
    exact Nat.lt_irrefl _ hlt_sum

/-- Computable selector picking the largest Harangi `s = 3` fiber `(u, v)` modulo `p`. -/
def harangiS3Best {k1 k2 k3 k4 k5 : Nat}
    (A1 : List (Point k1)) (A2 : List (Point k2)) (A3 : List (Point k3))
    (A4 : List (Point k4)) (A5 : List (Point k5))
    (p : Nat) : List (Point (k1 + k2 + k3 + k4 + k5)) :=
  let f : Nat × Nat → Nat := fun (u, v) =>
    (harangiS3Idx A1.length A2.length A3.length A4.length A5.length p u v).length
  let bestPair := (allPairs5 p p).foldl
    (fun best pr => if f best ≤ f pr then pr else best) (0, 0)
  harangiS3Set A1 A2 A3 A4 A5 p bestPair.1 bestPair.2

private theorem foldl_max_ge_gen {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : α),
      f init ≤ f (xs.foldl (fun best t => if f best ≤ f t then t else best) init) ∧
      ∀ x ∈ xs, f x ≤ f (xs.foldl (fun best t => if f best ≤ f t then t else best) init)
  | [], init => ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | a :: xs, init => by
    simp only [List.foldl_cons]
    let next := if f init ≤ f a then a else init
    have hrec := foldl_max_ge_gen f xs next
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

theorem harangiS3Best_spec {k1 k2 k3 k4 k5 : Nat}
    {A1 : List (Point k1)} {A2 : List (Point k2)} {A3 : List (Point k3)}
    {A4 : List (Point k4)} {A5 : List (Point k5)}
    (h1 : IsAcute A1) (h2 : IsAcute A2) (h3 : IsAcute A3) (h4 : IsAcute A4) (h5 : IsAcute A5)
    {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    (hl1 : A1.length ≤ p) (hl2 : A2.length ≤ p) (hl3 : A3.length ≤ p)
    (hl4 : A4.length ≤ p) (hl5 : A5.length ≤ p) :
    IsAcute (harangiS3Best A1 A2 A3 A4 A5 p) ∧
      A1.length * A2.length * A3.length * A4.length * A5.length ≤
        p * p * (harangiS3Best A1 A2 A3 A4 A5 p).length := by
  rcases exists_harangiS3_card_ge h1 h2 h3 h4 h5 hp hp5 hl1 hl2 hl3 hl4 hl5 with
    ⟨u0, hu0, v0, hv0, _, hcard0⟩
  unfold harangiS3Best
  let f : Nat × Nat → Nat := fun (u, v) =>
    (harangiS3Idx A1.length A2.length A3.length A4.length A5.length p u v).length
  let bestPair := (allPairs5 p p).foldl (fun best pr => if f best ≤ f pr then pr else best) (0, 0)
  have hmax := (foldl_max_ge_gen f (allPairs5 p p) (0, 0)).2 (u0, v0)
    ((mem_allPairs5 p p).mpr ⟨hu0, hv0⟩)
  refine ⟨isAcute_harangiS3Set h1 h2 h3 h4 h5 hp hp5 hl1 hl2 hl3 hl4 hl5 bestPair.1 bestPair.2, ?_⟩
  simp only [harangiS3Set, List.length_map] at hcard0 ⊢
  have hmul : p * p * f (u0, v0) ≤ p * p * f bestPair := Nat.mul_le_mul_left (p * p) hmax
  exact Nat.le_trans hcard0 hmul

/-- Harangi's Theorem 3.14 (`s = 3`, 5-block MDS construction modulo prime `p >= 5`). -/
theorem hasAcuteSet_harangi_s3 {k1 k2 k3 k4 k5 a1 a2 a3 a4 a5 p : Nat}
    (hp : IsPrime p) (hp5 : 5 ≤ p)
    (ha1 : a1 ≤ p) (ha2 : a2 ≤ p) (ha3 : a3 ≤ p) (ha4 : a4 ≤ p) (ha5 : a5 ≤ p)
    (h1 : HasAcuteSet k1 a1) (h2 : HasAcuteSet k2 a2) (h3 : HasAcuteSet k3 a3)
    (h4 : HasAcuteSet k4 a4) (h5 : HasAcuteSet k5 a5) :
    HasAcuteSet (k1 + k2 + k3 + k4 + k5) ((a1 * a2 * a3 * a4 * a5 + p * p - 1) / (p * p)) := by
  rcases h1 with ⟨A1, hA1, rfl⟩
  rcases h2 with ⟨A2, hA2, rfl⟩
  rcases h3 with ⟨A3, hA3, rfl⟩
  rcases h4 with ⟨A4, hA4, rfl⟩
  rcases h5 with ⟨A5, hA5, rfl⟩
  have ⟨hacute, hmul⟩ := harangiS3Best_spec hA1 hA2 hA3 hA4 hA5 hp hp5 ha1 ha2 ha3 ha4 ha5
  have hp2_pos : 0 < p * p := Nat.mul_pos (by omega) (by omega)
  have hdiv :
      (A1.length * A2.length * A3.length * A4.length * A5.length + p * p - 1) / (p * p) ≤
        (harangiS3Best A1 A2 A3 A4 A5 p).length := by
    have hlt :
        A1.length * A2.length * A3.length * A4.length * A5.length + p * p - 1 <
          p * p * ((harangiS3Best A1 A2 A3 A4 A5 p).length + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)
  exact hasAcuteSet_anti_card hdiv ⟨harangiS3Best A1 A2 A3 A4 A5 p, hacute, rfl⟩

/-- Refutation check: `IsPrime` rejects composite moduli such as `4`. -/
theorem not_isPrime_four : ¬ IsPrime 4 := by
  intro ⟨_, hdvd⟩
  rcases hdvd 2 (by decide) with h | h <;> cases h

/-- Refutation check: at composite modulus `p = 4`, `(0, 0, 0, 0, 0)` and `(0, 2, 0, 2, 0)`
    share both Vandermonde syndromes modulo `4` while agreeing in `3` coordinates. -/
theorem not_vandermonde_2x5_composite4 :
    syn1 (0, 0, 0, 0, 0) 4 = syn1 (0, 2, 0, 2, 0) 4 ∧
    syn2 (0, 0, 0, 0, 0) 4 = syn2 (0, 2, 0, 2, 0) 4 ∧
    (0, 0, 0, 0, 0) ≠ (0, 2, 0, 2, 0) := by
  decide

/-- Refutation check: at prime `p = 3 < 5`, `(0, 0, 0, 0, 0)` and `(1, 0, 0, 2, 0)`
    share both Vandermonde syndromes modulo `3` while agreeing in `3` coordinates. -/
theorem not_vandermonde_2x5_prime3 :
    syn1 (0, 0, 0, 0, 0) 3 = syn1 (1, 0, 0, 2, 0) 3 ∧
    syn2 (0, 0, 0, 0, 0) 3 = syn2 (1, 0, 0, 2, 0) 3 ∧
    (0, 0, 0, 0, 0) ≠ (1, 0, 0, 2, 0) := by
  decide

end HarangiS3Construction

end CubicAcuteSets

end
