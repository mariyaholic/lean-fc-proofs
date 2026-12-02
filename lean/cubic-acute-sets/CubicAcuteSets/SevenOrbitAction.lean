module

public import CubicAcuteSets.SevenOrbitSort

@[expose] public section

namespace CubicAcuteSets

/-- Apply the coordinate tuple directly to a point. -/
def orbitDirectPoint7 (p : List (Fin 7)) (x : Nat) : Point 7 :=
  fun i => (ofMask 7 x) (p.getD i.val 0)

/-- The point mask after applying a coordinate tuple. -/
def orbitDirectMask7 (p : List (Fin 7)) (x : Nat) : Nat :=
  toMask (orbitDirectPoint7 p x)

/-- Encode a point set by the bitset of the point masks it contains. -/
def orbitDirectCode7 (p : List (Fin 7)) (xs : List Nat) : Nat :=
  xs.foldr (fun x acc => (1 <<< orbitDirectMask7 p x) ||| acc) 0

def orbitDirectImages7 (p : List (Fin 7)) (xs : List Nat) : List Nat :=
  xs.map (orbitDirectMask7 p)

def orbitDirectCodes7 (xs : List Nat) : List Nat :=
  (orbitMergeAll 13
    (((orbitPerms 7 (List.finRange 7)).map (fun p => [orbitDirectCode7 p xs])))).eraseReps

theorem orbitDirectPoint7_eq_permPoint (p : List (Fin 7))
    (hp : p.Perm (List.finRange 7)) (x : Nat) :
    orbitDirectPoint7 p x = permPoint (coordPermOfTuple p hp) (ofMask 7 x) := rfl

theorem ofMask_orbitDirectMask7 (p : List (Fin 7)) (x : Nat) :
    ofMask 7 (orbitDirectMask7 p x) = orbitDirectPoint7 p x :=
  ofMask_toMask (orbitDirectPoint7 p x)

theorem orbitDirectImages_points_eq (p : List (Fin 7))
    (hp : p.Perm (List.finRange 7)) (xs : List Nat) :
    (orbitDirectImages7 p xs).map (ofMask 7) =
      (xs.map (ofMask 7)).map (permPoint (coordPermOfTuple p hp)) := by
  simp only [orbitDirectImages7, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro x hx
  exact ofMask_orbitDirectMask7 p x

theorem orbitDirectMask7_lt_128 (p : List (Fin 7)) (x : Nat) :
    orbitDirectMask7 p x < 128 := by
  exact toMask_lt (orbitDirectPoint7 p x)

theorem orbitDirectMask7_injective (p : List (Fin 7))
    (hp : p.Perm (List.finRange 7)) {x y : Nat}
    (hx : x < 128) (hy : y < 128)
    (hxy : orbitDirectMask7 p x = orbitDirectMask7 p y) : x = y := by
  have hpowx : x < 2 ^ 7 := by simpa using hx
  have hpowy : y < 2 ^ 7 := by simpa using hy
  have hdecoded := congrArg (ofMask 7) hxy
  rw [ofMask_orbitDirectMask7, ofMask_orbitDirectMask7] at hdecoded
  have hpts : permPoint (coordPermOfTuple p hp) (ofMask 7 x) =
      permPoint (coordPermOfTuple p hp) (ofMask 7 y) := by
    simpa [orbitDirectPoint7_eq_permPoint p hp] using hdecoded
  have hbase : ofMask 7 x = ofMask 7 y := permPoint_inj _ hpts
  have hm := congrArg (toMask (n := 7)) hbase
  simpa [toMask_ofMask hpowx, toMask_ofMask hpowy] using hm

theorem orbitDirectImages_nodup (p : List (Fin 7))
    (hp : p.Perm (List.finRange 7)) {xs : List Nat}
    (hxs : xs.Nodup) (hbound : ∀ x ∈ xs, x < 128) :
    (orbitDirectImages7 p xs).Nodup := by
  induction xs with
  | nil => simp [orbitDirectImages7]
  | cons x xs ih =>
    have hxnot : x ∉ xs := (List.nodup_cons.mp hxs).1
    have htail := ih (List.nodup_cons.mp hxs).2 (by
      intro y hy
      exact hbound y (by simp [hy]))
    simp only [orbitDirectImages7, List.map_cons, List.nodup_cons]
    refine ⟨?_, htail⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, heq⟩
    have hxy : x = y := orbitDirectMask7_injective p hp
      (hbound x (by simp)) (hbound y (by simp [hy])) heq.symm
    exact hxnot (hxy ▸ hy)

private theorem testBit_one_succ (i : Nat) : (1 : Nat).testBit (i + 1) = false := by
  rw [Nat.testBit]
  rw [Nat.shiftRight_eq_zero 1 (i + 1) (by exact Nat.one_lt_two_pow (by omega))]
  simp

private theorem testBit_one_shift (x i : Nat) :
    (1 <<< x).testBit i = decide (i = x) := by
  by_cases hlt : i < x
  · have hne : i ≠ x := by omega
    simp [Nat.testBit_shiftLeft, Nat.not_le_of_gt hlt, hne]
  · by_cases heq : i = x
    · subst i
      simp [Nat.testBit_shiftLeft, Nat.testBit_zero]
    · have hgt : x < i := by omega
      have hpos : 0 < i - x := Nat.sub_pos_of_lt hgt
      have hne : i ≠ x := by omega
      cases hd : i - x with
      | zero => omega
      | succ d =>
          rw [Nat.testBit_shiftLeft]
          simp [Nat.le_of_lt hgt, hd, testBit_one_succ, hne]

theorem orbitDirectCode7_testBit (p : List (Fin 7)) (xs : List Nat) (m : Nat) :
    (orbitDirectCode7 p xs).testBit m = decide (m ∈ orbitDirectImages7 p xs) := by
  induction xs with
  | nil => simp [orbitDirectCode7, orbitDirectImages7]
  | cons x xs ih =>
      simp only [orbitDirectCode7, List.foldr_cons, orbitDirectImages7, List.map_cons]
      unfold orbitDirectCode7 at ih
      rw [Nat.testBit_or, testBit_one_shift, ih]
      have hmem : m ∈ orbitDirectImages7 p xs ↔
          ∃ a, a ∈ xs ∧ m = orbitDirectMask7 p a := by
        simp [orbitDirectImages7, List.mem_map, eq_comm]
      have hdec : decide (m ∈ orbitDirectImages7 p xs) =
          decide (∃ a, a ∈ xs ∧ m = orbitDirectMask7 p a) := by
        by_cases hp : m ∈ orbitDirectImages7 p xs
        · have hq := hmem.mp hp
          simp [hp, hq]
        · have hq : ¬∃ a, a ∈ xs ∧ m = orbitDirectMask7 p a := by
            intro h
            exact hp (hmem.mpr h)
          simp [hp, hq]
      rw [hdec]
      simp [List.mem_cons, List.mem_map, eq_comm]

private theorem append_insert_perm {α : Type} (a : α) :
    ∀ (pre post : List α), (pre ++ a :: post).Perm (a :: pre ++ post) := by
  intro pre
  induction pre with
  | nil => intro post; simp
  | cons b pre ih =>
      intro post
      change (b :: (pre ++ a :: post)).Perm (a :: b :: (pre ++ post))
      exact (List.Perm.cons b (ih post)).trans (List.Perm.swap a b (pre ++ post))

private theorem perm_of_nodup_mem {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → ys.Nodup →
      (∀ x, x ∈ xs ↔ x ∈ ys) → xs.Perm ys := by
  intro xs
  induction xs with
  | nil =>
      intro ys hxs hys hm
      cases ys with
      | nil => simp
      | cons b bs =>
          have hb : b ∈ ([] : List α) := (hm b).mpr (by simp)
          simp at hb
  | cons a as ih =>
      intro ys hxs hys hm
      have haMem : a ∈ ys := (hm a).mp (by simp)
      obtain ⟨pre, post, hysEq⟩ := List.mem_iff_append.mp haMem
      subst ys
      have hysNodup : (pre ++ a :: post).Nodup := hys
      have hsub : (pre ++ post).Sublist (pre ++ a :: post) :=
        (List.Sublist.refl pre).append (List.Sublist.cons a (List.Sublist.refl post))
      have htailNodup : (pre ++ post).Nodup := hsub.nodup hysNodup
      have hparts := List.nodup_append.mp hysNodup
      have hpreDisj := hparts.2.2
      have hpostNodup := (List.nodup_cons.mp hparts.2.1).2
      have haNotPre : a ∉ pre := by
        intro hmem
        have hne := hpreDisj a hmem a (by simp)
        exact hne rfl
      have haNotPost : a ∉ post := (List.nodup_cons.mp hparts.2.1).1
      have haNotTail : a ∉ pre ++ post := by simp [haNotPre, haNotPost]
      have haNot : a ∉ as := (List.nodup_cons.mp hxs).1
      have hmemTail : ∀ x, x ∈ as ↔ x ∈ pre ++ post := by
        intro x
        constructor
        · intro hx
          have hxa : x ≠ a := by
            intro heq
            subst x
            exact haNot hx
          have hy : x ∈ pre ++ a :: post := (hm x).mp (by simp [hx])
          simp only [List.mem_append, List.mem_cons] at hy
          rcases hy with hp | hEq | ht
          · exact List.mem_append.mpr (Or.inl hp)
          · exact False.elim (hxa hEq)
          · exact List.mem_append.mpr (Or.inr ht)
        · intro hx
          have hxa : x ≠ a := by
            intro heq
            subst x
            exact haNotTail hx
          have hy : x ∈ pre ++ a :: post := by
            simp only [List.mem_append, List.mem_cons]
            rcases List.mem_append.mp hx with hp | ht
            · exact Or.inl hp
            · exact Or.inr (Or.inr ht)
          have hxAll : x ∈ a :: as := (hm x).mpr hy
          rcases List.mem_cons.mp hxAll with hEq | hx'
          · exact False.elim (hxa hEq)
          · exact hx'
      have htailPerm := ih (List.nodup_cons.mp hxs).2 htailNodup hmemTail
      exact (htailPerm.cons a).trans (append_insert_perm a pre post).symm

/-- Equal integer codes mean equal unordered lists of transformed masks, provided
    both source mask lists are nodup subsets of the seven-cube. -/
theorem orbitDirectCode7_eq_maskPerm
    (p q : List (Fin 7)) (hp : p.Perm (List.finRange 7))
    (hq : q.Perm (List.finRange 7)) {xs ys : List Nat}
    (hxs : xs.Nodup) (hys : ys.Nodup)
    (hxb : ∀ x ∈ xs, x < 128) (hyb : ∀ y ∈ ys, y < 128)
    (hc : orbitDirectCode7 p xs = orbitDirectCode7 q ys) :
    (orbitDirectImages7 p xs).Perm (orbitDirectImages7 q ys) := by
  apply perm_of_nodup_mem
  · exact orbitDirectImages_nodup p hp hxs hxb
  · exact orbitDirectImages_nodup q hq hys hyb
  · intro m
    have hbits := congrArg (fun z : Nat => z.testBit m) hc
    rw [orbitDirectCode7_testBit, orbitDirectCode7_testBit] at hbits
    constructor
    · intro hm
      have hleft : decide (m ∈ orbitDirectImages7 p xs) = true := by simp [hm]
      rw [hbits] at hleft
      simpa using hleft
    · intro hm
      have hright : decide (m ∈ orbitDirectImages7 q ys) = true := by simp [hm]
      rw [← hbits] at hright
      simpa using hright

end CubicAcuteSets

end
