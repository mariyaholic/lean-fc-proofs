module

public import CubicAcuteSets.SevenOrbitAction
public import CubicAcuteSets.SevenOrbitCompute

@[expose] public section

namespace CubicAcuteSets

private theorem testBit_one_succ_bridge (i : Nat) :
    (1 : Nat).testBit (i + 1) = false := by
  rw [Nat.testBit]
  rw [Nat.shiftRight_eq_zero 1 (i + 1) (by exact Nat.one_lt_two_pow (by omega))]
  simp

private theorem testBit_mod_two_bridge (x k i : Nat) :
    (((x >>> k) % 2).testBit i) = (if i = 0 then x.testBit k else false) := by
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i =>
      rw [Nat.testBit]
      have hlt : (x >>> k) % 2 < 2 := Nat.mod_lt _ (by omega)
      have hp : 2 ≤ 2 ^ (i + 1) := Nat.le_pow (a := 2) (b := i + 1) (by omega)
      rw [Nat.shiftRight_eq_zero _ _ (Nat.lt_of_lt_of_le hlt hp)]
      simp

private theorem testBit_shift_and_one_bridge (x k i : Nat) :
    (((x >>> k) &&& 1).testBit i) = (if i = 0 then x.testBit k else false) := by
  simpa using testBit_mod_two_bridge x k i

private theorem orbitActMask7_testBit (p : List (Fin 7)) (x i : Nat) :
    (orbitActMask7 p x).testBit i =
      (if i < p.length then x.testBit (p.getD i 0).val else false) := by
  induction p generalizing i with
  | nil => simp [orbitActMask7]
  | cons a p ih =>
      cases i with
      | zero =>
          rw [orbitActMask7, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
            testBit_shift_and_one_bridge]
          simp
      | succ i =>
          have hi := ih i
          unfold orbitActMask7 at hi
          rw [orbitActMask7, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
            testBit_shift_and_one_bridge]
          simp only [Nat.add_sub_cancel_right]
          rw [hi]
          simp

private theorem orbitDirectMask7_testBit (p : List (Fin 7)) (x i : Nat) :
    (orbitDirectMask7 p x).testBit i =
      (if i < 7 then (ofMask 7 x) (p.getD i 0) else false) := by
  by_cases hi : i < 7
  · simp [orbitDirectMask7, testBit_toMask, orbitDirectPoint7, hi]
  · simp [orbitDirectMask7, testBit_toMask, hi]

/-- The optimized bit action used by the computation agrees with the direct
    point action used in the semantic bridge. -/
theorem orbitActMask7_eq_orbitDirectMask7 (p : List (Fin 7)) (x : Nat)
    (hlen : p.length = 7) : orbitActMask7 p x = orbitDirectMask7 p x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [orbitActMask7_testBit, orbitDirectMask7_testBit]
  by_cases hi : i < 7
  · have hip : i < p.length := by simpa [hlen] using hi
    simp [hi, hip, ofMask]
  · have hip : ¬ i < p.length := by simpa [hlen] using hi
    simp [hi, hip]

private theorem orbitCode7_eq_directFoldl (p : List (Fin 7))
    (hp : p.Perm (List.finRange 7)) (xs : List Nat) :
    orbitCode7 p xs =
      xs.foldl (fun acc x => acc ||| (1 <<< orbitDirectMask7 p x)) 0 := by
  have hlen : p.length = 7 := by
    have h := hp.length_eq
    simpa using h
  have hfold : ∀ (ys : List Nat) (acc : Nat),
      ys.foldl (fun acc x => acc ||| (1 <<< orbitActMask7 p x)) acc =
        ys.foldl (fun acc x => acc ||| (1 <<< orbitDirectMask7 p x)) acc := by
    intro ys
    induction ys with
    | nil => intro acc; rfl
    | cons y ys ih =>
        intro acc
        simp only [List.foldl_cons]
        rw [orbitActMask7_eq_orbitDirectMask7 p y hlen]
        exact ih (acc ||| (1 <<< orbitDirectMask7 p y))
  unfold orbitCode7
  exact hfold xs 0

private theorem foldl_orbitCode_eq_foldr (f : Nat → Nat) :
    ∀ (xs : List Nat) (acc : Nat),
      xs.foldl (fun z x => z ||| f x) acc =
        acc ||| xs.foldr (fun x z => f x ||| z) 0 := by
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.foldr_cons]
      rw [ih (acc ||| f x)]
      simp [Nat.or_assoc]

/-- The bitwise computation and direct `toMask` code produce identical
    per-permutation set codes. -/
theorem orbitCode7_eq_orbitDirectCode7 (p : List (Fin 7))
    (hp : p.Perm (List.finRange 7)) (xs : List Nat) :
    orbitCode7 p xs = orbitDirectCode7 p xs := by
  rw [orbitCode7_eq_directFoldl p hp xs]
  unfold orbitDirectCode7
  simpa using foldl_orbitCode_eq_foldr
    (fun x => 1 <<< orbitDirectMask7 p x) xs 0

/-- The kernel-computed orbit-code list is exactly the list obtained by the
    direct coordinate action. -/
theorem orbitCodes7_eq_orbitDirectCodes7 (xs : List Nat) :
    orbitCodes7 xs = orbitDirectCodes7 xs := by
  unfold orbitCodes7 orbitDirectCodes7
  have hmap :
      (orbitPerms 7 (List.finRange 7)).map (fun p => [orbitCode7 p xs]) =
        (orbitPerms 7 (List.finRange 7)).map (fun p => [orbitDirectCode7 p xs]) := by
    apply List.map_congr_left
    intro p hp
    have hperm := orbitPerms_perm_of_length 7 (List.finRange 7)
      (List.nodup_finRange 7) (by rfl) p hp
    simp [orbitCode7_eq_orbitDirectCode7 p hperm xs]
  rw [hmap]

theorem orbitDirectCodes7_witness0_length :
    (orbitDirectCodes7 (sevenMasks 0)).length = 1260 := by
  rw [← orbitCodes7_eq_orbitDirectCodes7]
  exact orbitCodes7_witness0_length

end CubicAcuteSets

end
