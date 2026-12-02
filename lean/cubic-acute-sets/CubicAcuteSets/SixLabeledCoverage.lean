module

public import CubicAcuteSets.SixWitnesses
public import CubicAcuteSets.SixLabeledTable
public import CubicAcuteSets.SixClassification

@[expose] public section

namespace CubicAcuteSets

/-! This file proves that the checked candidate tables from `SixLabeledTable6`
    are exactly the labeled maximum-set table, by checking every coordinate choice. -/

def checkCoordChoices (P : List (Fin 6) → Bool) (avail : List (Fin 6)) : Nat → Bool
  | 0 => P []
  | k + 1 => avail.all fun a =>
      checkCoordChoices (fun xs => P (a :: xs)) (avail.filter (fun b => b != a)) k

theorem checkCoordChoices_sound (xs : List (Fin 6)) (h : xs.Nodup)
    (avail : List (Fin 6)) (hs : ∀ x ∈ xs, x ∈ avail)
    (P : List (Fin 6) → Bool) (hc : checkCoordChoices P avail xs.length = true) :
    P xs = true := by
  induction xs generalizing avail P with
  | nil => exact hc
  | cons a xs ih =>
    rcases List.nodup_cons.mp h with ⟨ha, hxs⟩
    have hca := (List.all_eq_true.mp hc) a (hs a (by simp))
    apply ih hxs _ ?_ (fun ys => P (a :: ys)) hca
    intro x hx
    apply List.mem_filter.mpr
    exact ⟨hs x (by simp [hx]), by simp only [bne_iff_ne]; intro he; subst x; exact ha hx⟩

def checkCoordFirst (P : List (Fin 6) → Bool) (a : Fin 6) : Bool :=
  checkCoordChoices (fun xs => P (a :: xs))
    ((List.finRange 6).filter (fun b => b != a)) 5

theorem combineCoordFirst (P : List (Fin 6) → Bool)
    (h0 : checkCoordFirst P 0 = true) (h1 : checkCoordFirst P 1 = true)
    (h2 : checkCoordFirst P 2 = true) (h3 : checkCoordFirst P 3 = true)
    (h4 : checkCoordFirst P 4 = true) (h5 : checkCoordFirst P 5 = true) :
    checkCoordChoices P (List.finRange 6) 6 = true := by
  change (checkCoordFirst P 0 && (checkCoordFirst P 1 && (checkCoordFirst P 2 &&
    (checkCoordFirst P 3 && (checkCoordFirst P 4 && (checkCoordFirst P 5 && true)))))) = true
  simp only [h0, h1, h2, h3, h4, h5, Bool.true_and]

def permTuple6 (π : CoordPerm 6) : List (Fin 6) :=
  (List.finRange 6).map π.toFun

theorem permTuple6_nodup (π : CoordPerm 6) : (permTuple6 π).Nodup := by
  apply (List.nodup_finRange 6).map
  intro a b hab he
  apply hab
  have hh := congrArg π.invFun he
  simpa only [π.left_inv] using hh

theorem checkCoordChoices_covers (P : List (Fin 6) → Bool)
    (hc : checkCoordChoices P (List.finRange 6) 6 = true) (π : CoordPerm 6) :
    P (permTuple6 π) = true := by
  apply checkCoordChoices_sound (permTuple6 π) (permTuple6_nodup π) (List.finRange 6)
  · intro x _
    exact List.mem_finRange x
  · simpa [permTuple6] using hc

def tuplePoint6 (xs : List (Fin 6)) (p : Point 6) : Point 6 :=
  fun i => p (xs.getD i.val 0)

theorem tuplePoint6_perm {π : CoordPerm 6} (p : Point 6) :
    tuplePoint6 ((List.finRange 6).map π.toFun) p = permPoint π p := by
  funext i
  simp [tuplePoint6, permPoint, List.getD_eq_getElem?_getD]

def insertMaskSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertMaskSorted x ys

def sortMaskList : List Nat → List Nat
  | [] => []
  | x :: xs => insertMaskSorted x (sortMaskList xs)

theorem insertMaskSorted_perm (x : Nat) : ∀ xs : List Nat,
    (insertMaskSorted x xs).Perm (x :: xs)
  | [] => List.Perm.refl [x]
  | y :: ys => by
    by_cases hxy : x ≤ y
    · simp [insertMaskSorted, hxy]
    · have ih := insertMaskSorted_perm x ys
      simp [insertMaskSorted, hxy]
      exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem sortMaskList_perm : ∀ xs : List Nat, (sortMaskList xs).Perm xs
  | [] => List.Perm.refl []
  | x :: xs => by
    exact (insertMaskSorted_perm x (sortMaskList xs)).trans
      (List.Perm.cons x (sortMaskList_perm xs))

def sixOrbitImageMasks (i : Fin 3) (xs : List (Fin 6)) : List Nat :=
  sortMaskList (((sixWitness i).map (tuplePoint6 xs)).map toMask)

def sixOrbitImageInTable (i : Fin 3) (xs : List (Fin 6)) : Bool :=
  decide (sixOrbitImageMasks i xs ∈ sixLabeledMaskTable)

def sixOrbitFirstCheck (i : Fin 3) (a : Fin 6) : Bool :=
  checkCoordFirst (sixOrbitImageInTable i) a

theorem sixOrbitFirstCheck_0_0 : sixOrbitFirstCheck 0 0 = true := by decide

theorem sixOrbitFirstCheck_0_1 : sixOrbitFirstCheck 0 1 = true := by decide

theorem sixOrbitFirstCheck_0_2 : sixOrbitFirstCheck 0 2 = true := by decide

theorem sixOrbitFirstCheck_0_3 : sixOrbitFirstCheck 0 3 = true := by decide

theorem sixOrbitFirstCheck_0_4 : sixOrbitFirstCheck 0 4 = true := by decide

theorem sixOrbitFirstCheck_0_5 : sixOrbitFirstCheck 0 5 = true := by decide

theorem sixOrbitFirstCheck_1_0 : sixOrbitFirstCheck 1 0 = true := by decide

theorem sixOrbitFirstCheck_1_1 : sixOrbitFirstCheck 1 1 = true := by decide

theorem sixOrbitFirstCheck_1_2 : sixOrbitFirstCheck 1 2 = true := by decide

theorem sixOrbitFirstCheck_1_3 : sixOrbitFirstCheck 1 3 = true := by decide

theorem sixOrbitFirstCheck_1_4 : sixOrbitFirstCheck 1 4 = true := by decide

theorem sixOrbitFirstCheck_1_5 : sixOrbitFirstCheck 1 5 = true := by decide

theorem sixOrbitFirstCheck_2_0 : sixOrbitFirstCheck 2 0 = true := by decide

theorem sixOrbitFirstCheck_2_1 : sixOrbitFirstCheck 2 1 = true := by decide

theorem sixOrbitFirstCheck_2_2 : sixOrbitFirstCheck 2 2 = true := by decide

theorem sixOrbitFirstCheck_2_3 : sixOrbitFirstCheck 2 3 = true := by decide

theorem sixOrbitFirstCheck_2_4 : sixOrbitFirstCheck 2 4 = true := by decide

theorem sixOrbitFirstCheck_2_5 : sixOrbitFirstCheck 2 5 = true := by decide

theorem sixOrbitFirstChecks :
    (List.finRange 3).all (fun i =>
      (List.finRange 6).all (fun a => sixOrbitFirstCheck i a)) = true := by
  simp [List.finRange, sixOrbitFirstCheck_0_0, sixOrbitFirstCheck_0_1, sixOrbitFirstCheck_0_2, sixOrbitFirstCheck_0_3, sixOrbitFirstCheck_0_4, sixOrbitFirstCheck_0_5, sixOrbitFirstCheck_1_0, sixOrbitFirstCheck_1_1, sixOrbitFirstCheck_1_2, sixOrbitFirstCheck_1_3, sixOrbitFirstCheck_1_4, sixOrbitFirstCheck_1_5, sixOrbitFirstCheck_2_0, sixOrbitFirstCheck_2_1, sixOrbitFirstCheck_2_2, sixOrbitFirstCheck_2_3, sixOrbitFirstCheck_2_4, sixOrbitFirstCheck_2_5]

theorem sixOrbitAllChoices (i : Fin 3) :
    checkCoordChoices (sixOrbitImageInTable i) (List.finRange 6) 6 = true := by
  have hi := (List.all_eq_true.mp sixOrbitFirstChecks) i (List.mem_finRange i)
  have h0 : checkCoordFirst (sixOrbitImageInTable i) 0 = true := by
    simpa [sixOrbitFirstCheck] using (List.all_eq_true.mp hi) 0 (by simp)
  have h1 : checkCoordFirst (sixOrbitImageInTable i) 1 = true := by
    simpa [sixOrbitFirstCheck] using (List.all_eq_true.mp hi) 1 (by simp)
  have h2 : checkCoordFirst (sixOrbitImageInTable i) 2 = true := by
    simpa [sixOrbitFirstCheck] using (List.all_eq_true.mp hi) 2 (by simp)
  have h3 : checkCoordFirst (sixOrbitImageInTable i) 3 = true := by
    simpa [sixOrbitFirstCheck] using (List.all_eq_true.mp hi) 3 (by simp)
  have h4 : checkCoordFirst (sixOrbitImageInTable i) 4 = true := by
    simpa [sixOrbitFirstCheck] using (List.all_eq_true.mp hi) 4 (by simp)
  have h5 : checkCoordFirst (sixOrbitImageInTable i) 5 = true := by
    simpa [sixOrbitFirstCheck] using (List.all_eq_true.mp hi) 5 (by simp)
  exact combineCoordFirst (sixOrbitImageInTable i) h0 h1 h2 h3 h4 h5

theorem sixOrbit_any_permutation_in_table (i : Fin 3) (π : CoordPerm 6) :
    sortMaskList (((sixWitness i).map (permPoint π)).map toMask) ∈ sixLabeledMaskTable := by
  have hc := checkCoordChoices_covers (sixOrbitImageInTable i) (sixOrbitAllChoices i) π
  have hm : sixOrbitImageMasks i (permTuple6 π) ∈ sixLabeledMaskTable :=
    decide_eq_true_eq.mp hc
  have heq : sixOrbitImageMasks i (permTuple6 π) =
      sortMaskList (((sixWitness i).map (permPoint π)).map toMask) := by
    have hinner : (sixWitness i).map (tuplePoint6 (permTuple6 π)) =
        (sixWitness i).map (permPoint π) := by
      apply List.map_congr_left
      intro p hp
      exact tuplePoint6_perm (π := π) p
    have hmap := congrArg (fun xs : List (Point 6) => sortMaskList (xs.map toMask)) hinner
    simpa [sixOrbitImageMasks] using hmap
  exact heq ▸ hm

theorem sixLabeledMaskTable_member_ok (xs : List Nat) (hxs : xs ∈ sixLabeledMaskTable) :
    xs.length = 8 ∧ IsAcute (xs.map (ofMask 6)) := by
  rcases List.mem_flatten.mp hxs with ⟨chunk, hchunk, hx⟩
  have hchunks := (List.all_eq_true.mp sixLabeledChunks_checked) chunk hchunk
  have hrow := (List.all_eq_true.mp hchunks) xs hx
  unfold sixLabeledMaskSetOK at hrow
  simp only [Bool.and_eq_true] at hrow
  have hprops := decide_eq_true_eq.mp hrow.1
  have hacute := (isAcuteMaskB_iff 6 xs).mp hrow.2
  exact ⟨hprops.1, hacute.2⟩

theorem sixLabeled_maximum_coverage {S : List (Point 6)}
    (hS : IsAcute S) (hlen : S.length = 8) :
    ∃ xs ∈ sixLabeledMaskTable, (S.map toMask).Perm xs := by
  rcases acute_six_set_coordClass_complete hS hlen with ⟨i, hcoord⟩
  rcases coordEquiv_symm hcoord with ⟨π, hperm⟩
  let image := ((sixWitness i).map (permPoint π)).map toMask
  have himage : sortMaskList image ∈ sixLabeledMaskTable := by
    simpa [image] using sixOrbit_any_permutation_in_table i π
  have hsort : (sortMaskList image).Perm image := sortMaskList_perm image
  have hpermMask : image.Perm (S.map toMask) := by
    simpa [image, List.map_map, Function.comp_def] using hperm.map toMask
  exact ⟨sortMaskList image, himage, (hsort.trans hpermMask).symm⟩

/-- A complete, distinct 240-entry mask table for the labeled maximum acute six-sets. -/
theorem sixLabeled_240_exact :
    sixLabeledMaskTable.length = 240 ∧ sixLabeledMaskTable.Nodup ∧
    (∀ xs ∈ sixLabeledMaskTable, xs.length = 8 ∧ IsAcute (xs.map (ofMask 6))) ∧
    (∀ S : List (Point 6), IsAcute S → S.length = 8 →
      ∃ xs ∈ sixLabeledMaskTable, (S.map toMask).Perm xs) := by
  exact ⟨sixLabeledMaskTable_length, sixLabeledMaskTable_nodup,
    sixLabeledMaskTable_member_ok, fun S hS hlen => sixLabeled_maximum_coverage hS hlen⟩

end CubicAcuteSets

end
