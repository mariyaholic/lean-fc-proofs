module

public import AmeMdsCertify.Adjugate
public import AmeMdsCertify.QuantumAME

@[expose] public section

namespace AmeMdsCertify

def printed5 : Array Nat := #[
  1,1,1,1,1,2,
  23,1,2,3,5,3,
  19,7,1,22,17,12,
  9,15,11,2,18,15,
  1,4,22,9,2,1,
  6,7,18,15,10,2]

def A5 (i j : Fin 6) : Elt 5 :=
  let n := printed5[i.val * 6 + j.val]!
  ofPrinted 5 3 ⟨n % 5, Nat.mod_lt _ (by decide)⟩ ⟨n / 5 % 5, Nat.mod_lt _ (by decide)⟩

theorem A5_hermitian : HermitianIdentity 3 A5 := by unfold HermitianIdentity; decide +kernel

theorem A5_minors : AllMinorsNonzero 3 A5 := by
  unfold AllMinorsNonzero
  decide +kernel

private def checkAdjugates (s : Nat) : Bool :=
  let indices := selections s (List.finRange 6)
  indices.all fun r => indices.all fun c => adjugateCheck 3 A5 r c

private theorem adj1 : checkAdjugates 1 = true := by decide +kernel
private theorem adj2 : checkAdjugates 2 = true := by decide +kernel
private theorem adj3 : checkAdjugates 3 = true := by decide +kernel
private theorem adj4 : checkAdjugates 4 = true := by decide +kernel
private theorem adj5 : checkAdjugates 5 = true := by decide +kernel
private theorem adj6 : checkAdjugates 6 = true := by decide +kernel

theorem A5_minorKernels : MinorKernels 3 A5 := by
  intro r c hr hc he u hk i hi
  have pos := List.length_pos_of_mem hi
  have bound := hr.length_le
  rw [List.length_finRange] at bound
  have inRange : r.length ∈ List.range' 1 6 :=
    List.mem_range'.mpr ⟨r.length - 1, by omega, by simp; omega⟩
  have rows := mem_selections_of_sublist hr
  have cols : c ∈ selections r.length (List.finRange 6) := he ▸ mem_selections_of_sublist hc
  have det := minor_ne_zero_of_check 3 A5 (A5_minors r.length inRange) rows cols
  have checks : checkAdjugates r.length = true := by
    change r.length ∈ [1,2,3,4,5,6] at inRange
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inRange
    rcases inRange with h | h | h | h | h | h <;> rw [h]
    · exact adj1
    · exact adj2
    · exact adj3
    · exact adj4
    · exact adj5
    · exact adj6
  exact adjugateCheck_sound 3 (fun x => inverse5 x.1 x.2) A5 r c he det
    (List.all_eq_true.mp (List.all_eq_true.mp checks r rows) c cols) u hk i hi

theorem A5_mds : IsMDS (encodeMatrix (mul 3) (systematic A5)) :=
  minorKernels_mds 3 A5 A5_minorKernels

noncomputable def ame_12_5 : Pauli.EvenTableau 5 6 :=
  Pauli.tableauOfSystematic 3 A5
    ((systematicField_orthogonal_iff 3 A5 identityGram5).mpr A5_hermitian)
    (mds_informationSets 3 _ A5_mds)

end AmeMdsCertify
