module

public import AmeMdsCertify.DetBridge
public import AmeMdsCertify.QuantumAME

@[expose] public section

namespace AmeMdsCertify

def kernel11 : Array (Elt 11) := #[
  (4,8), (10,3), (9,10),
  (8,10), (0,8), (8,10),
  (9,10), (10,3), (4,8)]

def A11 (i j : Fin 9) : Elt 11 := kernel11[difference i j]!

theorem A11_hermitian : HermitianIdentity 10 A11 := by unfold HermitianIdentity; decide +kernel

/-- Coordinates of the nine kernel entries after conversion to the quadratic basis. -/
private def rawKernel : Nat → Nat × Nat
  | 0 => (4, 8)
  | 1 => (10, 3)
  | 2 => (9, 10)
  | 3 => (8, 10)
  | 4 => (0, 8)
  | 5 => (8, 10)
  | 6 => (9, 10)
  | 7 => (10, 3)
  | _ => (4, 8)

private def rawMatrix (i j : Nat) := rawKernel
  (3 * ((j % 3 + 3 - i % 3) % 3) + ((j / 3 + 3 - i / 3) % 3))

private theorem rawMatrix_eq : ∀ i j : Fin 9, rawMatrix i.val j.val = coords (A11 i j) := by
  decide +kernel

private theorem shortRows : checkShortRows 10 A11 = true := by decide +kernel

private theorem four0123 : checkFourRow 11 10 rawMatrix [0, 1, 2, 3] = true := by decide +kernel
private theorem four0134 : checkFourRow 11 10 rawMatrix [0, 1, 3, 4] = true := by decide +kernel
private theorem four0234 : checkFourRow 11 10 rawMatrix [0, 2, 3, 4] = true := by decide +kernel
private theorem four1234 : checkFourRow 11 10 rawMatrix [1, 2, 3, 4] = true := by decide +kernel
private theorem four0345 : checkFourRow 11 10 rawMatrix [0, 3, 4, 5] = true := by decide +kernel
private theorem four0136 : checkFourRow 11 10 rawMatrix [0, 1, 3, 6] = true := by decide +kernel
private theorem four0236 : checkFourRow 11 10 rawMatrix [0, 2, 3, 6] = true := by decide +kernel
private theorem four1236 : checkFourRow 11 10 rawMatrix [1, 2, 3, 6] = true := by decide +kernel
private theorem four0146 : checkFourRow 11 10 rawMatrix [0, 1, 4, 6] = true := by decide +kernel
private theorem four0246 : checkFourRow 11 10 rawMatrix [0, 2, 4, 6] = true := by decide +kernel
private theorem four1246 : checkFourRow 11 10 rawMatrix [1, 2, 4, 6] = true := by decide +kernel
private theorem four1346 : checkFourRow 11 10 rawMatrix [1, 3, 4, 6] = true := by decide +kernel
private theorem four0156 : checkFourRow 11 10 rawMatrix [0, 1, 5, 6] = true := by decide +kernel
private theorem four1256 : checkFourRow 11 10 rawMatrix [1, 2, 5, 6] = true := by decide +kernel

private theorem fourRows : ∀ r ∈ orbitRows9.filter (fun r => r.length == 4),
    checkFourRow 11 10 rawMatrix r = true := by
  intro r hr
  change r ∈ [[0, 1, 2, 3], [0, 1, 3, 4], [0, 2, 3, 4], [1, 2, 3, 4], [0, 3, 4, 5], [0, 1, 3, 6], [0, 2, 3, 6], [1, 2, 3, 6], [0, 1, 4, 6], [0, 2, 4, 6], [1, 2, 4, 6], [1, 3, 4, 6], [0, 1, 5, 6], [1, 2, 5, 6]] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact four0123
  · exact four0134
  · exact four0234
  · exact four1234
  · exact four0345
  · exact four0136
  · exact four0236
  · exact four1236
  · exact four0146
  · exact four0246
  · exact four1246
  · exact four1346
  · exact four0156
  · exact four1256

theorem A11_mds : IsMDS (encodeMatrix (mul 10) (systematic A11)) := by
  have both := checked_halfKernels 10 A11 (fun x => inverse11 x.1 x.2)
    (fun g i j => by simp only [A11, difference_translate9]) rawMatrix rawMatrix_eq shortRows fourRows
  exact halfSize_mds 10 A11 A11_hermitian both.1 both.2

noncomputable def ame_18_11 : Pauli.EvenTableau 11 9 :=
  Pauli.tableauOfSystematic 10 A11
    ((systematicField_orthogonal_iff 10 A11 identityGram11).mpr A11_hermitian)
    (mds_informationSets 10 _ A11_mds)

noncomputable def ame_17_11 : Pauli.OddTableau 11 8 := ame_18_11.measureFirst

end AmeMdsCertify
