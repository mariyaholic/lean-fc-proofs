module

public import AmeMdsCertify.DetBridge
public import AmeMdsCertify.QuantumAME

@[expose] public section

namespace AmeMdsCertify

def kernel13 : Array (Fin 13 × Fin 13) := #[
  (6,12), (9,9), (1,7),
  (1,10), (11,7), (0,5),
  (8,12), (6,9), (2,7)]

def A13 (i j : Fin 9) : Elt 13 :=
  let (a,b) := kernel13[difference i j]!
  ofPrinted 13 7 a b

theorem A13_hermitian : HermitianIdentity 6 A13 := by unfold HermitianIdentity; decide +kernel

/-- Coordinates of the nine kernel entries after conversion to the quadratic basis. -/
private def rawKernel : Nat → Nat × Nat
  | 0 => (0, 6)
  | 1 => (11, 11)
  | 2 => (4, 10)
  | 3 => (9, 5)
  | 4 => (1, 10)
  | 5 => (4, 9)
  | 6 => (2, 6)
  | 7 => (8, 11)
  | _ => (5, 10)

private def rawMatrix (i j : Nat) := rawKernel
  (3 * ((j % 3 + 3 - i % 3) % 3) + ((j / 3 + 3 - i / 3) % 3))

private theorem rawMatrix_eq : ∀ i j : Fin 9, rawMatrix i.val j.val = coords (A13 i j) := by
  decide +kernel

private theorem shortRows : checkShortRows 6 A13 = true := by decide +kernel

private theorem four0123 : checkFourRow 13 6 rawMatrix [0, 1, 2, 3] = true := by decide +kernel
private theorem four0134 : checkFourRow 13 6 rawMatrix [0, 1, 3, 4] = true := by decide +kernel
private theorem four0234 : checkFourRow 13 6 rawMatrix [0, 2, 3, 4] = true := by decide +kernel
private theorem four1234 : checkFourRow 13 6 rawMatrix [1, 2, 3, 4] = true := by decide +kernel
private theorem four0345 : checkFourRow 13 6 rawMatrix [0, 3, 4, 5] = true := by decide +kernel
private theorem four0136 : checkFourRow 13 6 rawMatrix [0, 1, 3, 6] = true := by decide +kernel
private theorem four0236 : checkFourRow 13 6 rawMatrix [0, 2, 3, 6] = true := by decide +kernel
private theorem four1236 : checkFourRow 13 6 rawMatrix [1, 2, 3, 6] = true := by decide +kernel
private theorem four0146 : checkFourRow 13 6 rawMatrix [0, 1, 4, 6] = true := by decide +kernel
private theorem four0246 : checkFourRow 13 6 rawMatrix [0, 2, 4, 6] = true := by decide +kernel
private theorem four1246 : checkFourRow 13 6 rawMatrix [1, 2, 4, 6] = true := by decide +kernel
private theorem four1346 : checkFourRow 13 6 rawMatrix [1, 3, 4, 6] = true := by decide +kernel
private theorem four0156 : checkFourRow 13 6 rawMatrix [0, 1, 5, 6] = true := by decide +kernel
private theorem four1256 : checkFourRow 13 6 rawMatrix [1, 2, 5, 6] = true := by decide +kernel

private theorem fourRows : ∀ r ∈ orbitRows9.filter (fun r => r.length == 4),
    checkFourRow 13 6 rawMatrix r = true := by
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

theorem A13_mds : IsMDS (encodeMatrix (mul 6) (systematic A13)) := by
  have both := checked_halfKernels 6 A13 (fun x => inverse13 x.1 x.2)
    (fun g i j => by simp only [A13, difference_translate9]) rawMatrix rawMatrix_eq shortRows fourRows
  exact halfSize_mds 6 A13 A13_hermitian both.1 both.2

noncomputable def ame_18_13 : Pauli.EvenTableau 13 9 :=
  Pauli.tableauOfSystematic 6 A13
    ((systematicField_orthogonal_iff 6 A13 identityGram13).mpr A13_hermitian)
    (mds_informationSets 6 _ A13_mds)

noncomputable def ame_17_13 : Pauli.OddTableau 13 8 := ame_18_13.measureFirst

end AmeMdsCertify
