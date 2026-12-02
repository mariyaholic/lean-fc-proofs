module

public import CubicAcuteSets.SevenOrbitSort

@[expose] public section

namespace CubicAcuteSets

/-- The coordinate permutation action on an integer mask encoded by the
    ordered list of input coordinates, using the bit ordering of `act`. -/
def orbitActMask7 (p : List (Fin 7)) (x : Nat) : Nat :=
  p.foldr (fun a acc => (acc <<< 1) ||| ((x >>> a.val) &&& 1)) 0

/-- Encode a transformed point set as the bitset of its point masks. -/
def orbitCode7 (p : List (Fin 7)) (xs : List Nat) : Nat :=
  xs.foldl (fun acc x => acc ||| (1 <<< orbitActMask7 p x)) 0

/-- Sort and remove repeated point-set codes in the full coordinate orbit. -/
def orbitCodes7 (xs : List Nat) : List Nat :=
  (orbitMergeAll 13
    (((orbitPerms 7 (List.finRange 7)).map (fun p => [orbitCode7 p xs])))).eraseReps

theorem orbitCodes7_witness0_length :
    (orbitCodes7 (sevenMasks 0)).length = 1260 := by decide +kernel

end CubicAcuteSets

end
