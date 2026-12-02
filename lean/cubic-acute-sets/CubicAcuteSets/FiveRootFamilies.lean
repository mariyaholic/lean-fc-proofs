module

public import CubicAcuteSets.FiveRooted

@[expose] public section

namespace CubicAcuteSets

def coordKey5 (k : Nat) : CoordPerm 5 := permOfKey (fun i => k / (5 ^ i.val) % 5)

def root5Masks : Nat → List Nat
  | 0 => [0, 3, 5, 9, 17, 30]
  | 1 => [0, 3, 5, 14, 22, 25]
  | 2 => [0, 3, 13, 21, 25, 30]
  | 3 => [0, 7, 11, 19, 29, 30]
  | 4 => [0, 15, 23, 27, 29, 30]
  | _ => []

def root5Family (i : Nat) : List (Point 5) := (root5Masks i).map (ofMask 5)

structure Root5Certificate where
  masks : List Nat
  family : Nat
  key : Nat

def root5Certificates : List Root5Certificate :=
  [
    ⟨[0, 3, 5, 9, 17, 30], 0, 2930⟩,
    ⟨[0, 3, 5, 14, 22, 25], 1, 2930⟩,
    ⟨[0, 3, 6, 10, 18, 29], 0, 2926⟩,
    ⟨[0, 3, 6, 13, 21, 26], 1, 2926⟩,
    ⟨[0, 3, 9, 14, 21, 26], 1, 2830⟩,
    ⟨[0, 3, 10, 13, 22, 25], 1, 2826⟩,
    ⟨[0, 3, 13, 17, 22, 26], 1, 1830⟩,
    ⟨[0, 3, 13, 21, 25, 30], 2, 2930⟩,
    ⟨[0, 3, 14, 18, 21, 25], 1, 1826⟩,
    ⟨[0, 3, 14, 22, 26, 29], 2, 2926⟩,
    ⟨[0, 5, 6, 11, 19, 28], 1, 2886⟩,
    ⟨[0, 5, 6, 12, 20, 27], 0, 2886⟩,
    ⟨[0, 5, 9, 14, 19, 28], 1, 2790⟩,
    ⟨[0, 5, 11, 12, 22, 25], 1, 2766⟩,
    ⟨[0, 5, 11, 17, 22, 28], 1, 1790⟩,
    ⟨[0, 5, 11, 19, 25, 30], 2, 2910⟩,
    ⟨[0, 5, 14, 19, 20, 25], 1, 1766⟩,
    ⟨[0, 5, 14, 22, 27, 28], 2, 2886⟩,
    ⟨[0, 6, 10, 13, 19, 28], 1, 2778⟩,
    ⟨[0, 6, 11, 12, 21, 26], 1, 2758⟩,
    ⟨[0, 6, 11, 18, 21, 28], 1, 1778⟩,
    ⟨[0, 6, 11, 19, 26, 29], 2, 2902⟩,
    ⟨[0, 6, 13, 19, 20, 26], 1, 1758⟩,
    ⟨[0, 6, 13, 21, 27, 28], 2, 2882⟩,
    ⟨[0, 7, 9, 10, 19, 28], 1, 2586⟩,
    ⟨[0, 7, 9, 12, 21, 26], 1, 2566⟩,
    ⟨[0, 7, 9, 17, 26, 28], 1, 1490⟩,
    ⟨[0, 7, 9, 19, 21, 30], 2, 2710⟩,
    ⟨[0, 7, 10, 12, 22, 25], 1, 2558⟩,
    ⟨[0, 7, 10, 18, 25, 28], 1, 1478⟩,
    ⟨[0, 7, 10, 19, 22, 29], 2, 2702⟩,
    ⟨[0, 7, 11, 13, 17, 30], 2, 1210⟩,
    ⟨[0, 7, 11, 14, 18, 29], 2, 1202⟩,
    ⟨[0, 7, 11, 17, 18, 28], 1, 586⟩,
    ⟨[0, 7, 11, 19, 29, 30], 3, 2930⟩,
    ⟨[0, 7, 12, 20, 25, 26], 1, 1398⟩,
    ⟨[0, 7, 12, 21, 22, 27], 2, 2642⟩,
    ⟨[0, 7, 13, 14, 20, 27], 2, 1142⟩,
    ⟨[0, 7, 13, 17, 20, 26], 1, 566⟩,
    ⟨[0, 7, 13, 21, 27, 30], 3, 2910⟩,
    ⟨[0, 7, 14, 18, 20, 25], 1, 558⟩,
    ⟨[0, 7, 14, 22, 27, 29], 3, 2902⟩,
    ⟨[0, 9, 10, 12, 23, 24], 0, 2586⟩,
    ⟨[0, 9, 14, 19, 21, 24], 1, 1366⟩,
    ⟨[0, 9, 14, 23, 26, 28], 2, 2586⟩,
    ⟨[0, 10, 13, 19, 22, 24], 1, 1358⟩,
    ⟨[0, 10, 13, 23, 25, 28], 2, 2582⟩,
    ⟨[0, 11, 12, 21, 22, 24], 1, 1298⟩,
    ⟨[0, 11, 12, 23, 25, 26], 2, 2542⟩,
    ⟨[0, 11, 13, 14, 23, 24], 2, 742⟩,
    ⟨[0, 11, 13, 17, 22, 24], 1, 366⟩,
    ⟨[0, 11, 13, 23, 25, 30], 3, 2710⟩,
    ⟨[0, 11, 14, 18, 21, 24], 1, 358⟩,
    ⟨[0, 11, 14, 23, 26, 29], 3, 2702⟩,
    ⟨[0, 13, 14, 19, 20, 24], 1, 298⟩,
    ⟨[0, 13, 14, 23, 27, 28], 3, 2642⟩,
    ⟨[0, 15, 17, 18, 20, 24], 0, 586⟩,
    ⟨[0, 15, 17, 22, 26, 28], 2, 586⟩,
    ⟨[0, 15, 18, 21, 25, 28], 2, 582⟩,
    ⟨[0, 15, 19, 20, 25, 26], 2, 542⟩,
    ⟨[0, 15, 19, 21, 22, 24], 2, 242⟩,
    ⟨[0, 15, 19, 21, 25, 30], 3, 1210⟩,
    ⟨[0, 15, 19, 22, 26, 29], 3, 1202⟩,
    ⟨[0, 15, 21, 22, 27, 28], 3, 1142⟩,
    ⟨[0, 15, 23, 25, 26, 28], 3, 742⟩,
    ⟨[0, 15, 23, 27, 29, 30], 4, 2930⟩
  ]

def root5CertOK (r : Root5Certificate) : Bool :=
  decide (r.family < 5) && decide (((r.masks.map (ofMask 5)).map (permPoint (coordKey5 r.key))).Perm (root5Family r.family))

theorem roots5_covered : root5Certificates.map Root5Certificate.masks = rootedLabels5 := by decide

theorem roots5_certificates_checked : root5Certificates.all root5CertOK = true := by decide

theorem rootedLabel_matches_family (xs : List Nat) (hx : xs ∈ rootedLabels5) :
    ∃ j : Nat, j < 5 ∧ CoordEquiv (xs.map (ofMask 5)) (root5Family j) := by
  have hm : xs ∈ root5Certificates.map Root5Certificate.masks := by rw [roots5_covered]; exact hx
  rcases List.mem_map.mp hm with ⟨r, hr, he⟩
  have hc := (List.all_eq_true.mp roots5_certificates_checked) r hr
  simp only [root5CertOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  subst xs
  exact ⟨r.family, hc.1, ⟨coordKey5 r.key, hc.2⟩⟩

end CubicAcuteSets

end
