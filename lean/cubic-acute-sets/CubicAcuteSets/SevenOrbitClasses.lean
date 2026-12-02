module

public import CubicAcuteSets.SevenOrbitMembership

@[expose] public section

namespace CubicAcuteSets

private theorem sevenMasks_nodup_and_bounded (i : Fin 64) :
    (sevenMasks i).Nodup ∧ ∀ x ∈ sevenMasks i, x < 128 := by
  have hc : ∀ j : Fin 64, (sevenMasks j).Nodup ∧
      ∀ x ∈ sevenMasks j, x < 128 := by decide
  exact hc i

/-- If two generated codes agree, the original maximum sets lie in the same
    coordinate-permutation class. -/
theorem orbitDirectCode7_equal_implies_coordEquiv
    (i j : Fin 64) (p q : List (Fin 7))
    (hp : p.Perm (List.finRange 7)) (hq : q.Perm (List.finRange 7))
    (hc : orbitDirectCode7 p (sevenMasks i) = orbitDirectCode7 q (sevenMasks j)) :
    CoordEquiv (sevenWitness i) (sevenWitness j) := by
  have hpropsI := sevenMasks_nodup_and_bounded i
  have hpropsJ := sevenMasks_nodup_and_bounded j
  have hmaskPerm := orbitDirectCode7_eq_maskPerm p q hp hq
    hpropsI.1 hpropsJ.1 hpropsI.2 hpropsJ.2 hc
  have hpointPerm := hmaskPerm.map (ofMask 7)
  rw [orbitDirectImages_points_eq p hp (sevenMasks i),
      orbitDirectImages_points_eq q hq (sevenMasks j)] at hpointPerm
  have hleft : CoordEquiv (sevenWitness i)
      ((sevenWitness i).map (permPoint (coordPermOfTuple p hp))) :=
    ⟨coordPermOfTuple p hp, List.Perm.refl _⟩
  have hmid : CoordEquiv
      ((sevenWitness i).map (permPoint (coordPermOfTuple p hp)))
      ((sevenWitness j).map (permPoint (coordPermOfTuple q hq))) := by
    refine ⟨coordId 7, ?_⟩
    have hid : permPoint (coordId 7) = id := by
      funext z k
      rfl
    rw [hid, List.map_id]
    simpa [sevenWitness, List.map_map, Function.comp_def] using hpointPerm
  have hright : CoordEquiv
      ((sevenWitness j).map (permPoint (coordPermOfTuple q hq))) (sevenWitness j) :=
    coordEquiv_symm ⟨coordPermOfTuple q hq, List.Perm.refl _⟩
  exact coordEquiv_trans (coordEquiv_trans hleft hmid) hright

/-- The 64 coordinate-orbit code lists are pairwise disjoint. -/
theorem orbitDirectCodes7_pairwise_disjoint :
    ∀ i j : Fin 64, i ≠ j → ∀ c,
      c ∈ orbitDirectCodes7 (sevenMasks i) →
      c ∉ orbitDirectCodes7 (sevenMasks j) := by
  intro i j hij c hci hcj
  obtain ⟨p, hp, hpi⟩ := (orbitDirectCodes7_mem_iff (sevenMasks i) c).mp hci
  obtain ⟨q, hq, hqj⟩ := (orbitDirectCodes7_mem_iff (sevenMasks j) c).mp hcj
  have hpiPerm := orbitPerms_perm_of_length 7 (List.finRange 7)
    (List.nodup_finRange 7) (by rfl) p hp
  have hqjPerm := orbitPerms_perm_of_length 7 (List.finRange 7)
    (List.nodup_finRange 7) (by rfl) q hq
  have hcode : orbitDirectCode7 p (sevenMasks i) =
      orbitDirectCode7 q (sevenMasks j) := hpi.trans hqj.symm
  have hcoord := orbitDirectCode7_equal_implies_coordEquiv i j p q
    hpiPerm hqjPerm hcode
  exact (sevenWitness_inequivalent i j hij) hcoord

end CubicAcuteSets

end
