module

public import CubicAcuteSets.SixWitnesses

@[expose] public section

namespace CubicAcuteSets

/-! Scratch certificate module. Each entry records an XOR translation of the first rooted n=6
    maximum witness, the coordinate-permutation class it reaches, and a key whose sorted coordinate
    order realizes the displayed permutation. All certificates are checked in the Lean kernel.
-/

def coordKey6Scratch (key : Nat) : CoordPerm 6 :=
  permOfKey (fun i => key / (6 ^ i.val) % 6)

structure Trans6CertificateScratch where
  flip : Nat
  target : Fin 3
  key : Nat

def trans6CertificatesScratch : List Trans6CertificateScratch :=
  [
    ⟨0, ⟨0, by decide⟩, 44790⟩,
    ⟨1, ⟨1, by decide⟩, 43710⟩,
    ⟨2, ⟨1, by decide⟩, 30745⟩,
    ⟨3, ⟨1, by decide⟩, 29605⟩,
    ⟨4, ⟨1, by decide⟩, 29605⟩,
    ⟨5, ⟨1, by decide⟩, 30745⟩,
    ⟨6, ⟨1, by decide⟩, 43710⟩,
    ⟨7, ⟨0, by decide⟩, 44790⟩,
    ⟨8, ⟨1, by decide⟩, 26125⟩,
    ⟨9, ⟨1, by decide⟩, 23935⟩,
    ⟨10, ⟨1, by decide⟩, 4475⟩,
    ⟨11, ⟨2, by decide⟩, 12720⟩,
    ⟨12, ⟨2, by decide⟩, 12720⟩,
    ⟨13, ⟨1, by decide⟩, 4475⟩,
    ⟨14, ⟨1, by decide⟩, 23935⟩,
    ⟨15, ⟨1, by decide⟩, 26125⟩,
    ⟨16, ⟨1, by decide⟩, 23935⟩,
    ⟨17, ⟨1, by decide⟩, 26125⟩,
    ⟨18, ⟨2, by decide⟩, 12720⟩,
    ⟨19, ⟨1, by decide⟩, 4475⟩,
    ⟨20, ⟨1, by decide⟩, 4475⟩,
    ⟨21, ⟨2, by decide⟩, 12720⟩,
    ⟨22, ⟨1, by decide⟩, 26125⟩,
    ⟨23, ⟨1, by decide⟩, 23935⟩,
    ⟨24, ⟨1, by decide⟩, 43710⟩,
    ⟨25, ⟨0, by decide⟩, 44790⟩,
    ⟨26, ⟨1, by decide⟩, 29605⟩,
    ⟨27, ⟨1, by decide⟩, 30745⟩,
    ⟨28, ⟨1, by decide⟩, 30745⟩,
    ⟨29, ⟨1, by decide⟩, 29605⟩,
    ⟨30, ⟨0, by decide⟩, 44790⟩,
    ⟨31, ⟨1, by decide⟩, 43710⟩,
    ⟨32, ⟨1, by decide⟩, 4475⟩,
    ⟨33, ⟨2, by decide⟩, 12720⟩,
    ⟨34, ⟨1, by decide⟩, 26125⟩,
    ⟨35, ⟨1, by decide⟩, 23935⟩,
    ⟨36, ⟨1, by decide⟩, 23935⟩,
    ⟨37, ⟨1, by decide⟩, 26125⟩,
    ⟨38, ⟨2, by decide⟩, 12720⟩,
    ⟨39, ⟨1, by decide⟩, 4475⟩,
    ⟨40, ⟨1, by decide⟩, 30745⟩,
    ⟨41, ⟨1, by decide⟩, 29605⟩,
    ⟨42, ⟨0, by decide⟩, 44790⟩,
    ⟨43, ⟨1, by decide⟩, 43710⟩,
    ⟨44, ⟨1, by decide⟩, 43710⟩,
    ⟨45, ⟨0, by decide⟩, 44790⟩,
    ⟨46, ⟨1, by decide⟩, 29605⟩,
    ⟨47, ⟨1, by decide⟩, 30745⟩,
    ⟨48, ⟨1, by decide⟩, 29605⟩,
    ⟨49, ⟨1, by decide⟩, 30745⟩,
    ⟨50, ⟨1, by decide⟩, 43710⟩,
    ⟨51, ⟨0, by decide⟩, 44790⟩,
    ⟨52, ⟨0, by decide⟩, 44790⟩,
    ⟨53, ⟨1, by decide⟩, 43710⟩,
    ⟨54, ⟨1, by decide⟩, 30745⟩,
    ⟨55, ⟨1, by decide⟩, 29605⟩,
    ⟨56, ⟨2, by decide⟩, 12720⟩,
    ⟨57, ⟨1, by decide⟩, 4475⟩,
    ⟨58, ⟨1, by decide⟩, 23935⟩,
    ⟨59, ⟨1, by decide⟩, 26125⟩,
    ⟨60, ⟨1, by decide⟩, 26125⟩,
    ⟨61, ⟨1, by decide⟩, 23935⟩,
    ⟨62, ⟨1, by decide⟩, 4475⟩,
    ⟨63, ⟨2, by decide⟩, 12720⟩
  ]

def trans6CertOKScratch (r : Trans6CertificateScratch) : Bool :=
  decide ((((sixWitness 0).map (xorPoint (ofMask 6 r.flip))).map
    (permPoint (coordKey6Scratch r.key))).Perm (sixWitness r.target))

theorem trans6_coveredScratch :
    trans6CertificatesScratch.map Trans6CertificateScratch.flip = List.range 64 := by decide

theorem trans6_certificates_checkedScratch :
    trans6CertificatesScratch.all trans6CertOKScratch = true := by decide

theorem translatedSixFamily_matchesScratch (v : Nat) (hv : v < 64) :
    ∃ i : Fin 3, CoordEquiv ((sixWitness 0).map (xorPoint (ofMask 6 v))) (sixWitness i) := by
  have hm : v ∈ trans6CertificatesScratch.map Trans6CertificateScratch.flip := by
    rw [trans6_coveredScratch]
    simpa using hv
  rcases List.mem_map.mp hm with ⟨r, hr, he⟩
  have hc := (List.all_eq_true.mp trans6_certificates_checkedScratch) r hr
  simp only [trans6CertOKScratch, decide_eq_true_eq] at hc
  subst v
  exact ⟨r.target, ⟨coordKey6Scratch r.key, hc⟩⟩

end CubicAcuteSets

end
