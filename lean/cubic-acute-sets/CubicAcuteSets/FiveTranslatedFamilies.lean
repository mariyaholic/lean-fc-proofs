module

public import CubicAcuteSets.FiveRootFamilies

@[expose] public section

namespace CubicAcuteSets

structure Trans5Certificate where
  family : Nat
  flip : Nat
  target : Fin 18
  key : Nat

def trans5Certificates : List Trans5Certificate :=
  [
    ⟨0, 0, ⟨0, by decide⟩, 2930⟩,
    ⟨0, 1, ⟨5, by decide⟩, 2930⟩,
    ⟨0, 2, ⟨7, by decide⟩, 2930⟩,
    ⟨0, 3, ⟨0, by decide⟩, 2926⟩,
    ⟨0, 4, ⟨7, by decide⟩, 2910⟩,
    ⟨0, 5, ⟨0, by decide⟩, 2886⟩,
    ⟨0, 6, ⟨16, by decide⟩, 2930⟩,
    ⟨0, 7, ⟨7, by decide⟩, 2902⟩,
    ⟨0, 8, ⟨7, by decide⟩, 2710⟩,
    ⟨0, 9, ⟨0, by decide⟩, 2586⟩,
    ⟨0, 10, ⟨16, by decide⟩, 2830⟩,
    ⟨0, 11, ⟨7, by decide⟩, 2702⟩,
    ⟨0, 12, ⟨16, by decide⟩, 2790⟩,
    ⟨0, 13, ⟨7, by decide⟩, 2642⟩,
    ⟨0, 14, ⟨15, by decide⟩, 586⟩,
    ⟨0, 15, ⟨16, by decide⟩, 2778⟩,
    ⟨0, 16, ⟨7, by decide⟩, 1210⟩,
    ⟨0, 17, ⟨0, by decide⟩, 586⟩,
    ⟨0, 18, ⟨16, by decide⟩, 1830⟩,
    ⟨0, 19, ⟨7, by decide⟩, 1202⟩,
    ⟨0, 20, ⟨16, by decide⟩, 1790⟩,
    ⟨0, 21, ⟨7, by decide⟩, 1142⟩,
    ⟨0, 22, ⟨15, by decide⟩, 2586⟩,
    ⟨0, 23, ⟨16, by decide⟩, 1778⟩,
    ⟨0, 24, ⟨16, by decide⟩, 1490⟩,
    ⟨0, 25, ⟨7, by decide⟩, 742⟩,
    ⟨0, 26, ⟨15, by decide⟩, 2886⟩,
    ⟨0, 27, ⟨16, by decide⟩, 1478⟩,
    ⟨0, 28, ⟨15, by decide⟩, 2926⟩,
    ⟨0, 29, ⟨16, by decide⟩, 1398⟩,
    ⟨0, 30, ⟨4, by decide⟩, 2930⟩,
    ⟨0, 31, ⟨15, by decide⟩, 2930⟩,
    ⟨1, 0, ⟨1, by decide⟩, 2930⟩,
    ⟨1, 1, ⟨6, by decide⟩, 2930⟩,
    ⟨1, 2, ⟨8, by decide⟩, 2930⟩,
    ⟨1, 3, ⟨1, by decide⟩, 2926⟩,
    ⟨1, 4, ⟨8, by decide⟩, 2910⟩,
    ⟨1, 5, ⟨1, by decide⟩, 2886⟩,
    ⟨1, 6, ⟨9, by decide⟩, 742⟩,
    ⟨1, 7, ⟨8, by decide⟩, 2902⟩,
    ⟨1, 8, ⟨13, by decide⟩, 2558⟩,
    ⟨1, 9, ⟨12, by decide⟩, 242⟩,
    ⟨1, 10, ⟨11, by decide⟩, 2642⟩,
    ⟨1, 11, ⟨13, by decide⟩, 2566⟩,
    ⟨1, 12, ⟨11, by decide⟩, 2702⟩,
    ⟨1, 13, ⟨13, by decide⟩, 2586⟩,
    ⟨1, 14, ⟨2, by decide⟩, 742⟩,
    ⟨1, 15, ⟨11, by decide⟩, 2710⟩,
    ⟨1, 16, ⟨13, by decide⟩, 558⟩,
    ⟨1, 17, ⟨12, by decide⟩, 742⟩,
    ⟨1, 18, ⟨11, by decide⟩, 1142⟩,
    ⟨1, 19, ⟨13, by decide⟩, 566⟩,
    ⟨1, 20, ⟨11, by decide⟩, 1202⟩,
    ⟨1, 21, ⟨13, by decide⟩, 586⟩,
    ⟨1, 22, ⟨2, by decide⟩, 242⟩,
    ⟨1, 23, ⟨11, by decide⟩, 1210⟩,
    ⟨1, 24, ⟨14, by decide⟩, 1490⟩,
    ⟨1, 25, ⟨3, by decide⟩, 742⟩,
    ⟨1, 26, ⟨17, by decide⟩, 1398⟩,
    ⟨1, 27, ⟨14, by decide⟩, 1478⟩,
    ⟨1, 28, ⟨17, by decide⟩, 1478⟩,
    ⟨1, 29, ⟨14, by decide⟩, 1398⟩,
    ⟨1, 30, ⟨10, by decide⟩, 742⟩,
    ⟨1, 31, ⟨17, by decide⟩, 1490⟩,
    ⟨2, 0, ⟨2, by decide⟩, 2930⟩,
    ⟨2, 1, ⟨9, by decide⟩, 2930⟩,
    ⟨2, 2, ⟨10, by decide⟩, 2930⟩,
    ⟨2, 3, ⟨2, by decide⟩, 2926⟩,
    ⟨2, 4, ⟨11, by decide⟩, 2146⟩,
    ⟨2, 5, ⟨8, by decide⟩, 698⟩,
    ⟨2, 6, ⟨17, by decide⟩, 2886⟩,
    ⟨2, 7, ⟨11, by decide⟩, 2134⟩,
    ⟨2, 8, ⟨11, by decide⟩, 1946⟩,
    ⟨2, 9, ⟨8, by decide⟩, 898⟩,
    ⟨2, 10, ⟨17, by decide⟩, 2586⟩,
    ⟨2, 11, ⟨11, by decide⟩, 1934⟩,
    ⟨2, 12, ⟨13, by decide⟩, 2170⟩,
    ⟨2, 13, ⟨1, by decide⟩, 298⟩,
    ⟨2, 14, ⟨14, by decide⟩, 586⟩,
    ⟨2, 15, ⟨13, by decide⟩, 2154⟩,
    ⟨2, 16, ⟨11, by decide⟩, 446⟩,
    ⟨2, 17, ⟨8, by decide⟩, 1398⟩,
    ⟨2, 18, ⟨17, by decide⟩, 586⟩,
    ⟨2, 19, ⟨11, by decide⟩, 434⟩,
    ⟨2, 20, ⟨13, by decide⟩, 1670⟩,
    ⟨2, 21, ⟨1, by decide⟩, 1298⟩,
    ⟨2, 22, ⟨14, by decide⟩, 2586⟩,
    ⟨2, 23, ⟨13, by decide⟩, 1654⟩,
    ⟨2, 24, ⟨13, by decide⟩, 1470⟩,
    ⟨2, 25, ⟨1, by decide⟩, 1398⟩,
    ⟨2, 26, ⟨14, by decide⟩, 2886⟩,
    ⟨2, 27, ⟨13, by decide⟩, 1454⟩,
    ⟨2, 28, ⟨12, by decide⟩, 2926⟩,
    ⟨2, 29, ⟨6, by decide⟩, 1398⟩,
    ⟨2, 30, ⟨3, by decide⟩, 2930⟩,
    ⟨2, 31, ⟨12, by decide⟩, 2930⟩,
    ⟨3, 0, ⟨3, by decide⟩, 2930⟩,
    ⟨3, 1, ⟨12, by decide⟩, 2930⟩,
    ⟨3, 2, ⟨12, by decide⟩, 2926⟩,
    ⟨3, 3, ⟨6, by decide⟩, 1398⟩,
    ⟨3, 4, ⟨14, by decide⟩, 2886⟩,
    ⟨3, 5, ⟨13, by decide⟩, 1454⟩,
    ⟨3, 6, ⟨13, by decide⟩, 1470⟩,
    ⟨3, 7, ⟨1, by decide⟩, 1398⟩,
    ⟨3, 8, ⟨14, by decide⟩, 2586⟩,
    ⟨3, 9, ⟨13, by decide⟩, 1654⟩,
    ⟨3, 10, ⟨13, by decide⟩, 1670⟩,
    ⟨3, 11, ⟨1, by decide⟩, 1298⟩,
    ⟨3, 12, ⟨17, by decide⟩, 586⟩,
    ⟨3, 13, ⟨11, by decide⟩, 434⟩,
    ⟨3, 14, ⟨11, by decide⟩, 446⟩,
    ⟨3, 15, ⟨8, by decide⟩, 1398⟩,
    ⟨3, 16, ⟨14, by decide⟩, 586⟩,
    ⟨3, 17, ⟨13, by decide⟩, 2154⟩,
    ⟨3, 18, ⟨13, by decide⟩, 2170⟩,
    ⟨3, 19, ⟨1, by decide⟩, 298⟩,
    ⟨3, 20, ⟨17, by decide⟩, 2586⟩,
    ⟨3, 21, ⟨11, by decide⟩, 1934⟩,
    ⟨3, 22, ⟨11, by decide⟩, 1946⟩,
    ⟨3, 23, ⟨8, by decide⟩, 898⟩,
    ⟨3, 24, ⟨17, by decide⟩, 2886⟩,
    ⟨3, 25, ⟨11, by decide⟩, 2134⟩,
    ⟨3, 26, ⟨11, by decide⟩, 2146⟩,
    ⟨3, 27, ⟨8, by decide⟩, 698⟩,
    ⟨3, 28, ⟨10, by decide⟩, 2930⟩,
    ⟨3, 29, ⟨2, by decide⟩, 2926⟩,
    ⟨3, 30, ⟨2, by decide⟩, 2930⟩,
    ⟨3, 31, ⟨9, by decide⟩, 2930⟩,
    ⟨4, 0, ⟨4, by decide⟩, 2930⟩,
    ⟨4, 1, ⟨15, by decide⟩, 2930⟩,
    ⟨4, 2, ⟨15, by decide⟩, 2926⟩,
    ⟨4, 3, ⟨16, by decide⟩, 1398⟩,
    ⟨4, 4, ⟨15, by decide⟩, 2886⟩,
    ⟨4, 5, ⟨16, by decide⟩, 1478⟩,
    ⟨4, 6, ⟨16, by decide⟩, 1490⟩,
    ⟨4, 7, ⟨7, by decide⟩, 742⟩,
    ⟨4, 8, ⟨15, by decide⟩, 2586⟩,
    ⟨4, 9, ⟨16, by decide⟩, 1778⟩,
    ⟨4, 10, ⟨16, by decide⟩, 1790⟩,
    ⟨4, 11, ⟨7, by decide⟩, 1142⟩,
    ⟨4, 12, ⟨16, by decide⟩, 1830⟩,
    ⟨4, 13, ⟨7, by decide⟩, 1202⟩,
    ⟨4, 14, ⟨7, by decide⟩, 1210⟩,
    ⟨4, 15, ⟨0, by decide⟩, 586⟩,
    ⟨4, 16, ⟨15, by decide⟩, 586⟩,
    ⟨4, 17, ⟨16, by decide⟩, 2778⟩,
    ⟨4, 18, ⟨16, by decide⟩, 2790⟩,
    ⟨4, 19, ⟨7, by decide⟩, 2642⟩,
    ⟨4, 20, ⟨16, by decide⟩, 2830⟩,
    ⟨4, 21, ⟨7, by decide⟩, 2702⟩,
    ⟨4, 22, ⟨7, by decide⟩, 2710⟩,
    ⟨4, 23, ⟨0, by decide⟩, 2586⟩,
    ⟨4, 24, ⟨16, by decide⟩, 2930⟩,
    ⟨4, 25, ⟨7, by decide⟩, 2902⟩,
    ⟨4, 26, ⟨7, by decide⟩, 2910⟩,
    ⟨4, 27, ⟨0, by decide⟩, 2886⟩,
    ⟨4, 28, ⟨7, by decide⟩, 2930⟩,
    ⟨4, 29, ⟨0, by decide⟩, 2926⟩,
    ⟨4, 30, ⟨0, by decide⟩, 2930⟩,
    ⟨4, 31, ⟨5, by decide⟩, 2930⟩
  ]

def trans5CertOK (r : Trans5Certificate) : Bool :=
  decide (((root5Family r.family).map (xorPoint (ofMask 5 r.flip))).map
      (permPoint (coordKey5 r.key)) |>.Perm (fiveWitness r.target))

theorem trans5_covered :
    trans5Certificates.map (fun r => (r.family, r.flip)) =
      (List.range 5).flatMap (fun j => (List.range 32).map (fun v => (j,v))) := by decide

theorem trans5_certificates_checked : trans5Certificates.all trans5CertOK = true := by decide

theorem translatedFamily_matches (j v : Nat) (hj : j < 5) (hv : v < 32) :
    ∃ t : Fin 18, CoordEquiv ((root5Family j).map (xorPoint (ofMask 5 v))) (fiveWitness t) := by
  have hm : (j,v) ∈ trans5Certificates.map (fun r => (r.family, r.flip)) := by
    rw [trans5_covered]
    apply List.mem_flatMap.mpr
    exact ⟨j, by simpa using hj, List.mem_map.mpr ⟨v, by simpa using hv, rfl⟩⟩
  rcases List.mem_map.mp hm with ⟨r, hr, he⟩
  have hc := (List.all_eq_true.mp trans5_certificates_checked) r hr
  simp only [trans5CertOK, decide_eq_true_eq] at hc
  have hrj : r.family = j := congrArg Prod.fst he
  have hrv : r.flip = v := congrArg Prod.snd he
  exact ⟨r.target, ⟨coordKey5 r.key, by simpa [hrj, hrv] using hc⟩⟩

end CubicAcuteSets

end
