module

public import CubicAcuteSets.ExactBounds

@[expose] public section

namespace CubicAcuteSets

/-- Coordinate permutations identify lists up to permutation of their points. -/
def CoordEquiv {n : Nat} (S T : List (Point n)) : Prop :=
  ∃ π : CoordPerm n, (S.map (permPoint π)).Perm T

def coordId (n : Nat) : CoordPerm n where
  toFun := id
  invFun := id
  left_inv := by intro i; rfl
  right_inv := by intro i; rfl

def coordInverse {n : Nat} (π : CoordPerm n) : CoordPerm n where
  toFun := π.invFun
  invFun := π.toFun
  left_inv := π.right_inv
  right_inv := π.left_inv

def coordCompose {n : Nat} (π τ : CoordPerm n) : CoordPerm n where
  toFun := fun i => π.toFun (τ.toFun i)
  invFun := fun i => τ.invFun (π.invFun i)
  left_inv := by intro i; simp [π.left_inv, τ.left_inv]
  right_inv := by intro i; simp [π.right_inv, τ.right_inv]

theorem permPoint_coordInverse {n : Nat} (π : CoordPerm n) (p : Point n) :
    permPoint (coordInverse π) (permPoint π p) = p := by
  funext i
  simp [permPoint, coordInverse, π.right_inv]

theorem permPoint_coordCompose {n : Nat} (π τ : CoordPerm n) (p : Point n) :
    permPoint τ (permPoint π p) = permPoint (coordCompose π τ) p := by
  rfl

theorem coordEquiv_refl {n : Nat} (S : List (Point n)) : CoordEquiv S S := by
  refine ⟨coordId n, ?_⟩
  have hid : permPoint (coordId n) = id := by
    funext p i
    rfl
  rw [hid, List.map_id]

theorem coordEquiv_symm {n : Nat} {S T : List (Point n)} (h : CoordEquiv S T) : CoordEquiv T S := by
  rcases h with ⟨π, hp⟩
  refine ⟨coordInverse π, ?_⟩
  have hp' := hp.map (permPoint (coordInverse π))
  have hm : (S.map (permPoint π)).map (permPoint (coordInverse π)) = S := by
    rw [List.map_map]
    simp [Function.comp_def, permPoint_coordInverse]
  rw [hm] at hp'
  exact hp'.symm

theorem coordEquiv_trans {n : Nat} {S T U : List (Point n)} (h1 : CoordEquiv S T) (h2 : CoordEquiv T U) : CoordEquiv S U := by
  rcases h1 with ⟨π, hπ⟩
  rcases h2 with ⟨τ, hτ⟩
  refine ⟨coordCompose π τ, ?_⟩
  have h := (hπ.map (permPoint τ)).trans hτ
  have hm : (S.map (permPoint π)).map (permPoint τ) = S.map (permPoint (coordCompose π τ)) := by
    rw [List.map_map]
    rfl
  rwa [hm] at h

theorem coordEquiv_length {n : Nat} {S T : List (Point n)} (h : CoordEquiv S T) : S.length = T.length := by
  rcases h with ⟨π, hp⟩
  simpa using hp.length_eq

theorem coordEquiv_isAcute {n : Nat} {S T : List (Point n)} (h : CoordEquiv S T) (hS : IsAcute S) : IsAcute T := by
  rcases h with ⟨π, hp⟩
  have ha := isAcute_map_perm π hS
  exact isAcute_subset ha (hp.nodup_iff.mp ha.1) (fun p hpT => hp.mem_iff.mpr hpT)


theorem coord_map_nodup {n : Nat} (π : CoordPerm n) :
    ∀ S : List (Point n), S.Nodup → (S.map (permPoint π)).Nodup
  | [], _ => by simp
  | p :: rest, hs => by
    rw [List.nodup_cons] at hs
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, coord_map_nodup π rest hs.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨q, hq, heq⟩
    have hqp : q = p := permPoint_inj π heq
    exact hs.1 (hqp ▸ hq)

theorem coordEquiv_nodup {n : Nat} {S T : List (Point n)} (h : CoordEquiv S T) :
    S.Nodup ↔ T.Nodup := by
  have forward : ∀ {A B : List (Point n)}, CoordEquiv A B → A.Nodup → B.Nodup := by
    intro A B hab ha
    rcases hab with ⟨π, hp⟩
    exact hp.nodup_iff.mp (coord_map_nodup π A ha)
  exact ⟨forward h, forward (coordEquiv_symm h)⟩


/-- Cube symmetries identify lists up to permutation of their points. -/
def HyperEquiv {n : Nat} (S T : List (Point n)) : Prop :=
  ∃ (π : CoordPerm n) (a : Point n), (S.map (fun x => xorPoint a (permPoint π x))).Perm T

theorem permPoint_xorPoint {n : Nat} (π : CoordPerm n) (a p : Point n) :
    permPoint π (xorPoint a p) = xorPoint (permPoint π a) (permPoint π p) := by
  rfl

theorem xorPoint_assoc {n : Nat} (a b p : Point n) :
    xorPoint a (xorPoint b p) = xorPoint (xorPoint a b) p := by
  funext i
  dsimp [xorPoint]
  cases a i <;> cases b i <;> cases p i <;> rfl

theorem hyperEquiv_refl {n : Nat} (S : List (Point n)) : HyperEquiv S S := by
  refine ⟨coordId n, zeroPoint n, ?_⟩
  have hid : (fun x => xorPoint (zeroPoint n) (permPoint (coordId n) x)) = id := by
    funext p i
    simp [xorPoint, zeroPoint, permPoint, coordId]
  rw [hid, List.map_id]

theorem hyperEquiv_symm {n : Nat} {S T : List (Point n)} (h : HyperEquiv S T) : HyperEquiv T S := by
  rcases h with ⟨π, a, hp⟩
  refine ⟨coordInverse π, permPoint (coordInverse π) a, ?_⟩
  have hp' := hp.map (fun x => xorPoint (permPoint (coordInverse π) a) (permPoint (coordInverse π) x))
  have hm : (S.map (fun x => xorPoint a (permPoint π x))).map
      (fun x => xorPoint (permPoint (coordInverse π) a) (permPoint (coordInverse π) x)) = S := by
    rw [List.map_map]
    simp only [Function.comp_def, permPoint_xorPoint, xorPoint_invol, permPoint_coordInverse]
    exact List.map_id S
  rw [hm] at hp'
  exact hp'.symm

theorem hyperEquiv_trans {n : Nat} {S T U : List (Point n)} (h1 : HyperEquiv S T) (h2 : HyperEquiv T U) : HyperEquiv S U := by
  rcases h1 with ⟨π, a, hπ⟩
  rcases h2 with ⟨τ, b, hτ⟩
  refine ⟨coordCompose π τ, xorPoint b (permPoint τ a), ?_⟩
  have h := (hπ.map (fun x => xorPoint b (permPoint τ x))).trans hτ
  have hm : (S.map (fun x => xorPoint a (permPoint π x))).map (fun x => xorPoint b (permPoint τ x)) =
      S.map (fun x => xorPoint (xorPoint b (permPoint τ a)) (permPoint (coordCompose π τ) x)) := by
    rw [List.map_map]
    simp only [Function.comp_def, permPoint_xorPoint, xorPoint_assoc, permPoint_coordCompose]
  rwa [hm] at h

theorem hyperEquiv_length {n : Nat} {S T : List (Point n)} (h : HyperEquiv S T) : S.length = T.length := by
  rcases h with ⟨π, a, hp⟩
  simpa using hp.length_eq

theorem hyperEquiv_isAcute {n : Nat} {S T : List (Point n)} (h : HyperEquiv S T) (hS : IsAcute S) : IsAcute T := by
  rcases h with ⟨π, a, hp⟩
  have ha := isAcute_map_xorPoint a (isAcute_map_perm π hS)
  rw [List.map_map] at ha
  exact isAcute_subset ha (hp.nodup_iff.mp ha.1) (fun p hpT => hp.mem_iff.mpr hpT)


theorem xor_map_nodup {n : Nat} (a : Point n) :
    ∀ S : List (Point n), S.Nodup → (S.map (xorPoint a)).Nodup
  | [], _ => by simp
  | p :: rest, hs => by
    rw [List.nodup_cons] at hs
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, xor_map_nodup a rest hs.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨q, hq, heq⟩
    have hqp : q = p := xorPoint_inj a heq
    exact hs.1 (hqp ▸ hq)

theorem hyperEquiv_nodup {n : Nat} {S T : List (Point n)} (h : HyperEquiv S T) :
    S.Nodup ↔ T.Nodup := by
  have forward : ∀ {A B : List (Point n)}, HyperEquiv A B → A.Nodup → B.Nodup := by
    intro A B hab ha
    rcases hab with ⟨π, a, hp⟩
    have hm := xor_map_nodup a (A.map (permPoint π)) (coord_map_nodup π A ha)
    rw [List.map_map] at hm
    exact hp.nodup_iff.mp hm
  exact ⟨forward h, forward (hyperEquiv_symm h)⟩

theorem hyperEquiv_of_canonical_action {n : Nat} {S T : List (Point n)} (π : CoordPerm n)
    (a : Point n) (h : T = S.map (fun x => permPoint π (xorPoint a x))) : HyperEquiv S T := by
  refine ⟨π, permPoint π a, ?_⟩
  rw [h]
  simp only [permPoint_xorPoint]
  exact List.Perm.refl _

theorem coordEquiv_isAcute_iff {n : Nat} {S T : List (Point n)} (h : CoordEquiv S T) :
    IsAcute S ↔ IsAcute T :=
  ⟨coordEquiv_isAcute h, coordEquiv_isAcute (coordEquiv_symm h)⟩

theorem hyperEquiv_isAcute_iff {n : Nat} {S T : List (Point n)} (h : HyperEquiv S T) :
    IsAcute S ↔ IsAcute T :=
  ⟨hyperEquiv_isAcute h, hyperEquiv_isAcute (hyperEquiv_symm h)⟩


theorem coordEquiv_implies_hyperEquiv {n : Nat} {S T : List (Point n)} (h : CoordEquiv S T) : HyperEquiv S T := by
  rcases h with ⟨π, hp⟩
  refine ⟨π, zeroPoint n, ?_⟩
  have hf : (fun x => xorPoint (zeroPoint n) (permPoint π x)) = permPoint π := by
    funext p i
    simp [xorPoint, zeroPoint]
  rw [hf]
  exact hp

theorem singleton_not_coordEquiv :
    ¬ CoordEquiv [zeroPoint 1] [allOnes 1] := by
  rintro ⟨π, hp⟩
  have hm : permPoint π (zeroPoint 1) ∈ [allOnes 1] := hp.mem_iff.mp (by simp)
  simp only [List.mem_singleton] at hm
  have he := congrFun hm ⟨0, by decide⟩
  simp [permPoint, zeroPoint, allOnes] at he

theorem singleton_hyperEquiv :
    HyperEquiv [zeroPoint 1] [allOnes 1] := by
  refine ⟨coordId 1, allOnes 1, ?_⟩
  have he : xorPoint (allOnes 1) (permPoint (coordId 1) (zeroPoint 1)) = allOnes 1 := by
    funext i
    simp [xorPoint, zeroPoint, allOnes, permPoint]
  simp [he]


/-- Canonical roots preserve their original cube-symmetry orbit and all root constraints. -/
theorem exists_hyper_canonical_root {n : Nat} {S : List (Point n)}
    (hS : IsAcute S) (hlen : 4 ≤ S.length) :
    ∃ d p q r0 r1 r2 r3 : Nat,
      2 ≤ d ∧ d < n ∧ 1 ≤ p ∧ p ≤ d / 2 ∧ 1 ≤ q ∧ q ≤ n - d ∧
      d ≤ p + q ∧ d ≤ d - p + q ∧ p + q < n ∧
      r0 ≤ p ∧ r1 ≤ d - p ∧ r2 ≤ q ∧ r3 ≤ n - d - q ∧
      p + q ≤ r0 + r1 + r2 + r3 ∧ r0 + r1 + r2 + r3 < n ∧
      cMask d p q r0 r1 r2 r3 ≠ 0 ∧
      cMask d p q r0 r1 r2 r3 ≠ aMask d ∧
      cMask d p q r0 r1 r2 r3 ≠ bMask d p q ∧
      acute3Zero (aMask d) (cMask d p q r0 r1 r2 r3) = true ∧
      acute3Zero (bMask d p q) (cMask d p q r0 r1 r2 r3) = true ∧
      acute3Mask (aMask d) (bMask d p q) (cMask d p q r0 r1 r2 r3) = true ∧
      p + q ≤ popcnt n (cMask d p q r0 r1 r2 r3 ^^^ aMask d) ∧
      d ≤ popcnt n (cMask d p q r0 r1 r2 r3 ^^^ bMask d p q) ∧
      ∃ S' : List (Point n), IsAcute S' ∧ S'.length = S.length ∧ HyperEquiv S S' ∧
        zeroPoint n ∈ S' ∧
        ofMask n (aMask d) ∈ S' ∧
        ofMask n (bMask d p q) ∈ S' ∧
        ofMask n (cMask d p q r0 r1 r2 r3) ∈ S' ∧
        (∀ x ∈ S', ∀ y ∈ S', x ≠ y → d ≤ dist x y) ∧
        (∀ x ∈ S',
          x ≠ zeroPoint n →
          x ≠ ofMask n (aMask d) →
          x ≠ ofMask n (bMask d p q) →
          x ≠ ofMask n (cMask d p q r0 r1 r2 r3) →
          rootPred n d p q r0 r1 r2 r3 (toMask x) = true) ∧
        (∀ x y : Point n, x ∈ S' → y ∈ S' → x ≠ y →
          x ≠ zeroPoint n → x ≠ ofMask n (aMask d) →
          x ≠ ofMask n (bMask d p q) → x ≠ ofMask n (cMask d p q r0 r1 r2 r3) →
          y ≠ zeroPoint n → y ≠ ofMask n (aMask d) →
          y ≠ ofMask n (bMask d p q) → y ≠ ofMask n (cMask d p q r0 r1 r2 r3) →
          compat n d (aMask d) (bMask d p q) (cMask d p q r0 r1 r2 r3) (toMask x) (toMask y) = true) := by
  rcases exists_canonical_root_with_symmetry hS hlen with
    ⟨d, p, q, r0, r1, r2, r3,
      hd2, hdn, hp1, hphalf, hq1, hqnd, hwb_d, hdab_d, hwb_n,
      hr0, hr1, hr2, hr3, hwc_wb, hwc_n,
      hc_ne0, hc_nea, hc_neb, ha30_ac, ha30_bc, ha3m_abc, hpop_ca, hpop_cb,
      S', hS', hS'_len, ⟨t, π, hmap⟩, hz', ha', hb', hc', hdist, hpred, hcompat⟩
  exact ⟨d, p, q, r0, r1, r2, r3,
      hd2, hdn, hp1, hphalf, hq1, hqnd, hwb_d, hdab_d, hwb_n,
      hr0, hr1, hr2, hr3, hwc_wb, hwc_n,
      hc_ne0, hc_nea, hc_neb, ha30_ac, ha30_bc, ha3m_abc, hpop_ca, hpop_cb,
      S', hS', hS'_len, hyperEquiv_of_canonical_action π t hmap, hz', ha', hb', hc', hdist, hpred, hcompat⟩

theorem coordEquiv_equivalence (n : Nat) : Equivalence (@CoordEquiv n) :=
  ⟨coordEquiv_refl, fun h => coordEquiv_symm h, fun h₁ h₂ => coordEquiv_trans h₁ h₂⟩

theorem hyperEquiv_equivalence (n : Nat) : Equivalence (@HyperEquiv n) :=
  ⟨hyperEquiv_refl, fun h => hyperEquiv_symm h, fun h₁ h₂ => hyperEquiv_trans h₁ h₂⟩


theorem coordEquiv_contains_origin {n : Nat} {S T : List (Point n)}
    (h : CoordEquiv S T) (hz : zeroPoint n ∈ S) : zeroPoint n ∈ T := by
  rcases h with ⟨π, hp⟩
  have hm : zeroPoint n ∈ S.map (permPoint π) := by
    refine List.mem_map.mpr ⟨zeroPoint n, hz, ?_⟩
    rfl
  exact hp.mem_iff.mp hm

def evenThree : List (Point 3) := [0, 3, 5, 6].map (ofMask 3)
def oddThree : List (Point 3) := [1, 2, 4, 7].map (ofMask 3)

theorem evenThree_isAcute : IsAcute evenThree := by
  have hc : isAcuteMaskB 3 [0, 3, 5, 6] = true := by decide
  exact ((isAcuteMaskB_iff 3 [0, 3, 5, 6]).mp hc).2

theorem oddThree_isAcute : IsAcute oddThree := by
  have hc : isAcuteMaskB 3 [1, 2, 4, 7] = true := by decide
  exact ((isAcuteMaskB_iff 3 [1, 2, 4, 7]).mp hc).2

theorem origin_mem_evenThree : zeroPoint 3 ∈ evenThree := by
  have hz : ofMask 3 0 = zeroPoint 3 := by
    funext i
    simp [ofMask, zeroPoint]
  unfold evenThree
  rw [← hz]
  exact List.mem_map.mpr ⟨0, by simp, rfl⟩

theorem origin_not_mem_oddThree : zeroPoint 3 ∉ oddThree := by
  intro h
  rcases List.mem_map.mp h with ⟨x, hx, he⟩
  have hxlt : x < 2 ^ 3 := by simp at hx; omega
  have hm := congrArg toMask he
  rw [toMask_ofMask hxlt] at hm
  have hz : toMask (zeroPoint 3) = 0 := by decide
  rw [hz] at hm
  subst x
  simp at hx

theorem evenThree_not_coordEquiv_oddThree : ¬ CoordEquiv evenThree oddThree := by
  intro h
  exact origin_not_mem_oddThree (coordEquiv_contains_origin h origin_mem_evenThree)

theorem a384529_3_ge_2_witnesses :
    IsAcute evenThree ∧ evenThree.length = 4 ∧
    IsAcute oddThree ∧ oddThree.length = 4 ∧ ¬ CoordEquiv evenThree oddThree := by
  exact ⟨evenThree_isAcute, rfl, oddThree_isAcute, rfl, evenThree_not_coordEquiv_oddThree⟩

end CubicAcuteSets

end
