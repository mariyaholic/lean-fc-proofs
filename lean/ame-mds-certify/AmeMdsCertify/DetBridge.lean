module

public import AmeMdsCertify.SmallDet
public import AmeMdsCertify.OrbitRows

@[expose] public section

namespace AmeMdsCertify

def coords {p : Nat} (x : Elt p) : Nat × Nat := (x.1.val, x.2.val)

def rawAdd (p : Nat) (x y : Nat × Nat) : Nat × Nat :=
  ((x.1 + y.1) % p, (x.2 + y.2) % p)

def rawSub (p : Nat) (x y : Nat × Nat) : Nat × Nat :=
  (((p - y.1) + x.1) % p, ((p - y.2) + x.2) % p)

def rawMul (p d : Nat) (x y : Nat × Nat) : Nat × Nat :=
  ((x.1*y.1 + d*x.2*y.2) % p, (x.1*y.2 + x.2*y.1) % p)

def rawBlock (p d : Nat) (a b c e : Nat × Nat) : Nat × Nat :=
  rawSub p (rawMul p d a e) (rawMul p d b c)

/-- Fetch each entry once and expand the determinant along the first two rows. -/
def det4Fast (p d : Nat) (m : Nat → Nat → Nat × Nat) : Bool :=
  match m 0 0, m 0 1, m 0 2, m 0 3,
        m 1 0, m 1 1, m 1 2, m 1 3,
        m 2 0, m 2 1, m 2 2, m 2 3,
        m 3 0, m 3 1, m 3 2, m 3 3 with
  | (x00,y00), (x01,y01), (x02,y02), (x03,y03),
    (x10,y10), (x11,y11), (x12,y12), (x13,y13),
    (x20,y20), (x21,y21), (x22,y22), (x23,y23),
    (x30,y30), (x31,y31), (x32,y32), (x33,y33) =>
    let b0_01 := rawBlock p d (x00,y00) (x01,y01) (x10,y10) (x11,y11)
    let b0_02 := rawBlock p d (x00,y00) (x02,y02) (x10,y10) (x12,y12)
    let b0_03 := rawBlock p d (x00,y00) (x03,y03) (x10,y10) (x13,y13)
    let b0_12 := rawBlock p d (x01,y01) (x02,y02) (x11,y11) (x12,y12)
    let b0_13 := rawBlock p d (x01,y01) (x03,y03) (x11,y11) (x13,y13)
    let b0_23 := rawBlock p d (x02,y02) (x03,y03) (x12,y12) (x13,y13)
    let b2_01 := rawBlock p d (x20,y20) (x21,y21) (x30,y30) (x31,y31)
    let b2_02 := rawBlock p d (x20,y20) (x22,y22) (x30,y30) (x32,y32)
    let b2_03 := rawBlock p d (x20,y20) (x23,y23) (x30,y30) (x33,y33)
    let b2_12 := rawBlock p d (x21,y21) (x22,y22) (x31,y31) (x32,y32)
    let b2_13 := rawBlock p d (x21,y21) (x23,y23) (x31,y31) (x33,y33)
    let b2_23 := rawBlock p d (x22,y22) (x23,y23) (x32,y32) (x33,y33)
    let pos := rawAdd p (rawAdd p (rawAdd p (rawMul p d b0_01 b2_23)
      (rawMul p d b0_03 b2_12)) (rawMul p d b0_12 b2_03)) (rawMul p d b0_23 b2_01)
    let neg := rawAdd p (rawMul p d b0_02 b2_13) (rawMul p d b0_13 b2_02)
    rawSub p pos neg != (0, 0)

private theorem coords_mul {p : Nat} (d : Fin p) (x y : Elt p) :
    coords (mul d x y) = rawMul p d.val (coords x) (coords y) := by
  simp [coords, mul, rawMul, Fin.val_add, Fin.val_mul, Nat.mod_add_mod, Nat.add_mod_mod,
    Nat.mod_mul_mod]

theorem det4Fast_sound {p : Nat} [NeZero p] (d : Fin p) (M : Nat → Nat → Elt p)
    (h : det4Fast p d.val (fun a b => coords (M a b)) = true) :
    @smallDet (Elt p) (quadraticRing d) 4 M ≠ zero p := by
  have block (a b i j : Nat) : coords (@block2 (Elt p) (quadraticRing d) M a b i j) =
      rawBlock p d.val (coords (M a i)) (coords (M a j)) (coords (M b i)) (coords (M b j)) := by
    change rawSub p (coords (mul d _ _)) (coords (mul d _ _)) = _
    rw [coords_mul, coords_mul]
    rfl
  have addEq (x y : Elt p) : coords (add x y) = rawAdd p (coords x) (coords y) := rfl
  have subEq (x y : Elt p) : coords (sub x y) = rawSub p (coords x) (coords y) := rfl
  have eq : (coords (@smallDet (Elt p) (quadraticRing d) 4 M) != (0, 0)) =
      det4Fast p d.val (fun a b => coords (M a b)) := by
    unfold smallDet det4
    change (coords (sub (add (add (add (mul d _ _) (mul d _ _)) (mul d _ _)) (mul d _ _))
      (add (mul d _ _) (mul d _ _))) != (0, 0)) = _
    simp only [subEq, addEq, coords_mul, block]
    rfl
  intro hz
  rw [← eq, hz] at h
  exact Bool.noConfusion h

/-- Column checks for a size-four row representative, using natural coordinates. -/
def checkFourRow (p d : Nat) (m : Nat → Nat → Nat × Nat) (r : List (Fin 9)) : Bool :=
  (selections 4 (List.finRange 9)).all fun c =>
    det4Fast p d (fun a b => m r[a]!.val c[b]!.val)

def checkShortRows {p : Nat} [NeZero p] (d : Fin p) (A : Fin 9 → Fin 9 → Elt p) : Bool :=
  (orbitRows9.filter (fun r => 1 ≤ r.length ∧ r.length ≤ 3)).all fun r =>
    (selections r.length (List.finRange 9)).all fun c => selectedDet d A r c != zero p

theorem checked_halfKernels {p : Nat} [NeZero p] (d : Fin p) (A : Fin 9 → Fin 9 → Elt p)
    (hinv : ∀ x : Elt p, x ≠ zero p → mul d x (inv d x) = one p)
    (ha : ∀ g i j, A (translate9 g i) (translate9 g j) = A i j)
    (m : Nat → Nat → Nat × Nat) (hm : ∀ i j : Fin 9, m i.val j.val = coords (A i j))
    (hshort : checkShortRows d A = true)
    (hfour : ∀ r ∈ orbitRows9.filter (fun r => r.length == 4), checkFourRow p d.val m r = true) :
    HalfKernels d A ∧ HalfKernels d (fun j i => A i j) := by
  apply orbitRows9_halfKernels d A ha
  intro r hr c hc hlen hn
  have hcols := mem_selections_of_sublist hc
  have hdet : selectedDet d A r c ≠ zero p := by
    by_cases h4 : r.length = 4
    · have hrow := hfour r (List.mem_filter.mpr ⟨hr, by simp [h4]⟩)
      have check := List.all_eq_true.mp hrow c (by simpa only [← h4, hlen] using hcols)
      unfold selectedDet
      rw [h4]
      apply det4Fast_sound
      simpa only [hm] using check
    · have short : 1 ≤ r.length ∧ r.length ≤ 3 := by omega
      have hrow := List.all_eq_true.mp hshort r (List.mem_filter.mpr ⟨hr, decide_eq_true short⟩)
      exact bne_iff_ne.mp (List.all_eq_true.mp hrow c (hlen.symm ▸ hcols))
  exact ⟨smallDet_leftKernel d hinv A r c hn hlen hdet,
    smallDet_rightKernel d hinv A r c hn hlen hdet⟩

end AmeMdsCertify
