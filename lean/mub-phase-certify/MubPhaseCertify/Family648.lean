import MubPhaseCertify.Dim648
import MubPhaseCertify.FastFourier

namespace MubPhaseCertify.Dim648

private abbrev Block := Fin 36
private abbrev Freq := Fin 18
private abbrev Basis := Fin 9
private abbrev Digit := Fin 2 × Fin 3 × Fin 3

private def decode (x : Freq) : Digit :=
  (⟨x.val/9, by omega⟩, ⟨x.val/3%3, by omega⟩, ⟨x.val%3, by omega⟩)

private def encode (x : Digit) : Freq :=
  ⟨9*x.1.val + 3*x.2.1.val + x.2.2.val, by omega⟩

private theorem encode_inj (x y : Digit) (h : encode x = encode y) : x = y := by
  have h' (t : Digit) : decode (encode t) = t := by
    exact (by decide : ∀ i : Fin 2, ∀ j k : Fin 3, decode (encode (i,j,k)) = (i,j,k)) t.1 t.2.1 t.2.2
  exact (h' x).symm.trans ((congrArg decode h).trans (h' y))

private def tag (c : Block) (a : Basis) : Digit :=
  let t := entry c.val a.val
  (⟨(t/2)%2, by omega⟩, ⟨(t/4)%3, by omega⟩, ⟨(t/12)%3, by omega⟩)

private def plus (x y : Digit) : Digit := (x.1+y.1, x.2.1+y.2.1, x.2.2+y.2.2)
private def minus (x y : Digit) : Digit := (x.1-y.1, x.2.1-y.2.1, x.2.2-y.2.2)
private def shifted (c : Block) (a : Basis) (u : Freq) : Freq :=
  encode (plus (tag c a) (decode u))

private theorem shift_eq (c : Block) (a b : Basis) (u v : Freq) :
    shifted c a u = shifted c b v ↔ minus (tag c a) (tag c b) = minus (decode v) (decode u) := by
  have h2 : ∀ x y i j : Fin 2, x+i = y+j ↔ x-y = j-i := by decide
  have h3 : ∀ x y i j : Fin 3, x+i = y+j ↔ x-y = j-i := by decide
  have he (x y : Digit) : encode x = encode y ↔ x = y := ⟨encode_inj x y, congrArg encode⟩
  simp only [shifted, he, plus, minus, Prod.mk.injEq, h2, h3]

private theorem shift_same (c : Block) (a : Basis) (u v : Freq) :
    shifted c a u = shifted c a v ↔ u = v := by
  have h : ∀ (t : Digit) (i j : Freq), plus t (decode i) = plus t (decode j) ↔ i = j := by
    intro t
    exact (by decide +kernel : ∀ z : Fin 2, ∀ x y : Fin 3, ∀ i j : Freq,
      plus (z,x,y) (decode i) = plus (z,x,y) (decode j) ↔ i = j) t.1 t.2.1 t.2.2
  exact ⟨fun he => (h _ _ _).mp (encode_inj _ _ he), fun he => congrArg _ he⟩

private def oddBit (c : Block) (a : Basis) : Bool := entry c.val a.val % 2 == 1
private def signedUnit (odd positive : Bool) : Cyc :=
  if odd then (if positive then Cyc.I else -Cyc.I) else (if positive then 1 else -1)

private def amp (a : Basis) (c j : Block) : Cyc := signedUnit (oddBit c a) (paleyBit c.val j.val)

/-- The Fourier column within each Paley block is translated by the three
character digits of the mask. Its remaining bit selects a quarter turn. -/
def basisMatrix (a : Basis) : Matrix (Fin 36 × Fin 18) := fun r u =>
  amp a r.1 u.1 * fourierMatrix [2,3,3] r.2 (shifted r.1 a u.2)

private def rows := productRows (List.finRange 36) (List.finRange 18)

private theorem gram18 (u v : Freq) :
    inner (List.finRange 18) (fourierMatrix [2,3,3]) (fourierMatrix [2,3,3]) u v =
      if u = v then Cyc.ofInt 18 else 0 :=
  fourier_gram [2,3,3] (by decide) (by decide +kernel) u v

private theorem nested_sum {α β : Type} (xs : List α) (ys : List β) (f : α × β → Cyc) :
    csum (productRows xs ys) f = csum xs (fun x => csum ys (fun y => f (x,y))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change csum (ys.map (Prod.mk x) ++ productRows xs ys) f = _
    rw [sum_append, csum_map, ih, csum_cons]

private def overlap (a b : Basis) (c j k : Block) := Cyc.conj (amp a c j) * amp b c k

private theorem block_inner (a b : Basis) (u v : Block × Freq) :
    inner rows (basisMatrix a) (basisMatrix b) u v =
      csum (List.finRange 36) (fun c =>
        if shifted c a u.2 = shifted c b v.2 then overlap a b c u.1 v.1 else 0) * Cyc.ofInt 18 := by
  unfold inner rows
  rw [nested_sum, ← csum_mul_right]
  apply csum_congr
  intro c _
  let F := fourierMatrix [2,3,3]
  let i := shifted c a u.2
  let j := shifted c b v.2
  calc
    _ = csum (List.finRange 18) (fun t =>
        (Cyc.conj (F t i) * F t j) * overlap a b c u.1 v.1) := by
      apply csum_congr
      intro t _
      unfold basisMatrix
      rw [Cyc.conj_mul, Cyc.mul_mul_mul_comm, Cyc.mul_comm]
      rfl
    _ = _ := by
      rw [csum_mul_right]
      change inner (List.finRange 18) F F i j * _ = (if i = j then _ else _) * _
      rw [gram18]
      by_cases he : i = j <;> simp [he, Cyc.zero_mul, Cyc.mul_comm]

private def sign (v : Bool) : Int := if v then 1 else -1

private theorem paley_sign (r u : Block) : sign (paleyBit r.val u.val) = paleyEntry r.val u.val := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp paley_construction r.val
    (List.mem_range.mpr r.isLt)) u.val (List.mem_range.mpr u.isLt)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h.2 with he|he <;> simp [h.1, he, sign]

private theorem same_amp (a : Basis) (c j k : Block) :
    overlap a a c j k = Cyc.ofInt (paleyEntry c.val j.val * paleyEntry c.val k.val) := by
  have h : ∀ o x y, Cyc.conj (signedUnit o x) * signedUnit o y = Cyc.ofInt (sign x * sign y) := by
    decide
  rw [← paley_sign, ← paley_sign]
  exact h _ _ _

private theorem sum_int {α : Type} (xs : List α) (f : α → Int) (s : Int) :
    Cyc.ofInt (xs.foldl (fun n r => n + f r) s) =
      Cyc.ofInt s + csum xs (fun x => Cyc.ofInt (f x)) := by
  induction xs generalizing s with
  | nil => exact (Cyc.add_zero _).symm
  | cons x xs ih =>
    rw [List.foldl_cons, ih, csum_cons, ← Cyc.add_assoc]
    rfl

private theorem sum_paley (u v : Block) :
    csum (List.finRange 36) (fun c => Cyc.ofInt (paleyEntry c.val u.val * paleyEntry c.val v.val)) =
      (if u = v then Cyc.ofInt 36 else 0) := by
  have hr : (List.finRange 36).map Fin.val = List.range 36 := by
    apply List.ext_getElem <;> simp
  have h := congrArg Cyc.ofInt (paley_column_dot _ _ u.isLt v.isLt)
  simp only [columnDot, ← hr, List.foldl_map, sum_int, show Cyc.ofInt 0 = 0 from rfl,
    Cyc.zero_add, Fin.val_inj] at h
  by_cases he : u = v
  · simpa only [if_pos he] using h
  · simpa only [if_neg he, show Cyc.ofInt 0 = 0 from rfl] using h

private theorem basis_gram (a : Basis) (u v : Block × Freq) :
    inner rows (basisMatrix a) (basisMatrix a) u v = if u = v then Cyc.ofInt 648 else 0 := by
  rw [block_inner]
  simp only [shift_same, same_amp]
  by_cases ht : u.2 = v.2
  · simp only [ht, ↓reduceIte, sum_paley]
    by_cases hc : u.1 = v.1
    · simp [Prod.ext_iff, hc, ht]; rfl
    · simp [Prod.ext_iff, hc, Cyc.zero_mul]
  · simp [ht, csum_all_zero, Prod.ext_iff, Cyc.zero_mul]


private def hits (a b : Basis) (q : Freq) : List Block :=
  (List.finRange 36).filter fun c => encode (minus (tag c a) (tag c b)) == q

private def parity (a b : Basis) (c : Block) := oddBit c a == oddBit c b

private def opposite (a b : Basis) : List Block → Bool
  | [r,s] => parity a b r != parity a b s
  | _ => false

/-- Each difference of Fourier labels selects two blocks. Their quarter-turn
exponents differ in parity, independently of the two Paley column labels. -/
private theorem pairs : ∀ a b : Basis, a < b → ∀ q : Freq, opposite a b (hits a b q) = true := by
  decide +kernel

private theorem sum_filter {α : Type} (xs : List α) (p : α → Bool) (f : α → Cyc) :
    csum xs (fun x => if p x then f x else 0) = csum (xs.filter p) f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases he : p x <;> simp [he, ih, Cyc.zero_add]

private theorem quadrature_blocks (a b : Basis) (r s j k : Block)
    (h : parity a b r ≠ parity a b s) :
    Cyc.normSq ((overlap a b r j k + overlap a b s j k) * Cyc.ofInt 18) = Cyc.ofInt 648 := by
  have hh : ∀ (w x y z e f g h : Bool), (w == x) ≠ (y == z) →
    Cyc.normSq ((Cyc.conj (signedUnit w e) * signedUnit x f +
      Cyc.conj (signedUnit y g) * signedUnit z h) * Cyc.ofInt 18) = Cyc.ofInt 648 := by
    decide +kernel
  exact hh _ _ _ _ _ _ _ _ h

private theorem ordered_cross (a b : Basis) (hab : a < b) (u v : Block × Freq) :
    Cyc.normSq (inner rows (basisMatrix a) (basisMatrix b) u v) = Cyc.ofInt 648 := by
  let q := encode (minus (decode v.2) (decode u.2))
  have he (c : Block) : shifted c a u.2 = shifted c b v.2 ↔
      (encode (minus (tag c a) (tag c b)) == q) = true := by
    rw [shift_eq, beq_iff_eq]
    exact ⟨congrArg encode, encode_inj _ _⟩
  rw [block_inner]
  simp only [he, sum_filter]
  change Cyc.normSq (csum (hits a b q) (fun c => overlap a b c u.1 v.1) * _) = _
  have hp := pairs a b hab q
  cases hs : hits a b q with
  | nil => simp [hs, opposite] at hp
  | cons r rs =>
    cases rs with
    | nil => simp [hs, opposite] at hp
    | cons s tail =>
      cases tail with
      | cons t ts => simp [hs, opposite] at hp
      | nil =>
        simp only [hs, opposite, bne_iff_ne] at hp
        simp only [csum_cons, csum_nil, Cyc.add_zero]
        exact quadrature_blocks a b r s u.1 v.1 hp

/-- The coordinate basis and the nine masked Fourier–Paley matrices in dimension 648. -/
theorem family_isMUB : IsMUB (productRows (List.finRange 36) (List.finRange 18)) 648
    (fun i => Option.elim i identity basisMatrix) (phaseScale 648) := by
  apply adjoin_identity
  · exact product_nodup (List.nodup_finRange _) (List.nodup_finRange _)
  · intro r
    exact List.mem_flatMap.mpr ⟨r.1, List.mem_finRange _, List.mem_map.mpr ⟨r.2, List.mem_finRange _, rfl⟩⟩
  · rw [product_length]; decide
  · decide
  · intro a r u
    have hu : ∀ o p, Cyc.normSq (signedUnit o p) = 1 := by decide
    unfold basisMatrix amp fourierMatrix
    rw [Cyc.normSq_mul, root12_unit, hu, Cyc.one_mul]
  · exact basis_gram
  · intro a b hn u v
    by_cases h : a < b
    · exact ordered_cross a b h u v
    · rw [← Cyc.normSq_conj, inner_conj_swap]
      have hne : a.val ≠ b.val := fun eq => hn (Fin.ext eq)
      exact ordered_cross b a (Nat.lt_of_le_of_ne (Nat.le_of_not_gt h) (Ne.symm hne)) v u

end MubPhaseCertify.Dim648
