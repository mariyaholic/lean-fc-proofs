module

public import KissingCodesCertify.Basic

@[expose] public section

namespace KissingCodesCertify

/-- Systematic basis of the extended binary Golay code in the archive's coordinate order. -/
def golayBasis (i : Nat) : BitVec 24 := (#[5711,11475,16637,36237,69398,134884,
  264551,525230,1050584,2100145,4195643,8391290] : Array (BitVec 24)).getD i 0

def encode (n : Nat) (k : BitVec 12) : BitVec 24 :=
  match n with
  | 0 => 0
  | m+1 => encode m k ^^^ (if k.getLsbD m then golayBasis m else 0)

def golayWord := encode 12

private theorem encode_xor (n : Nat) (k l : BitVec 12) :
    encode n (k ^^^ l) = encode n k ^^^ encode n l := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    simp only [encode, ih, BitVec.getLsbD_xor]
    cases k.getLsbD n <;> cases l.getLsbD n <;> simp <;>
      apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> simp only [BitVec.getLsbD_xor] <;>
      cases (encode n k).getLsbD i <;> cases (encode n l).getLsbD i <;>
      cases (golayBasis n).getLsbD i <;> rfl

private theorem golay_ones : golayWord 4095 = -1 := by decide +kernel

def isum {d : Nat} (x : Fin d → Int) : Int :=
  match d with
  | 0 => 0
  | n+1 => isum (fun i : Fin n => x i.castSucc) + x (Fin.last n)

private theorem isum_sub {d : Nat} (x y : Fin d → Int) :
    isum (fun i => x i - y i) = isum x - isum y := by
  induction d with
  | zero => rfl
  | succ n ih => simp only [isum, ih]; omega

private theorem isum_add {d : Nat} (x y : Fin d → Int) :
    isum (fun i => x i + y i) = isum x + isum y := by
  induction d with
  | zero => rfl
  | succ n ih => simp only [isum, ih]; omega

private theorem isum_mul {d : Nat} (a : Int) (x : Fin d → Int) :
    isum (fun i => a * x i) = a * isum x := by
  induction d with
  | zero => simp [isum]
  | succ n ih => simp only [isum, ih, Int.mul_add]

private theorem isum_one (d : Nat) : isum (fun _ : Fin d => (1 : Int)) = d := by
  induction d with
  | zero => rfl
  | succ n ih => simp [isum, ih]

private theorem isum_nonneg {d : Nat} (x : Fin d → Int) (h : ∀ i, 0 ≤ x i) : 0 ≤ isum x := by
  induction d with
  | zero => exact Int.le_refl 0
  | succ n ih => exact Int.add_nonneg (ih _ (fun i => h i.castSucc)) (h (Fin.last n))

private theorem isum_mono {d : Nat} {x y : Fin d → Int} (h : ∀ i, x i ≤ y i) : isum x ≤ isum y := by
  have hh := isum_nonneg (fun i => y i - x i) (fun i => by have := h i; omega)
  rw [isum_sub] at hh
  omega

private theorem entry_le_sum {d : Nat} {x : Fin d → Int} (h : ∀ i, 0 ≤ x i) (i : Fin d) :
    x i ≤ isum x := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hh := isum_nonneg (fun j : Fin n => x j.castSucc) (fun j => h j.castSucc)
      change _ ≤ isum _ + _
      omega
    · have hh := ih (fun j => h j.castSucc) j
      have hl := h (Fin.last n)
      change _ ≤ isum _ + _
      omega

private theorem isum_single {d : Nat} (a : Int) (i : Fin d) :
    isum (fun j => if j = i then a else 0) = a := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have ne (j : Fin n) : j.castSucc ≠ Fin.last n := fun h => by
        have := congrArg Fin.val h
        change j.val = n at this
        omega
      have hz := isum_mul (d := n) 0 (fun _ => 0)
      simp [isum, ne, show (isum fun _ : Fin n => (0 : Int)) = 0 by simpa using hz]
    · have ne : Fin.last n ≠ j.castSucc := fun h => by
        have := congrArg Fin.val h
        change n = j.val at this
        omega
      simpa [isum, ne, Fin.ext_iff] using ih j


def digit (k : BitVec 12) (i : Fin 24) : Int := ((golayWord k).getLsbD i.val).toNat

/-- Integer coordinates before the common Leech normalization by √8. -/
def LeechResidue (v : Fin 24 → Int) (p : Bool) (k : BitVec 12) : Prop :=
  (∀ i, v i % 4 = (p.toNat : Int) + 2 * digit k i) ∧ isum v % 8 = 4 * (p.toNat : Int)

def InLeech (v : Fin 24 → Int) : Prop := ∃ p k, LeechResidue v p k

private theorem weight_facts : ∀ k : BitVec 12,
    (isum (digit k) = 0 ∨ 8 ≤ isum (digit k)) ∧ isum (digit k) % 4 = 0 := by
  decide +kernel

private theorem digit_nonneg (k : BitVec 12) (i : Fin 24) : 0 ≤ digit k i := by
  exact Int.natCast_nonneg _

private theorem digit_binary (k : BitVec 12) (i : Fin 24) : digit k i = 0 ∨ digit k i = 1 := by
  unfold digit
  cases (golayWord k).getLsbD i.val <;> decide

/-- Subtracting odd and even cosets may complement the residue word. -/
theorem inLeech_sub {v w : Fin 24 → Int} (hv : InLeech v) (hw : InLeech w) :
    InLeech (fun i => v i - w i) := by
  obtain ⟨p, k, hk, hs⟩ := hv
  obtain ⟨q, l, hl, ht⟩ := hw
  refine ⟨p ^^ q, if !p && q then k ^^^ l ^^^ 4095 else k ^^^ l, ?_, ?_⟩
  · intro i
    have h1 := hk i
    have h2 := hl i
    have hx (a b : BitVec 12) : golayWord (a ^^^ b) = golayWord a ^^^ golayWord b :=
      encode_xor 12 a b
    have hones : ∀ j : Fin 24, (golayWord 4095).getLsbD j.val = true := by decide
    have table : ∀ p q a b : Bool,
        (((p.toNat : Int) + 2*a.toNat) - (q.toNat + 2*b.toNat)) % 4 =
          (p ^^ q).toNat + 2 * ((a ^^ b) ^^ (!p && q)).toNat := by decide
    rw [Int.sub_emod, h1, h2]
    unfold digit
    rw [table]
    split
    next h =>
      rw [hx, hx, BitVec.getLsbD_xor, BitVec.getLsbD_xor, hones, h]
    next h =>
      rw [hx, BitVec.getLsbD_xor, Bool.eq_false_iff.mpr h, Bool.xor_false]
  · rw [isum_sub]
    cases p <;> cases q <;> simp_all <;> omega

private theorem sq_nonneg (x : Int) : 0 ≤ x*x := Int.le_trans (by decide : (0 : Int) ≤ 0 * 0) (by
  by_cases h : 0 ≤ x
  · exact Int.mul_self_le_mul_self (Int.le_refl 0) h
  · simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using
      Int.mul_self_le_mul_self (Int.le_refl 0) (show 0 ≤ -x by omega))
private theorem sq_ge (x a : Int) (ha : 0 ≤ a) (h : x ≥ a ∨ x ≤ -a) : a*a ≤ x*x := by
  obtain h | h := h
  · exact Int.mul_self_le_mul_self ha h
  · have ht : a*a ≤ (-x)*(-x) := Int.mul_self_le_mul_self ha (by omega)
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using ht

private theorem norm_sum {d : Nat} (v : Fin d → Int) : dot v v = isum (fun i => v i * v i) := by
  induction d with
  | zero => rfl
  | succ n ih => simp only [dot, isum, ih]

theorem leech_minimum {v : Fin 24 → Int} (hv : InLeech v) (hne : ∃ i, v i ≠ 0) :
    32 ≤ dot v v := by
  rw [norm_sum]
  obtain ⟨p, k, hk, hs⟩ := hv
  obtain ⟨hw, hm⟩ := weight_facts k
  apply Classical.byContradiction
  intro hsmall
  cases p with
  | false =>
    simp only [Bool.toNat_false, Int.ofNat_zero, Int.zero_add, Int.mul_zero] at hk hs
    have bound (i : Fin 24) : 4 * digit k i ≤ v i * v i := by
      have hh := hk i
      rcases digit_binary k i with hb | hb
      · rw [hb]; exact sq_nonneg _
      · rw [hb] at hh ⊢
        exact sq_ge _ 2 (by decide) (by omega)
    have hsum := isum_mono bound
    rw [isum_mul] at hsum
    have hz : isum (digit k) = 0 := by omega
    have div4 (i : Fin 24) : v i % 4 = 0 := by
      have h := entry_le_sum (digit_nonneg k) i
      have hn := digit_nonneg k i
      have he := hk i
      omega
    obtain ⟨i, hi⟩ := hne
    have h16 := sq_ge (v i) 4 (by decide) (by have := div4 i; omega)
    have lone (j : Fin 24) (hji : j ≠ i) : v j = 0 := by
      apply Classical.byContradiction
      intro h
      have h16' := sq_ge (v j) 4 (by decide) (by have := div4 j; omega)
      have two (t : Fin 24) :
          (if t=i then (16 : Int) else 0) + (if t=j then 16 else 0) ≤ v t * v t := by
        split <;> split <;> first | subst_vars; omega | exact sq_nonneg _
      have ht := isum_mono two
      rw [isum_add, isum_single, isum_single] at ht
      omega
    have heq : v = (fun j => if j=i then v i else 0) := by
      funext j; split <;> simp_all
    have hsum' : isum v = v i := (congrArg isum heq).trans (isum_single _ _)
    have hlarge := sq_ge (v i) 8 (by decide) (by omega)
    have ht := entry_le_sum (fun j => sq_nonneg (v j)) i
    omega
  | true =>
    simp only [Bool.toNat_true, Int.ofNat_one, Int.mul_one] at hk hs
    have base (i : Fin 24) : 1 ≤ v i * v i := by
      have hh := hk i
      have hh' := digit_binary k i
      exact sq_ge _ 1 (by decide) (by omega)
    have one (i : Fin 24) : v i = 1 - 2 * digit k i := by
      have hh := hk i
      apply Classical.byContradiction
      intro h
      have ha := sq_ge (v i) 3 (by decide) (by have := digit_binary k i; omega)
      have bound (j : Fin 24) : (1 : Int) + (if j=i then 8 else 0) ≤ v j * v j := by
        split
        · subst j; exact ha
        · exact base j
      have ht := isum_mono bound
      rw [isum_add, isum_one, isum_single] at ht
      omega
    have hsum' := congrArg isum (funext one)
    rw [isum_sub, isum_one, isum_mul] at hsum'
    omega

theorem leech_shell_separated {v w : Fin 24 → Int} (hv : InLeech v) (hw : InLeech w)
    (hnv : dot v v = 32) (hnw : dot w w = 32) (hne : v ≠ w) : dot v w ≤ 16 := by
  have hh := leech_minimum (inLeech_sub hv hw) (by
    apply Classical.byContradiction; intro h
    exact hne (funext (fun i => by
      have hi : ¬ v i - w i ≠ 0 := fun hn => h ⟨i,hn⟩
      omega)))
  have identity {d : Nat} (x y : Fin d → Int) :
      dot (fun i => x i-y i) (fun i => x i-y i) = dot x x + dot y y - 2 * dot x y := by
    induction d with
    | zero => rfl
    | succ n ih =>
      simp only [dot, ih]
      grind
  rw [identity, hnv, hnw] at hh
  omega

end KissingCodesCertify
