import AmeMdsCertify.Concrete

namespace AmeMdsCertify

/-- Hamming weight counts the nonzero coordinates of a finite word. -/
def hammingWeight {F : Type} [Zero F] [DecidableEq F] {n : Nat}
    (v : Fin n → F) : Nat :=
  ((List.finRange n).filter (fun j => decide (v j ≠ 0))).length

/-- A set of `k` coordinates, enumerated without repetitions. -/
def CoordinateSelection (k n : Nat) := {s : Fin k → Fin n // Function.Injective s}

/-- Every choice of `k` coordinates determines the message. -/
def InformationSets {F : Type} {k n : Nat} (encode : (Fin k → F) → Fin n → F) : Prop :=
  ∀ s : CoordinateSelection k n, Function.Injective (fun u i => encode u (s.val i))

/-- A code has the Singleton-bound minimum Hamming weight. -/
def IsMDS {F : Type} [Zero F] [DecidableEq F] {k n : Nat}
    (encode : (Fin k → F) → Fin n → F) : Prop :=
  ∀ u, u ≠ (fun _ => 0) → n - k + 1 ≤ hammingWeight (encode u)

/-- If fewer than `k` coordinates can vanish, the weight reaches the Singleton bound. -/
theorem weight_of_no_k_zero {F : Type} [Zero F] [DecidableEq F] {k n : Nat}
    (hkn : k ≤ n) (v : Fin n → F)
    (h : ∀ s : CoordinateSelection k n, ¬ ∀ i, v (s.val i) = 0) :
    n - k + 1 ≤ hammingWeight v := by
  let zs := (List.finRange n).filter (fun j => decide (v j = 0))
  have hn : zs.Nodup := List.Sublist.nodup List.filter_sublist (List.nodup_finRange n)
  have hz : zs.length < k := by
    by_cases hsmall : zs.length < k
    · exact hsmall
    · have hnot : ¬ zs.length < k := hsmall
      have hlen : k ≤ zs.length := by omega
      let s : Fin k → Fin n := fun i => zs[i.val]'(by omega)
      have hs : Function.Injective s := by
        intro i j hij
        apply Fin.ext
        by_cases heq : i.val = j.val
        · exact heq
        · exfalso
          have hp := List.pairwise_iff_getElem.mp hn
          rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
          · exact hp i.val j.val (by omega) (by omega) hlt hij
          · exact hp j.val i.val (by omega) (by omega) hgt hij.symm
      have hzero : ∀ i, v (s i) = 0 := by
        intro i
        have hm : s i ∈ zs := List.getElem_mem (by omega)
        exact of_decide_eq_true ((List.mem_filter.mp hm).2)
      exact False.elim (h ⟨s, hs⟩ hzero)
  have hcount := List.length_eq_countP_add_countP (fun j : Fin n => decide (v j = 0)) (l := List.finRange n)
  simp only [List.length_finRange, List.countP_eq_length_filter] at hcount
  have hcomp : (List.filter (fun a : Fin n => decide (¬(decide (v a = 0) = true))) (List.finRange n)).length = hammingWeight v := by
    unfold hammingWeight
    congr 2
    funext a
    by_cases hv : v a = 0 <;> simp [hv]
  rw [hcomp] at hcount
  change n = zs.length + hammingWeight v at hcount
  omega

/-- Information sets force every nonzero message to meet the MDS weight bound. -/
theorem informationSets_implies_mds {F : Type} [Zero F] [DecidableEq F]
    {k n : Nat} (hkn : k ≤ n) (encode : (Fin k → F) → Fin n → F)
    (hzero : ∀ j, encode (fun _ => 0) j = 0)
    (hinf : InformationSets encode) : IsMDS encode := by
  intro u hu
  apply weight_of_no_k_zero hkn
  intro s hz
  apply hu
  apply hinf s
  funext i
  change encode u (s.val i) = encode (fun _ => 0) (s.val i)
  rw [hz i, hzero]


/-- A matrix generates each coordinate as the sum of message-weighted rows. -/
def encodeMatrix {F : Type} [Zero F] [Add F] {k n : Nat}
    (mul : F → F → F) (G : Fin k → Fin n → F)
    (u : Fin k → F) (j : Fin n) : F :=
  (List.ofFn fun i => mul (u i) (G i j)).sum

/-- Every square column restriction has trivial left kernel. -/
def RestrictedFullRowRank {F : Type} [Zero F] {k n : Nat}
    (encode : (Fin k → F) → Fin n → F) : Prop :=
  ∀ s : CoordinateSelection k n, ∀ u,
    (∀ i, encode u (s.val i) = 0) → u = (fun _ => 0)

/-- Trivial kernels yield information sets when differences of equally encoded
    messages encode to zero, and a zero difference identifies the messages. -/
theorem restrictedFullRowRank_implies_informationSets
    {F : Type} [Zero F] {k n : Nat}
    (encode : (Fin k → F) → Fin n → F)
    (difference : (Fin k → F) → (Fin k → F) → Fin k → F)
    (hlinear : ∀ u v j, encode u j = encode v j → encode (difference u v) j = 0)
    (hdiff : ∀ u v, difference u v = (fun _ => 0) → u = v)
    (hrank : RestrictedFullRowRank encode) : InformationSets encode := by
  intro s u v huv
  apply hdiff u v
  apply hrank s
  intro i
  apply hlinear
  exact congrFun huv i

/-- Full row rank of all square column restrictions gives the MDS bound. -/
theorem restrictedFullRowRank_implies_mds
    {F : Type} [Zero F] [DecidableEq F] {k n : Nat} (hkn : k ≤ n)
    (encode : (Fin k → F) → Fin n → F)
    (difference : (Fin k → F) → (Fin k → F) → Fin k → F)
    (hzero : ∀ j, encode (fun _ => 0) j = 0)
    (hlinear : ∀ u v j, encode u j = encode v j → encode (difference u v) j = 0)
    (hdiff : ∀ u v, difference u v = (fun _ => 0) → u = v)
    (hrank : RestrictedFullRowRank encode) : IsMDS encode :=
  informationSets_implies_mds hkn encode hzero
    (restrictedFullRowRank_implies_informationSets encode difference hlinear hdiff hrank)

/-- The generator `[I | A]`, with rows indexed by message coordinates. -/
def systematic {F : Type} [Zero F] [One F] {k : Nat}
    (A : Fin k → Fin k → F) (i : Fin k) : Fin (k + k) → F :=
  Fin.addCases (fun j => if i = j then 1 else 0) (A i)

/-- Hermitian product of two finite vectors. -/
def hermitianProduct {F : Type} [Zero F] [Add F] {n : Nat}
    (mul : F → F → F) (star : F → F) (u v : Fin n → F) : F :=
  (List.ofFn fun j => mul (u j) (star (v j))).sum

/-- The parity-block Gram matrix is `A A†`. -/
def parityGram {F : Type} [Zero F] [Add F] {k : Nat}
    (mul : F → F → F) (star : F → F) (A : Fin k → Fin k → F)
    (i j : Fin k) : F := hermitianProduct mul star (A i) (A j)


/-- The abstract parity Gram agrees with the concrete field computation. -/
theorem parityGram_eq_hermitianEntry {p k : Nat} [NeZero p] (d : Fin p)
    (A : Fin k → Fin k → Elt p) (i j : Fin k) :
    parityGram (mul d) conj A i j = hermitianEntry d A i j := by
  unfold parityGram hermitianProduct hermitianEntry
  rw [List.sum_eq_foldl]
  change (List.ofFn (fun x => mul d (A i x) (conj (A j x)))).foldl add (zero p) = _
  have hh : (List.finRange k).map (fun x => mul d (A i x) (conj (A j x))) =
      List.ofFn (fun x => mul d (A i x) (conj (A j x))) := by
    simp [List.finRange, List.map_ofFn, Function.comp_def]
  rw [← hh, List.foldl_map]

/-- Cancellation for the coordinate representation of the extension field. -/
theorem elt_add_eq_zero_iff {p : Nat} [NeZero p] (x y : Elt p) :
    x + y = 0 ↔ y = -x := by
  constructor
  · intro h
    change add x y = zero p at h
    change y = neg x
    calc
      y = add (zero p) y := by rw [add_comm, add_zero]
      _ = add (add (neg x) x) y := by rw [add_comm (neg x) x, add_neg]
      _ = add (neg x) (add x y) := add_assoc _ _ _
      _ = neg x := by rw [h, add_zero]
  · intro h
    change y = neg x at h
    change add x y = zero p
    rw [h, add_neg]

/-- Splitting the systematic generator into blocks splits its Gram matrix. -/
theorem systematic_gram_split {F : Type} [Zero F] [One F] [Add F]
    [Std.LawfulLeftIdentity (α := F) (· + ·) 0]
    [Std.Associative (α := F) (· + ·)] {k : Nat}
    (mul : F → F → F) (star : F → F) (A : Fin k → Fin k → F)
    (i j : Fin k) :
    hermitianProduct mul star (systematic A i) (systematic A j) =
      hermitianProduct mul star (fun x => if i = x then 1 else 0)
        (fun x => if j = x then 1 else 0) + parityGram mul star A i j := by
  unfold parityGram hermitianProduct
  rw [List.ofFn_add, List.sum_append]
  have hc : ∀ x : Fin k, Fin.castLE (Nat.le_add_right k k) x = Fin.castAdd k x := by
    intro x
    rfl
  simp only [hc, systematic, Fin.addCases_left, Fin.addCases_right]

/-- Once the identity block has its usual Gram matrix, orthogonal rows are
    equivalent to `A A† = -I`. -/
theorem systematic_orthogonal_iff {F : Type} [Zero F] [One F] [Add F] [Neg F]
    [Std.LawfulLeftIdentity (α := F) (· + ·) 0]
    [Std.Associative (α := F) (· + ·)] {k : Nat}
    (mul : F → F → F) (star : F → F) (A : Fin k → Fin k → F)
    (hid : ∀ i j : Fin k,
      hermitianProduct mul star (fun x => if i = x then 1 else 0)
        (fun x => if j = x then 1 else 0) = if i = j then 1 else 0)
    (hcancel : ∀ x y : F, x + y = 0 ↔ y = -x) :
    (∀ i j, hermitianProduct mul star (systematic A i) (systematic A j) = 0) ↔
      (∀ i j, parityGram mul star A i j = -(if i = j then 1 else 0)) := by
  constructor <;> intro h i j
  · have hh := h i j
    rw [systematic_gram_split, hid, hcancel] at hh
    exact hh
  · rw [systematic_gram_split, hid, hcancel]
    exact h i j


/-- In the extension-field representation, the Hermitian identity is exactly
    orthogonality of the systematic generator's rows. -/
theorem systematicField_orthogonal_iff {p k : Nat} [NeZero p] (d : Fin p)
    (A : Fin k → Fin k → Elt p)
    (hid : ∀ i j : Fin k,
      hermitianProduct (mul d) conj (fun x => if i = x then 1 else 0)
        (fun x => if j = x then 1 else 0) = if i = j then 1 else 0) :
    (∀ i j, hermitianProduct (mul d) conj (systematic A i) (systematic A j) = 0) ↔
      HermitianIdentity d A := by
  rw [systematic_orthogonal_iff (mul d) conj A hid elt_add_eq_zero_iff]
  unfold HermitianIdentity
  have hn : -(0 : Elt p) = zero p := by
    change neg (zero p) = zero p
    simp [neg, zero, Fin.neg_def]
  simp only [parityGram_eq_hermitianEntry, apply_ite, hn]
  rfl

/-- Identity-block Gram evaluations for the three certificate dimensions. -/
theorem identityGram5 : ∀ i j : Fin 6,
    hermitianProduct (mul (3 : Fin 5)) conj (fun x => if i = x then 1 else 0)
      (fun x => if j = x then 1 else 0) = if i = j then 1 else 0 := by
  decide +kernel

theorem identityGram11 : ∀ i j : Fin 9,
    hermitianProduct (mul (10 : Fin 11)) conj (fun x => if i = x then 1 else 0)
      (fun x => if j = x then 1 else 0) = if i = j then 1 else 0 := by
  decide +kernel

theorem identityGram13 : ∀ i j : Fin 9,
    hermitianProduct (mul (6 : Fin 13)) conj (fun x => if i = x then 1 else 0)
      (fun x => if j = x then 1 else 0) = if i = j then 1 else 0 := by
  decide +kernel

end AmeMdsCertify
