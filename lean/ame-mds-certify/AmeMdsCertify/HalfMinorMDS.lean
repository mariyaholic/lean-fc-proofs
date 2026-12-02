module

public import AmeMdsCertify.MinorMDS

@[expose] public section

namespace AmeMdsCertify

variable {p k : Nat} [NeZero p]

/-- On the selected rows, a linear combination vanishing on the selected
columns has zero coefficients. Transposition gives the right kernel. -/
def LeftKernelOn (d : Fin p) (A : Fin k → Fin k → Elt p)
    (r c : List (Fin k)) : Prop :=
  ∀ u : Fin k → Elt p, (∀ j ∈ c, sumOver r (fun i => mul d (u i) (A i j)) = 0) →
    ∀ i ∈ r, u i = 0

def HalfKernels (d : Fin p) (A : Fin k → Fin k → Elt p) : Prop :=
  ∀ r c : List (Fin k), r.Sublist (List.finRange k) → c.Sublist (List.finRange k) →
    r.length = c.length → 0 < r.length → r.length ≤ k / 2 → LeftKernelOn d A r c

private theorem sparse_zero (d : Fin p) (A : Fin k → Fin k → Elt p)
    (h : HalfKernels d A) (u : Fin k → Elt p) (hhalf : hammingWeight u ≤ k / 2)
    (hbound : hammingWeight u + hammingWeight (encodeMatrix (mul d) A u) ≤ k) :
    u = fun _ => 0 := by
  let r := (List.finRange k).filter fun i => decide (u i ≠ 0)
  let v := encodeMatrix (mul d) A u
  let z := (List.finRange k).filter fun j => decide (v j = 0)
  have hz := weight_partition v
  change k = z.length + hammingWeight v at hz
  change r.length + hammingWeight v ≤ k at hbound
  have hlen : r.length ≤ z.length := by omega
  let c := z.take r.length
  have heq : r.length = c.length := by simp [c, Nat.min_eq_left hlen]
  funext i
  by_cases hi : u i = 0
  · exact hi
  have hm : i ∈ r := List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hi⟩
  apply h r c List.filter_sublist ((List.take_sublist ..).trans List.filter_sublist)
    heq (List.length_pos_of_mem hm) hhalf u _ i hm
  intro j hj
  rw [support_sum, sumOver_eq_encodeMatrix]
  exact of_decide_eq_true (List.mem_filter.mp ((List.take_sublist _ z).subset hj)).2

private theorem conj_conj (x : Elt p) : conj (conj x) = x := by
  apply Prod.ext <;> simp [conj] <;> grind

private theorem weight_conj (u : Fin k → Elt p) :
    hammingWeight (fun i => conj (u i)) = hammingWeight u := by
  have hz (x : Elt p) : conj x = 0 ↔ x = 0 :=
    ⟨fun h => (conj_conj x).symm.trans ((congrArg conj h).trans conj_zero),
     fun h => by rw [h]; exact conj_zero⟩
  simp [hammingWeight, hz]

private theorem weight_neg (u : Fin k → Elt p) :
    hammingWeight (fun i => -u i) = hammingWeight u := by
  have hz (x : Elt p) : -x = 0 ↔ x = 0 := by
    constructor
    · intro h
      have he := add_neg x
      change add x (-x) = 0 at he
      rw [h] at he
      exact (add_zero x).symm.trans he
    · rintro rfl
      change neg (zero p) = zero p
      simp [neg, zero, Fin.neg_def]
  simp [hammingWeight, hz]

/-- Multiplication by the conjugate transpose recovers the negative message. -/
theorem hermitian_recover (d : Fin p) (A : Fin k → Fin k → Elt p)
    (ha : HermitianIdentity d A) (u : Fin k → Elt p) (m : Fin k) :
    hermitianProduct (mul d) conj (encodeMatrix (mul d) A u) (A m) = -u m := by
  rw [inner_sum_left]
  have gram (i : Fin k) : hermitianProduct (mul d) conj (A i) (A m) =
      if i = m then neg (one p) else zero p :=
    (parityGram_eq_hermitianEntry d A i m).trans (ha i m)
  have hn (x : Elt p) : mul d x (neg (one p)) = -x := by
    apply (elt_add_eq_zero_iff ..).mp
    change add x (mul d x (neg (one p))) = 0
    conv => lhs; arg 1; rw [← mul_one d x]
    rw [← mul_add, add_neg]
    exact field_mul_zero ..
  have hz (x : Elt p) : mul d x (zero p) = 0 := field_mul_zero ..
  simp only [gram, apply_ite, hn, hz]
  exact fieldSum_delta (fun i => -u i) m

/-- Either the message or its conjugated parity block has at most half
the coordinates. Each then meets a square minor on vanishing coordinates. -/
theorem halfSize_mds (d : Fin p) (A : Fin k → Fin k → Elt p)
    (ha : HermitianIdentity d A) (left : HalfKernels d A)
    (right : HalfKernels d (fun j i => A i j)) :
    IsMDS (encodeMatrix (mul d) (systematic A)) := by
  intro u hu
  let w := encodeMatrix (mul d) (systematic A) u
  let v := encodeMatrix (mul d) A u
  have hl : (fun i => w (Fin.castAdd k i)) = u := funext (encode_systematic_left d A u)
  have hr : (fun i => w (Fin.natAdd k i)) = v := by
    funext i
    simp only [w, v, encodeMatrix, systematic, Fin.addCases_right]
  have hw := weight_split w
  rw [hl, hr] at hw
  change k+k-k+1 ≤ hammingWeight w
  apply Classical.byContradiction
  intro hsmall
  apply hu
  by_cases hs : hammingWeight u ≤ k / 2
  · exact sparse_zero d A left u hs (by change hammingWeight u + hammingWeight v ≤ k; omega)
  let t := fun j => conj (v j)
  have recov : encodeMatrix (mul d) (fun j i => A i j) t = fun i => conj (-u i) := by
    funext m
    have he := congrArg conj (hermitian_recover d A ha u m)
    simpa only [hermitianProduct, conj_sum, conj_mul, conj_conj, encodeMatrix, t, v,
      fieldSum] using he
  have ht : t = (fun _ => 0) := by
    apply sparse_zero d _ right
    · rw [show hammingWeight t = hammingWeight v from weight_conj v]
      omega
    · rw [recov, weight_conj (fun i => -u i), weight_neg, show hammingWeight t = hammingWeight v from weight_conj v]
      omega
  rw [ht, encode_zero] at recov
  have he := congrArg hammingWeight recov
  rw [weight_conj, weight_neg] at he
  have hz : hammingWeight (fun _ : Fin k => (0 : Elt p)) = 0 := by simp [hammingWeight]
  omega

end AmeMdsCertify
