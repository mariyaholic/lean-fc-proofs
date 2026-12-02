module

public import AmeMdsCertify.MinorMDS

@[expose] public section

namespace AmeMdsCertify

variable {p k : Nat} [NeZero p] [NeZero k]

private theorem normalizeAdjugate {n : Nat} (d : Fin p) (det : Elt p)
    (hinv : mul d det (inv d det) = one p) (M adj : Fin n → Fin n → Elt p)
    (hprod : ∀ i t, sumOver (List.finRange n) (fun j => mul d (M i j) (adj j t)) =
      if i = t then det else zero p) :
    inverseCheck d M (fun j t => mul d (adj j t) (inv d det)) = true := by
  apply List.all_eq_true.mpr
  intro i _
  apply List.all_eq_true.mpr
  intro t _
  apply decide_eq_true
  calc
    _ = mul d (sumOver (List.finRange n) (fun j => mul d (M i j) (adj j t))) (inv d det) := by
      rw [sumOver_mul_right]
      exact sumOver_congr _ _ _ (fun j _ => (mul_assoc d _ _ _).symm)
    _ = _ := by rw [hprod]; split <;> first | exact hinv | exact field_zero_mul ..

/-- Check the product with the cofactor transpose against the determinant times the identity. -/
def adjugateCheck (d : Fin p) (A : Fin k → Fin k → Elt p) (r c : List (Fin k)) : Bool :=
  let n := r.length
  let det := minorDet d A r c
  let adj := Array.ofFn fun j : Fin n => Array.ofFn fun i : Fin n =>
    let x := minorDet d A (r.eraseIdx i.val) (c.eraseIdx j.val)
    if (i.val + j.val) % 2 = 0 then x else neg x
  (List.finRange n).all fun i => (List.finRange n).all fun t =>
    decide (sumOver (List.finRange n) (fun j => mul d (A r[i.val]! c[j.val]!) (adj[j.val]![t.val]!)) =
      if i = t then det else zero p)

theorem adjugateCheck_sound (d : Fin p)
    (hinv : ∀ x : Elt p, x ≠ zero p → mul d x (inv d x) = one p)
    (A : Fin k → Fin k → Elt p) (r c : List (Fin k)) (hlen : r.length = c.length)
    (hdet : minorDet d A r c ≠ zero p) (hcheck : adjugateCheck d A r c = true)
    (u : Fin k → Elt p) (hk : ∀ j ∈ c, sumOver r (fun i => mul d (u i) (A i j)) = 0) :
    ∀ i ∈ r, u i = 0 := by
  let n := r.length
  let det := minorDet d A r c
  let M := fun i j : Fin n => A r[i.val]! c[j.val]!
  let adj := Array.ofFn fun j : Fin n => Array.ofFn fun i : Fin n =>
    let x := minorDet d A (r.eraseIdx i.val) (c.eraseIdx j.val)
    if (i.val + j.val) % 2 = 0 then x else neg x
  let W := fun j t : Fin n => adj[j.val]![t.val]!
  have check := normalizeAdjugate d det (hinv _ hdet) M W (fun i t =>
    of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp hcheck i (List.mem_finRange i)) t (List.mem_finRange t)))
  intro i hi
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hi
  have h := inverseCheck_sound d M _ check (fun i => u r[i.val]!) (fun j => ?_) ⟨a, ha⟩
  · change u r[a] = zero p
    rwa [getElem!_pos r a ha] at h
  · have hj : c[j.val]! ∈ c := by
      rw [getElem!_pos c j.val (hlen ▸ j.isLt)]
      exact List.getElem_mem _
    refine Eq.trans ?_ (hk _ hj)
    unfold sumOver
    congr 1
    apply List.ext_getElem (by simp [n])
    intros
    simp [M, getElem!_pos, n]

end AmeMdsCertify
