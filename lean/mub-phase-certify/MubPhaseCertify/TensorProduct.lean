module

public import MubPhaseCertify.Basic

@[expose] public section

namespace MubPhaseCertify

def productRows {ι κ : Type} (xs : List ι) (ys : List κ) : List (ι × κ) :=
  xs.flatMap fun x => ys.map (Prod.mk x)

def kronecker {ι κ : Type} (A : Matrix ι) (B : Matrix κ) : Matrix (ι × κ) :=
  fun r k => A r.1 k.1 * B r.2 k.2

theorem product_length {ι κ : Type} (xs : List ι) (ys : List κ) :
    (productRows xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [productRows]
  | cons x xs ih =>
    simp [productRows, List.flatMap_cons, productRows] at ih ⊢
    rw [Nat.add_mul]; omega

theorem product_nodup {ι κ : Type} {xs : List ι} {ys : List κ}
    (hx : xs.Nodup) (hy : ys.Nodup) : (productRows xs ys).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    apply List.pairwise_map.mpr
    exact hy.imp (by intro a b hab he; exact hab (congrArg Prod.snd he))
  · apply hx.imp
    intro x y hxy a ha b hb he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    exact hxy (congrArg Prod.fst he)

theorem sum_append {ι : Type} (xs ys : List ι) (f : ι → Cyc) :
    csum (xs ++ ys) f = csum xs f + csum ys f := by
  induction xs with
  | nil => exact (Cyc.zero_add _).symm
  | cons x xs ih => exact (congrArg (f x + ·) ih).trans (Cyc.add_assoc ..).symm

private theorem sum_row {ι κ : Type} (ys : List κ) (f : ι → Cyc) (g : κ → Cyc) (x : ι) :
    csum (ys.map (Prod.mk x)) (fun r => f r.1 * g r.2) = f x * csum ys g := by
  induction ys with
  | nil => exact (Cyc.mul_zero _).symm
  | cons y ys ih => exact (congrArg (f x * g y + ·) ih).trans (Cyc.mul_add ..).symm

theorem sum_product {ι κ : Type} (xs : List ι) (ys : List κ) (f : ι → Cyc) (g : κ → Cyc) :
    csum (productRows xs ys) (fun r => f r.1 * g r.2) = csum xs f * csum ys g := by
  induction xs with
  | nil => exact (Cyc.zero_mul _).symm
  | cons x xs ih =>
    change csum (ys.map (Prod.mk x) ++ productRows xs ys) _ = (f x + csum xs f) * csum ys g
    rw [sum_append, sum_row, ih, Cyc.add_mul]

theorem mul_interchange (a b c d : Cyc) : (a*b)*(c*d) = (a*c)*(b*d) := by
  rw [Cyc.mul_assoc, ← Cyc.mul_assoc b, Cyc.mul_comm b c, Cyc.mul_assoc c, ← Cyc.mul_assoc]

theorem inner_kronecker {ι κ : Type} (xs : List ι) (ys : List κ)
    (A C : Matrix ι) (B D : Matrix κ) (u v : ι × κ) :
    inner (productRows xs ys) (kronecker A B) (kronecker C D) u v =
      inner xs A C u.1 v.1 * inner ys B D u.2 v.2 := by
  unfold inner kronecker
  apply Eq.trans (b := csum (productRows xs ys) (fun r =>
    (Cyc.conj (A r.1 u.1) * C r.1 v.1) * (Cyc.conj (B r.2 u.2) * D r.2 v.2)))
  · apply csum_congr
    intro r _
    rw [Cyc.conj_mul]
    exact mul_interchange ..
  · exact sum_product xs ys (fun r => Cyc.conj (A r u.1) * C r v.1)
      (fun r => Cyc.conj (B r u.2) * D r v.2)

private theorem embed_mul (x y : Int) : Cyc.ofInt (x*y) = Cyc.ofInt x * Cyc.ofInt y := by
  apply Cyc.ext <;> simp [Cyc.ofInt]

/-- Tensor corresponding bases; the squared norm of a tensor column is the product
of the squared norms of its two factors. -/
theorem tensor_product {ι κ β : Type} [DecidableEq ι] [DecidableEq κ]
    {xs : List ι} {ys : List κ} {d e : Int}
    {A : β → Matrix ι} {B : β → Matrix κ} {s t : β → Int}
    (hA : IsMUB xs d A s) (hB : IsMUB ys e B t) :
    IsMUB (productRows xs ys) (d*e) (fun b => kronecker (A b) (B b)) (fun b => s b * t b) where
  nodup := product_nodup hA.nodup hB.nodup
  complete r := List.mem_flatMap.mpr ⟨r.1, hA.complete _, List.mem_map.mpr ⟨r.2, hB.complete _, rfl⟩⟩
  dimension_eq := by rw [product_length, Int.natCast_mul, ← hA.dimension_eq, ← hB.dimension_eq]
  dimension_pos := Int.mul_pos hA.dimension_pos hB.dimension_pos
  scale_pos b := Int.mul_pos (hA.scale_pos b) (hB.scale_pos b)
  orthogonal b u v := by
    rw [inner_kronecker, hA.orthogonal, hB.orthogonal]
    by_cases h : u.1 = v.1 <;> by_cases i : u.2 = v.2 <;>
      simp_all [Prod.ext_iff, embed_mul, Cyc.mul_zero, Cyc.zero_mul]
  unbiased b c h u v := by
    rw [inner_kronecker, Cyc.normSq_mul, embed_mul d e, mul_interchange,
        hA.unbiased b c h, hB.unbiased b c h, ← embed_mul]
    congr 1
    ac_rfl

end MubPhaseCertify
