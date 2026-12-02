module

public import MubPhaseCertify.TensorProduct

@[expose] public section

namespace MubPhaseCertify

/-- A lower bound witnessed by k explicitly indexed, integrally scaled bases. -/
def MuAtLeast (d k : Nat) : Prop :=
  ∃ (ι : Type) (_ : DecidableEq ι) (rows : List ι) (A : Fin k → Matrix ι) (s : Fin k → Int),
    IsMUB rows (d : Int) A s

theorem IsMUB.reindex {ι β γ : Type} [DecidableEq ι]
    {rows : List ι} {d : Int} {A : β → Matrix ι} {s : β → Int}
    (h : IsMUB rows d A s) (f : γ → β) (hf : ∀ {a b}, f a = f b → a = b) :
    IsMUB rows d (fun a => A (f a)) (fun a => s (f a)) :=
  ⟨h.nodup, h.complete, h.dimension_eq, h.dimension_pos, fun _ => h.scale_pos _,
    fun _ => h.orthogonal _, fun _ _ hn => h.unbiased _ _ (fun he => hn (hf he))⟩

theorem lower_bound_of_family {ι : Type} [DecidableEq ι] {d m : Nat}
    {rows : List ι} {A : Option (Fin m) → Matrix ι} {s : Option (Fin m) → Int}
    (h : IsMUB rows (d : Int) A s) : MuAtLeast d (m+1) := by
  let f : Fin (m+1) → Option (Fin m) := Fin.cases none some
  refine ⟨ι, inferInstance, rows, _, _, h.reindex f ?_⟩
  intro a b
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;>
    simp [f]

theorem MuAtLeast.weaken {d m k : Nat} (h : MuAtLeast d m) (hle : k ≤ m) : MuAtLeast d k := by
  obtain ⟨ι, inst, rows, A, s, hA⟩ := h
  exact ⟨ι, inst, rows, _, _, hA.reindex (fun i : Fin k => i.castLE hle)
    (fun he => Fin.ext (congrArg (Fin.val (n := m)) he))⟩

/-- Tensor corresponding bases after restricting both families to the smaller size. -/
theorem mub_tensor {d e k l : Nat} (h : MuAtLeast d k) (g : MuAtLeast e l) :
    MuAtLeast (d*e) (min k l) := by
  obtain ⟨ι, _, xs, A, s, hA⟩ := h.weaken (Nat.min_le_left k l)
  obtain ⟨κ, _, ys, B, t, hB⟩ := g.weaken (Nat.min_le_right k l)
  refine ⟨ι × κ, inferInstance, productRows xs ys, fun b => kronecker (A b) (B b), fun b => s b * t b, ?_⟩
  rw [Int.natCast_mul]
  exact tensor_product hA hB

end MubPhaseCertify
