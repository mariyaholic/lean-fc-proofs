module

public import KissingCodesCertify.Basic

@[expose] public section

namespace KissingCodesCertify

/-- Gram data for a scaled Leech lift. Base and auxiliary inner products use
    squared norm 4; assembled vectors use squared norm 12. -/
structure LiftData (α : Type) [Zero α] [Add α] [Mul α] [LE α] [LT α]
    (d n m : Nat) where
  embed : Int → α
  positive : 0 < embed 12
  double_bound : ∀ t : Int, t ≤ 6 → embed t + embed t ≤ embed 12
  points : Fin n → Fin d → α
  lifted : Fin n → Bool
  base : Fin n → Fin m
  group : Fin n → Nat
  baseGram : Fin m → Fin m → Int
  fiberGram : Fin n → Fin n → Int
  base_norm : ∀ x, baseGram x x = 4
  base_distinct : ∀ x y, x ≠ y → baseGram x y ≤ 2
  fiber_bound : ∀ i j, fiberGram i j ≤ 4
  same_group_base : ∀ i j, lifted i = true → lifted j = true →
    group i = group j → base i ≠ base j → baseGram (base i) (base j) ≤ 1
  same_base_fiber : ∀ i j, i ≠ j → lifted i = true → lifted j = true →
    base i = base j → fiberGram i j ≤ -2
  different_group_fiber : ∀ i j, lifted i = true → lifted j = true →
    group i ≠ group j → fiberGram i j ≤ 2
  retained_injective : ∀ i j, lifted i = false → lifted j = false →
    base i = base j → i = j
  same_base_group : ∀ i j, lifted i = true → lifted j = true →
    base i = base j → group i = group j
  retained_dot : ∀ i j, lifted i = false → lifted j = false →
    dot (points i) (points j) = embed (3 * baseGram (base i) (base j))
  lifted_dot : ∀ i j, lifted i = true → lifted j = true →
    dot (points i) (points j) = embed (2 * baseGram (base i) (base j) + fiberGram i j)
  fiber_norm : ∀ i, lifted i = true → fiberGram i i = 4
  mixed_bound : ∀ i j, lifted i ≠ lifted j → dot (points i) (points j) + dot (points i) (points j) ≤ embed 12

/-- The weighted inner-product inequalities certify every separation case in
    the lifting construction. The placement equations explicitly expose the
    required coordinate scaling. -/
theorem leech_lift {α : Type} [Zero α] [Add α] [Mul α] [LE α] [LT α]
    {d n m : Nat} (a : LiftData α d n m) :
    IsKissingCode d (a.embed 12) n a.points := by
  refine ⟨a.positive, ?_, ?_⟩
  · intro i
    cases h : a.lifted i with
    | false => rw [a.retained_dot i i h h, a.base_norm]; rfl
    | true => rw [a.lifted_dot i i h h, a.base_norm, a.fiber_norm i h]; rfl
  · intro i j hij
    cases hi : a.lifted i with
    | false =>
      cases hj : a.lifted j with
      | false =>
          have hb : a.base i ≠ a.base j := by
            intro he
            exact hij (a.retained_injective i j hi hj he)
          rw [a.retained_dot i j hi hj]
          apply a.double_bound
          have h := a.base_distinct (a.base i) (a.base j) hb
          omega
      | true => exact a.mixed_bound i j (by simp [hi, hj])
    | true =>
      cases hj : a.lifted j with
      | false => exact a.mixed_bound i j (by simp [hi, hj])
      | true =>
          rw [a.lifted_dot i j hi hj]
          apply a.double_bound
          by_cases hb : a.base i = a.base j
          · have hf := a.same_base_fiber i j hij hi hj hb
            rw [hb, a.base_norm]
            omega
          · by_cases hg : a.group i = a.group j
            · have hs := a.same_group_base i j hi hj hg hb
              have hf := a.fiber_bound i j
              omega
            · have hs := a.base_distinct (a.base i) (a.base j) hb
              have hf := a.different_group_fiber i j hi hj hg
              omega

end KissingCodesCertify

namespace KissingCodesCertify

/-- Join indexed coordinate families; the resulting index has exactly n + m points. -/
def joinPoints {α : Type} {d n m : Nat}
    (a : Fin n → Fin d → α) (b : Fin m → Fin d → α) :
    Fin (n + m) → Fin d → α := Fin.addCases a b

/-- Two codes with bounded cross inner products form a code of the summed size. -/
theorem join_codes {α : Type} [Zero α] [Add α] [Mul α] [LE α] [LT α]
    {d n m : Nat} {R : α} {a : Fin n → Fin d → α} {b : Fin m → Fin d → α}
    (ha : IsKissingCode d R n a) (hb : IsKissingCode d R m b)
    (hab : ∀ i j, dot (a i) (b j) + dot (a i) (b j) ≤ R)
    (hba : ∀ i j, dot (b j) (a i) + dot (b j) (a i) ≤ R) :
    IsKissingCode d R (n + m) (joinPoints a b) := by
  refine ⟨ha.positive, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i => simpa [joinPoints] using ha.norm i
    | right i => simpa [joinPoints] using hb.norm i
  · intro i j hne
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [joinPoints, Fin.addCases_left]
        apply ha.separated i j
        intro h
        apply hne
        cases h
        rfl
      | right j => simpa [joinPoints] using hab i j
    | right i =>
      induction j using Fin.addCases with
      | left j => simpa [joinPoints] using hba j i
      | right j =>
        simp only [joinPoints, Fin.addCases_right]
        apply hb.separated i j
        intro h
        apply hne
        cases h
        rfl

/-- Coordinate concatenation for a scaled base vector and an auxiliary vector. -/
def scaledBlocks {α : Type} [Mul α] {d e : Nat} (s t : α)
    (x : Fin d → α) (y : Fin e → α) : Fin (d + e) → α :=
  Fin.addCases (fun i => s * x i) (fun j => t * y j)

end KissingCodesCertify
