module

public import KissingCodesCertify.Basic

@[expose] public section

namespace KissingCodesCertify

open Lean.Grind Std
attribute [local instance] Lean.Grind.Ring.intCast
attribute [local instance] Lean.Grind.Semiring.natCast

variable {R : Type} [Lean.Grind.CommRing R]

/-- Transfer a sum of products from integers to an ordered-ring realization. -/
theorem dim13_dot_transfer {d : Nat} (x y : Fin d → R) (a b : Fin d → Int)
    (h : ∀ i, x i * y i = ((a i * b i : Int) : R)) :
    dot x y = ((dot a b : Int) : R) := by
  induction d with
  | zero =>
    simp [dot, Lean.Grind.Ring.intCast_zero]
  | succ d ih =>
    change dot (fun i : Fin d => x i.castSucc) (fun i => y i.castSucc) +
      x (Fin.last d) * y (Fin.last d) =
      ((dot (fun i : Fin d => a i.castSucc) (fun i => b i.castSucc) +
        a (Fin.last d) * b (Fin.last d) : Int) : R)
    rw [Lean.Grind.Ring.intCast_add]
    rw [ih _ _ _ _ (fun i => h i.castSucc), h (Fin.last d)]

/-- Coordinate scaling realizes the diagonal quadratic form over any ring containing its roots. -/
def dim13_realize (s t : R) (v : Fin 13 → Int) (k : Fin 13) : R :=
  if k.val < 11 then (v k : R) * s
  else if k.val = 11 then (v k : R) * t
  else (v k : R)

def dim13_weight (v : Fin 13 → Int) (k : Fin 13) : Int :=
  if k.val < 11 then 18 * v k
  else if k.val = 11 then 6 * v k
  else v k

theorem dim13_realize_dot (s t : R) (hs : s*s = 18) (ht : t*t = 6)
    (u v : Fin 13 → Int) :
    dot (dim13_realize s t u) (dim13_realize s t v) =
      ((dot (dim13_weight u) v : Int) : R) := by
  apply dim13_dot_transfer
  intro i
  unfold dim13_realize dim13_weight
  split <;> rename_i h
  · simp only [Lean.Grind.Ring.intCast_mul ]
    have hh := congrArg (fun x : R => ((u i : R) * (v i : R)) * x) hs
    grind
  · split <;> rename_i h'
    · simp only [Lean.Grind.Ring.intCast_mul ]
      have hh := congrArg (fun x : R => ((u i : R) * (v i : R)) * x) ht
      grind
    · simp only [Lean.Grind.Ring.intCast_mul]

/-- A positive diagonal integral certificate gives a Euclidean code over every
    ordered ring containing the required square roots. -/
theorem dim13_weighted_realization [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
    [Lean.Grind.OrderedRing R] (s t : R) (hs : s*s = 18) (ht : t*t = 6)
    {n : Nat} (p : Fin n → Fin 13 → Int)
    (hn : ∀ i, dot (dim13_weight (p i)) (p i) = 288)
    (hd : ∀ i j, i ≠ j →
      dot (dim13_weight (p i)) (p j) + dot (dim13_weight (p i)) (p j) ≤ 288) :
    IsKissingCode 13 (288 : R) n (fun i => dim13_realize s t (p i)) := by
  constructor
  · have h := Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg (R := R) (287 : Int) (by decide)
    have hid : ((287 : Int) : R) = 287 := Lean.Grind.Ring.intCast_ofNat 287
    rw [hid] at h
    grind
  · intro i
    rw [dim13_realize_dot s t hs ht, hn i]
    exact Lean.Grind.Ring.intCast_ofNat 288
  · intro i j hij
    rw [dim13_realize_dot s t hs ht]
    have hh := hd i j hij
    have h := Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg (R := R)
      (288 - (dot (dim13_weight (p i)) (p j) + dot (dim13_weight (p i)) (p j))) (by omega)
    simp only [Lean.Grind.Ring.intCast_sub, Lean.Grind.Ring.intCast_add] at h
    have hid : ((288 : Int) : R) = 288 := Lean.Grind.Ring.intCast_ofNat 288
    rw [hid] at h
    grind

end KissingCodesCertify
