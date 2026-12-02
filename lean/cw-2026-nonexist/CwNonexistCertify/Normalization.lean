module

public import CwNonexistCertify.Substitution

@[expose] public section

namespace CwNonexistCertify
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

private def modTotal {n : Nat} [NeZero n] (a : Fin n → Fin n) : Fin n :=
  ((List.finRange n).map a).sum

private theorem sum_perm {n : Nat} [NeZero n] {xs ys : List (Fin n)}
    (h : xs.Perm ys) (f : Fin n → Fin n) : (xs.map f).sum = (ys.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.map_cons, List.sum_cons]; grind
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem modTotal_reindex {n : Nat} [NeZero n] (f g : Fin n → Fin n)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) (a : Fin n → Fin n) :
    modTotal (fun i => a (f i)) = modTotal a := by
  have hn : ((List.finRange n).map f).Nodup := (List.nodup_finRange n).map f
    (by intro x y h e; exact h (by simpa only [hgf] using congrArg g e))
  have hp := (List.perm_ext_iff_of_nodup hn (List.nodup_finRange n)).2 (by
    intro i
    simp only [List.mem_finRange, List.mem_map, true_and, iff_true]
    exact ⟨g i, hfg i⟩)
  simpa [modTotal, List.map_map, Function.comp_def] using sum_perm hp a

private theorem sum_add {n : Nat} [NeZero n] (xs : List (Fin n)) (a b : Fin n → Fin n) :
    (xs.map fun i => a i + b i).sum = (xs.map a).sum + (xs.map b).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, Lean.Grind.AddCommMonoid.zero_add]
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; grind

private theorem sum_scale {n : Nat} [NeZero n] (xs : List (Fin n)) (s : Fin n)
    (a : Fin n → Fin n) :
    (xs.map fun i => s * a i).sum = s * (xs.map a).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, Lean.Grind.Semiring.mul_zero]
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; grind

private theorem sum_cast {n : Nat} [NeZero n] (xs : List (Fin n)) (a : Fin n → Int) :
    ((xs.map a).sum : Fin n) = (xs.map fun i => (a i : Fin n)).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, Lean.Grind.Ring.intCast_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Lean.Grind.Ring.intCast_add, ih]

private theorem translated_CW {n k : Nat} [NeZero n] {a : Fin n → Int}
    (h : IsCW n k a) (w : Fin n) : IsCW n k (fun i => a (i+w)) := by
  refine ⟨h.positive, fun i => h.entries (i+w), ?_, ?_⟩
  · have hn : ((List.finRange n).map (· + w)).Nodup :=
      (List.nodup_finRange n).map (· + w) (by intro x y h e; apply h; grind)
    have hp : ((List.finRange n).map (· + w)).Perm (List.finRange n) :=
      (List.perm_ext_iff_of_nodup hn (List.nodup_finRange n)).2 (by
        intro i
        simp only [List.mem_finRange, List.mem_map, true_and, iff_true]
        exact ⟨i-w, by grind⟩)
    have he := (hp.filter (fun i => a i != 0)).length_eq
    simpa [List.filter_map, List.length_map, Function.comp_def] using he.trans h.weight
  · intro t
    have ht := h.corr t
    change (total fun i => a (i+w) * a ((i+t)+w)) = _
    change (total fun i => a i * a (i+t)) = _ at ht
    rw [← total_reindex (· + w) (· - w) (by intro; grind) (by intro; grind)
      (fun i => a i * a (i+t))] at ht
    have he : ∀ i : Fin n, i + w + t = i + t + w := by intro i; grind
    simpa only [he] using ht

/-- A coprime augmentation removes the affine translation by a cyclic shift. -/
theorem normalize_affine_shift {n s p : Nat} {a : Fin n → Int} (h : IsCW n (s*s) a)
    (hs : Nat.Coprime s n) (hp : Nat.Coprime p n)
    (u : Fin n) [NeZero n] (inv : ∀ i, a ((p : Fin n)*i+u) = a i) :
    ∃ w : Fin n, IsCW n (s*s) (fun i => a (i+w)) ∧ ∀ i, a ((p : Fin n)*i+w) = a (i+w) := by
  obtain ⟨q, hq⟩ := inverse_multiplier hp
  obtain ⟨r, hr⟩ := inverse_multiplier hs
  let aug : Fin n := (total a : Fin n)
  let mom : Fin n := modTotal fun i => i * (a i : Fin n)
  have auginv : ∃ v : Fin n, aug * v = 1 := by
    rcases augmentation_sign h with he | he
    · refine ⟨r, ?_⟩
      simp only [aug, he, Lean.Grind.Ring.intCast_natCast]
      exact hr
    · refine ⟨-r, ?_⟩
      simp only [aug, he, Lean.Grind.Ring.intCast_neg, Lean.Grind.Ring.intCast_natCast]
      grind
  obtain ⟨v, hv⟩ := auginv
  have hm : (p : Fin n)*mom + u*aug = mom := by
    have he := modTotal_reindex (fun i => (p : Fin n)*i+u) (fun i => q*(i-u))
      (by intro i; grind) (by intro i; grind) (fun i => i * (a i : Fin n))
    have he' : modTotal (fun i => ((p : Fin n)*i+u) * (a i : Fin n)) = mom := by
      simpa only [inv, mom] using he
    have he'' : modTotal (fun i => ((p : Fin n)*i+u) * (a i : Fin n)) =
        (p : Fin n)*mom + u*aug := by
      change ((List.finRange n).map _).sum = _
      have hf : (fun i => ((p : Fin n)*i+u) * (a i : Fin n)) =
          (fun i => (p : Fin n)*(i*(a i : Fin n)) + u*(a i : Fin n)) := by
        funext i; grind
      rw [hf, sum_add, sum_scale, sum_scale]
      change (p : Fin n)*mom + u*((List.finRange n).map fun i => (a i : Fin n)).sum = _
      rw [← sum_cast]
      rfl
    rw [he''] at he'
    exact he'
  let w := mom * v
  have hw : (p : Fin n)*w + u = w := by dsimp [w]; grind
  refine ⟨w, translated_CW h w, ?_⟩
  intro i
  have hh := inv (i+w)
  have he : (p : Fin n)*(i+w)+u = (p : Fin n)*i+w := by grind
  simpa only [he] using hh

theorem normalize_affine {n s p : Nat} {a : Fin n → Int} (h : IsCW n (s*s) a)
    (hs : Nat.Coprime s n) (hp : Nat.Coprime p n)
    (u : Fin n) [NeZero n] (inv : ∀ i, a ((p : Fin n)*i+u) = a i) :
    ∃ a' : Fin n → Int, IsCW n (s*s) a' ∧ ∀ i, a' ((p : Fin n)*i) = a' i := by
  obtain ⟨w, hw, fixed⟩ := normalize_affine_shift h hs hp u inv
  exact ⟨fun i => a (i+w), hw, fixed⟩

end CwNonexistCertify
