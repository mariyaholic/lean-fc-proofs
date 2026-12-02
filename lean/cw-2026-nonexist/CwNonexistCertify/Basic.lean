module

public import Std

@[expose] public section

namespace CwNonexistCertify

def total {n : Nat} (a : Fin n → Int) : Int := ((List.finRange n).map a).sum

def conv {n : Nat} (a b : Fin n → Int) (t : Fin n) : Int :=
  total fun i => a i * b (t - i)

def correlation {n : Nat} (a : Fin n → Int) (t : Fin n) : Int :=
  total fun i => a i * a (i + t)

structure IsCW (n k : Nat) (a : Fin n → Int) : Prop where
  positive : 0 < n
  entries (i : Fin n) : a i = -1 ∨ a i = 0 ∨ a i = 1
  weight : ((List.finRange n).filter (fun i => a i != 0)).length = k
  corr (t : Fin n) : correlation a t = if t.val = 0 then (k : Int) else 0

private theorem sum_reindex {α : Type} {xs ys : List α} (h : xs.Perm ys) (f : α → Int) :
    (xs.map f).sum = (ys.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Int.add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem total_reindex {n : Nat} (f g : Fin n → Fin n)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) (a : Fin n → Int) :
    (total fun i => a (f i)) = total a := by
  have hn : ((List.finRange n).map f).Nodup := (List.nodup_finRange n).map f
    (by intro x y h e; exact h (by simpa only [hgf] using congrArg g e))
  have h := (List.perm_ext_iff_of_nodup hn (List.nodup_finRange n)).2 (by
    intro i
    simp only [List.mem_finRange, List.mem_map, true_and, iff_true]
    exact ⟨g i, hfg i⟩)
  simpa [total, List.map_map, Function.comp_def] using sum_reindex h a

private theorem map_sum_add {α : Type} (xs : List α) (a b : α → Int) :
    (xs.map fun i => a i + b i).sum = (xs.map a).sum + (xs.map b).sum := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]; omega

theorem total_add {n : Nat} (a b : Fin n → Int) :
    (total fun i => a i + b i) = total a + total b := map_sum_add _ _ _

private theorem map_sum_scale {α : Type} (xs : List α) (s : Int) (a : α → Int) :
    (xs.map fun i => s * a i).sum = s * (xs.map a).sum := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih, Int.mul_add]

theorem total_scale {n : Nat} (s : Int) (a : Fin n → Int) :
    (total fun i => s * a i) = s * total a := map_sum_scale _ _ _

private theorem map_sum_zero {α : Type} (xs : List α) :
    (xs.map fun _ => (0:Int)).sum = 0 := by induction xs <;> simp_all

theorem total_zero {n : Nat} : total (n := n) (fun _ => 0) = 0  := map_sum_zero _

private theorem map_sum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    (xs.map fun i => (ys.map (f i)).sum).sum =
      (ys.map fun j => (xs.map fun i => f i j).sum).sum := by
  induction xs with
  | nil => simp [map_sum_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, map_sum_add]

theorem total_swap {n m : Nat} (f : Fin n → Fin m → Int) :
    (total fun i => total (f i)) = (total fun j => total fun i => f i j) := map_sum_swap _ _ _

private theorem sum_single {α : Type} [DecidableEq α] (xs : List α) (hx : xs.Nodup)
    (j : α) (v : Int) :
    (xs.map fun i => if i = j then v else 0).sum = if j ∈ xs then v else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hx
    by_cases h : x = j
    · subst x; simp [ih ht, hn]
    · simp [ih ht, h, Ne.symm h]

theorem total_single {n : Nat} (j : Fin n) (v : Int) :
    (total fun i => if i = j then v else 0) = v := by
  simp [total, sum_single _ (List.nodup_finRange _), List.mem_finRange]

theorem augmentation {n k : Nat} {a : Fin n → Int} (h : IsCW n k a) :
    (total a)^2 = (k : Int) := by
  letI : NeZero n := ⟨Nat.ne_of_gt h.positive⟩
  have shifted (i : Fin n) : (total fun t => a (i+t)) = total a :=
    total_reindex (i + ·) (· - i) (by intro; grind) (by intro; grind) _
  calc
    (total a)^2 = (total fun i => a i * total a) := by
      simpa only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one, Int.mul_comm] using (total_scale (total a) a).symm
    _ = (total fun i => total fun t => a i * a (i+t)) := by simp only [total_scale, shifted]
    _ = total (correlation a) := total_swap _
    _ = (k : Int) := by
      have eqn (i : Fin n) : correlation a i = if i = 0 then (k:Int) else 0 := by
        simpa only [Fin.ext_iff, Fin.val_zero] using h.corr i
      simp only [funext eqn, total_single]

theorem augmentation_sign {n s : Nat} {a : Fin n → Int} (h : IsCW n (s*s) a) :
    total a = (s:Int) ∨ total a = -(s:Int) := by
  have he := augmentation h
  rw [Int.natCast_mul] at he
  have hz : (total a - (s:Int)) * (total a + (s:Int)) = 0 := by grind
  rcases Int.mul_eq_zero.mp hz with h' | h' <;> omega

private theorem count_entries {α : Type} (xs : List α) (a : α → Int)
    (h : ∀ i ∈ xs, a i = -1 ∨ a i = 0 ∨ a i = 1) :
    (xs.map a).sum = ((xs.filter fun i => a i == 1).length : Int) -
      ((xs.filter fun i => a i == -1).length : Int) ∧
    (xs.filter fun i => a i != 0).length =
      (xs.filter fun i => a i == 1).length + (xs.filter fun i => a i == -1).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hs, hw⟩ := ih (fun i hi => h i (by simp [hi]))
    rcases h x (by simp) with hx | hx | hx <;>
      simp [hx] <;> omega

theorem signed_counts {n s : Nat} {a : Fin n → Int} (h : IsCW n (s*s) a) :
    let pos := ((List.finRange n).filter (fun i => a i == 1)).length
    let neg := ((List.finRange n).filter (fun i => a i == -1)).length
    (pos = (s*s+s)/2 ∧ neg = (s*s-s)/2) ∨
    (pos = (s*s-s)/2 ∧ neg = (s*s+s)/2) := by
  dsimp only
  obtain ⟨hs, hw⟩ := count_entries (List.finRange n) a (fun i _ => h.entries i)
  rw [h.weight] at hw
  change total a = _ at hs
  rcases augmentation_sign h with he | he <;> omega

end CwNonexistCertify
