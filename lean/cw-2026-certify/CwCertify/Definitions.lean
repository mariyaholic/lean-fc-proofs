module

public import Init

@[expose] public section

namespace CwCertify

def entry (pos neg : List Nat) (i : Nat) : Int :=
  (if i ∈ pos then 1 else 0) - (if i ∈ neg then 1 else 0)

def correlation (n : Nat) (pos neg : List Nat) (d : Nat) : Int :=
  ((List.range n).map (fun i => entry pos neg i * entry pos neg ((i + d) % n))).sum

structure Supports (n k : Nat) (pos neg : List Nat) : Prop where
  positive : 0 < n
  pos_lt : ∀ i ∈ pos, i < n
  neg_lt : ∀ i ∈ neg, i < n
  pos_nodup : pos.Nodup
  neg_nodup : neg.Nodup
  disjoint : ∀ i ∈ pos, i ∉ neg
  weight : pos.length + neg.length = k

structure IsCW (n k : Nat) (pos neg : List Nat) : Prop extends Supports n k pos neg where
  corr : ∀ d, d < n → correlation n pos neg d = if d = 0 then (k : Int) else 0

def ProperSupport (n : Nat) (pos neg : List Nat) : Prop :=
  ∀ d, 1 < d → d ∣ n → ∀ r, ¬ (∀ i ∈ pos ++ neg, i % d = r)

def ProperCW (n k : Nat) (pos neg : List Nat) : Prop :=
  IsCW n k pos neg ∧ ProperSupport n pos neg

def ExistsCW (n k : Nat) : Prop := ∃ pos neg, IsCW n k pos neg

def ExistsProperCW (n k : Nat) : Prop := ∃ pos neg, ProperCW n k pos neg

end CwCertify

namespace CwCertify

private theorem perm_sum_int {a b : List Int} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Int.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem map_nodup_on {α β : Type} {l : List α} (f : α → β)
    (h : l.Nodup) (inj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hh := List.nodup_cons.mp h
    change (f a :: l.map f).Nodup
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
      have : b = a := inj b (by simp [hb]) a (by simp) he
      exact hh.1 (this ▸ hb)
    · apply ih hh.2
      intro a ha b hb he
      exact inj a (by simp [ha]) b (by simp [hb]) he

private theorem cyclic_cancel (n s a b : Nat) (hn : 0 < n) (ha : a < n) (hb : b < n)
    (h : (s + a) % n = (s + b) % n) : a = b := by
  have h1 := Nat.mod_add_mod_eq (a := s) (b := a) (c := n)
  have h2 := Nat.mod_add_mod_eq (a := s) (b := b) (c := n)
  have hs := Nat.mod_lt s hn
  simp only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1 h2
  split at h1 <;> split at h2 <;> omega

private theorem cyclic_perm (n s : Nat) (hn : 0 < n) :
    ((List.range n).map (fun a => (s + a) % n)).Perm (List.range n) := by
  apply (List.perm_ext_iff_of_nodup ?_ List.nodup_range).2
  · intro x
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨a, _, rfl⟩
      exact Nat.mod_lt _ hn
    · intro hx
      refine ⟨(n - s % n + x) % n, Nat.mod_lt _ hn, ?_⟩
      rw [Nat.add_mod_mod]
      have hsn := Nat.mod_lt s hn
      have ht : s + (n - s % n + x) = n + x + n * (s / n) := by
        have hd := Nat.mod_add_div s n
        omega
      rw [ht, Nat.add_mul_mod_self_left, Nat.add_mod_left, Nat.mod_eq_of_lt hx]
  · apply map_nodup_on _ List.nodup_range
    intro a ha b hb hab
    exact cyclic_cancel n s a b hn (List.mem_range.mp ha) (List.mem_range.mp hb) hab

theorem cyclic_sum (n s : Nat) (hn : 0 < n) (f : Nat → Int) :
    ((List.range n).map (fun a => f ((s + a) % n))).sum =
      ((List.range n).map f).sum := by
  have h := (cyclic_perm n s hn).map f
  exact perm_sum_int (by simpa [List.map_map, Function.comp_def] using h)

end CwCertify

namespace CwCertify

def matrix (n : Nat) (pos neg : List Nat) (i j : Fin n) : Int :=
  entry pos neg ((j.val + n - i.val) % n)

def rowDot (n : Nat) (pos neg : List Nat) (i j : Fin n) : Int :=
  ((List.finRange n).map (fun col => matrix n pos neg i col * matrix n pos neg j col)).sum

private theorem finRange_values (n : Nat) :
    ((List.finRange n).map Fin.val) = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ_last, List.map_append, List.range_succ]
    simp only [List.map_map, List.map_cons, List.map_nil]
    change ((List.finRange n).map Fin.val) ++ [n] = List.range n ++ [n]
    rw [ih]

private theorem shift_row (n a b t : Nat) (_hn : 0 < n) (_ha : a < n) (hb : b < n)
    (_ht : t < n) :
    (((a + t) % n + n - b) % n) = ((t + (n + a - b) % n) % n) := by
  rw [Nat.add_mod_mod]
  have hle : b ≤ a + n := by omega
  have he : a + t + n - b = t + (n + a - b) := by omega
  have hh : ((a + t) % n + n - b) % n = (a + t + n - b) % n := by
    have hmod := Nat.mod_add_div (a+t) n
    have hb1 : b ≤ (a+t) % n + n := by omega
    have heq : a+t+n-b = ((a+t) % n+n-b) + n*((a+t)/n) := by omega
    rw [heq, Nat.add_mul_mod_self_left]
  rw [hh, he]

private theorem shift_same (n a t : Nat) (hn : 0 < n) (ha : a < n) (ht : t < n) :
    ((a + t) % n + n - a) % n = t := by
  have hh := shift_row n a a t hn ha ha ht
  have he : n + a - a = n := by omega
  simpa [he, Nat.mod_eq_of_lt ht] using hh

theorem rowDot_correlation (n : Nat) (pos neg : List Nat) (i j : Fin n)
    (hn : 0 < n) :
    rowDot n pos neg i j = correlation n pos neg ((n + i.val - j.val) % n) := by
  let f : Nat → Int := fun col => entry pos neg ((col + n - i.val) % n) *
    entry pos neg ((col + n - j.val) % n)
  have hr : rowDot n pos neg i j = ((List.range n).map f).sum := by
    unfold rowDot matrix
    rw [← finRange_values n, List.map_map]
    rfl
  rw [hr, ← cyclic_sum n i.val hn f]
  unfold correlation
  congr 1
  apply List.map_congr_left
  intro t ht
  simp only [List.mem_range] at ht
  dsimp [f]
  rw [shift_same n i.val t hn i.isLt ht, shift_row n i.val j.val t hn i.isLt j.isLt ht]

theorem rowDot_identity (n k : Nat) (pos neg : List Nat) (h : IsCW n k pos neg)
    (i j : Fin n) : rowDot n pos neg i j = if i = j then (k : Int) else 0 := by
  rw [rowDot_correlation n pos neg i j h.positive, h.corr _ (Nat.mod_lt _ h.positive)]
  have hzero : (n + i.val - j.val) % n = 0 ↔ i = j := by
    constructor
    · intro hz
      have ha := i.isLt
      have hb := j.isLt
      have hs : n + i.val - j.val < 2 * n := by omega
      by_cases hc : n + i.val - j.val < n
      · rw [Nat.mod_eq_of_lt hc] at hz
        omega
      · have he : (n + i.val - j.val) % n = (n + i.val - j.val - n) % n :=
          Nat.mod_eq_sub_mod (by omega)
        have hlt : n + i.val - j.val - n < n := by omega
        rw [Nat.mod_eq_of_lt hlt] at he
        apply Fin.ext
        omega
    · intro hij
      subst j
      simp
  simp [hzero]

end CwCertify
