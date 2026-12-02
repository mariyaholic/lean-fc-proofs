module

public import MubPhaseCertify.Basic
public import MubPhaseCertify.Fourier

@[expose] public section

namespace MubPhaseCertify

private def residue (x : Int) : Fin 12 := ⟨(x % 12).toNat, by omega⟩

private theorem root_congr {x y : Int} (h : x % 12 = y % 12) : root12 x = root12 y := by
  unfold root12
  rw [h]

private theorem residue_eq (x : Int) : ((residue x).val : Int) = x % 12 := by
  change ((x % 12).toNat : Int) = _
  omega

theorem root12_add (x y : Int) : root12 x * root12 y = root12 (x+y) := by
  have h : ∀ a b : Fin 12, root12 (a.val : Int) * root12 b.val = root12 (a.val + (b.val : Int)) := by decide +kernel
  have step := h (residue x) (residue y)
  rw [residue_eq, residue_eq] at step
  rw [← root_congr (Int.emod_emod x 12), ← root_congr (Int.emod_emod y 12)]
  exact step.trans (root_congr (Int.add_emod x y 12).symm)

theorem root12_conj (x : Int) : Cyc.conj (root12 x) = root12 (-x) := by
  have h : ∀ a : Fin 12, Cyc.conj (root12 a.val) = root12 (-(a.val : Int)) := by decide +kernel
  have step := h (residue x)
  rw [residue_eq] at step
  calc
    _ = Cyc.conj (root12 (x%12)) := congrArg Cyc.conj (root_congr (Int.emod_emod x 12).symm)
    _ = _ := step.trans (root_congr (by omega))

theorem root12_unit (x : Int) : Cyc.normSq (root12 x) = 1 := by
  rw [Cyc.normSq, root12_conj, root12_add, show -x + x = 0 by omega]
  rfl

abbrev volume (factors : List Nat) := factors.foldl (· * ·) 1

theorem volume_cons (n : Nat) (ns : List Nat) : volume (n::ns) = n * volume ns := by
  change ns.foldl (· * ·) (1*n) = _
  rw [Nat.one_mul, ← Nat.mul_one n, List.foldl_assoc, Nat.mul_one]

/-- Characters only depend on the residue of the flattened column index. -/
theorem character_period (ns : List Nat) (r k : Nat) :
    character ns r (k % volume ns) = character ns r k := by
  induction ns generalizing k with
  | nil => rfl
  | cons n ns ih =>
    simp only [character, volume_cons]
    change (↑(12/n) * ↑((r / volume ns)%n) * (↑((k % (n*volume ns) / volume ns)%n) : Int) +
      character ns r (k % (n * volume ns))) = _
    have h (x : Nat) : character ns r (x % volume ns) = character ns r x := by
      exact ih x
    rw [Nat.mul_comm n, Nat.mod_mul_right_div_self, Nat.mod_mod,
      ← h (k % (volume ns*n)), Nat.mod_mul_right_mod, h]

theorem character_row_period (ns : List Nat) (r k : Nat) :
    character ns (r % volume ns) k = character ns r k := by
  induction ns generalizing r with
  | nil => rfl
  | cons n ns ih =>
    simp only [character, volume_cons]
    change (↑(12/n) * ↑((r % (n*volume ns) / volume ns)%n) * _ +
      character ns (r % (n*volume ns)) k) = _
    rw [Nat.mul_comm n, Nat.mod_mul_right_div_self, Nat.mod_mod,
      ← ih (r % (volume ns*n)), Nat.mod_mul_right_mod, ih]

private def goodRadix (n : Nat) := n = 2 ∨ n = 3 ∨ n = 6

private theorem digit_difference (n : Nat) (hn : goodRadix n) :
    ∀ i j x : Fin n, let b := (j.val + n - i.val) % n
      (b = 0 ↔ i = j) ∧
      ((↑(12/n) * ↑x.val * ↑b : Int) % 12 =
       (↑(12/n) * ↑x.val * ↑j.val - ↑(12/n) * ↑x.val * ↑i.val : Int) % 12) := by
  rcases hn with h|h|h <;> subst n <;> decide +kernel

/-- Subtracting two column labels coordinatewise selects one Fourier frequency. -/
theorem column_difference (fs : List Nat) (hf : ∀ n ∈ fs, n = 2 ∨ n = 3 ∨ n = 6)
    (j k : Fin (volume fs)) : ∃ l : Fin (volume fs), (l.val = 0 ↔ j = k) ∧
      ∀ r, character fs r l.val % 12 = (character fs r k.val - character fs r j.val) % 12 := by
  induction fs with
  | nil =>
    refine ⟨⟨0, by decide⟩, ?_, fun _ => rfl⟩
    have hj : j.val < 1 := j.isLt
    have hk : k.val < 1 := k.isLt
    exact ⟨fun _ => Fin.ext (by omega), fun _ => rfl⟩
  | cons n ns ih =>
    have hn := hf n (by simp)
    have hnpos : 0 < n := by rcases hn with h|h|h <;> omega
    let m := volume ns
    have hj : j.val < n*m := volume_cons n ns ▸ j.isLt
    have hk : k.val < n*m := volume_cons n ns ▸ k.isLt
    have hm : 0 < m := by cases h : m with | zero => simp [h] at hj | succ a => omega
    let hi (v : Fin (volume (n::ns))) : Fin n :=
      ⟨v.val / m, (Nat.div_lt_iff_lt_mul hm).mpr (volume_cons n ns ▸ v.isLt)⟩
    let lo (v : Fin (volume (n::ns))) : Fin m := ⟨v.val % m, Nat.mod_lt _ hm⟩
    obtain ⟨t, ht, hchar⟩ := ih (fun a ha => hf a (by simp [ha])) (lo j) (lo k)
    let b := ((hi k).val+n-(hi j).val)%n
    have hb : b < n := Nat.mod_lt _ hnpos
    let l := t.val + m*b
    have hlt : l < n*m := calc
      _ < m + m*b := Nat.add_lt_add_right t.isLt _
      _ = (b+1)*m := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm b, Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ hb
    have htm : t.val < m := t.isLt
    have hd : l / m = b := by simp [l, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt htm]
    have hr : l % m = t.val := by simp [l, Nat.mod_eq_of_lt htm]
    refine ⟨⟨l, volume_cons n ns ▸ hlt⟩, ?_, ?_⟩
    · have hz := (digit_difference n hn (hi j) (hi k) (hi j)).1
      change (b = 0 ↔ hi j = hi k) at hz
      constructor
      · intro h
        change l = 0 at h
        rw [h] at hd hr
        have eqhi := hz.mp (by simpa using hd.symm)
        have eqlo := ht.mp (by simpa using hr.symm)
        apply Fin.ext
        have h1 := congrArg Fin.val eqhi
        have h2 := congrArg Fin.val eqlo
        exact (Nat.ext_div_mod_iff m _ _).mpr ⟨h1, h2⟩
      · rintro rfl
        have h1 := hz.mpr rfl
        have h2 := ht.mpr rfl
        simp [l, h1, h2]
    · intro r
      let x : Fin n := ⟨(r/m)%n, Nat.mod_lt _ hnpos⟩
      have hdigit := (digit_difference n hn (hi j) (hi k) x).2
      have htail := hchar r
      change character ns r t.val % 12 =
        (character ns r (k.val % m) - character ns r (j.val % m)) % 12 at htail
      rw [character_period, character_period] at htail
      simp only [character]
      change (_ * _ * (↑((l / m)%n) : Int) + character ns r l) % 12 = _
      rw [hd, Nat.mod_eq_of_lt hb, ← character_period ns r l, hr]
      have hjd := Nat.mod_eq_of_lt (hi j).isLt
      have hkd := Nat.mod_eq_of_lt (hi k).isLt
      change j.val / m % n = j.val / m at hjd
      change k.val / m % n = k.val / m at hkd
      change _ = (_ * _ * (↑(k.val / m % n) : Int) + _ -
                  (_ * _ * (↑(j.val / m % n) : Int) + _)) % 12
      rw [hjd, hkd]
      change (↑(12/n) * ↑x.val * ↑b + character ns r t.val : Int) % 12 = _
      change _ = (↑(12/n) * ↑x.val * ↑(hi k).val + character ns r k.val -
        (↑(12/n) * ↑x.val * ↑(hi j).val + character ns r j.val) : Int) % 12
      change (↑(12/n) * ↑x.val * ↑b : Int) % 12 = _ at hdigit
      omega

end MubPhaseCertify
