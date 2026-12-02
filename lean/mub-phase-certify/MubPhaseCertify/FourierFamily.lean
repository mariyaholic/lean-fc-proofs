module

public import MubPhaseCertify.Bounds
public import MubPhaseCertify.FourierBridge

@[expose] public section

namespace MubPhaseCertify

def fourierMatrix (fs : List Nat) : Matrix (Fin (volume fs)) :=
  fun r u => root12 (character fs r.val u.val)

theorem fold_sum {ι : Type} (xs : List ι) (f : ι → Cyc) (s : Cyc) :
    xs.foldl (fun acc r => acc + f r) s = s + csum xs f := by
  induction xs generalizing s with
  | nil => exact (Cyc.add_zero s).symm
  | cons r rs ih => rw [List.foldl_cons, ih, csum_cons, Cyc.add_assoc]

private theorem spectrum_sum (fs : List Nat) (p : Nat → Nat → Int) (a b k : Nat) :
    spectrum (volume fs) fs p a b k = csum (List.finRange (volume fs))
      (fun r => root12 (p b r.val - p a r.val + character fs r.val k)) := by
  have hr (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp
  unfold spectrum
  rw [← hr, List.foldl_map, fold_sum, Cyc.zero_add]

/-- Character sums of the unmasked Fourier matrix, one per frequency. -/
def gramCheck (fs : List Nat) : Bool :=
  (List.range (volume fs)).all fun k =>
    spectrum (volume fs) fs (fun _ _ => 0) 0 0 k ==
      (if k = 0 then Cyc.ofInt (volume fs) else 0)

private theorem interference_frequency (fs : List Nat) (p : Nat → Nat → Int)
    {m : Nat} (a b : Fin m) (u v l : Fin (volume fs))
    (hl : ∀ r, character fs r l.val % 12 =
      (character fs r v.val - character fs r u.val) % 12) :
    interference (List.finRange (volume fs)) (fourierMatrix fs)
      (fun (i : Fin m) r => root12 (p i.val r.val)) a b u v =
      spectrum (volume fs) fs p a.val b.val l.val := by
  rw [spectrum_sum]
  apply csum_congr
  intro r _
  simp only [fourierMatrix, root12_conj, root12_add]
  unfold root12
  congr 1
  have := hl r.val
  omega

theorem fourier_gram (fs : List Nat) (hf : ∀ n ∈ fs, n = 2 ∨ n = 3 ∨ n = 6)
    (hg : gramCheck fs = true) (u v : Fin (volume fs)) :
    inner (List.finRange (volume fs)) (fourierMatrix fs) (fourierMatrix fs) u v =
      if u = v then Cyc.ofInt (volume fs) else 0 := by
  obtain ⟨l, hz, hl⟩ := column_difference fs hf u v
  have hs := interference_frequency fs (fun _ _ => 0) (0 : Fin 1) 0 u v l hl
  have he : (fun (_ : Fin 1) (_ : Fin (volume fs)) => root12 0) =
      (fun _ _ => (1 : Cyc)) := rfl
  rw [he] at hs
  simp only [interference, Cyc.conj_one, Cyc.mul_one] at hs
  have hh := List.all_eq_true.mp hg l.val (List.mem_range.mpr l.isLt)
  exact hs.trans (by simpa only [beq_iff_eq, hz, Fin.val_zero] using hh)

theorem fourier_lower_bound (fs : List Nat) (m : Nat) (p : Nat → Nat → Int)
    (hf : ∀ n ∈ fs, n = 2 ∨ n = 3 ∨ n = 6) (hp : 0 < volume fs)
    (hg : gramCheck fs = true) (hs : spectrumCheck (volume fs) m fs p = true) :
    MuAtLeast (volume fs) (m+1) := by
  apply lower_bound_of_family (ι := Fin (volume fs)) (rows := List.finRange (volume fs)) (A := phaseFamily (fourierMatrix fs) (fun (i : Fin m) r => root12 (p i.val r.val))) (s := phaseScale (volume fs))
  apply phased_reduction_ordered (List.finRange (volume fs)) (volume fs) (fourierMatrix fs)
    (fun (i : Fin m) r => root12 (p i.val r.val)) (List.nodup_finRange _) List.mem_finRange
    (by simp) (by omega) (fun _ _ => root12_unit _) (fun _ _ => root12_unit _)
    (fourier_gram fs hf hg) (fun a b hn => by omega)
  intro a b hab u v
  obtain ⟨l, _, hl⟩ := column_difference fs hf u v
  rw [interference_frequency fs p a b u v l hl]
  have h := List.all_eq_true.mp (List.all_eq_true.mp hs a.val (List.mem_range.mpr a.isLt))
    b.val (List.mem_range.mpr b.isLt)
  have hlt : ¬ a.val ≥ b.val := Nat.not_le.mpr hab
  simp only [hlt, decide_false, Bool.false_or] at h
  exact beq_iff_eq.mp (List.all_eq_true.mp h l.val (List.mem_range.mpr l.isLt))

end MubPhaseCertify
