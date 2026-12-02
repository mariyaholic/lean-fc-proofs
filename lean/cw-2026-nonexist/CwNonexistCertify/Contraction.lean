module

public import CwNonexistCertify.Normalization
public import CwNonexistCertify.PrimePower
public import CwNonexistCertify.Orbits

@[expose] public section

namespace CwNonexistCertify
namespace Parity858

private def character (i : Fin 858) : Int := if i.val % 2 = 0 then 1 else -1

private theorem twisted_CW {a : Fin 858 → Int} (h : IsCW 858 361 a) :
    IsCW 858 361 (fun i => character i * a i) := by
  have prod (i t : Fin 858) : character i * character (i+t) = character t := by
    simp only [character, Fin.val_add]
    split <;> split <;> split <;> first | decide | omega
  refine ⟨h.positive, ?_, ?_, ?_⟩
  · intro i
    unfold character
    split <;> rcases h.entries i with e | e | e <;> rw [e] <;> decide
  · have nz (i : Fin 858) : (character i * a i != 0) = (a i != 0) := by
      unfold character
      split <;> rcases h.entries i with e | e | e <;> rw [e] <;> decide
    simpa only [nz] using h.weight
  · intro t
    have eqn (i : Fin 858) : (character i * a i) * (character (i+t) * a (i+t)) =
        character t * (a i * a (i+t)) := by rw [← prod i t]; grind
    simp only [correlation, eqn, total_scale]
    rw [show (total fun i => a i * a (i+t)) = _ from h.corr t]
    split <;> simp_all [character]

private def embed (offset : Nat) (x : Fin 429) : Fin 858 :=
  Fin.ofNat 858 (2*x.val + 429*offset)

private def parts : List (Nat × Nat) := [
  (0,1), (1,60), (2,60), (3,60), (5,60), (10,60), (11,12), (13,10),
  (15,60), (22,12), (26,10), (33,12), (39,10), (143,1), (286,1)]

private theorem partition : orbitPartition (n := 429) 19 0 parts := by decide +kernel

private def count {n : Nat} (a : Fin n → Int) (v : Int) :=
  ((List.finRange n).filter fun i => a i == v).length

private theorem count_halves (a : Fin 858 → Int) (v : Int) :
    count a v = count (fun i => a (embed 0 i)) v + count (fun i => a (embed 1 i)) v := by
  let xs := (List.finRange 429).map (embed 0) ++ (List.finRange 429).map (embed 1)
  have cover : radixSort 10 xs = List.finRange 858 := by decide +kernel
  have perm := (radixSort_perm 10 xs).symm.trans (List.Perm.of_eq cover)
  simpa [xs, count, List.filter_map, Function.comp_def] using
    ((perm.filter (fun i => a i == v)).length_eq).symm

private theorem selected {a : Fin 858 → Int} (h : IsCW 858 361 a)
    (inv : ∀ i, a (19*i) = a i) (d : Fin 2) :
    SignedSelection (orbitSizes parts)
      (count (fun i => a (embed d.val i)) 1) (count (fun i => a (embed d.val i)) (-1)) := by
  apply signedSelection_of_orbitPartition 19 0 parts _ _ (fun i => h.entries _) partition
  intro i
  have eqn : ∀ (j : Fin 429), embed d.val ⟨(19*j.val+0)%429, by omega⟩ =
      19 * embed d.val j := by
    revert d
    decide +kernel
  rw [eqn, inv]

private theorem incompatible {i j k : Nat}
    (same : SignedSelection (orbitSizes parts) i i)
    (other : SignedSelection (orbitSizes parts) j k)
    (pos : i+j = 190) (neg : i+k = 171) : False := by
  let bits := signedTable 430 (orbitSizes parts)
  have check : ∀ t : Fin 172,
      (bits.testBit (t.val*430+t.val) &&
       bits.testBit ((190-t.val)*430+(171-t.val))) = false := by decide +kernel
  have test := check ⟨i, by omega⟩
  have hj : 190-i = j := by omega
  have hk : 171-i = k := by omega
  simp only [hj, hk, bits, signedTable_complete 430 same, signedTable_complete 430 other] at test
  contradiction

private theorem negative_counts (b : Fin 429 → Int) :
    count (fun i => -(b i)) 1 = count b (-1) := by
  have eqn (i : Fin 429) : (-b i == 1) = (b i == -1) := by
    by_cases h : b i = -1
    · simp [h]
    · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (show -b i ≠ 1 by omega)]
  simp only [count, eqn]

theorem exclude_normalized {a : Fin 858 → Int} (h : IsCW 858 361 a)
    (inv : ∀ i, a (19*i) = a i) : False := by
  let even := fun i => a (embed 0 i)
  let odd := fun i => a (embed 1 i)
  let twist := fun i => character i * a i
  have A := selected h inv 0
  have B := selected h inv 1
  change SignedSelection _ (count even 1) (count even (-1)) at A
  change SignedSelection _ (count odd 1) (count odd (-1)) at B
  have counts := signed_counts (s := 19) h
  change (count a 1 = 190 ∧ count a (-1) = 171) ∨
    (count a 1 = 171 ∧ count a (-1) = 190) at counts
  rw [count_halves a 1, count_halves a (-1)] at counts
  have tc := signed_counts (s := 19) (twisted_CW h)
  have twistCount : count twist 1 = 190 ∨ count twist 1 = 171 := tc.imp And.left And.left
  have evenChar : ∀ i, character (embed 0 i) = 1 := by decide +kernel
  have oddChar : ∀ i, character (embed 1 i) = -1 := by decide +kernel
  rw [count_halves twist 1] at twistCount
  simp only [twist, evenChar, oddChar, Int.one_mul, Int.neg_one_mul, negative_counts] at twistCount
  change count even 1 + count odd (-1) = 190 ∨ count even 1 + count odd (-1) = 171 at twistCount
  change (count even 1 + count odd 1 = 190 ∧ count even (-1) + count odd (-1) = 171) ∨
    (count even 1 + count odd 1 = 171 ∧ count even (-1) + count odd (-1) = 190) at counts
  rcases counts with ⟨hp, hn⟩ | ⟨hp, hn⟩ <;> rcases twistCount with ht | ht
  · have eqn : count odd 1 = count odd (-1) := by omega
    rw [← eqn] at B
    exact incompatible B A (by omega) (by omega)
  · have eqn : count even 1 = count even (-1) := by omega
    rw [← eqn] at A
    exact incompatible A B hp (by omega)
  · have eqn : count even 1 = count even (-1) := by omega
    rw [← eqn] at A
    exact incompatible A B.swap (by omega) hp
  · have eqn : count odd 1 = count odd (-1) := by omega
    rw [← eqn] at B
    exact incompatible B A.swap (by omega) (by omega)

end Parity858

/-- Contraction onto the two parity classes excludes order 858 at weight 361. -/
theorem noCW_858_361 : ∀ a, ¬ IsCW 858 361 a := by
  intro a h
  obtain ⟨u, hu⟩ := prime_power_multiplier (p := 19) (e := 2) (by decide) (by decide) h
  obtain ⟨b, hb, inv⟩ := normalize_affine (s := 19) h (by decide) (p := 19) (by decide) u hu
  exact Parity858.exclude_normalized hb inv

end CwNonexistCertify
