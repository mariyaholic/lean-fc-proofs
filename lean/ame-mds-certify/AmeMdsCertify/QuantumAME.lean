module

public import AmeMdsCertify.CodeAlgebra

@[expose] public section

namespace AmeMdsCertify
namespace Pauli

/-- The shift and clock exponents of a phase-free Pauli word. -/
abbrev Word (p n : Nat) := Fin n → Elt p

/-- The symplectic commutator exponent in the prime field. -/
def pairing {p n : Nat} [NeZero p] (v w : Word p n) : Fin p :=
  (List.ofFn fun i => (v i).1 * -(w i).2 + (v i).2 * (w i).1).sum

/-- The commutator exponent is the imaginary coordinate of the
Hermitian product. The scalar parameter affects only its real coordinate. -/
theorem pairing_eq_hermitian_snd {p n : Nat} [NeZero p]
    (d : Fin p) (v w : Word p n) :
    pairing v w = (hermitianProduct (mul d) conj v w).2 := by
  have hs (xs : List (Elt p)) : (xs.map Prod.snd).sum = xs.sum.2 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; rfl
  unfold pairing hermitianProduct
  rw [← hs]
  simp only [List.map_ofFn, Function.comp_def, mul, conj]

/-- Hermitian-orthogonal labels commute as Pauli operators. -/
theorem commute_of_hermitian {p n : Nat} [NeZero p] (d : Fin p)
    (v w : Word p n) (h : hermitianProduct (mul d) conj v w = 0) :
    pairing v w = 0 := by
  rw [pairing_eq_hermitian_snd d, h]
  rfl

/-- The labels remaining after the first clock-basis measurement, with the
first site deleted. A label survives precisely when its first shift is zero. -/
def measured {p n : Nat} [NeZero p] (labels : Word p (n + 1) → Prop)
    (w : Word p n) : Prop :=
  ∃ v, labels v ∧ (v 0).1 = 0 ∧ (fun i => v i.succ) = w

/-- The first summand of the commutator vanishes for two surviving labels. -/
theorem pairing_delete {p n : Nat} [NeZero p] (v w : Word p (n + 1))
    (hv : (v 0).1 = 0) (hw : (w 0).1 = 0) :
    pairing v w = pairing (fun i => v i.succ) (fun i => w i.succ) := by
  unfold pairing
  rw [List.ofFn_succ]
  simp [hv, hw, Fin.zero_mul, Fin.mul_zero, Fin.add_zero, Fin.neg_def]

/-- Commuting Pauli labels remain commuting after measurement and deletion. -/
theorem measured_commute {p n : Nat} [NeZero p]
    (labels : Word p (n + 1) → Prop)
    (hcomm : ∀ v, labels v → ∀ w, labels w → pairing v w = 0) :
    ∀ v, measured labels v → ∀ w, measured labels w → pairing v w = 0 := by
  intro v ⟨v', hv', hv0, hv⟩ w ⟨w', hw', hw0, hw⟩
  rw [← hv, ← hw, ← pairing_delete v' w' hv0 hw0]
  exact hcomm v' hv' w' hw'

/-- Deleting one site removes at most one nonzero coordinate. -/
theorem hammingWeight_delete {F : Type} [Zero F] [DecidableEq F]
    {n : Nat} (v : Fin (n + 1) → F) :
    hammingWeight v ≤ hammingWeight (fun i : Fin n => v i.succ) + 1 := by
  unfold hammingWeight
  rw [List.finRange_succ]
  simp only [List.filter_cons, List.filter_map, Function.comp_def]
  split <;> simp_all <;> omega

/-- The distance bound survives deletion of the measured party. -/
theorem measured_distance {p n : Nat} [NeZero p]
    (labels : Word p (n + 1) → Prop) (d : Nat)
    (hd : ∀ v, labels v → v ≠ (fun _ => 0) → d + 1 ≤ hammingWeight v) :
    ∀ w, measured labels w → w ≠ (fun _ => 0) → d ≤ hammingWeight w := by
  intro w ⟨v, hv, _, ht⟩ hw
  have hvne : v ≠ (fun _ => 0) := by
    intro hz
    apply hw
    rw [← ht, hz]
  have h := hd v hv hvne
  have hdel := hammingWeight_delete v
  rw [ht] at hdel
  omega

/-- Full projection on every selection of `t` distinct parties. -/
def ProjectsAt {p n : Nat} (labels : Word p n → Prop) (t : Nat) : Prop :=
  ∀ s : CoordinateSelection t n, ∀ x : Fin t → Elt p,
    ∃ w, labels w ∧ ∀ i, w (s.val i) = x i

/-- Prefix a selected set of surviving parties with the measured party. -/
def prefixSelection {t n : Nat} (s : CoordinateSelection t n) :
    CoordinateSelection (t + 1) (n + 1) := by
  let f : Fin (t + 1) → Fin (n + 1) := Fin.cases 0 (fun i => (s.val i).succ)
  refine ⟨f, ?_⟩
  intro i j hij
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => rfl
    | succ j =>
      simp only [f, Fin.cases_zero, Fin.cases_succ] at hij
      exact False.elim ((Fin.succ_ne_zero _ ) hij.symm)
  | succ i =>
    induction j using Fin.cases with
    | zero =>
      simp only [f, Fin.cases_zero, Fin.cases_succ] at hij
      exact False.elim ((Fin.succ_ne_zero _) hij)
    | succ j =>
      simp only [f, Fin.cases_succ] at hij
      exact congrArg Fin.succ (s.property (Fin.succ_inj.mp hij))

/-- A full projection involving the measured party induces a full projection
on the remaining selected parties. The selected first-site value is zero. -/
theorem measured_projectsAt {p n t : Nat} [NeZero p]
    (labels : Word p (n + 1) → Prop)
    (hproj : ProjectsAt labels (t + 1)) : ProjectsAt (measured labels) t := by
  intro s x
  let x' : Fin (t + 1) → Elt p := Fin.cases 0 x
  obtain ⟨w, hw, he⟩ := hproj (prefixSelection s) x'
  have h0 : w 0 = 0 := by simpa [prefixSelection, x'] using he 0
  refine ⟨(fun i => w i.succ), ⟨w, hw, congrArg Prod.fst h0, rfl⟩, ?_⟩
  intro i
  simpa [prefixSelection, x'] using he i.succ

/-- The phase-free labels supplied by an encoded classical code. -/
def codeLabels {p k n : Nat} (encode : (Fin k → Elt p) → Word p n)
    (w : Word p n) : Prop := ∃ u, encode u = w

/-- Hermitian orthogonality of all encoded words gives a commuting
phase-free Pauli group. -/
theorem codeLabels_commute {p k n : Nat} [NeZero p] (d : Fin p)
    (encode : (Fin k → Elt p) → Word p n)
    (horth : ∀ u v, hermitianProduct (mul d) conj (encode u) (encode v) = 0) :
    ∀ v, codeLabels encode v → ∀ w, codeLabels encode w → pairing v w = 0 := by
  intro v ⟨u, hu⟩ w ⟨t, ht⟩
  rw [← hu, ← ht]
  exact commute_of_hermitian d _ _ (horth u t)

/-- An injective self-map of an exhaustively enumerated finite type is
surjective. The proof compares a duplicate-free image with the enumeration. -/
theorem surjective_of_injective_of_enumeration {α : Type}
    (univ : List α) (hnodup : univ.Nodup) (hall : ∀ x, x ∈ univ)
    (f : α → α) (hinj : Function.Injective f) : Function.Surjective f := by
  intro y
  classical
  by_cases h : ∃ a, f a = y
  · exact h
  exfalso
  have hmiss : y ∉ univ.map f := by
    intro hm
    obtain ⟨x, _, hx⟩ := List.mem_map.mp hm
    exact h ⟨x, hx⟩
  have hmap : (univ.map f).Nodup :=
    hnodup.map f (fun _ _ hne heq => hne (hinj heq))
  have hn : (y :: univ.map f).Nodup := List.nodup_cons.mpr ⟨hmiss, hmap⟩
  have hlen := hn.length_le_of_subset (fun x _ => hall x)
  simp only [List.length_cons, List.length_map] at hlen
  omega

/-- Encoded labels form an additive subgroup of the Pauli label space. -/
theorem codeLabels_zero {p k n : Nat} [NeZero p] (d : Fin p)
    (G : Fin k → Fin n → Elt p) :
    codeLabels (encodeMatrix (mul d) G) (fun _ => 0) :=
  ⟨fun _ => 0, encode_zero d G⟩

theorem codeLabels_add {p k n : Nat} [NeZero p] (d : Fin p)
    (G : Fin k → Fin n → Elt p) (v w : Word p n)
    (hv : codeLabels (encodeMatrix (mul d) G) v)
    (hw : codeLabels (encodeMatrix (mul d) G) w) :
    codeLabels (encodeMatrix (mul d) G) (fun i => v i + w i) := by
  obtain ⟨u, rfl⟩ := hv
  obtain ⟨t, rfl⟩ := hw
  exact ⟨fun i => u i + t i, encode_add d G u t⟩

theorem codeLabels_neg {p k n : Nat} [NeZero p] (d : Fin p)
    (G : Fin k → Fin n → Elt p) (v : Word p n)
    (hv : codeLabels (encodeMatrix (mul d) G) v) :
    codeLabels (encodeMatrix (mul d) G) (fun i => -v i) := by
  obtain ⟨u, rfl⟩ := hv
  exact ⟨fun i => -u i, encode_neg d G u⟩

/-- Measurement preserves addition of surviving labels. -/
theorem measured_add {p n : Nat} [NeZero p]
    (labels : Word p (n + 1) → Prop)
    (hadd : ∀ v w, labels v → labels w → labels (fun i => v i + w i))
    (v w : Word p n) (hv : measured labels v) (hw : measured labels w) :
    measured labels (fun i => v i + w i) := by
  obtain ⟨v', hv', hv0, rfl⟩ := hv
  obtain ⟨w', hw', hw0, rfl⟩ := hw
  refine ⟨(fun i => v' i + w' i), hadd v' w' hv' hw', ?_, rfl⟩
  change (v' 0).1 + (w' 0).1 = 0
  simp [hv0, hw0]

/-- Information-set injectivity yields full projection after enumerating all
messages. This separates finite counting from the coding argument. -/
theorem codeLabels_projectsAt {p k n : Nat}
    (encode : (Fin k → Elt p) → Word p n)
    (hinf : InformationSets encode)
    (univ : List (Fin k → Elt p)) (hnodup : univ.Nodup)
    (hall : ∀ x, x ∈ univ) : ProjectsAt (codeLabels encode) k := by
  intro s x
  have hsurj := surjective_of_injective_of_enumeration univ hnodup hall
    (fun u i => encode u (s.val i)) (hinf s)
  obtain ⟨u, hu⟩ := hsurj x
  exact ⟨encode u, ⟨u, rfl⟩, fun i => congrFun hu i⟩

/-- The classical MDS distance is the Pauli-label distance: a nonzero
label must arise from a nonzero message. -/
theorem codeLabels_distance {p k n : Nat} [NeZero p]
    (encode : (Fin k → Elt p) → Word p n)
    (hzero : encode (fun _ => 0) = (fun _ => 0))
    (hmds : IsMDS encode) :
    ∀ w, codeLabels encode w → w ≠ (fun _ => 0) →
      n - k + 1 ≤ hammingWeight w := by
  intro w ⟨u, hu⟩ hw
  have hunz : u ≠ (fun _ => 0) := by
    intro he
    apply hw
    rw [← hu, he, hzero]
  rw [← hu]
  exact hmds u hunz

/-- An information set entirely in the tail makes deletion injective on
code labels. -/
theorem codeLabels_tail_injective {p k n : Nat}
    (encode : (Fin k → Elt p) → Word p (n + 1))
    (hinf : InformationSets encode) (s : CoordinateSelection k n)
    (v w : Word p (n + 1)) (hv : codeLabels encode v) (hw : codeLabels encode w)
    (htail : (fun i : Fin n => v i.succ) = (fun i : Fin n => w i.succ)) : v = w := by
  obtain ⟨u, rfl⟩ := hv
  obtain ⟨t, rfl⟩ := hw
  let s' : CoordinateSelection k (n + 1) :=
    ⟨fun i => (s.val i).succ, fun _ _ he => s.property (Fin.succ_inj.mp he)⟩
  have he : u = t := hinf s' (by
    funext i
    exact congrFun htail (s.val i))
  rw [he]

/-- A full, injective coordinate projection parametrizes the measured labels
by one scalar at the measured site and one pair at each selected tail site. -/
theorem measured_parametrization {p n t : Nat} [NeZero p]
    (labels : Word p (n + 1) → Prop) (s : CoordinateSelection t n)
    (hproj : ProjectsAt labels (t + 1))
    (huniq : ∀ v, labels v → ∀ w, labels w →
      (∀ i, v ((prefixSelection s).val i) = w ((prefixSelection s).val i)) → v = w)
    (hdel : ∀ v, labels v → ∀ w, labels w →
      (fun i : Fin n => v i.succ) = (fun i : Fin n => w i.succ) → v = w) :
    ∃ f : (Fin p × (Fin t → Elt p)) → Word p n,
      Function.Injective f ∧ ∀ w, measured labels w ↔ ∃ x, f x = w := by
  classical
  let vals : (Fin p × (Fin t → Elt p)) → Fin (t + 1) → Elt p :=
    fun x => Fin.cases (0, x.1) x.2
  let choose (x : Fin p × (Fin t → Elt p)) : Word p (n + 1) :=
    Classical.choose (hproj (prefixSelection s) (vals x))
  have hs (x : Fin p × (Fin t → Elt p)) : labels (choose x) ∧
      ∀ i, choose x ((prefixSelection s).val i) = vals x i :=
    Classical.choose_spec (hproj (prefixSelection s) (vals x))
  have head (x : Fin p × (Fin t → Elt p)) : choose x 0 = (0, x.1) := by
    simpa [prefixSelection, vals] using (hs x).2 0
  let f : (Fin p × (Fin t → Elt p)) → Word p n := fun x i => choose x i.succ
  refine ⟨f, ?_, ?_⟩
  · intro x y he
    have heq := hdel (choose x) (hs x).1 (choose y) (hs y).1 he
    apply Prod.ext
    · have hh := congrArg (fun z : Word p (n + 1) => (z 0).2) heq
      simpa [head] using hh
    · funext i
      have hh := congrArg (fun z : Word p (n + 1) => z ((s.val i).succ)) heq
      simpa [prefixSelection, vals] using
        (calc
          x.2 i = choose x ((s.val i).succ) := by
            symm; simpa [prefixSelection, vals] using (hs x).2 i.succ
          _ = choose y ((s.val i).succ) := hh
          _ = y.2 i := by simpa [prefixSelection, vals] using (hs y).2 i.succ)
  · intro w
    constructor
    · rintro ⟨v, hv, hv0, rfl⟩
      let x : Fin p × (Fin t → Elt p) := ((v 0).2, fun i => v ((s.val i).succ))
      have hx : choose x = v := by
        apply huniq (choose x) (hs x).1 v hv
        intro i
        induction i using Fin.cases with
        | zero =>
          have hvhead : v 0 = (0, (v 0).2) := by
            apply Prod.ext <;> simp [hv0]
          change choose x 0 = v 0
          exact (head x).trans hvhead.symm
        | succ i =>
          simpa [prefixSelection, vals, x] using (hs x).2 i.succ
      exact ⟨x, funext fun i => congrFun hx i.succ⟩
    · rintro ⟨x, rfl⟩
      refine ⟨choose x, (hs x).1, ?_, rfl⟩
      rw [head]

/-- Orthogonal MDS generators produce commuting Pauli labels with the
expected distance and full projection on every half-size selection. -/
theorem orthogonal_mds_labels {p k : Nat} [NeZero p] (d : Fin p)
    (G : Fin k → Fin (k + k) → Elt p)
    (hrows : ∀ i j, hermitianProduct (mul d) conj (G i) (G j) = 0)
    (hinf : InformationSets (encodeMatrix (mul d) G)) :
    (∀ v, codeLabels (encodeMatrix (mul d) G) v →
      ∀ w, codeLabels (encodeMatrix (mul d) G) w → pairing v w = 0) ∧
    (∀ w, codeLabels (encodeMatrix (mul d) G) w → w ≠ (fun _ => 0) →
      k + 1 ≤ hammingWeight w) ∧
    ProjectsAt (codeLabels (encodeMatrix (mul d) G)) k := by
  obtain ⟨univ, hnodup, hall⟩ := message_enumeration p k
  refine ⟨codeLabels_commute d _ (encoded_orthogonal d G hrows), ?_,
    codeLabels_projectsAt _ hinf univ hnodup hall⟩
  intro w hw hn
  have hz := encode_zero d G
  have hmds := informationSets_implies_mds (Nat.le_add_right k k)
    (encodeMatrix (mul d) G) (fun j => congrFun hz j) hinf
  have h := codeLabels_distance _ hz hmds w hw hn
  have heq : k + k - k + 1 = k + 1 := by omega
  simpa only [heq] using h

/-- Measurement preserves the zero label and additive inverses. -/
theorem measured_zero {p n : Nat} [NeZero p]
    (labels : Word p (n + 1) → Prop) (hzero : labels (fun _ => 0)) :
    measured labels (fun _ => 0) := ⟨fun _ => 0, hzero, rfl, rfl⟩

theorem measured_neg {p n : Nat} [NeZero p]
    (labels : Word p (n + 1) → Prop)
    (hneg : ∀ v, labels v → labels (fun i => -v i))
    (v : Word p n) (hv : measured labels v) :
    measured labels (fun i => -v i) := by
  obtain ⟨v', hv', hv0, rfl⟩ := hv
  refine ⟨(fun i => -v' i), hneg v' hv', ?_, rfl⟩
  change -(v' 0).1 = 0
  rw [hv0]
  apply Fin.ext
  simp [Fin.neg_def]

/-- An even-party isotropic additive tableau with the correct number of labels,
full half-party projections, and the MDS distance. -/
structure EvenTableau (p k : Nat) [NeZero p] where
  labels : Word p (k+k) → Prop
  zero : labels (fun _ => 0)
  add : ∀ v w, labels v → labels w → labels (fun i => v i + w i)
  neg : ∀ v, labels v → labels (fun i => -v i)
  commute : ∀ v, labels v → ∀ w, labels w → pairing v w = 0
  distance : ∀ w, labels w → w ≠ (fun _ => 0) → k + 1 ≤ hammingWeight w
  project : ProjectsAt labels k
  information : ∀ s : CoordinateSelection k (k+k), ∀ v, labels v → ∀ w, labels w →
    (∀ i, v (s.val i) = w (s.val i)) → v = w
  dimension : ∃ f : (Fin k → Elt p) → Word p (k+k),
    Function.Injective f ∧ ∀ w, labels w ↔ ∃ x, f x = w

/-- An odd-party isotropic additive tableau with the correct number of labels,
full half-party projections, and the MDS distance. -/
structure OddTableau (p k : Nat) [NeZero p] where
  labels : Word p (k+k+1) → Prop
  zero : labels (fun _ => 0)
  add : ∀ v w, labels v → labels w → labels (fun i => v i + w i)
  neg : ∀ v, labels v → labels (fun i => -v i)
  commute : ∀ v, labels v → ∀ w, labels w → pairing v w = 0
  distance : ∀ w, labels w → w ≠ (fun _ => 0) → k + 1 ≤ hammingWeight w
  project : ProjectsAt labels k
  dimension : ∃ f : (Fin p × (Fin k → Elt p)) → Word p (k+k+1),
    Function.Injective f ∧ ∀ w, labels w ↔ ∃ x, f x = w

noncomputable def measureFirstAux {p k m : Nat} [NeZero p]
    (hmk : k ≤ m) (hmk1 : k + 1 ≤ m)
    (labels : Word p (m + 1) → Prop)
    (hzero : labels (fun _ => 0))
    (hadd : ∀ v w, labels v → labels w → labels (fun i => v i + w i))
    (hneg : ∀ v, labels v → labels (fun i => -v i))
    (hcomm : ∀ v, labels v → ∀ w, labels w → pairing v w = 0)
    (hdist : ∀ w, labels w → w ≠ (fun _ => 0) → k + 2 ≤ hammingWeight w)
    (hproj : ProjectsAt labels (k + 1))
    (hinfo : ∀ s : CoordinateSelection (k + 1) (m + 1), ∀ v, labels v → ∀ w, labels w →
      (∀ i, v (s.val i) = w (s.val i)) → v = w)
    (hm : m = k + k + 1) : OddTableau p k := by
  subst hm
  let s : CoordinateSelection k (k + k + 1) :=
    ⟨Fin.castLE hmk, fun _ _ h => Fin.ext (congrArg (fun i : Fin (k + k + 1) => i.val) h)⟩
  let r : CoordinateSelection (k + 1) (k + k + 1) :=
    ⟨Fin.castLE hmk1, fun _ _ h => Fin.ext (congrArg (fun i : Fin (k + k + 1) => i.val) h)⟩
  have hdel : ∀ v, labels v → ∀ w, labels w →
      (fun i : Fin (k + k + 1) => v i.succ) = (fun i : Fin (k + k + 1) => w i.succ) → v = w := by
    intro v hv w hw ht
    let r' : CoordinateSelection (k + 1) (k + k + 1 + 1) :=
      ⟨fun i => (r.val i).succ, fun _ _ he => r.property (Fin.succ_inj.mp he)⟩
    apply hinfo r' v hv w hw
    intro i
    exact congrFun ht (r.val i)
  refine ⟨measured labels, measured_zero _ hzero, measured_add _ hadd,
    measured_neg _ hneg, measured_commute _ hcomm, ?_,
    measured_projectsAt _ hproj, ?_⟩
  · exact measured_distance _ (k + 1) hdist
  · exact measured_parametrization labels s hproj (hinfo (prefixSelection s)) hdel

/-- Measuring the first party of an even tableau yields an odd tableau. -/
noncomputable def EvenTableau.measureFirst {p k : Nat} [NeZero p]
    (T : EvenTableau p (k+1)) : OddTableau p k := by
  have hdim : (k + 1) + (k + 1) = (k + k + 1) + 1 := by omega
  let go : ∀ (n : Nat) (h : n = (k + k + 1) + 1)
      (labels : Word p n → Prop),
      labels (fun _ => 0) →
      (∀ v w, labels v → labels w → labels (fun i => v i + w i)) →
      (∀ v, labels v → labels (fun i => -v i)) →
      (∀ v, labels v → ∀ w, labels w → pairing v w = 0) →
      (∀ w, labels w → w ≠ (fun _ => 0) → k + 2 ≤ hammingWeight w) →
      ProjectsAt labels (k + 1) →
      (∀ s : CoordinateSelection (k + 1) n, ∀ v, labels v → ∀ w, labels w →
        (∀ i, v (s.val i) = w (s.val i)) → v = w) →
      OddTableau p k := by
    intro n h
    subst h
    intro labels hz ha hn hc hd hp hi
    exact measureFirstAux (by omega) (by omega) labels hz ha hn hc hd hp hi rfl
  exact go ((k + 1) + (k + 1)) hdim T.labels T.zero T.add T.neg T.commute T.distance T.project T.information

/-- A systematic Hermitian-orthogonal MDS generator supplies an even tableau. -/
noncomputable def tableauOfSystematic {p k : Nat} [NeZero p] (d : Fin p)
    (A : Fin k → Fin k → Elt p)
    (hrows : ∀ i j, hermitianProduct (mul d) conj (systematic A i) (systematic A j) = 0)
    (hinf : InformationSets (encodeMatrix (mul d) (systematic A))) : EvenTableau p k := by
  let G := systematic A
  have hall := orthogonal_mds_labels d G hrows hinf
  refine ⟨codeLabels (encodeMatrix (mul d) G), codeLabels_zero d G,
    codeLabels_add d G, codeLabels_neg d G, hall.1, hall.2.1, hall.2.2, ?_, ?_⟩
  · intro s v hv w hw he
    obtain ⟨u, rfl⟩ := hv
    obtain ⟨t, rfl⟩ := hw
    have hut : u = t := hinf s (funext he)
    rw [hut]
  · refine ⟨encodeMatrix (mul d) G, ?_, fun _ => Iff.rfl⟩
    intro u v h
    funext i
    have hi := congrFun h (Fin.castAdd k i)
    simpa [G, encode_systematic_left] using hi

end Pauli
end AmeMdsCertify
