module

public import MubPhaseCertify.Cyclotomic

@[expose] public section

namespace MubPhaseCertify

/-- A matrix, indexed by rows and columns. -/
abbrev Matrix (ι : Type) := ι → ι → Cyc

/-- An exact finite sum, with the supplied list specifying the row order. -/
def csum {ι : Type} (rows : List ι) (f : ι → Cyc) : Cyc :=
  rows.foldr (fun r acc => f r + acc) 0

/-- The unnormalized Hermitian inner product of two matrix columns. -/
def inner {ι : Type} (rows : List ι) (A B : Matrix ι) (u v : ι) : Cyc :=
  csum rows (fun r => Cyc.conj (A r u) * B r v)

/-- A family of bases with a positive integral squared norm for each basis.
The cross condition is the usual unbiasedness equation after clearing both
normalizing factors.  The list must enumerate the row and column type once. -/
structure IsMUB {ι β : Type} [DecidableEq ι] (rows : List ι) (dimension : Int)
    (family : β → Matrix ι) (scale : β → Int) : Prop where
  nodup : rows.Nodup
  complete : ∀ r, r ∈ rows
  dimension_eq : dimension = (rows.length : Int)
  dimension_pos : 0 < dimension
  scale_pos : ∀ b, 0 < scale b
  orthogonal : ∀ b u v, inner rows (family b) (family b) u v =
    if u = v then Cyc.ofInt (scale b) else 0
  unbiased : ∀ b c, b ≠ c → ∀ u v,
    Cyc.ofInt dimension * Cyc.normSq (inner rows (family b) (family c) u v) =
      Cyc.ofInt (scale b * scale c)

/-- Orthogonal columns with the same positive integral squared norm. -/
def IsUnitaryScaled {ι : Type} [DecidableEq ι]
    (rows : List ι) (scale : Int) (A : Matrix ι) : Prop :=
  0 < scale ∧ ∀ u v, inner rows A A u v = if u = v then Cyc.ofInt scale else 0

/-- An unnormalized complex Hadamard matrix has unit entries and scaled unitary columns. -/
def IsComplexHadamard {ι : Type} [DecidableEq ι]
    (rows : List ι) (dimension : Int) (A : Matrix ι) : Prop :=
  IsUnitaryScaled rows dimension A ∧ ∀ r u, Cyc.normSq (A r u) = 1

abbrev IsMubFamily := @IsMUB

def identity {ι : Type} [DecidableEq ι] : Matrix ι :=
  fun r u => if r = u then 1 else 0

def phased {ι β : Type} (U : Matrix ι) (phase : β → ι → Cyc) (b : β) : Matrix ι :=
  fun r u => phase b r * U r u

def phaseFamily {ι β : Type} [DecidableEq ι]
    (U : Matrix ι) (phase : β → ι → Cyc) : Option β → Matrix ι :=
  fun i => Option.elim i identity (phased U phase)

def phaseScale {β : Type} (dimension : Int) : Option β → Int
  | none => 1
  | some _ => dimension

@[simp] theorem csum_nil {ι : Type} (f : ι → Cyc) : csum [] f = 0 := rfl
@[simp] theorem csum_cons {ι : Type} (r : ι) (rs : List ι) (f : ι → Cyc) :
    csum (r :: rs) f = f r + csum rs f := rfl

theorem csum_congr {ι : Type} (rows : List ι) (f g : ι → Cyc)
    (h : ∀ r ∈ rows, f r = g r) : csum rows f = csum rows g := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    simp only [csum_cons]
    rw [h a (by simp), ih (fun r hr => h r (by simp [hr]))]

theorem csum_all_zero {ι : Type} (rows : List ι) :
    csum rows (fun _ => (0 : Cyc)) = 0 := by
  induction rows with
  | nil => rfl
  | cons a rows ih => rw [csum_cons, Cyc.zero_add, ih]

theorem conj_csum {ι : Type} (rows : List ι) (f : ι → Cyc) :
    Cyc.conj (csum rows f) = csum rows (fun r => Cyc.conj (f r)) := by
  induction rows with
  | nil => exact Cyc.conj_zero
  | cons a rows ih => simp only [csum_cons, Cyc.conj_add, ih]

theorem inner_conj_swap {ι : Type} (rows : List ι) (A B : Matrix ι) (u v : ι) :
    Cyc.conj (inner rows A B u v) = inner rows B A v u := by
  unfold inner
  rw [conj_csum]
  apply csum_congr
  intro r _
  rw [Cyc.conj_mul, Cyc.conj_conj, Cyc.mul_comm]

theorem csum_select_absent {ι : Type} [DecidableEq ι] (rows : List ι) (u : ι)
    (f : ι → Cyc) (hu : u ∉ rows) :
    csum rows (fun r => if r = u then f r else 0) = 0 := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    have ha : a ≠ u := by
      intro h
      subst a
      exact hu (by simp)
    have hu' : u ∉ rows := by
      intro h
      exact hu (by simp [h])
    simp only [csum_cons, if_neg ha, Cyc.zero_add, ih hu']

theorem csum_select {ι : Type} [DecidableEq ι] (rows : List ι) (u : ι) (f : ι → Cyc)
    (hn : rows.Nodup) (hu : u ∈ rows) :
    csum rows (fun r => if r = u then f r else 0) = f u := by
  induction rows with
  | nil => simp at hu
  | cons a rows ih =>
    have hn' := List.nodup_cons.mp hn
    by_cases ha : a = u
    · subst a
      simp only [csum_cons, ↓reduceIte, csum_select_absent rows u f hn'.1, Cyc.add_zero]
    · have hu' : u ∈ rows := by simpa [ha, Ne.symm ha] using hu
      simp only [csum_cons, if_neg ha, Cyc.zero_add]
      exact ih hn'.2 hu'

theorem inner_identity_left {ι : Type} [DecidableEq ι] (rows : List ι)
    (hn : rows.Nodup) (hc : ∀ r, r ∈ rows) (B : Matrix ι) (u v : ι) :
    inner rows identity B u v = B u v := by
  unfold inner
  calc
    csum rows (fun r => Cyc.conj (identity r u) * B r v) =
        csum rows (fun r => if r = u then B r v else 0) := by
          apply csum_congr
          intro r _
          by_cases h : r = u <;> simp [identity, h, Cyc.conj_one, Cyc.conj_zero,
            Cyc.one_mul, Cyc.zero_mul]
    _ = B u v := csum_select rows u (fun r => B r v) hn (hc u)

/-- The phase-dependent entries of U† diag(conj w_b * w_c) U. -/
def interference {ι β : Type} (rows : List ι) (U : Matrix ι) (phase : β → ι → Cyc)
    (b c : β) (u v : ι) : Cyc :=
  csum rows (fun r => (Cyc.conj (U r u) *
    (Cyc.conj (phase b r) * phase c r)) * U r v)

theorem inner_phased {ι β : Type} (rows : List ι) (U : Matrix ι)
    (phase : β → ι → Cyc) (b c : β) (u v : ι) :
    inner rows (phased U phase b) (phased U phase c) u v =
      interference rows U phase b c u v := by
  unfold inner interference phased
  apply csum_congr
  intro r _
  rw [Cyc.conj_mul, Cyc.mul_comm (Cyc.conj (phase b r)) (Cyc.conj (U r u)),
    Cyc.mul_assoc, ← Cyc.mul_assoc (Cyc.conj (phase b r)), ← Cyc.mul_assoc]

theorem phased_orthogonal {ι β : Type} [DecidableEq ι] (rows : List ι)
    (U : Matrix ι) (phase : β → ι → Cyc) (b : β) (u v : ι)
    (hu : ∀ r ∈ rows, Cyc.normSq (phase b r) = 1) :
    inner rows (phased U phase b) (phased U phase b) u v = inner rows U U u v := by
  rw [inner_phased]
  unfold interference inner
  apply csum_congr
  intro r hr
  change (Cyc.conj (U r u) * Cyc.normSq (phase b r)) * U r v = _
  rw [hu r hr, Cyc.mul_one]


/-- Adjoin the coordinate basis to a family of flat, pairwise unbiased bases. -/
theorem adjoin_identity {ι β : Type} [DecidableEq ι]
    (rows : List ι) (dimension : Int) (A : β → Matrix ι)
    (hn : rows.Nodup) (hc : ∀ r, r ∈ rows)
    (hd : dimension = (rows.length : Int)) (hp : 0 < dimension)
    (hentry : ∀ b r u, Cyc.normSq (A b r u) = 1)
    (hgram : ∀ b u v, inner rows (A b) (A b) u v = if u = v then Cyc.ofInt dimension else 0)
    (hcross : ∀ b c, b ≠ c → ∀ u v, Cyc.normSq (inner rows (A b) (A c) u v) = Cyc.ofInt dimension) :
    IsMUB rows dimension (fun i => Option.elim i identity A) (phaseScale dimension) := by
  refine ⟨hn, hc, hd, hp, ?_, ?_, ?_⟩
  · intro b
    cases b with
    | none => change (0 : Int) < 1; decide
    | some b => exact hp
  · intro b u v
    cases b with
    | none =>
      change inner rows identity identity u v = if u = v then Cyc.ofInt 1 else 0
      rw [inner_identity_left rows hn hc]
      simp only [identity, Cyc.ofInt_one]
    | some b =>
      change inner rows (A b) (A b) u v =
        if u = v then Cyc.ofInt dimension else 0
      exact hgram b u v
  · intro b c hbc u v
    cases b with
    | none =>
      cases c with
      | none => exact False.elim (hbc rfl)
      | some c =>
        change Cyc.ofInt dimension * Cyc.normSq (inner rows identity (A c) u v) =
          Cyc.ofInt (1 * dimension)
        rw [inner_identity_left rows hn hc, Int.one_mul]
        rw [hentry c, Cyc.mul_one]
    | some b =>
      cases c with
      | none =>
        change Cyc.ofInt dimension * Cyc.normSq (inner rows (A b) identity u v) =
          Cyc.ofInt (dimension * 1)
        rw [Int.mul_one]
        rw [← Cyc.normSq_conj (inner rows (A b) identity u v), inner_conj_swap,
          inner_identity_left rows hn hc]
        rw [hentry b, Cyc.mul_one]
      | some c =>
        have hne : b ≠ c := by
          intro h
          apply hbc
          exact congrArg some h
        change Cyc.ofInt dimension * Cyc.normSq
          (inner rows (A b) (A c) u v) = Cyc.ofInt (dimension * dimension)
        rw [hcross b c hne, Cyc.ofInt_mul]


/-- Unit phases preserve a Hadamard basis.  The remaining phase interference
checks certify unbiasedness between the resulting bases. -/
theorem phased_reduction {ι β : Type} [DecidableEq ι]
    (rows : List ι) (dimension : Int) (U : Matrix ι) (phase : β → ι → Cyc)
    (hn : rows.Nodup) (hc : ∀ r, r ∈ rows)
    (hd : dimension = (rows.length : Int)) (hp : 0 < dimension)
    (hphase : ∀ b r, Cyc.normSq (phase b r) = 1)
    (hentry : ∀ r u, Cyc.normSq (U r u) = 1)
    (hgram : ∀ u v, inner rows U U u v = if u = v then Cyc.ofInt dimension else 0)
    (hcross : ∀ b c, b ≠ c → ∀ u v,
      Cyc.normSq (interference rows U phase b c u v) = Cyc.ofInt dimension) :
    IsMUB rows dimension (phaseFamily U phase) (phaseScale dimension) := by
  apply adjoin_identity rows dimension (phased U phase) hn hc hd hp
  · intro b r u
    unfold phased
    rw [Cyc.normSq_mul, hentry, hphase, Cyc.one_mul]
  · intro b u v
    rw [phased_orthogonal rows U phase b u v (fun r _ => hphase b r), hgram]
  · intro b c h u v
    rw [inner_phased, hcross b c h]

theorem interference_norm_swap {ι β : Type} (rows : List ι) (U : Matrix ι)
    (phase : β → ι → Cyc) (b c : β) (u v : ι) :
    Cyc.normSq (interference rows U phase b c u v) =
      Cyc.normSq (interference rows U phase c b v u) := by
  rw [← inner_phased, ← inner_phased,
    ← Cyc.normSq_conj (inner rows (phased U phase b) (phased U phase c) u v),
    inner_conj_swap]

/-- Ordered pair checks suffice because reversing an inner product conjugates it. -/
theorem phased_reduction_ordered {ι β : Type} [DecidableEq ι] [LT β]
    (rows : List ι) (dimension : Int) (U : Matrix ι) (phase : β → ι → Cyc)
    (hn : rows.Nodup) (hc : ∀ r, r ∈ rows)
    (hd : dimension = (rows.length : Int)) (hp : 0 < dimension)
    (hphase : ∀ b r, Cyc.normSq (phase b r) = 1)
    (hentry : ∀ r u, Cyc.normSq (U r u) = 1)
    (hgram : ∀ u v, inner rows U U u v = if u = v then Cyc.ofInt dimension else 0)
    (horder : ∀ (b c : β), b ≠ c → b < c ∨ c < b)
    (hcross : ∀ b c, b < c → ∀ u v,
      Cyc.normSq (interference rows U phase b c u v) = Cyc.ofInt dimension) :
    IsMUB rows dimension (phaseFamily U phase) (phaseScale dimension) := by
  apply phased_reduction rows dimension U phase hn hc hd hp hphase hentry hgram
  intro b c hne u v
  rcases horder b c hne with hlt | hlt
  · exact hcross b c hlt u v
  · rw [interference_norm_swap]
    exact hcross c b hlt v u

end MubPhaseCertify
