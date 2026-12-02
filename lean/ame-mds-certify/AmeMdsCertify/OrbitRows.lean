module

public import AmeMdsCertify.HalfMinorMDS

@[expose] public section

namespace AmeMdsCertify

/-- Translation of a coordinate in the regular action of (ℤ/3ℤ)². -/
def translate9 (g i : Fin 9) : Fin 9 :=
  Fin.ofNat 9 (3 * ((g.val / 3 + i.val / 3) % 3) + (g.val % 3 + i.val % 3) % 3)

private def opposite9 (g : Fin 9) : Fin 9 := Fin.ofNat 9
  (3 * ((3 - g.val / 3) % 3) + ((3 - g.val % 3) % 3))

private theorem undo_translate9 : ∀ g i, translate9 (opposite9 g) (translate9 g i) = i := by
  decide +kernel

theorem difference_translate9 : ∀ g i j, difference (translate9 g i) (translate9 g j) =
    difference i j := by decide +kernel

/-- The least row mask in each orbit under the nine group translations. -/
def orbitRows9 : List (List (Fin 9)) := [
  [], [0], [0,1], [0,1,2], [0,3],
  [1,3], [0,1,3], [2,3], [0,2,3], [1,2,3],
  [0,1,2,3], [0,3,4], [1,3,4], [0,1,3,4], [2,3,4],
  [0,2,3,4], [1,2,3,4], [0,1,2,3,4], [0,3,4,5], [0,1,3,4,5],
  [0,1,2,3,4,5], [0,3,6], [1,3,6], [0,1,3,6], [2,3,6],
  [0,2,3,6], [1,2,3,6], [0,1,2,3,6], [0,1,4,6], [2,4,6],
  [0,2,4,6], [1,2,4,6], [0,1,2,4,6], [1,3,4,6], [0,1,3,4,6],
  [0,2,3,4,6], [1,2,3,4,6], [0,1,2,3,4,6], [1,5,6], [0,1,5,6],
  [1,2,5,6], [0,1,2,5,6], [0,1,3,5,6], [0,2,3,5,6], [1,2,3,5,6],
  [0,1,2,3,5,6], [0,1,4,5,6], [0,2,4,5,6], [1,2,4,5,6], [0,1,2,4,5,6],
  [0,1,3,4,5,6], [0,2,3,4,5,6], [1,2,3,4,5,6], [0,1,2,3,4,5,6], [0,1,3,4,6,7],
  [0,2,3,4,6,7], [1,2,3,4,6,7], [0,1,2,3,4,6,7], [1,2,3,5,6,7], [0,1,2,3,5,6,7],
  [0,2,4,5,6,7], [0,1,2,4,5,6,7], [0,1,2,3,4,5,6,7], [0,1,2,3,4,5,6,7,8]]

-- For each mask, store a translation and the index of its row representative.
private def rowLocator : Array Nat := #[
  0,9,11,18,10,19,20,27,15,36,45,54,63,72,81,90,
  17,65,38,74,47,83,56,92,24,99,108,117,126,135,144,153,
  16,46,64,82,37,55,73,91,25,109,127,145,100,118,136,154,
  26,128,101,137,110,146,119,155,33,162,164,171,163,172,173,180,
  12,39,68,102,49,112,131,165,42,189,198,207,216,225,234,243,
  51,204,221,252,261,270,279,288,60,213,297,306,286,315,324,333,
  69,222,342,351,202,301,360,369,78,231,368,378,259,387,396,405,
  87,240,359,414,277,423,432,441,96,249,377,450,295,459,468,477,
  14,48,41,111,67,130,104,167,71,201,224,300,344,362,353,371,
  44,218,191,227,200,236,209,245,80,258,233,389,367,398,380,407,
  53,263,206,272,220,281,254,290,89,276,242,425,358,434,416,443,
  62,285,215,317,299,326,308,335,98,294,251,461,376,470,452,479,
  21,57,77,120,85,148,140,174,105,210,255,309,354,381,417,453,
  114,303,230,392,275,428,320,464,123,312,395,486,439,495,504,513,
  132,283,364,436,238,328,400,472,141,321,404,501,421,508,522,531,
  150,330,386,510,430,540,500,549,159,339,413,519,448,556,539,558,
  13,66,50,129,40,103,113,166,52,219,262,280,205,253,271,289,
  70,343,203,361,223,352,302,370,88,357,278,433,241,415,424,442,
  43,199,217,235,190,208,226,244,61,298,287,325,214,307,316,334,
  79,366,260,397,232,379,388,406,97,375,296,469,250,451,460,478,
  22,75,86,138,58,121,149,175,115,228,273,318,304,390,426,462,
  133,365,239,401,284,437,329,473,151,384,431,498,331,511,541,550,
  106,256,355,418,211,310,382,454,124,393,440,505,313,487,496,514,
  142,402,422,523,322,502,509,532,160,411,449,537,340,520,557,559,
  23,84,59,147,76,139,122,176,134,237,282,327,363,399,435,471,
  107,356,212,383,257,419,311,455,143,420,323,507,403,524,503,533,
  116,274,305,427,229,319,391,463,152,429,332,542,385,499,512,551,
  125,438,314,497,394,506,488,515,161,447,341,555,412,538,521,560,
  30,93,95,156,94,157,158,183,168,246,291,336,372,408,444,480,
  170,374,248,410,293,446,338,482,177,456,467,516,475,534,552,561,
  169,292,373,445,247,337,409,481,178,465,476,553,457,517,535,562,
  179,474,458,536,466,554,518,563,186,483,485,564,484,565,566,567]

private def locate (r : List (Fin 9)) := rowLocator[r.foldl (fun m i => m ||| (1 <<< i.val)) 0]!

private theorem rowCoverage : ∀ s : Fin 10, ∀ r ∈ selections s.val (List.finRange 9),
    let loc := locate r
    loc / 9 < orbitRows9.length ∧
    (r.map (translate9 (Fin.ofNat 9 loc))).Perm (orbitRows9[loc / 9]!) := by decide +kernel

private theorem sumOver_perm {p : Nat} [NeZero p] {α : Type} {xs ys : List α}
    (h : xs.Perm ys) (f : α → Elt p) : sumOver xs f = sumOver ys f := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (fun z => f a + z) ih
  | swap a b l =>
    change add (f b) (add (f a) _) = add (f a) (add (f b) _)
    rw [← add_assoc, add_comm (f b) (f a), add_assoc]
  | trans _ _ hi hj => exact hi.trans hj

private theorem translated_selection (r c : List (Fin 9))
    (hr : r.Sublist (List.finRange 9)) (hc : c.Sublist (List.finRange 9)) :
    ∃ g rr cc, rr ∈ orbitRows9 ∧ cc.Sublist (List.finRange 9) ∧
      (r.map (translate9 g)).Perm rr ∧ (c.map (translate9 g)).Perm cc := by
  have hsize := hr.length_le
  rw [List.length_finRange] at hsize
  have hcov := rowCoverage ⟨r.length, by omega⟩ r (mem_selections_of_sublist hr)
  let g := Fin.ofNat 9 (locate r)
  let rr := orbitRows9[(locate r)/9]!
  let cc := (List.finRange 9).filter fun j => (c.map (translate9 g)).contains j
  have hrp : (r.map (translate9 g)).Perm rr := hcov.2
  have hget : rr ∈ orbitRows9 := by
    have hpos : orbitRows9[(locate r)/9]! = orbitRows9[(locate r)/9]'(hcov.1) :=
      getElem!_pos orbitRows9 ((locate r)/9) hcov.1
    change orbitRows9[(locate r)/9]! ∈ orbitRows9
    rw [hpos]
    exact List.getElem_mem _
  have hinj : Function.Injective (translate9 g) := by
    intro a b e
    have := congrArg (translate9 (opposite9 g)) e
    simpa only [undo_translate9] using this
  have hc' : (c.map (translate9 g)).Nodup :=
    List.pairwise_map.mpr ((hc.nodup (List.nodup_finRange 9)).imp (fun hne he => hne (hinj he)))
  have hcp : (c.map (translate9 g)).Perm cc := by
    apply (List.perm_ext_iff_of_nodup hc' (List.filter_sublist.nodup (List.nodup_finRange 9))).mpr
    intro j
    simp
  exact ⟨g, rr, cc, hget, List.filter_sublist, hrp, hcp⟩

private theorem pullback_kernel {p : Nat} [NeZero p] (d : Fin p)
    (A : Fin 9 → Fin 9 → Elt p)
    (ha : ∀ g i j, A (translate9 g i) (translate9 g j) = A i j)
    {g : Fin 9} {r c rr cc : List (Fin 9)}
    (hrp : (r.map (translate9 g)).Perm rr) (hcp : (c.map (translate9 g)).Perm cc)
    (h : LeftKernelOn d A rr cc) : LeftKernelOn d A r c := by
  intro u hker i hi
  let v := fun i => u (translate9 (opposite9 g) i)
  have hker' (j) (hj : j ∈ cc) : sumOver rr (fun i => mul d (v i) (A i j)) = 0 := by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (hcp.mem_iff.mpr hj)
    rw [← sumOver_perm hrp]
    simpa only [sumOver, List.map_map, Function.comp_def, v, undo_translate9, ha] using hker b hb
  have hz := h v hker' (translate9 g i) (hrp.mem_iff.mp (List.mem_map.mpr ⟨i, hi, rfl⟩))
  simpa only [v, undo_translate9] using hz

/-- For a translation-invariant matrix, checking the representative rows
against every column selection covers every square submatrix. -/
theorem orbitRows9_sound {p : Nat} [NeZero p] (d : Fin p) (A : Fin 9 → Fin 9 → Elt p)
    (ha : ∀ g i j, A (translate9 g i) (translate9 g j) = A i j)
    (hreps : ∀ r ∈ orbitRows9, ∀ c : List (Fin 9), c.Sublist (List.finRange 9) →
      r.length = c.length → ∀ u : Fin 9 → Elt p,
      (∀ j ∈ c, sumOver r (fun i => mul d (u i) (A i j)) = 0) → ∀ i ∈ r, u i = 0) :
    MinorKernels d A := by
  intro r c hr hc hlen
  obtain ⟨g, rr, cc, hm, hs, hrp, hcp⟩ := translated_selection r c hr hc
  apply pullback_kernel d A ha hrp hcp
  have er : r.length = rr.length := by simpa using hrp.length_eq
  have ec : c.length = cc.length := by simpa using hcp.length_eq
  exact hreps rr hm cc hs (by omega)

/-- A single orbit representative certifies both kernels of each translated minor. -/
theorem orbitRows9_halfKernels {p : Nat} [NeZero p] (d : Fin p) (A : Fin 9 → Fin 9 → Elt p)
    (ha : ∀ g i j, A (translate9 g i) (translate9 g j) = A i j)
    (hreps : ∀ r ∈ orbitRows9, ∀ c : List (Fin 9), c.Sublist (List.finRange 9) →
      r.length = c.length → 1 ≤ r.length ∧ r.length ≤ 4 →
      LeftKernelOn d A r c ∧ LeftKernelOn d (fun j i => A i j) c r) :
    HalfKernels d A ∧ HalfKernels d (fun j i => A i j) := by
  have both (r c : List (Fin 9)) (hr : r.Sublist (List.finRange 9))
      (hc : c.Sublist (List.finRange 9)) (hlen : r.length = c.length)
      (hn : 1 ≤ r.length ∧ r.length ≤ 4) :
      LeftKernelOn d A r c ∧ LeftKernelOn d (fun j i => A i j) c r := by
    obtain ⟨g, rr, cc, hm, hs, hrp, hcp⟩ := translated_selection r c hr hc
    have er : r.length = rr.length := by simpa using hrp.length_eq
    have ec : c.length = cc.length := by simpa using hcp.length_eq
    obtain ⟨left, right⟩ := hreps rr hm cc hs (by omega) (er ▸ hn)
    exact ⟨pullback_kernel d A ha hrp hcp left,
      pullback_kernel d _ (fun g i j => ha g j i) hcp hrp right⟩
  exact ⟨fun r c hr hc he hpos hhalf => (both r c hr hc he ⟨hpos, hhalf⟩).1,
    fun r c hr hc he hpos hhalf => (both c r hc hr he.symm (he ▸ And.intro hpos hhalf)).2⟩

end AmeMdsCertify
