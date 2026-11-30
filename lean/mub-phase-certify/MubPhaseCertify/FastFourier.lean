import MubPhaseCertify.FourierFamily

namespace MubPhaseCertify

instance : Inhabited Cyc := ⟨0⟩

/-- Multiplication by the most common radix twiddles only needs signs and additions. -/
private def twiddle (x : Cyc) (t : Int) : Cyc :=
  match t % 12 with
  | 0 => x
  | 6 => -x
  | 4 => ⟨-x.c, -x.d, x.a-x.c, x.b-x.d⟩
  | 8 => ⟨x.c-x.a, x.d-x.b, -x.a, -x.b⟩
  | _ => x * root12 t

private theorem twiddle_eq (x : Cyc) (t : Int) : twiddle x t = x * root12 t := by
  unfold twiddle
  split <;> rename_i h
  · simp [root12, h, Cyc.mul_one, show (⟨1,0,0,0⟩ : Cyc) = 1 from rfl]
  · change (⟨-x.a, -x.b, -x.c, -x.d⟩ : Cyc) = _
    apply Cyc.ext <;> simp [root12, h] <;> omega
  · apply Cyc.ext <;> simp [root12, h] <;> omega
  · apply Cyc.ext <;> simp [root12, h] <;> omega
  · rfl

/-- Fold the radix factors from the inside out. Each child transform is shared by
all frequencies with the same low digits. -/
def radixTransform (fs : List Nat) (f : Nat → Cyc) : Array Cyc :=
  match fs with
  | [] => #[f 0]
  | n :: ns =>
    let m := volume ns
    let children := Array.ofFn fun i : Fin n => radixTransform ns (fun j => f (m*i.val+j))
    Array.ofFn fun k : Fin (volume (n::ns)) =>
      csum (List.finRange n) fun i =>
        twiddle (children[i.val]![k.val % m]!) (↑(12/n) * (i.val : Int) * ↑((k.val/m)%n))

private theorem sum_flat_map {α β : Type} (xs : List α) (g : α → List β) (f : β → Cyc) :
    csum (xs.flatMap g) f = csum xs (fun x => csum (g x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, sum_append, csum_cons, ih]

theorem csum_map {α β : Type} (xs : List α) (g : α → β) (f : β → Cyc) :
    csum (xs.map g) f = csum xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, csum_cons, csum_cons, ih]

theorem csum_mul_right {α : Type} (xs : List α) (f : α → Cyc) (s : Cyc) :
    csum xs (fun x => f x * s) = csum xs f * s := by
  induction xs with
  | nil => exact (Cyc.zero_mul _).symm
  | cons x xs ih => rw [csum_cons, csum_cons, ih, Cyc.add_mul]

def radixRows : List Nat → List Nat
  | [] => [0]
  | n :: ns => (List.finRange n).flatMap fun i =>
      (radixRows ns).map fun j => volume ns * i.val + j

private theorem radixRows_lt (fs : List Nat) (j : Nat) (hj : j ∈ radixRows fs) :
    j < volume fs := by
  induction fs generalizing j with
  | nil => simpa [radixRows] using hj
  | cons n ns ih =>
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hj
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hi
    rw [volume_cons]
    calc
      _ < volume ns * i.val + volume ns := Nat.add_lt_add_left (ih _ ht) _
      _ = (i.val+1) * volume ns := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (volume ns)]
      _ ≤ _ := Nat.mul_le_mul_right _ i.isLt

@[simp] theorem radixTransform_size (fs : List Nat) (f : Nat → Cyc) :
    (radixTransform fs f).size = volume fs := by
  cases fs <;> simp [radixTransform, volume]

private theorem at_fin {α : Type} [Inhabited α] {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Array.ofFn f)[i.val]! = f i := by
  rw [getElem!_pos _ _ (by simp), Array.getElem_ofFn]

theorem radixTransform_coeff (fs : List Nat) (f : Nat → Cyc) (k : Fin (volume fs)) :
    (radixTransform fs f)[k.val]! =
      csum (radixRows fs) (fun r => f r * root12 (character fs r k.val)) := by
  induction fs generalizing f with
  | nil =>
    simp [radixTransform, radixRows, character, show root12 0 = 1 from rfl,
      show k.val = 0 from Nat.lt_one_iff.mp k.isLt, Cyc.mul_one, Cyc.add_zero]
  | cons n ns ih =>
    have hm : 0 < volume ns := by
      have h : k.val < n * volume ns := volume_cons n ns ▸ k.isLt
      cases hh : volume ns with
      | zero => simp [hh] at h
      | succ v => omega
    let l : Fin (volume ns) := ⟨k.val % volume ns, Nat.mod_lt _ hm⟩
    rw [radixRows, sum_flat_map]
    simp only [radixTransform, at_fin, twiddle_eq]
    apply csum_congr
    intro i _
    rw [csum_map]
    change (radixTransform ns (fun j => f (volume ns * i.val + j)))[l.val]! * _ = _
    rw [ih _ l, ← csum_mul_right]
    apply csum_congr
    intro t ht
    have hlt := radixRows_lt ns t ht
    have hdiv : (volume ns * i.val + t) / volume ns = i.val := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hlt, Nat.zero_add]
    have hmod : (volume ns * i.val + t) % volume ns = t := by simp [Nat.mod_eq_of_lt hlt]
    rw [Cyc.mul_assoc, root12_add]
    congr 2
    change character ns t (k.val % volume ns) + _ = _ + character ns _ _
    rw [character_period, ← character_row_period ns (volume ns * i.val + t), hmod]
    change _ = (↑(12/n) : Int) * ↑(((volume ns * i.val + t) / volume ns)%n) * _ + _
    rw [hdiv, Nat.mod_eq_of_lt i.isLt, Int.add_comm]

private theorem transform_spectrum (fs : List Nat) (p : Nat → Nat → Int) (a b : Nat)
    (hr : radixRows fs = List.range (volume fs)) (k : Fin (volume fs)) :
    (radixTransform fs (fun r => root12 (p b r - p a r)))[k.val]! =
      spectrum (volume fs) fs p a b k.val := by
  rw [radixTransform_coeff, hr, spectrum, fold_sum, Cyc.zero_add]
  apply csum_congr
  intro r _
  exact root12_add _ _

def transformPair (fs : List Nat) (p : Nat → Nat → Int) (a b : Nat) : Bool :=
  let coeff := radixTransform fs (fun r => root12 (p b r - p a r))
  (List.range (volume fs)).all fun k => Cyc.normSq coeff[k]! == Cyc.ofInt (volume fs)

theorem spectrum_of_transform (fs : List Nat) (m : Nat) (p : Nat → Nat → Int)
    (hr : radixRows fs = List.range (volume fs))
    (h : ∀ a b : Fin m, a < b → transformPair fs p a.val b.val = true) :
    spectrumCheck (volume fs) m fs p = true := by
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  by_cases hab : a ≥ b
  · simp [hab]
  · simp only [hab, decide_false, Bool.false_or]
    have hh := h ⟨a, List.mem_range.mp ha⟩ ⟨b, List.mem_range.mp hb⟩ (Nat.lt_of_not_ge hab)
    apply List.all_eq_true.mpr
    intro k hk
    rw [← transform_spectrum fs p a b hr ⟨k, List.mem_range.mp hk⟩]
    exact List.all_eq_true.mp hh k hk

def transformGram (fs : List Nat) : Bool :=
  let coeff := radixTransform fs (fun _ => 1)
  (List.range (volume fs)).all fun k =>
    coeff[k]! == (if k = 0 then Cyc.ofInt (volume fs) else 0)

theorem gram_of_transform (fs : List Nat) (hr : radixRows fs = List.range (volume fs))
    (h : transformGram fs = true) : gramCheck fs = true := by
  apply List.all_eq_true.mpr
  intro k hk
  rw [← transform_spectrum fs (fun _ _ => 0) 0 0 hr ⟨k, List.mem_range.mp hk⟩]
  exact List.all_eq_true.mp h k hk


/-- Each word stores a whole FFT stage, in row order. Four signed ten-bit
digits per entry suffice for these certificates. Every decoded entry is
checked against its inputs, including the first and last stages. -/
private def lane (w : Nat) (j : Nat) : Cyc :=
  let x := w >>> (40*j)
  let digit (s : Nat) := (((x >>> s) % 1024 : Nat) : Int) - 512
  ⟨digit 0, digit 10, digit 20, digit 30⟩

private def butterfly (n m : Nat) (read : Nat → Cyc) (k : Nat) : Cyc :=
  csum (List.finRange n) fun i =>
    twiddle (read (m*i.val + k%m)) (↑(12/n) * (i.val : Int) * ↑((k/m)%n))

private def checkStages (d : Nat) (input : Nat → Cyc) : List Nat → List Nat → Bool
  | [], [w] => (List.range d).all fun r => lane w r == input r
  | n::ns, w::v::rest =>
    checkStages d input ns (v::rest) &&
    (List.range (d / volume (n::ns))).all fun b =>
      let base := volume (n::ns)*b
      (List.range (volume (n::ns))).all fun k =>
        lane w (base+k) == butterfly n (volume ns) (fun r => lane v (base+r)) k
  | _, _ => false

private theorem checked_coeff (d : Nat) (input : Nat → Cyc) (fs : List Nat) (w : Nat)
    (rest : List Nat) (hc : checkStages d input fs (w::rest) = true)
    (b : Nat) (hb : volume fs * (b+1) ≤ d) (k : Fin (volume fs)) :
    (radixTransform fs (fun r => input (volume fs*b+r)))[k.val]! =
      lane w (volume fs*b+k.val) := by
  induction fs generalizing w rest b with
  | nil =>
    cases rest with
    | cons => contradiction
    | nil =>
      have hk : k.val = 0 := Nat.lt_one_iff.mp k.isLt
      have hb' : b < d := by simp [volume] at hb; omega
      simpa [radixTransform, volume, hk] using
        (beq_iff_eq.mp (List.all_eq_true.mp hc b (List.mem_range.mpr hb'))).symm
  | cons n ns ih =>
    cases rest with
    | nil => contradiction
    | cons v rest =>
      obtain ⟨hchild, hstage⟩ := Bool.and_eq_true_iff.mp hc
      have hpos : 0 < volume (n::ns) := Nat.zero_lt_of_lt k.isLt
      have hm : 0 < volume ns := by
        rw [volume_cons] at hpos
        exact Nat.pos_of_ne_zero (fun h => by simp [h] at hpos)
      have hb' : b < d / volume (n::ns) :=
        Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hpos).mpr (by rwa [Nat.mul_comm]))
      have hs := beq_iff_eq.mp (List.all_eq_true.mp
        (List.all_eq_true.mp hstage b (List.mem_range.mpr hb')) k.val (List.mem_range.mpr k.isLt))
      rw [hs]
      simp only [radixTransform, at_fin, butterfly]
      apply csum_congr
      intro i _
      congr 1
      let j := n*b + i.val
      have hbase : volume ns*j = volume (n::ns)*b + volume ns*i.val := by
        rw [volume_cons]
        dsimp only [j]
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (volume ns) n]
      have hbound : volume ns * (j+1) ≤ d := by
        calc
          _ ≤ volume ns * (n*b + n) := Nat.mul_le_mul_left _ (by dsimp [j]; omega)
          _ = volume (n::ns)*(b+1) := by
            rw [volume_cons, Nat.mul_add, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (volume ns) n]
          _ ≤ d := hb
      have hh := ih v rest hchild j hbound ⟨k.val % volume ns, Nat.mod_lt _ hm⟩
      simpa only [hbase, Nat.add_assoc] using hh

/-- Check a radix trace and the requested predicate on every output coefficient. -/
def traceCheck (fs : List Nat) (input : Nat → Cyc) (test : Nat → Cyc → Bool)
    (trace : List Nat) : Bool :=
  match trace with
  | [] => false
  | w::rest => checkStages (volume fs) input fs (w::rest) &&
    (List.range (volume fs)).all fun k => test k (lane w k)

theorem traceCheck_sound (fs : List Nat) (input : Nat → Cyc) (test : Nat → Cyc → Bool)
    (trace : List Nat) (h : traceCheck fs input test trace = true) (k : Fin (volume fs)) :
    test k.val (radixTransform fs input)[k.val]! = true := by
  cases trace with
  | nil => contradiction
  | cons w rest =>
    obtain ⟨hc, ht⟩ := Bool.and_eq_true_iff.mp h
    have he := checked_coeff _ input fs w rest hc 0 (by simp) k
    simp only [Nat.mul_zero, Nat.zero_add] at he
    rw [he]
    exact List.all_eq_true.mp ht k.val (List.mem_range.mpr k.isLt)

/-- Construct stage words for the kernel to check. -/
def makeTrace (fs : List Nat) (input : Nat → Cyc) : List Nat := Id.run do
  let d := volume fs
  let mut values := Array.ofFn fun r : Fin d => input r.val
  let pack (xs : Array Cyc) := xs.foldr (fun x w =>
    let digit (a : Int) := (a+512).toNat % 1024
    digit x.a + (digit x.b <<< 10) + (digit x.c <<< 20) + (digit x.d <<< 30) + (w <<< 40)) 0
  let mut stages := [pack values]
  let mut m := 1
  for n in fs.reverse do
    let size := n*m
    values := Array.ofFn fun r : Fin d =>
      let base := r.val / size * size
      butterfly n m (fun j => values[base+j]!) (r.val % size)
    stages := pack values :: stages
    m := size
  return stages


/-- Evaluate a vector of cyclotomic coefficients as a polynomial at 1024. -/
private def packCoeffs : Nat → (Nat → Cyc) → Cyc
  | 0, _ => 0
  | n+1, f => f 0 + packCoeffs n (fun k => f (k+1)) * Cyc.ofInt 1024

private theorem pack_congr (n : Nat) {f g : Nat → Cyc} (h : ∀ k < n, f k = g k) :
    packCoeffs n f = packCoeffs n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [packCoeffs, h 0 (by omega)]
    rw [ih (f := fun k => f (k+1)) (g := fun k => g (k+1)) (fun k hk => h _ (by omega))]

private theorem pack_mul (n : Nat) (f : Nat → Cyc) (s : Cyc) :
    packCoeffs n (fun k => f k * s) = packCoeffs n f * s := by
  induction n generalizing f with
  | zero => exact (Cyc.zero_mul _).symm
  | succ n ih =>
    simp only [packCoeffs, ih, Cyc.add_mul, Cyc.mul_assoc]
    rw [Cyc.mul_comm s (Cyc.ofInt 1024)]

private theorem pack_sum {α : Type} (n : Nat) (xs : List α) (f : α → Nat → Cyc) :
    packCoeffs n (fun k => csum xs (fun i => f i k)) = csum xs (fun i => packCoeffs n (f i)) := by
  have h (a b : Cyc) (x y : Cyc) : (a+b) + (x+y) = (a+x) + (b+y) := by
    rw [Cyc.add_assoc, ← Cyc.add_assoc b, Cyc.add_comm b x, Cyc.add_assoc x, ← Cyc.add_assoc]
  have hz (n : Nat) : packCoeffs n (fun _ => 0) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [packCoeffs, ih, Cyc.zero_mul, Cyc.zero_add]
  have hadd (n : Nat) (a b : Nat → Cyc) :
      packCoeffs n (fun k => a k + b k) = packCoeffs n a + packCoeffs n b := by
    induction n generalizing a b with
    | zero => rfl
    | succ n ih => simp only [packCoeffs, ih, Cyc.add_mul, h]
  induction xs with
  | nil => exact hz n
  | cons x xs ih => simp only [csum_cons, hadd, ih]

private def place (n : Nat) := Cyc.ofInt (1024 ^ n)

private theorem pack_append (m n : Nat) (f : Nat → Cyc) :
    packCoeffs (m+n) f = packCoeffs m f + packCoeffs n (fun k => f (m+k)) * place m := by
  induction m generalizing f with
  | zero => simp [packCoeffs, place, Cyc.ofInt_one, Cyc.mul_one, Cyc.zero_add]
  | succ m ih =>
    rw [Nat.succ_add, packCoeffs, ih, Cyc.add_mul, ← Cyc.add_assoc, ← packCoeffs]
    simp only [place, Int.pow_succ, ← Cyc.ofInt_mul, Cyc.mul_assoc, Nat.succ_add, Nat.add_one]

/-- The radix transform evaluated at 1024. A shift by one child block is
multiplication by 1024 raised to the number of frequencies in that block. -/
private def packBlocks (m : Nat) : Nat → (Nat → Cyc) → Cyc
  | 0, _ => 0
  | q+1, f => packBlocks m q f + f q * place (m*q)

private theorem pack_blocks (m n : Nat) (f : Nat → Cyc) :
    packCoeffs (n*m) f = packBlocks m n (fun q => packCoeffs m (fun k => f (m*q+k))) := by
  induction n with
  | zero => simp only [Nat.zero_mul, packCoeffs, packBlocks]
  | succ n ih =>
    rw [Nat.succ_mul, pack_append, ih, packBlocks, Nat.mul_comm m n]

def packedRadix : List Nat → (Nat → Cyc) → Cyc
  | [], f => f 0
  | n::ns, f =>
    let m := volume ns
    let children := fun i : Fin n => packedRadix ns (fun j => f (m*i.val+j))
    packBlocks m n (fun q => csum (List.finRange n) fun i =>
      twiddle (children i) (↑(12/n) * (i.val : Int) * ↑q))

private theorem packedRadix_eq (fs : List Nat) (f : Nat → Cyc) :
    packedRadix fs f = packCoeffs (volume fs) (fun k => (radixTransform fs f)[k]!) := by
  induction fs generalizing f with
  | nil => simp [packedRadix, radixTransform, volume, packCoeffs, Cyc.zero_mul, Cyc.add_zero]
  | cons n ns ih =>
    rw [volume_cons, pack_blocks, packedRadix]
    have blocks (q : Nat) (hq : q < n) :
        packCoeffs (volume ns) (fun k => (radixTransform (n::ns) f)[volume ns*q+k]!) =
        csum (List.finRange n) (fun i => twiddle (packedRadix ns (fun j => f (volume ns*i.val+j)))
          (↑(12/n) * (i.val : Int) * ↑q)) := by
      let child (i : Fin n) := radixTransform ns (fun j => f (volume ns*i.val+j))
      let angle (i : Fin n) := (↑(12/n) : Int) * i.val * q
      calc
        _ = packCoeffs (volume ns) (fun k => csum (List.finRange n) (fun i =>
            (child i)[k]! * root12 (angle i))) := by
          apply pack_congr
          intro k hk
          have hm := Nat.zero_lt_of_lt hk
          have hlt : volume ns*q+k < volume (n::ns) := by
            rw [volume_cons, Nat.mul_comm n]
            calc
              _ < volume ns*q+volume ns := Nat.add_lt_add_left hk _
              _ = volume ns*(q+1) := (Nat.mul_succ ..).symm
              _ ≤ _ := Nat.mul_le_mul_left _ hq
          change (radixTransform (n::ns) f)[(⟨_,hlt⟩ : Fin _).val]! = _
          simp only [radixTransform, at_fin, twiddle_eq]
          have hd : (volume ns*q+k)/volume ns = q := by
            rw [Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hk, Nat.zero_add]
          rw [getElem!_pos _ _ (by simpa using hlt), Array.getElem_ofFn]
          simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hk, hd, Nat.mod_eq_of_lt hq]
          rfl
        _ = _ := by simp only [pack_sum, pack_mul, twiddle_eq, ih, child, angle]
    have aux (l : Nat) (hl : l ≤ n) :
        packBlocks (volume ns) l (fun q => csum (List.finRange n) (fun i =>
          twiddle (packedRadix ns (fun j => f (volume ns*i.val+j))) (↑(12/n) * (i.val : Int) * ↑q))) =
        packBlocks (volume ns) l (fun q => packCoeffs (volume ns) (fun k =>
          (radixTransform (n::ns) f)[volume ns*q+k]!)) := by
      induction l with
      | zero => rfl
      | succ l il => rw [packBlocks, packBlocks, il (by omega), blocks l (by omega)]
    exact aux n (Nat.le_refl _)


private def rowFactor (m n i : Nat) : Cyc :=
  packBlocks m n (fun q => root12 (↑(12/n) * (i : Int) * ↑q))

private theorem packBlocks_sum {α : Type} (m n : Nat) (xs : List α) (f : α → Nat → Cyc) :
    packBlocks m n (fun q => csum xs (fun i => f i q)) =
      csum xs (fun i => packBlocks m n (f i)) := by
  have add (g h : α → Cyc) :
      csum xs (fun i => g i + h i) = csum xs g + csum xs h := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [csum_cons, ih, Cyc.add_assoc]
      rw [← Cyc.add_assoc (h x), Cyc.add_comm (h x), Cyc.add_assoc]
  induction n with
  | zero => exact (csum_all_zero _).symm
  | succ n ih => simp only [packBlocks, ih, add, csum_mul_right]

private theorem packBlocks_mul (m n : Nat) (x : Cyc) (f : Nat → Cyc) :
    packBlocks m n (fun q => x * f q) = x * packBlocks m n f := by
  induction n with
  | zero => exact (Cyc.mul_zero _).symm
  | succ n ih => simp only [packBlocks, ih, Cyc.mul_add, Cyc.mul_assoc]

private theorem packed_step (n : Nat) (ns : List Nat) (f : Nat → Cyc) :
    packedRadix (n::ns) f = csum (List.finRange n) (fun i =>
      packedRadix ns (fun j => f (volume ns*i.val+j)) * rowFactor (volume ns) n i.val) := by
  simp only [packedRadix, twiddle_eq, packBlocks_sum, packBlocks_mul, rowFactor]

/-- Each node records the packed polynomial for one block of rows. -/
inductive FourierTrace where
  | leaf (value : Cyc)
  | node (value : Cyc) (children : Array FourierTrace)
  deriving Inhabited

private def FourierTrace.value : FourierTrace → Cyc
  | .leaf v | .node v _ => v

def makeFourierTrace (f : Nat → Cyc) : List Nat → Nat → FourierTrace
  | [], start => .leaf (f start)
  | n::ns, start =>
    let children := Array.ofFn fun i : Fin n => makeFourierTrace f ns (start + volume ns*i.val)
    let value := csum (List.finRange n) fun i => children[i.val]!.value * rowFactor (volume ns) n i.val
    .node value children

private def checkNode (f : Nat → Cyc) : List Nat → Nat → FourierTrace → Bool
  | [], start, .leaf v => v == f start
  | n::ns, start, .node v children =>
    (List.finRange n).all (fun i => checkNode f ns (start + volume ns*i.val) children[i.val]!) &&
    v == csum (List.finRange n) (fun i => children[i.val]!.value * rowFactor (volume ns) n i.val)
  | _, _, _ => false

private theorem checkNode_sound (f : Nat → Cyc) (fs : List Nat) (s : Nat) (tr : FourierTrace)
    (h : checkNode f fs s tr = true) :
    tr.value = packedRadix fs (fun j => f (s+j)) := by
  induction fs generalizing s tr with
  | nil =>
    cases tr with
    | leaf v => simpa only [FourierTrace.value, packedRadix, Nat.add_zero] using beq_iff_eq.mp h
    | node => contradiction
  | cons n ns ih =>
    cases tr with
    | leaf => contradiction
    | node v ch =>
      obtain ⟨hc, hv⟩ := Bool.and_eq_true_iff.mp h
      rw [FourierTrace.value, beq_iff_eq.mp hv, packed_step]
      apply csum_congr
      intro i hi
      rw [ih _ _ (List.all_eq_true.mp hc i hi)]
      simp only [Nat.add_assoc]


private def Small (n : Int) (x : Cyc) : Prop :=
  -n ≤ x.a ∧ x.a ≤ n ∧ -n ≤ x.b ∧ x.b ≤ n ∧
  -n ≤ x.c ∧ x.c ≤ n ∧ -n ≤ x.d ∧ x.d ≤ n

private theorem root_small (t : Int) : Small 1 (root12 t) := by
  unfold root12
  split <;> unfold Small <;> decide

private theorem spectrum_small (d : Nat) (fs : List Nat) (p : Nat → Nat → Int) (a b k : Nat) :
    Small d (spectrum d fs p a b k) := by
  have h (xs : List Nat) (f : Nat → Int) : Small xs.length (csum xs (fun r => root12 (f r))) := by
    induction xs with
    | nil =>
      change Small 0 0
      unfold Small
      decide
    | cons x xs ih =>
      have hx := root_small (f x)
      simp only [csum_cons, List.length_cons, Int.natCast_add,
        Small, Cyc.add_a, Cyc.add_b, Cyc.add_c, Cyc.add_d] at *
      omega
  rw [spectrum, fold_sum, Cyc.zero_add]
  simpa only [List.length_range] using h (List.range d) (fun r => p b r - p a r + character fs r k)

private def low (x : Int) := (x+512)%1024-512
private def high (x : Int) := (x+512)/1024
private def firstCoeff (x : Cyc) : Cyc := ⟨low x.a, low x.b, low x.c, low x.d⟩
private def restCoeffs (x : Cyc) : Cyc := ⟨high x.a, high x.b, high x.c, high x.d⟩

private theorem unpack_coeffs (x y : Cyc) (hx : Small 511 x) :
    firstCoeff (x+y*Cyc.ofInt 1024) = x ∧ restCoeffs (x+y*Cyc.ofInt 1024) = y := by
  unfold Small at hx
  constructor <;> apply Cyc.ext <;>
    simp [firstCoeff, restCoeffs, low, high, Cyc.ofInt] <;> omega

def packedTest (test : Nat → Cyc → Bool) : Nat → Nat → Cyc → Bool
  | 0, _, _ => true
  | n+1, k, x => test k (firstCoeff x) && packedTest test n (k+1) (restCoeffs x)

private theorem packedTest_sound (test : Nat → Cyc → Bool) (f : Nat → Cyc) (n s : Nat)
    (hb : ∀ k < n, Small 511 (f k)) (h : packedTest test n s (packCoeffs n f) = true) :
    ∀ k < n, test (s+k) (f k) = true := by
  induction n generalizing s f with
  | zero => omega
  | succ n ih =>
    have hh := unpack_coeffs (f 0) (packCoeffs n (fun j => f (j+1))) (hb 0 (by omega))
    simp only [packCoeffs, packedTest, hh, Bool.and_eq_true] at h
    intro k hk
    cases k with
    | zero => simpa using h.1
    | succ k =>
      simpa only [Nat.add_assoc, Nat.add_comm 1 k] using
        ih (fun j => f (j+1)) (s+1) (fun j hj => hb _ (by omega)) h.2 k (by omega)

/-- The radix trace and the balanced digits of its root certify every frequency. -/
def packedPair (fs : List Nat) (p : Nat → Nat → Int) (a b : Nat) (tr : FourierTrace) : Bool :=
  checkNode (fun r => root12 (p b r - p a r)) fs 0 tr &&
  packedTest (fun _ x => Cyc.normSq x == Cyc.ofInt (volume fs)) (volume fs) 0 tr.value

private theorem checked_spectrum (fs : List Nat) (p : Nat → Nat → Int) (a b : Nat)
    (hr : radixRows fs = List.range (volume fs)) (hd : volume fs ≤ 511)
    (tr : FourierTrace) {test : Nat → Cyc → Bool}
    (hc : checkNode (fun r => root12 (p b r - p a r)) fs 0 tr = true)
    (ht : packedTest test (volume fs) 0 tr.value = true) (k : Fin (volume fs)) :
    test k.val (spectrum (volume fs) fs p a b k.val) = true := by
  have he := checkNode_sound _ _ _ _ hc
  simp only [Nat.zero_add, packedRadix_eq] at he
  rw [he, pack_congr _ (g := spectrum (volume fs) fs p a b)
    (fun j hj => transform_spectrum fs p a b hr ⟨j,hj⟩)] at ht
  simpa only [Nat.zero_add] using packedTest_sound test _ _ 0 (by
    intro j _
    have hh := spectrum_small (volume fs) fs p a b j
    unfold Small at *
    omega) ht k.val k.isLt

theorem spectrum_of_packed (fs : List Nat) (m : Nat) (p : Nat → Nat → Int)
    (hr : radixRows fs = List.range (volume fs)) (hd : volume fs ≤ 511)
    (tr : Nat → Nat → FourierTrace)
    (h : ∀ a b : Fin m, a < b → packedPair fs p a.val b.val (tr a.val b.val) = true) :
    spectrumCheck (volume fs) m fs p = true := by
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  by_cases hab : a ≥ b
  · simp [hab]
  · simp only [hab, decide_false, Bool.false_or]
    obtain ⟨hc, ht⟩ := Bool.and_eq_true_iff.mp
      (h ⟨a,List.mem_range.mp ha⟩ ⟨b,List.mem_range.mp hb⟩ (Nat.lt_of_not_ge hab))
    apply List.all_eq_true.mpr
    intro k hk
    exact checked_spectrum fs p a b hr hd _ hc ht ⟨k,List.mem_range.mp hk⟩

end MubPhaseCertify
