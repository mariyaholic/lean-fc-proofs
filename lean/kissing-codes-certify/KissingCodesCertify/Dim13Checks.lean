module

public import KissingCodesCertify.Dim13Data
public import KissingCodesCertify.Dim13Geometry

@[expose] public section

namespace KissingCodesCertify

noncomputable def dim13Point (i : Nat) (k : Fin 13) : Int :=
  PackedGram.value (dim13Column k) i

noncomputable def dim13Limit : List Nat :=
  [0, 0, 0, 0, (1 <<< 1146) - 1, 0, 0, (1 <<< 1146) - 1]

noncomputable def dim13RowCheck (i : Nat) : Bool :=
  let p := dim13Point i
  let a := PackedGram.linear (dim13_weight p) dim13Column
  (dot (dim13_weight p) p == 288) &&
    (PackedGram.greater a.pos (PackedGram.add a.neg dim13Limit) == 1 <<< i)

noncomputable def dim13CheckBlock (start count : Nat) : Bool :=
  (List.range count).all fun i => dim13RowCheck (start + i)


end KissingCodesCertify
