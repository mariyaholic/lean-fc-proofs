module

public import AmeMdsCertify.Cert12_5
public import AmeMdsCertify.Cert18_11
public import AmeMdsCertify.Cert18_13
public import AmeMdsCertify.Refutations

@[expose] public section

namespace AmeMdsCertify

/-- Joint existence of the five Pauli tableaux. -/
theorem all_five_ame_2026 :
    Nonempty (Pauli.EvenTableau 5 6 × Pauli.EvenTableau 11 9 × Pauli.OddTableau 11 8 ×
      Pauli.EvenTableau 13 9 × Pauli.OddTableau 13 8) :=
  ⟨ame_12_5, ame_18_11, ame_17_11, ame_18_13, ame_17_13⟩

end AmeMdsCertify
