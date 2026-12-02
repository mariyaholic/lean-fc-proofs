module

public import KissingCodesCertify.Dim11Packed

@[expose] public section

namespace KissingCodesCertify.Dim11Packed

theorem rows27 : ∀ i : Fin 20, checkRow ⟨540 + i.val, by omega⟩ := by
  exact of_decide_eq_true rfl

end KissingCodesCertify.Dim11Packed
