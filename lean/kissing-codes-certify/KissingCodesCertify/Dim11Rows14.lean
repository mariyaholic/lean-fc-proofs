import KissingCodesCertify.Dim11Packed
namespace KissingCodesCertify.Dim11Packed

theorem rows14 : ∀ i : Fin 20, checkRow ⟨280 + i.val, by omega⟩ := by
  exact of_decide_eq_true rfl

end KissingCodesCertify.Dim11Packed
