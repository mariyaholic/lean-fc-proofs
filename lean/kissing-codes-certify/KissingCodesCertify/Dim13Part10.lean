module

public import KissingCodesCertify.Dim13Checks

@[expose] public section

namespace KissingCodesCertify

theorem dim13_part_10 : dim13CheckBlock 500 50 = true := by decide +kernel

end KissingCodesCertify
