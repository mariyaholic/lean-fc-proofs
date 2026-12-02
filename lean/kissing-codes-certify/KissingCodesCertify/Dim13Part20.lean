module

public import KissingCodesCertify.Dim13Checks

@[expose] public section

namespace KissingCodesCertify

theorem dim13_part_20 : dim13CheckBlock 1000 50 = true := by decide +kernel

end KissingCodesCertify
