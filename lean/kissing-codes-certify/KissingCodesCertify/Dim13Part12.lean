module

public import KissingCodesCertify.Dim13Checks

@[expose] public section

namespace KissingCodesCertify

theorem dim13_part_12 : dim13CheckBlock 600 50 = true := by decide +kernel

end KissingCodesCertify
