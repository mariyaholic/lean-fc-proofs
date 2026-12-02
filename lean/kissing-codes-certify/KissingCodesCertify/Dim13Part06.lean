module

public import KissingCodesCertify.Dim13Checks

@[expose] public section

namespace KissingCodesCertify

theorem dim13_part_06 : dim13CheckBlock 300 50 = true := by decide +kernel

end KissingCodesCertify
