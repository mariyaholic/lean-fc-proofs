module

public import KissingCodesCertify.Dim13Checks

@[expose] public section

namespace KissingCodesCertify

theorem dim13_part_01 : dim13CheckBlock 50 50 = true := by decide +kernel

end KissingCodesCertify
