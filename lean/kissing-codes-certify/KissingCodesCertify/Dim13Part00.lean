module

public import KissingCodesCertify.Dim13Checks

@[expose] public section

namespace KissingCodesCertify

theorem dim13_part_00 : dim13CheckBlock 0 50 = true := by decide +kernel

end KissingCodesCertify
