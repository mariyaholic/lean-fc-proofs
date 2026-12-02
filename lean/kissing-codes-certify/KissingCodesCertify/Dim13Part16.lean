module

public import KissingCodesCertify.Dim13Checks

@[expose] public section

namespace KissingCodesCertify

theorem dim13_part_16 : dim13CheckBlock 800 50 = true := by decide +kernel

end KissingCodesCertify
