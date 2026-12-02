module

public import KissingCodesCertify.Dim13Checks

@[expose] public section

namespace KissingCodesCertify

theorem dim13_part_04 : dim13CheckBlock 200 50 = true := by decide +kernel

end KissingCodesCertify
