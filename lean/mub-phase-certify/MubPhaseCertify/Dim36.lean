module

public import MubPhaseCertify.Fourier

@[expose] public section

namespace MubPhaseCertify

theorem dim36_spectrum : spectrumCheck 36 6 [3,3,2,2] PhaseVectors.d36 = true := by
  decide +kernel

end MubPhaseCertify
