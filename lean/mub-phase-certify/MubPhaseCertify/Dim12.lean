module

public import MubPhaseCertify.Fourier

@[expose] public section

namespace MubPhaseCertify

theorem dim12_spectrum : spectrumCheck 12 4 [6,2] PhaseVectors.d12 = true := by
  decide +kernel

end MubPhaseCertify
