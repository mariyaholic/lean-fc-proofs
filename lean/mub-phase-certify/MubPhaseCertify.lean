import MubPhaseCertify.Basic
import MubPhaseCertify.Bounds
import MubPhaseCertify.Cyclotomic
import MubPhaseCertify.Dim108
import MubPhaseCertify.Dim12
import MubPhaseCertify.Dim192
import MubPhaseCertify.Dim36
import MubPhaseCertify.Dim48
import MubPhaseCertify.Dim648
import MubPhaseCertify.Dim96
import MubPhaseCertify.Family648
import MubPhaseCertify.Fourier
import MubPhaseCertify.FourierBridge
import MubPhaseCertify.FourierFamily
import MubPhaseCertify.FourierHadamard
import MubPhaseCertify.PhaseTables
import MubPhaseCertify.PhaseVectors
import MubPhaseCertify.Refutations
import MubPhaseCertify.TensorBound
import MubPhaseCertify.TensorProduct

namespace MubPhaseCertify

theorem mub_dim12 : MuAtLeast 12 5 :=
  fourier_lower_bound [6, 2] 4 PhaseVectors.d12
    (by decide) (by decide) (by decide +kernel) dim12_spectrum

theorem mub_dim36 : MuAtLeast 36 7 :=
  fourier_lower_bound [3, 3, 2, 2] 6 PhaseVectors.d36
    (by decide) (by decide) (by decide +kernel) dim36_spectrum

theorem mub_dim48 : MuAtLeast 48 6 :=
  fourier_lower_bound [3, 2, 2, 2, 2] 5 PhaseVectors.d48
    (by decide) (by decide) (gram_of_transform _ (by decide +kernel) (by decide +kernel)) dim48_spectrum

theorem mub_dim96 : MuAtLeast 96 6 :=
  fourier_lower_bound [3, 2, 2, 2, 2, 2] 5 PhaseVectors.d96
    (by decide) (by decide) (gram_of_transform _ (by decide +kernel) (by decide +kernel)) dim96_spectrum

theorem mub_dim108 : MuAtLeast 108 7 :=
  fourier_lower_bound [3, 3, 3, 2, 2] 6 PhaseVectors.d108
    (by decide) (by decide) (gram_of_transform _ (by decide +kernel) (by decide +kernel)) dim108_spectrum

theorem mub_dim192 : MuAtLeast 192 6 :=
  fourier_lower_bound [3, 2, 2, 2, 2, 2, 2] 5 PhaseVectors.d192
    (by decide) (by decide) (gram_of_transform _ (by decide +kernel) (by decide +kernel)) dim192_spectrum

theorem mub_dim648 : MuAtLeast 648 10 := lower_bound_of_family Dim648.family_isMUB

theorem mub_strict_gains :
    (MuAtLeast 12 5 ∧ tensorBound 12 < 5) ∧
    (MuAtLeast 36 7 ∧ tensorBound 36 < 7) ∧
    (MuAtLeast 48 6 ∧ tensorBound 48 < 6) ∧
    (MuAtLeast 96 6 ∧ tensorBound 96 < 6) ∧
    (MuAtLeast 108 7 ∧ tensorBound 108 < 7) ∧
    (MuAtLeast 192 6 ∧ tensorBound 192 < 6) ∧
    (MuAtLeast 648 10 ∧ tensorBound 648 < 10) :=
  ⟨⟨mub_dim12, gain12.2⟩,
    ⟨mub_dim36, gain36.2⟩,
    ⟨mub_dim48, gain48.2⟩,
    ⟨mub_dim96, gain96.2⟩,
    ⟨mub_dim108, gain108.2⟩,
    ⟨mub_dim192, gain192.2⟩,
    ⟨mub_dim648, gain648.2⟩⟩

end MubPhaseCertify
