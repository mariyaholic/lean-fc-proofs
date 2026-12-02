module

public import MubPhaseCertify.TraceTable
public import MubPhaseCertify.PhaseTables
meta import MubPhaseCertify.TraceTable
meta import MubPhaseCertify.PhaseTables

@[expose] public section

namespace MubPhaseCertify

private noncomputable def traces : Array (Array FourierTrace) := by_elab
  traceTableExpr [3,2,2,2,2,2] 5 PhaseVectors.d96Table

theorem dim96_spectrum_table : spectrumCheck 96 5 [3,2,2,2,2,2] PhaseVectors.d96Table = true := by
  apply spectrum_of_packed [3,2,2,2,2,2] _ _ (by decide +kernel) (by decide)
    (fun a b => traces[a]![b-(a+1)]!)
  decide +kernel

theorem dim96_spectrum : spectrumCheck 96 5 [3,2,2,2,2,2] PhaseVectors.d96 = true := by
  apply spectrumCheck_congr _ _ _ _ _ _ dim96_spectrum_table
  intro a ha r hr
  exact (PhaseVectors.d96Table_eq_source ⟨a, ha⟩ ⟨r, hr⟩).symm
end MubPhaseCertify
