module

public import MubPhaseCertify.TraceTable
public import MubPhaseCertify.PhaseTables
meta import MubPhaseCertify.TraceTable
meta import MubPhaseCertify.PhaseTables

@[expose] public section

namespace MubPhaseCertify

private noncomputable def traces : Array (Array FourierTrace) := by_elab
  traceTableExpr [3,3,3,2,2] 6 PhaseVectors.d108Table

theorem dim108_spectrum_table : spectrumCheck 108 6 [3,3,3,2,2] PhaseVectors.d108Table = true := by
  apply spectrum_of_packed [3,3,3,2,2] _ _ (by decide +kernel) (by decide)
    (fun a b => traces[a]![b-(a+1)]!)
  decide +kernel

theorem dim108_spectrum : spectrumCheck 108 6 [3,3,3,2,2] PhaseVectors.d108 = true := by
  apply spectrumCheck_congr _ _ _ _ _ _ dim108_spectrum_table
  intro a ha r hr
  exact (PhaseVectors.d108Table_eq_source ⟨a, ha⟩ ⟨r, hr⟩).symm
end MubPhaseCertify
