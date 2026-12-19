import OMAStatements.S_mo_397315
-- Upstream: lefttosolve statements/mo-397315.lean (declaration OMA.S_mo_397315.main)
-- Credit: @TataSatyaPratheek
-- Lebesgue decomposition (Mathlib Measure.singularPart_add_rnDeriv).

namespace OMA.PMo397315
end OMA.PMo397315

open OMA.S_mo_397315 in
theorem OMA.solution : type_of% @OMA.S_mo_397315.main := by
  intro α _ mu nu _
  exact MeasureTheory.Measure.singularPart_add_rnDeriv mu nu
