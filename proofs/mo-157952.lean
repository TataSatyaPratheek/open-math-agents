import OMAStatements.S_mo_157952
-- Upstream: lefttosolve statements/mo-157952.lean (declaration OMA.S_mo_157952.main)
-- Credit: @TataSatyaPratheek
-- Mathlib: Haar measure is left invariant, haarMeasure_self, and uniqueness haarMeasure_eq_iff.

open OMA.S_mo_157952 in
theorem OMA.solution : type_of% @OMA.S_mo_157952.main := by
  intro G _ _ _ _ _ _ K₀
  refine ⟨inferInstance, MeasureTheory.Measure.haarMeasure_self, ?_⟩
  intro mu _ _
  exact (MeasureTheory.Measure.haarMeasure_eq_iff K₀ mu).symm
