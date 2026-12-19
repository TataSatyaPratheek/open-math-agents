import OMAStatements.S_mo_121251
-- Upstream: lefttosolve statements/mo-121251.lean (declaration OMA.S_mo_121251.main)
-- Credit: @TataSatyaPratheek
-- Countable subadditivity of measures (Mathlib measure_iUnion_null).

open OMA.S_mo_121251 in
theorem OMA.solution : type_of% @OMA.S_mo_121251.main := by
  intro α _ μ s hs
  exact MeasureTheory.measure_iUnion_null hs
