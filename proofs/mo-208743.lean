import OMAStatements.S_mo_208743
-- Upstream: lefttosolve statements/mo-208743.lean (declaration OMA.S_mo_208743.main)
-- Credit: @TataSatyaPratheek
-- Idea: Mathlib's integral_gaussian_Ioi at b = 1.
theorem OMA.solution : type_of% @OMA.S_mo_208743.main := by
  have := integral_gaussian_Ioi 1
  simpa using this
