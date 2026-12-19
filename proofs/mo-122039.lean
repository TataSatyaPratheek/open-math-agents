import OMAStatements.S_mo_122039
-- Upstream: lefttosolve statements/mo-122039.lean (declaration OMA.S_mo_122039.main)
-- Credit: @TataSatyaPratheek
-- Direct from Mathlib's characterisation Subgroup.mem_zpowers_iff.

open OMA.S_mo_122039 in
theorem OMA.solution : type_of% @OMA.S_mo_122039.main := by
  intro G _ a g
  exact Subgroup.mem_zpowers_iff
