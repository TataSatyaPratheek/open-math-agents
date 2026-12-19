import OMAStatements.S_mo_146966
-- Upstream: lefttosolve statements/mo-146966.lean (declaration OMA.S_mo_146966.main)
-- Credit: @TataSatyaPratheek
-- Idea: ultrafilter lemma, as in Mathlib (Filter.exists_ultrafilter_le).
open OMA.S_mo_146966 in
theorem OMA.solution : type_of% @OMA.S_mo_146966.main := by
  intro α f hf
  exact Filter.exists_ultrafilter_le f
