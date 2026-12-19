import OMAStatements.S_mo_344519
-- Upstream: lefttosolve statements/mo-344519.lean (declaration OMA.S_mo_344519.main)
-- Credit: @TataSatyaPratheek
-- Definition of a simple group (Mathlib IsSimpleGroup.eq_bot_or_eq_top_of_normal).

namespace OMA.PMo344519
end OMA.PMo344519

open OMA.S_mo_344519 in
theorem OMA.solution : type_of% @OMA.S_mo_344519.main := by
  intro G _ _ H hH
  exact IsSimpleGroup.eq_bot_or_eq_top_of_normal H hH
