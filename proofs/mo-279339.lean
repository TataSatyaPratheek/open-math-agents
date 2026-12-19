import OMAStatements.S_mo_279339
-- Upstream: lefttosolve statements/mo-279339.lean (declaration OMA.S_mo_279339.main)
-- Credit: @TataSatyaPratheek
-- Cauchy-Schwarz (Mathlib abs_real_inner_le_norm).

namespace OMA.PMo279339
end OMA.PMo279339

open OMA.S_mo_279339 in
theorem OMA.solution : type_of% @OMA.S_mo_279339.main := by
  intro H _ _ x y
  exact abs_real_inner_le_norm x y
