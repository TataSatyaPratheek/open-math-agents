import OMAStatements.S_mo_115747
-- Upstream: lefttosolve statements/mo-115747.lean (declaration OMA.S_mo_115747.main)
-- Credit: @TataSatyaPratheek
-- Independent L² variables are uncorrelated (Mathlib IndepFun.variance_add).

namespace OMA.PMo115747
end OMA.PMo115747

open OMA.S_mo_115747 in
theorem OMA.solution : type_of% @OMA.S_mo_115747.main := by
  intro Ω _ μ X Y hX hY h
  exact h.variance_add hX hY
