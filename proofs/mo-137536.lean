import OMAStatements.S_mo_137536
-- Upstream: lefttosolve statements/mo-137536.lean (declaration OMA.S_mo_137536.main)
-- Credit: @TataSatyaPratheek
-- Unfolding the definition of the torsion subgroup (Mathlib CommGroup.mem_torsion).

namespace OMA.PMo137536
end OMA.PMo137536

open OMA.S_mo_137536 in
theorem OMA.solution : type_of% @OMA.S_mo_137536.main := by
  intro G _ g
  exact CommGroup.mem_torsion g
