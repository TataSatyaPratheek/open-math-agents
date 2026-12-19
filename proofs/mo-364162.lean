import OMAStatements.S_mo_364162
-- Upstream: lefttosolve statements/mo-364162.lean (declaration OMA.S_mo_364162.main)
-- Credit: @TataSatyaPratheek
-- infDist is a nonnegative real and vanishes on members of the set.

namespace OMA.PMo364162
end OMA.PMo364162

open OMA.S_mo_364162 in
theorem OMA.solution : type_of% @OMA.S_mo_364162.main := by
  intro K _ f S
  exact ⟨Metric.infDist_nonneg, fun h => Metric.infDist_zero_of_mem h⟩
