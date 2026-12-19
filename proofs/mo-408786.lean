import OMAStatements.S_mo_408786
-- Upstream: lefttosolve statements/mo-408786.lean (declaration OMA.S_mo_408786.main)
-- Credit: @TataSatyaPratheek
-- Basic sup-norm facts (BoundedContinuousFunction.norm_coe_le_norm, norm_add_le).

namespace OMA.PMo408786
end OMA.PMo408786

open OMA.S_mo_408786 in
theorem OMA.solution : type_of% @OMA.S_mo_408786.main := by
  intro X _ f g
  exact ⟨fun x => f.norm_coe_le_norm x, norm_add_le f g⟩
