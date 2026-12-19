import OMAStatements.S_mo_126788
-- Upstream: lefttosolve statements/mo-126788.lean (declaration OMA.S_mo_126788.main)
-- Credit: @TataSatyaPratheek
-- Banach-Steinhaus (Mathlib banach_steinhaus).

namespace OMA.PMo126788
end OMA.PMo126788

open OMA.S_mo_126788 in
theorem OMA.solution : type_of% @OMA.S_mo_126788.main := by
  intro E F _ _ _ _ _ ι g h
  exact banach_steinhaus h
