import OMAStatements.S_mo_381011
-- Upstream: lefttosolve statements/mo-381011.lean (declaration OMA.S_mo_381011.main)
-- Credit: @TataSatyaPratheek
-- Composition of continuous maps is continuous (Mathlib Continuous.comp).

open OMA.S_mo_381011 in
theorem OMA.solution : type_of% @OMA.S_mo_381011.main := by
  intro X Y Z _ _ _ f g
  exact g.continuous.comp f.continuous
