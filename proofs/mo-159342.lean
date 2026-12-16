import OMAStatements.S_mo_159342
-- Upstream: lefttosolve statements/mo-159342.lean (declaration OMA.S_mo_159342.main), statement PR #110745
-- Credit: @TataSatyaPratheek
theorem OMA.solution : type_of% @OMA.S_mo_159342.main := by
  intro A B C k1 k2 _ _ _ _
  exact MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group _ _
