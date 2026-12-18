import OMAStatements.S_mo_372469
-- Upstream: lefttosolve statements/mo-372469.lean (declaration OMA.S_mo_372469.main)
-- Credit: @TataSatyaPratheek
-- Idea: <v,v> = |v|^2 and <v,-v> = -|v|^2, so the arguments are 1 and -1.
theorem OMA.solution : type_of% @OMA.S_mo_372469.main := by
  intro E _ _ v hv
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  constructor
  · rw [real_inner_self_eq_norm_mul_norm, div_self (mul_ne_zero hn hn), Real.arccos_one]
  · rw [inner_neg_right, real_inner_self_eq_norm_mul_norm, norm_neg, neg_div,
      div_self (mul_ne_zero hn hn), Real.arccos_neg_one]
