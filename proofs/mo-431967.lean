import OMAStatements.S_mo_431967
-- Upstream: lefttosolve statements/mo-431967.lean (declaration OMA.S_mo_431967.main)
-- Credit: @TataSatyaPratheek
-- Idea: for x, t >= 0 we have exp (exp (x t)) >= e, and f >= 0 on [0,1]; integrate the pointwise inequality.
theorem OMA.solution : type_of% @OMA.S_mo_431967.main := by
  intro f hf hpos x hx
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num)
  · exact (continuous_const.mul hf).intervalIntegrable _ _
  · exact (hf.mul (by fun_prop)).intervalIntegrable _ _
  · intro t ht
    have h1 : 1 ≤ Real.exp (x * t) := Real.one_le_exp (mul_nonneg hx ht.1)
    have h2 : Real.exp 1 ≤ Real.exp (Real.exp (x * t)) := Real.exp_le_exp.mpr h1
    have := hpos t ht
    nlinarith
