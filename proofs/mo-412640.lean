import OMAStatements.S_mo_412640
-- Upstream: lefttosolve statements/mo-412640.lean (declaration OMA.S_mo_412640.main)
-- Credit: @TataSatyaPratheek
-- Idea: the integral equals cos x - cos (x + L), whose absolute value is at most 2.
theorem OMA.solution : type_of% @OMA.S_mo_412640.main := by
  intro x L hL
  have hI : (∫ y : ℝ in (0 : ℝ)..L, Real.sin (x + y)) = Real.cos x - Real.cos (x + L) := by
    rw [intervalIntegral.integral_comp_add_left Real.sin x, integral_sin, add_zero]
  rw [hI, abs_div, abs_of_pos hL]
  gcongr
  have := Real.neg_one_le_cos x
  have := Real.cos_le_one x
  have := Real.neg_one_le_cos (x + L)
  have := Real.cos_le_one (x + L)
  rw [abs_le]
  constructor <;> linarith
