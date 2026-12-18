import OMAStatements.S_mo_135078
-- Upstream: lefttosolve statements/mo-135078.lean (declaration OMA.S_mo_135078.main)
-- Credit: @TataSatyaPratheek
-- Idea: Mathlib integral_exp_mul_complex on [0, T]; the constant integral is T.
theorem OMA.solution : type_of% @OMA.S_mo_135078.main := by
  refine ⟨fun a ha T => ?_, fun T => ?_⟩
  · rw [integral_exp_mul_complex ha]
    simp
  · simp
