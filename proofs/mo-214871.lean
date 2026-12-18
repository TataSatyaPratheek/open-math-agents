import OMAStatements.S_mo_214871
-- Upstream: lefttosolve statements/mo-214871.lean (declaration OMA.S_mo_214871.main)
-- Credit: @TataSatyaPratheek
-- Idea: parallelogram law: |x+y|^2 + |x-y|^2 = 2|x|^2 + 2|y|^2 <= 4; the second part is 2 <= m.
theorem OMA.solution : type_of% @OMA.S_mo_214871.main := by
  refine ⟨fun x₁ x₂ y₁ y₂ hx hy => ?_, fun m hm h => ?_⟩
  · by_contra hc
    push_neg at hc
    nlinarith [hc.1, hc.2]
  · have h2 : (2 : ℝ) ≤ m := by rcases h with h | h <;> norm_num at h <;> linarith
    linarith
