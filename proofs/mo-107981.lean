import OMAStatements.S_mo_107981
-- Upstream: lefttosolve statements/mo-107981.lean (declaration OMA.S_mo_107981.main)
-- Credit: @TataSatyaPratheek
-- Idea: lo, hi are the roots of q s X^2 - X + p s; verify via d^2 = 1 - 4pqs^2 after multiplying by 4qs.
theorem OMA.solution : type_of% @OMA.S_mo_107981.main := by
  intro p q s hqs hd
  dsimp only
  set d := Real.sqrt (1-4*p*q*s^2) with hd_def
  have hd2 : d ^ 2 = 1 - 4*p*q*s^2 := Real.sq_sqrt hd
  have hdn : 0 ≤ d := Real.sqrt_nonneg _
  have hqs0 : q * s ≠ 0 := ne_of_gt hqs
  have h4 : (4*q*s) ≠ 0 := by intro h0; nlinarith
  have h2 : (2*q*s) ≠ 0 := by intro h0; nlinarith
  set L := (1-d)/(2*q*s) with hL_def
  set H := (1+d)/(2*q*s) with hH_def
  have hL : 2*q*s*L = 1 - d := by rw [hL_def]; exact mul_div_cancel₀ (1 - d) h2
  have hH : 2*q*s*H = 1 + d := by rw [hH_def]; exact mul_div_cancel₀ (1 + d) h2
  refine ⟨?_, ?_, ?_⟩
  · apply mul_left_cancel₀ h4
    linear_combination (2 - (2*q*s*L) - (1-d)) * hL - hd2
  · apply mul_left_cancel₀ h4
    linear_combination (2 - (2*q*s*H) - (1+d)) * hH - hd2
  · rw [hL_def, hH_def, div_le_div_iff_of_pos_right (by nlinarith)]
    linarith
