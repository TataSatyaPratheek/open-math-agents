import OMAStatements.S_mo_34968
-- Upstream: lefttosolve statements/mo-34968.lean (declaration OMA.S_mo_34968.main)
-- Credit: @TataSatyaPratheek
-- Idea: ||x - y|| <= ||x|| + ||y|| and (||x||+||y||)^2 <= 2(||x||^2+||y||^2) <= 4; x = 1, y = -1 attains 2.
theorem OMA.solution : type_of% @OMA.S_mo_34968.main := by
  refine ⟨fun E _ _ x y h => ?_, ⟨1, -1, by norm_num, by norm_num⟩⟩
  have h1 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  have hs : ‖x‖ + ‖y‖ ≤ 2 := by nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  linarith
