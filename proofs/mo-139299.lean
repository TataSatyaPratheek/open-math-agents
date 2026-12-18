import OMAStatements.S_mo_139299
-- Upstream: lefttosolve statements/mo-139299.lean (declaration OMA.S_mo_139299.main)
-- Credit: @TataSatyaPratheek
-- Idea: t = sqrt(1/2): on the unit circle x^2+xy+y^2 = 1 + xy <= 3/2 = 3 t^2 since (x-y)^2 >= 0.
theorem OMA.solution : type_of% @OMA.S_mo_139299.main := by
  refine ⟨Real.sqrt (1/2), ?_, ?_⟩
  · rw [Real.sq_sqrt (by norm_num)]; norm_num
  · intro x y h
    have ht : Real.sqrt (1/2) ^ 2 = 1/2 := Real.sq_sqrt (by norm_num)
    have ht' : Real.sqrt (1/2) * Real.sqrt (1/2) = 1/2 := Real.mul_self_sqrt (by norm_num)
    rw [ht, ht']
    nlinarith [sq_nonneg (x - y)]
