import OMAStatements.S_mo_200925
-- Upstream: lefttosolve statements/mo-200925.lean (declaration OMA.S_mo_200925.main)
-- Credit: @TataSatyaPratheek
-- Idea: each term (a i j / sqrt n)^2 equals 1/n, and there are n^2 terms.
theorem OMA.solution : type_of% @OMA.S_mo_200925.main := by
  intro n a hn ha
  have hs : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hpos : (n : ℝ) ≠ 0 := by positivity
  simp only [div_pow, ha, hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
