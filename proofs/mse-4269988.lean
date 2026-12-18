import OMAStatements.S_mse_4269988
-- Upstream: lefttosolve statements/mse-4269988.lean (declaration OMA.S_mse_4269988.main)
-- Credit: @TataSatyaPratheek
-- Idea: an integer strictly between 2^r and t forces |2^r - t| >= 2; witness p=5, k=1, m=7, r=2, t=11 (49 = 5 + 4*11).
open OMA.S_mse_4269988 in
theorem OMA.solution : type_of% @OMA.S_mse_4269988.main := by
  refine ⟨fun m t r h1 h2 => ?_, ⟨5, 1, 7, 2, 11, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  rcases le_total ((2 : ℤ) ^ r) t with h | h
  · rw [min_eq_left h, max_eq_right h] at *
    rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right h, max_eq_left h] at *
    rw [abs_of_nonneg (by linarith)]
    linarith
