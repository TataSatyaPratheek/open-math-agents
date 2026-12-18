import OMAStatements.S_mse_4263930
-- Upstream: lefttosolve statements/mse-4263930.lean (declaration OMA.S_mse_4263930.main)
-- Credit: @TataSatyaPratheek
-- Idea: if 2^r < m < t the gap is (t-m-1)(m+2^r) >= 0; if t < m < 2^r it is (2^r-m-1)(m+t) >= 0.
open OMA.S_mse_4263930 in
theorem OMA.solution : type_of% @OMA.S_mse_4263930.main := by
  intro m t r ht hm
  have hA : (0 : ℤ) < 2 ^ r := by positivity
  rcases lt_trichotomy ((2 : ℤ) ^ r) t with h | h | h
  · rw [min_eq_left h.le, max_eq_right h.le] at hm
    rw [min_eq_left h.le, abs_of_neg (by linarith)]
    have h1 : (0 : ℤ) ≤ t - m - 1 := by linarith [hm.2]
    nlinarith [mul_nonneg h1 (by linarith [hm.1] : (0 : ℤ) ≤ m + 2 ^ r)]
  · rw [h, min_self, max_self] at hm; linarith [hm.1, hm.2]
  · rw [min_eq_right h.le, max_eq_left h.le] at hm
    rw [min_eq_right h.le, abs_of_pos (by linarith)]
    have h1 : (0 : ℤ) ≤ 2 ^ r - m - 1 := by linarith [hm.2]
    nlinarith [mul_nonneg h1 (by linarith [hm.1] : (0 : ℤ) ≤ m + t)]
