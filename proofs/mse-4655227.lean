import OMAStatements.S_mse_4655227
-- Upstream: lefttosolve statements/mse-4655227.lean (declaration OMA.S_mse_4655227.main)
-- Credit: @TataSatyaPratheek
-- Idea: arccos is strictly antitone; cos(pi/3) = 1/2 > 1/3 > (sqrt 5 - 1)/4 = cos(2pi/5); then 5 theta < 2 pi < 6 theta.
open OMA.S_mse_4655227 in
theorem OMA.solution : type_of% @OMA.S_mse_4655227.main := by
  have hpi := Real.pi_pos
  have h1 : Real.pi / 3 < Real.arccos (1 / 3) := by
    have e : Real.arccos (1 / 2) = Real.pi / 3 := by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith)]
    rw [← e]
    exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  have h2 : Real.arccos (1 / 3) < 2 * Real.pi / 5 := by
    have hc : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
      rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
      have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
      linear_combination (1 / 8) * h5
    have hs : Real.sqrt 5 < 7 / 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have e : Real.arccos (Real.cos (2 * Real.pi / 5)) = 2 * Real.pi / 5 :=
      Real.arccos_cos (by positivity) (by linarith)
    rw [← e, hc]
    exact Real.arccos_lt_arccos (by nlinarith [Real.sqrt_nonneg 5]) (by linarith) (by norm_num)
  refine ⟨h1, h2, fun n hn => ?_⟩
  have hθ : 0 < Real.arccos (1 / 3) := by linarith
  rcases Nat.lt_or_ge n 6 with h | h
  · have : (n : ℝ) ≤ 5 := by exact_mod_cast (by omega : n ≤ 5)
    nlinarith
  · have : (6 : ℝ) ≤ n := by exact_mod_cast h
    nlinarith
