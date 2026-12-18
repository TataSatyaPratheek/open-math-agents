import OMAStatements.S_mse_2069657
-- Upstream: lefttosolve statements/mse-2069657.lean (declaration OMA.S_mse_2069657.main)
-- Credit: @TataSatyaPratheek
-- Idea: j = 432/t with t = a(1-a), so (j-1728)/j = 1 - 4t = (1-2a)^2; for k < -864, s = sqrt(4k^2-1728^2) < -2k gives d > 0, and d solves the quadratic by s^2 = 4k^2 - 1728^2.
open OMA.S_mse_2069657 in
theorem OMA.solution : type_of% @OMA.S_mse_2069657.main := by
  constructor
  · intro a j ha h
    have hj : j = 432 * (1 / (a * (1 - a))) := by rw [h]; ring
    have e : (1 - 2 * a) ^ 2 = 1 - 4 * (a * (1 - a)) := by ring
    rw [hj, e]
    generalize a * (1 - a) = t at ha ⊢
    field_simp
    ring
  · intro k hk
    unfold d
    have hpos : (0 : ℝ) ≤ 4 * k ^ 2 - 1728 ^ 2 := by nlinarith
    have hs2 := Real.sq_sqrt hpos
    have hs0 := Real.sqrt_nonneg (4 * k ^ 2 - 1728 ^ 2)
    generalize Real.sqrt (4 * k ^ 2 - 1728 ^ 2) = s at *
    have hlt : s < -2 * k := by
      by_contra hc
      push_neg at hc
      nlinarith
    have q : (-(2 * k + s) / 1728) ^ 2 + (k / 432) * (-(2 * k + s) / 1728) + 1 = 0 := by
      linear_combination (1 / 1728 ^ 2) * hs2
    refine ⟨by apply div_pos <;> linarith, q, ?_⟩
    have hm : (-(2 * k + s) / 1728) * (-(-(2 * k + s) / 1728) - k / 432) = 1 := by
      linear_combination -q
    rw [inv_eq_of_mul_eq_one_right hm]
    ring
