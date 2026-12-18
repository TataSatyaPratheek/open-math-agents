import OMAStatements.S_mse_3626667
-- Upstream: lefttosolve statements/mse-3626667.lean (declaration OMA.S_mse_3626667.main)
-- Credit: @TataSatyaPratheek
-- Idea: for k = 1, sigma(q) = q+1 and i divides it, so 2n^2 = i(q+1) <= (q+1)^2 <= n^2, impossible.
open OMA.S_mse_3626667 in
theorem OMA.solution : type_of% @OMA.S_mse_3626667.main := by
  intro q k n i hq hqn hprod hdiv hk
  subst hk
  have hs : ArithmeticFunction.sigma 1 (q ^ 1) = q + 1 := by
    rw [ArithmeticFunction.sigma_apply_prime_pow hq]
    simp [Finset.sum_range_succ, add_comm]
  rw [hs] at hprod hdiv
  have hi : i ≤ q + 1 := Nat.le_of_dvd (by omega) hdiv
  nlinarith [Nat.mul_le_mul hi (le_refl (q + 1)), Nat.mul_le_mul hqn hqn]
