import OMAStatements.S_mse_3385196
-- Upstream: lefttosolve statements/mse-3385196.lean (declaration OMA.S_mse_3385196.main)
-- Credit: @TataSatyaPratheek
-- Idea: S / similarity(1,2S) = 4S^2/(2S+1); k(2S+1) = 4S^2 fails for k < 2S and for k >= 2S.
open OMA.S_mse_3385196 in
theorem OMA.solution : type_of% @OMA.S_mse_3385196.main := by
  intro S hS k h
  unfold similarity at h
  have hS' : (0 : ℚ) < S := by exact_mod_cast hS
  simp only [Nat.gcd_one_left, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at h
  rw [div_div_eq_mul_div, div_eq_iff (by positivity)] at h
  have h2 : ((4 * S * S : ℕ) : ℚ) = ((k * (2 * S + 1) : ℕ) : ℚ) := by
    push_cast
    linear_combination h
  have h3 : 4 * S * S = k * (2 * S + 1) := by exact_mod_cast h2
  rcases Nat.lt_or_ge k (2 * S) with hk | hk
  · have : k + 1 ≤ 2 * S := hk
    nlinarith
  · nlinarith
