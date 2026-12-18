import OMAStatements.S_mse_4265002
-- Upstream: lefttosolve statements/mse-4265002.lean (declaration OMA.S_mse_4265002.main)
-- Credit: @TataSatyaPratheek
-- Idea: both identities are linear combinations of the three hypotheses (linear_combination).
open OMA.S_mse_4265002 in
theorem OMA.solution : type_of% @OMA.S_mse_4265002.main := by
  intro n q s t i k hi h₁ h₂ h₃
  constructor
  · linear_combination q * h₂ - (q - 1) * h₁ + i * h₃
  · rw [eq_div_iff (mul_ne_zero two_ne_zero hi)]
    linear_combination (-i) * h₁ - 2 * h₂
