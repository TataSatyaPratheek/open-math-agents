import OMAStatements.S_mo_121589
-- Upstream: lefttosolve statements/mo-121589.lean (declaration OMA.S_mo_121589.main)
-- Credit: @TataSatyaPratheek
-- exp(2πim(τ+1)) = exp(2πimτ)·exp(m·2πi) and exp(m·2πi) = 1.

namespace OMA.PMo121589
end OMA.PMo121589

open OMA.S_mo_121589 in
theorem OMA.solution : type_of% @OMA.S_mo_121589.main := by
  intro m τ
  have h : 2 * (Real.pi : ℂ) * Complex.I * m * (τ + 1)
      = 2 * (Real.pi : ℂ) * Complex.I * m * τ + m * (2 * Real.pi * Complex.I) := by ring
  beta_reduce
  rw [h, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
