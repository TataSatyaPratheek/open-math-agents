import OMAStatements.S_mo_413403
-- Upstream: lefttosolve statements/mo-413403.lean (declaration OMA.S_mo_413403.main)
-- Credit: @TataSatyaPratheek
-- Idea: exp(a(t - z)) = exp(a(z0 - z)) exp(a(t - z0)); pull the constant out of the interval integral.
theorem OMA.solution : type_of% @OMA.S_mo_413403.main := by
  intro a z₀ lo hi f hz z
  have hfun : (fun t : ℝ => Complex.exp (a * ((t : ℂ) - z)) * f t) =
      fun t : ℝ => Complex.exp (a * (z₀ - z)) * (Complex.exp (a * ((t : ℂ) - z₀)) * f t) := by
    funext t
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [hfun, intervalIntegral.integral_const_mul, hz, mul_zero]
