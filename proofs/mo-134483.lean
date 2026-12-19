import OMAStatements.S_mo_134483
-- Upstream: lefttosolve statements/mo-134483.lean (declaration OMA.S_mo_134483.main)
-- Credit: @TataSatyaPratheek
-- Idea: n • v = (n : ℚ) • v and (n : ℚ) is invertible, so v = 0.
open OMA.S_mo_134483 in
theorem OMA.solution : type_of% @OMA.S_mo_134483.main := by
  intro V _ _ n v hn h
  have hq : ((n : ℚ)) • v = 0 := by rw [Nat.cast_smul_eq_nsmul]; exact h
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have := congrArg (fun w => ((n : ℚ)⁻¹) • w) hq
  simpa [smul_smul, inv_mul_cancel₀ hn'] using this
