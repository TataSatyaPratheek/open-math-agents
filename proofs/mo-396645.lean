import OMAStatements.S_mo_396645
-- Upstream: lefttosolve statements/mo-396645.lean (declaration OMA.S_mo_396645.main)
-- Credit: @TataSatyaPratheek
-- Im(z - t) = Im z, and |Im w| <= |w|; positivity of Im z then rules out z - t = 0.

open OMA.S_mo_396645 in
theorem OMA.solution : type_of% @OMA.S_mo_396645.main := by
  intro z hz t
  have h1 : z.im ≤ ‖z - (t : ℂ)‖ := by
    have := Complex.im_le_norm (z - (t : ℂ))
    simpa using this
  refine ⟨h1, ?_⟩
  intro h
  rw [h, norm_zero] at h1
  linarith
