import OMAStatements.S_mo_297439
-- Upstream: lefttosolve statements/mo-297439.lean (declaration OMA.S_mo_297439.main)
-- Credit: @TataSatyaPratheek
-- Idea: expand normSq, re and im of z * conj w; polynomial identity.
theorem OMA.solution : type_of% @OMA.S_mo_297439.main := by
  intro z w
  simp only [Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring
