import OMAStatements.S_mo_92112
-- Upstream: lefttosolve statements/mo-92112.lean (declaration OMA.S_mo_92112.main)
-- Credit: @TataSatyaPratheek
-- Idea: s x = s y gives s (x - y) = 0 in the field ZMod p, and x - y is nonzero.
theorem OMA.solution : type_of% @OMA.S_mo_92112.main := by
  intro p hp x y s t hxy hst h
  subst hst
  have := Fact.mk hp
  have h0 : s * (x - y) = 0 := by rw [mul_sub, h, sub_self]
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact ⟨h1, h1⟩
  · exact absurd (sub_eq_zero.mp h1) hxy
