import OMAStatements.S_mo_158836
-- Upstream: lefttosolve statements/mo-158836.lean (declaration OMA.S_mo_158836.main)
-- Credit: @TataSatyaPratheek
-- Idea: the trace of K over itself is the identity, so the condition reads x = 0 and x^k = 0.
theorem OMA.solution : type_of% @OMA.S_mo_158836.main := by
  intro p k hp hk x
  simp only [Algebra.trace_self_apply]
  constructor
  · exact fun h => h.1
  · intro h
    subst h
    exact ⟨rfl, zero_pow (Nat.pos_iff_ne_zero.mp hk)⟩
