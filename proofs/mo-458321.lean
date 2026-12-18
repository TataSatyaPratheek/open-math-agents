import OMAStatements.S_mo_458321
-- Upstream: lefttosolve statements/mo-458321.lean (declaration OMA.S_mo_458321.main)
-- Credit: @TataSatyaPratheek
-- Idea: linear arithmetic on the two halves of [lo, hi].
theorem OMA.solution : type_of% @OMA.S_mo_458321.main := by
  intro x lo hi h1 h2
  constructor
  · intro h
    exact ⟨by linarith, h2, by ring⟩
  · intro h
    push_neg at h
    exact ⟨h1, by linarith, by ring⟩
