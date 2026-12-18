import OMAStatements.S_mo_193485
-- Upstream: lefttosolve statements/mo-193485.lean (declaration OMA.S_mo_193485.main)
-- Credit: @TataSatyaPratheek
-- Idea: |c| < r and |1 - c| < r force 1 < 2r by the triangle inequality; the second part takes c0 = 0, c1 = 1.
theorem OMA.solution : type_of% @OMA.S_mo_193485.main := by
  refine ⟨fun c r hr h => ?_, fun r hr => ⟨0, 1, by simpa using hr, by simpa using hr⟩⟩
  obtain ⟨h1, h2⟩ := h
  rw [abs_lt] at h1 h2
  linarith [h1.1, h1.2, h2.1, h2.2]
