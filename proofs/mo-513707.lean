import OMAStatements.S_mo_513707
-- Upstream: lefttosolve statements/mo-513707.lean (declaration OMA.S_mo_513707.main)
-- Credit: @TataSatyaPratheek
-- Idea: h1 gives b = a, h7 then c = a, h6 then a = 0, and h2 gives d = 0.
theorem OMA.solution : type_of% @OMA.S_mo_513707.main := by
  intro G _ a b c d h₁ h₂ h₆ h₇
  have hb : b = a := by
    have h := h₁
    rw [neg_add_eq_zero] at h
    exact h.symm
  subst hb
  have hc : c = b := by
    rw [← sub_eq_zero, ← h₇]
    abel
  subst hc
  have ha : c = 0 := by
    rw [← h₆]
    abel
  subst ha
  refine ⟨rfl, rfl, rfl, ?_⟩
  simpa using h₂
