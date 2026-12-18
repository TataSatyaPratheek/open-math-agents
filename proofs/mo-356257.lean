import OMAStatements.S_mo_356257
-- Upstream: lefttosolve statements/mo-356257.lean (declaration OMA.S_mo_356257.main)
-- Credit: @TataSatyaPratheek
-- Idea: 2x2 determinant formula det !![a,b;c,d] = a d - b c.
theorem OMA.solution : type_of% @OMA.S_mo_356257.main := by
  intro a b
  simp only [Matrix.det_fin_two_of]
  refine ⟨by ring, by ring, ?_⟩
  constructor
  · intro h
    constructor
    · rintro rfl; simp at h
    · rintro rfl; simp at h
  · rintro ⟨ha, hb⟩
    have : a * b ≠ 0 := mul_ne_zero ha hb
    intro h; apply this; linarith
