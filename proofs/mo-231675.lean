import OMAStatements.S_mo_231675
-- Upstream: lefttosolve statements/mo-231675.lean (declaration OMA.S_mo_231675.main)
-- Credit: @TataSatyaPratheek
-- Idea: x/d <= t iff x <= d t for d > 0 (div_le_iff), and card (Icc 0 N) = N + 1.
theorem OMA.solution : type_of% @OMA.S_mo_231675.main := by
  intro d t hd
  refine ⟨fun x => ?_, by simp⟩
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hd']
  constructor
  · intro h
    have : (x:ℝ) ≤ ((d * t : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · intro h
    have : (x:ℝ) ≤ ((d * t : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    linarith
