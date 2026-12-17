import OMAStatements.S_mo_417131
-- Upstream: lefttosolve statements/mo-417131.lean (declaration OMA.S_mo_417131.main), statement PR #168177
-- Credit: @TataSatyaPratheek
open OMA.S_mo_417131 in
theorem OMA.solution : type_of% @OMA.S_mo_417131.main := by
  rintro ⟨V, hV, hdeck, h1, hn⟩
  let g : ℝ → ℝ := fun t => (V (t, 0)).2
  have hg : Continuous g := by
    show Continuous fun t : ℝ => (V (t, 0)).2
    fun_prop
  have hsq : ∀ t, g t ^ 2 = 1 := by
    intro t
    have := hn (t, 0)
    rw [h1] at this
    simpa [g] using this
  have h01 : g 1 = - g 0 := by
    have := hdeck (0, 0)
    have e : deck ((0 : ℝ), (0 : ℝ)) = (1, 0) := by simp [deck]
    rw [e] at this
    simp [g, this, linearPart]
  have h0 : (0 : ℝ) ∈ Set.uIcc (g 0) (g 1) := by
    rw [h01, Set.mem_uIcc]
    rcases le_total 0 (g 0) with h | h
    · right; constructor <;> linarith
    · left; constructor <;> linarith
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hg.continuousOn h0
  have := hsq t
  rw [ht] at this
  norm_num at this
