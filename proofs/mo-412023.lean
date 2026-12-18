import OMAStatements.S_mo_412023
-- Upstream: lefttosolve statements/mo-412023.lean (declaration OMA.S_mo_412023.main)
-- Credit: @TataSatyaPratheek
-- Idea: in a commutative group every commutator is 1, so derivedSeries (m+1) = [D_m, D_m] is trivial.
theorem OMA.solution : type_of% @OMA.S_mo_412023.main := by
  intro G _ k hk x
  constructor
  · intro hx
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [derivedSeries_succ] at hx
    have hle : ⁅derivedSeries G m, derivedSeries G m⁆ ≤ ⊥ := by
      rw [Subgroup.commutator_le]
      intro g₁ _ g₂ _
      rw [Subgroup.mem_bot, commutatorElement_def, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
      exact mul_comm _ _
    exact (Subgroup.mem_bot).1 (hle hx)
  · rintro rfl
    exact one_mem _
