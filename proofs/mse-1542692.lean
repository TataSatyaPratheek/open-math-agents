import OMAStatements.S_mse_1542692
-- Upstream: lefttosolve statements/mse-1542692.lean (declaration OMA.S_mse_1542692.main)
-- Credit: @TataSatyaPratheek
-- Idea: telescoping: 1/((i+1)(i+2)) = 1/(i+1) - 1/(i+2), partial sums 1 - 1/(n+1) tend to 1.
open OMA.S_mse_1542692 in
theorem OMA.solution : type_of% @OMA.S_mse_1542692.main := by
  have hs : ∀ n : ℕ, ∑ i ∈ Finset.range n, area i = 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      unfold area
      push_cast
      field_simp
      ring
  refine ⟨hs, ?_⟩
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by unfold area; positivity)]
  simp_rw [hs]
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (1 : ℝ)
  simpa using this
