import OMAStatements.S_mse_3089560
-- Upstream: lefttosolve statements/mse-3089560.lean (declaration OMA.S_mse_3089560.main)
-- Credit: @TataSatyaPratheek
-- Idea: even i get i/2, odd i get n - i/2; every clause is linear arithmetic after splitting on the parity (omega).
open OMA.S_mse_3089560 in
theorem OMA.solution : type_of% @OMA.S_mse_3089560.main := by
  intro n
  refine ⟨fun i hi => ?_, fun i j hi hj h => ?_, fun v hv => ?_, fun i hi => ?_⟩
  · unfold label; split_ifs <;> omega
  · unfold label at h; split_ifs at h <;> omega
  · by_cases h2 : 2 * v ≤ n
    · refine ⟨2 * v, h2, ?_⟩
      unfold label; split_ifs <;> omega
    · refine ⟨2 * (n - v) + 1, by omega, ?_⟩
      unfold label; split_ifs <;> omega
  · unfold label; split_ifs <;> omega
