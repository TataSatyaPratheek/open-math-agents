import OMAStatements.S_mse_1726236
-- Upstream: lefttosolve statements/mse-1726236.lean (declaration OMA.S_mse_1726236.main)
-- Credit: @TataSatyaPratheek
-- Idea: split off the last factor of the finite product (Finset.prod_range_succ); (1-1/p)^-1 = p/(p-1).
open OMA.S_mse_1726236 in
theorem OMA.solution : type_of% @OMA.S_mse_1726236.main := by
  refine ⟨fun n => ?_, fun p hp => ?_, fun n hn hnp => ?_⟩
  · unfold product
    apply Finset.prod_pos
    intro p _
    split_ifs with h
    · have h2 : (2 : ℚ) ≤ p := by exact_mod_cast h.two_le
      apply inv_pos.2
      have : 1 / (p : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
      linarith
    · exact one_pos
  · obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
    have hm : (1 : ℚ) ≤ m := by have := hp.two_le; exact_mod_cast (by omega : 1 ≤ m)
    simp only [Nat.add_sub_cancel]
    unfold product
    rw [Finset.prod_range_succ _ (m + 1), if_pos hp]
    push_cast
    have hm0 : (m : ℚ) ≠ 0 := by linarith
    have key : (1 - 1 / ((m : ℚ) + 1))⁻¹ = ((m : ℚ) + 1) / m := by
      have hm1 : (m : ℚ) + 1 ≠ 0 := by linarith
      rw [show (1 : ℚ) - 1 / ((m : ℚ) + 1) = m / ((m : ℚ) + 1) by field_simp; ring, inv_div]
    rw [key]
    generalize (∏ x ∈ Finset.range (m + 1), if Nat.Prime x then (1 - 1 / (x : ℚ))⁻¹ else 1) = P
    have : ((m : ℚ) + 1) * (m : ℚ)⁻¹ = 1 + (m : ℚ)⁻¹ := by
      rw [add_mul, mul_inv_cancel₀ hm0, one_mul]
    rw [show (m : ℚ) + 1 - 1 = m by ring, div_eq_mul_inv, div_eq_mul_inv, this]
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    unfold product
    rw [Finset.prod_range_succ _ (m + 1), if_neg hnp, mul_one]
