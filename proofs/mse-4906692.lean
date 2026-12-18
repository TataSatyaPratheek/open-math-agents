import OMAStatements.S_mse_4906692
-- Upstream: lefttosolve statements/mse-4906692.lean (declaration OMA.S_mse_4906692.main)
-- Credit: @TataSatyaPratheek
-- Idea: |sin n| >= C n^s gives 1/(n^3 sin^2 n) <= C^-2 n^-(3+2s); this tends to 0 for s > -3/2 and is a summable p-series for s > -1.
open OMA.S_mse_4906692 Filter in
theorem OMA.solution : type_of% @OMA.S_mse_4906692.main := by
  intro C s hC h
  have hnn : ∀ n, 0 ≤ term n := fun n => by unfold term; positivity
  have hbound : ∀ n : ℕ, 0 < n → term n ≤ (C ^ 2)⁻¹ * ((n : ℝ) ^ (3 + 2 * s))⁻¹ := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := h n hn
    have hpos : 0 < C * (n : ℝ) ^ s := mul_pos hC (Real.rpow_pos_of_pos hn' s)
    have hsin : (C * (n : ℝ) ^ s) ^ 2 ≤ (Real.sin n) ^ 2 := by
      rw [← sq_abs (Real.sin n)]
      exact pow_le_pow_left₀ hpos.le h1 2
    have hg : (n : ℝ) ^ (3 + 2 * s) = (n : ℝ) ^ 3 * ((n : ℝ) ^ s) ^ 2 := by
      rw [Real.rpow_add hn', show (2 : ℝ) * s = s * 2 by ring, Real.rpow_mul hn'.le, Real.rpow_two,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    unfold term
    rw [hg, ← mul_inv, one_div]
    apply inv_anti₀ (by positivity)
    have e : C ^ 2 * ((n : ℝ) ^ 3 * ((n : ℝ) ^ s) ^ 2) = (n : ℝ) ^ 3 * (C * (n : ℝ) ^ s) ^ 2 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hsin (by positivity)
  constructor
  · intro hs
    have ht : 0 < 3 + 2 * s := by linarith
    have hlim : Tendsto (fun n : ℕ => (C ^ 2)⁻¹ * ((n : ℝ) ^ (3 + 2 * s))⁻¹) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (-(3 + 2 * s))) atTop (nhds 0) := tendsto_rpow_neg_atTop ht
      have h2 := (h1.comp tendsto_natCast_atTop_atTop).const_mul ((C ^ 2)⁻¹)
      rw [mul_zero] at h2
      refine h2.congr' (Eventually.of_forall fun n => ?_)
      simp only [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg n)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall hnn) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact hbound n hn
  · intro hs
    have ht : 1 < 3 + 2 * s := by linarith
    have hsum : Summable (fun n : ℕ => (C ^ 2)⁻¹ * ((n : ℝ) ^ (3 + 2 * s))⁻¹) :=
      (Real.summable_nat_rpow_inv.2 ht).mul_left _
    refine Summable.of_nonneg_of_le hnn (fun n => ?_) hsum
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [term, Nat.cast_zero]
      rw [Real.zero_rpow (by linarith)]
      simp
    · exact hbound n hn
