import OMAStatements.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24
-- Upstream: lefttosolve statements/wp-values-of-the-hermite-constants-for-dimensions-other-than-1-8-and-24.lean (declaration OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.main)
-- Credit: @TataSatyaPratheek
-- Idea: det = -2 (det_fin_three); with a = u+v, b = u+w, c = v+w, a norm < 2 forces a,b,c in {-1,0,1} and a finite case check (omega) gives u = v = w = 0; 2/2^(2/3) = 2^(1/3) by rpow_sub.
open OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24 in
theorem OMA.solution : type_of% @OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.main := by
  have hdet : |basisMatrix.det| = 2 := by
    simp [basisMatrix, Matrix.det_fin_three]
  refine ⟨hdet, fun u v w h => ?_, by simp [latticeNorm], ?_⟩
  · unfold latticeNorm
    by_contra hlt
    push_neg at hlt
    obtain ⟨a, ha⟩ : ∃ a, u + v = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, u + w = b := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, v + w = c := ⟨_, rfl⟩
    rw [ha, hb, hc] at hlt
    have hb2 := sq_nonneg b
    have hc2 := sq_nonneg c
    have ha2 := sq_nonneg a
    have a1 : a ≤ 1 := by nlinarith
    have a2 : -1 ≤ a := by nlinarith
    have b1 : b ≤ 1 := by nlinarith
    have b2 : -1 ≤ b := by nlinarith
    have c1 : c ≤ 1 := by nlinarith
    have c2 : -1 ≤ c := by nlinarith
    interval_cases a <;> interval_cases b <;> interval_cases c <;> omega
  · rw [hdet]
    push_cast
    rw [show (1 / 3 : ℝ) = 1 - 2 / 3 by norm_num, Real.rpow_sub (by norm_num), Real.rpow_one]
