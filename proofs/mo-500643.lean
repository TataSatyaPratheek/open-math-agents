import OMAStatements.S_mo_500643
-- Upstream: lefttosolve statements/mo-500643.lean (declaration OMA.S_mo_500643.main)
-- Credit: @TataSatyaPratheek
-- Idea of the disproof: in the plane the kernel 1/|y|^2 is not locally integrable (each dyadic annulus
-- r/2 <= |y| < r contributes at least (3/4) vol(B(0,1))), so for f = indicator of B(0,1/2) the potential is
-- infinite on B(0,1/4); the left side is then infinite while the right side is finite.

namespace OMA.MO500643
open MeasureTheory Metric Set
open scoped ENNReal
open OMA.S_mo_500643

lemma vol_ball (r : ℝ) (hr : 0 ≤ r) :
    volume (ball (0 : Plane) r) = ENNReal.ofReal (r ^ 2) * volume (ball (0 : Plane) 1) := by
  rw [Measure.addHaar_ball volume (0 : Plane) hr, finrank_euclideanSpace_fin]

lemma annulus_bound (r : ℝ) (hr : 0 < r) :
    ENNReal.ofReal (3 / 4) * volume (ball (0 : Plane) 1) ≤
      ∫⁻ y in ball (0 : Plane) r \ ball 0 (r / 2), ENNReal.ofReal (1 / ‖y‖ ^ 2) := by
  have hc : volume (ball (0 : Plane) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hr0 : r ≠ 0 := hr.ne'
  have hmeas : volume (ball (0 : Plane) r \ ball 0 (r / 2)) =
      ENNReal.ofReal (3 / 4 * r ^ 2) * volume (ball (0 : Plane) 1) := by
    rw [measure_sdiff (ball_subset_ball (by linarith)) measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne, vol_ball r hr.le, vol_ball (r / 2) (by linarith),
      ← ENNReal.sub_mul (fun _ _ => hc),
      ← ENNReal.ofReal_sub (r ^ 2) (by positivity : (0 : ℝ) ≤ (r / 2) ^ 2)]
    rw [show r ^ 2 - (r / 2) ^ 2 = 3 / 4 * r ^ 2 by ring]
  calc ENNReal.ofReal (3 / 4) * volume (ball (0 : Plane) 1)
        = ENNReal.ofReal (1 / r ^ 2) * (ENNReal.ofReal (3 / 4 * r ^ 2) * volume (ball (0 : Plane) 1)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / r ^ 2)]
          rw [show 1 / r ^ 2 * (3 / 4 * r ^ 2) = 3 / 4 by field_simp]
    _ = ∫⁻ _ in ball (0 : Plane) r \ ball 0 (r / 2), ENNReal.ofReal (1 / r ^ 2) := by
          rw [setLIntegral_const, hmeas]
    _ ≤ _ := by
          apply setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball)
          intro y hy
          apply ENNReal.ofReal_le_ofReal
          have h1 : ‖y‖ < r := mem_ball_zero_iff.mp hy.1
          have h2 : r / 2 ≤ ‖y‖ := by
            have h3 := hy.2
            rw [mem_ball_zero_iff] at h3
            exact not_lt.mp h3
          have hy0 : 0 < ‖y‖ := by linarith
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith

lemma diverge (ρ : ℝ) (hρ : 0 < ρ) :
    ∫⁻ y in ball (0 : Plane) ρ, ENNReal.ofReal (1 / ‖y‖ ^ 2) = ⊤ := by
  set a : ℕ → ℝ := fun j => ρ * (1 / 2) ^ j with ha
  have hapos : ∀ j, 0 < a j := fun j => by simp only [ha]; positivity
  have hsucc : ∀ j, a (j + 1) = a j / 2 := fun j => by simp only [ha]; ring
  have hmono : ∀ i j, i ≤ j → a j ≤ a i := fun i j h => by
    simp only [ha]
    apply mul_le_mul_of_nonneg_left _ hρ.le
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  set A : ℕ → Set Plane := fun j => ball 0 (a j) \ ball 0 (a j / 2) with hA
  have hAm : ∀ j, MeasurableSet (A j) := fun j => measurableSet_ball.diff measurableSet_ball
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro y hyi hyj
    have k : ∀ i j, i < j → y ∈ A i → y ∈ A j → False := by
      intro i j hlt hi hj
      have h1 : ‖y‖ < a j := mem_ball_zero_iff.mp hj.1
      have h2 : ¬ ‖y‖ < a i / 2 := fun h => hi.2 (mem_ball_zero_iff.mpr h)
      have h3 : a j ≤ a (i + 1) := hmono _ _ hlt
      rw [hsucc] at h3
      exact h2 (lt_of_lt_of_le h1 h3)
    rcases lt_or_gt_of_ne hij with h | h
    · exact k i j h hyi hyj
    · exact k j i h hyj hyi
  have hsub : (⋃ j, A j) ⊆ ball (0 : Plane) ρ := by
    refine iUnion_subset fun j => ?_
    refine diff_subset.trans (ball_subset_ball ?_)
    calc a j ≤ a 0 := hmono 0 j (Nat.zero_le _)
      _ = ρ := by simp [ha]
  have hc : ENNReal.ofReal (3 / 4) * volume (ball (0 : Plane) 1) ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne' (measure_ball_pos volume _ one_pos).ne'
  apply eq_top_iff.mpr
  calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, ENNReal.ofReal (3 / 4) * volume (ball (0 : Plane) 1) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero hc).symm
    _ ≤ ∑' j, ∫⁻ y in A j, ENNReal.ofReal (1 / ‖y‖ ^ 2) :=
        ENNReal.tsum_le_tsum fun j => annulus_bound (a j) (hapos j)
    _ = ∫⁻ y in ⋃ j, A j, ENNReal.ofReal (1 / ‖y‖ ^ 2) := (lintegral_iUnion hAm hdisj _).symm
    _ ≤ _ := lintegral_mono_set hsub

end OMA.MO500643

open OMA.S_mo_500643 MeasureTheory Metric Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500643.main) := by
  rintro ⟨C, hC, hmain⟩
  set B : Set Plane := ball (0 : Plane) (1 / 2) with hBdef
  set f : Plane → ℂ := B.indicator (fun _ => (1 : ℂ)) with hf
  have hfm : Measurable f := measurable_const.indicator measurableSet_ball
  have hcube : (fun x => ‖f x‖ ^ 3) = B.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : x ∈ B <;> simp [hf, hx]
  have hBpos : volume B ≠ 0 := (measure_ball_pos volume (0 : Plane) (by norm_num)).ne'
  have hBfin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hinf : eLpNorm f ⊤ volume < ⊤ := by
    rw [hf]
    exact (eLpNorm_indicator_const_le (1 : ℂ) ⊤).trans_lt (by simp)
  have hsupp : ∀ t s, f t ≠ 0 → f s ≠ 0 → ‖t‖ ^ 2 + ‖s‖ ^ 2 ≤ 1 := by
    intro t s ht hs
    have ht' : t ∈ B := by
      by_contra h
      exact ht (by simp [hf, h])
    have hs' : s ∈ B := by
      by_contra h
      exact hs (by simp [hf, h])
    rw [hBdef, mem_ball_zero_iff] at ht' hs'
    nlinarith [norm_nonneg t, norm_nonneg s]
  have key := hmain f hfm hinf hsupp
  have hpot : ∀ x ∈ ball (0 : Plane) (1 / 4), potential f x = ⊤ := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    apply eq_top_iff.mpr
    rw [← OMA.MO500643.diverge (1 / 4) (by norm_num)]
    unfold potential
    calc ∫⁻ y in ball (0 : Plane) (1 / 4), ENNReal.ofReal (1 / ‖y‖ ^ 2)
        ≤ ∫⁻ y in ball (0 : Plane) (1 / 4), ENNReal.ofReal (‖f (x - y)‖ ^ 3 / ‖y‖ ^ 2) := by
          apply setLIntegral_mono' measurableSet_ball
          intro y hy
          rw [mem_ball_zero_iff] at hy
          have hxy : x - y ∈ B := by
            rw [hBdef, mem_ball_zero_iff]
            calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
              _ < 1 / 2 := by linarith
          simp [hf, hxy]
      _ ≤ ∫⁻ y, ENNReal.ofReal (‖f (x - y)‖ ^ 3 / ‖y‖ ^ 2) := setLIntegral_le_lintegral _ _
  have hess : essSup (potential f) volume = ⊤ := by
    by_contra hne
    have hae := ENNReal.ae_le_essSup (μ := volume) (potential f)
    have h0 : volume (ball (0 : Plane) (1 / 4)) = 0 := by
      rw [ae_iff] at hae
      apply measure_mono_null _ hae
      intro x hx
      simp only [mem_setOf_eq, not_le]
      rw [hpot x hx]
      exact lt_top_iff_ne_top.mpr hne
    exact (measure_ball_pos volume (0 : Plane) (by norm_num : (0 : ℝ) < 1 / 4)).ne' h0
  have hL1 : eLpNorm (fun x => ‖f x‖ ^ 3) 1 volume ≠ 0 := by
    rw [hcube, eLpNorm_indicator_const measurableSet_ball one_ne_zero ENNReal.one_ne_top]
    refine mul_ne_zero (by simp) ?_
    rw [ENNReal.toReal_one, div_one, ENNReal.rpow_one]
    exact hBpos
  have hR1 : eLpNorm f 3 volume ≠ ⊤ := by
    rw [hf, eLpNorm_indicator_const measurableSet_ball (by norm_num) (by simp)]
    exact ENNReal.mul_ne_top (by simp)
      (ENNReal.rpow_ne_top_of_nonneg (div_nonneg zero_le_one ENNReal.toReal_nonneg) hBfin)
  have hR2 : eLpNorm (fun x => ‖f x‖ ^ 3) 3 volume ≠ ⊤ := by
    rw [hcube, eLpNorm_indicator_const measurableSet_ball (by norm_num) (by simp)]
    exact ENNReal.mul_ne_top (by simp)
      (ENNReal.rpow_ne_top_of_nonneg (div_nonneg zero_le_one ENNReal.toReal_nonneg) hBfin)
  rw [hess, ENNReal.mul_top hL1, top_le_iff] at key
  exact (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC.ne (ENNReal.pow_ne_top hR1)) hR2) key
