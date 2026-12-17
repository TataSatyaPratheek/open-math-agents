import OMAStatements.S_mo_198314
-- Upstream: lefttosolve statements/mo-198314.lean (declaration OMA.S_mo_198314.main), statement PR #168235
-- Credit: @TataSatyaPratheek
open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_198314.main := by
  intro u v p q hu hv huv0 hu1 hv1 hu0 hv0 hp hp1 hq hq1
  have hpq : 0 < p + q := by linarith
  set a := q / (p + q) with ha
  set b := p / (p + q) with hb
  have hfdef : ∀ y, OMA.S_mo_198314.f u v p q y = a * u y + b * v y := fun y => rfl
  have hf : Integrable (fun x => OMA.S_mo_198314.f u v p q x) :=
    (hu.const_mul a).add (hv.const_mul b)
  have Iu : ∫ x in Set.Iio (0 : ℝ), u x = 1 := by
    rw [← integral_indicator measurableSet_Iio, ← hu1]
    congr 1; funext x
    by_cases hx : x < 0
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx, hu0 x (not_lt.mp hx)]
  have Iv : ∫ x in Set.Iio (0 : ℝ), v x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun x hx => hv0 x hx)
  have Ju : ∫ x in Set.Ici (0 : ℝ), u x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun x hx => hu0 x hx)
  have Jv : ∫ x in Set.Ici (0 : ℝ), v x = 1 := by
    rw [← integral_indicator measurableSet_Ici, ← hv1]
    congr 1; funext x
    by_cases hx : 0 ≤ x
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx, hv0 x (not_le.mp hx)]
  have If : ∫ x in Set.Iio (0 : ℝ), OMA.S_mo_198314.f u v p q x = a := by
    simp only [hfdef]
    rw [integral_add (hu.const_mul a).integrableOn (hv.const_mul b).integrableOn,
      integral_const_mul, integral_const_mul, Iu, Iv]; ring
  have Jf : ∫ x in Set.Ici (0 : ℝ), OMA.S_mo_198314.f u v p q x = b := by
    simp only [hfdef]
    rw [integral_add (hu.const_mul a).integrableOn (hv.const_mul b).integrableOn,
      integral_const_mul, integral_const_mul, Ju, Jv]; ring
  refine ⟨fun x y => ?_, fun x => ?_, fun x => ?_, ?_, fun y => ?_⟩
  · simp only [OMA.S_mo_198314.g]
    have h1 := huv0 y
    split_ifs
    · exact add_nonneg (mul_nonneg (by linarith) h1.1) (mul_nonneg hp.le h1.2)
    · exact add_nonneg (mul_nonneg hq.le h1.1) (mul_nonneg (by linarith) h1.2)
  · simp only [OMA.S_mo_198314.g]
    split_ifs
    · rw [integral_add (hu.const_mul _) (hv.const_mul _), integral_const_mul, integral_const_mul,
        hu1, hv1]; ring
    · rw [integral_add (hu.const_mul _) (hv.const_mul _), integral_const_mul, integral_const_mul,
        hu1, hv1]; ring
  · rw [hfdef]
    exact add_nonneg (mul_nonneg (div_nonneg hq.le hpq.le) (huv0 x).1)
      (mul_nonneg (div_nonneg hp.le hpq.le) (huv0 x).2)
  · simp only [hfdef]
    rw [integral_add (hu.const_mul a) (hv.const_mul b), integral_const_mul, integral_const_mul,
      hu1, hv1, ha, hb]
    field_simp
    ring
  · set A := (1 - p) * u y + p * v y with hA
    set B := q * u y + (1 - q) * v y with hB
    have hpt : ∀ x, OMA.S_mo_198314.f u v p q x * OMA.S_mo_198314.g u v p q x y =
        (Set.Iio (0 : ℝ)).indicator (fun x => OMA.S_mo_198314.f u v p q x * A) x +
        (Set.Ici (0 : ℝ)).indicator (fun x => OMA.S_mo_198314.f u v p q x * B) x := by
      intro x
      simp only [OMA.S_mo_198314.g]
      by_cases hx : x < 0
      · have hx' : ¬ (0 : ℝ) ≤ x := not_le.mpr hx
        simp [Set.indicator, hx, hx', hA]
      · have hx' : (0 : ℝ) ≤ x := not_lt.mp hx
        simp [Set.indicator, hx, hx', hB]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_add ((hf.mul_const A).indicator measurableSet_Iio)
        ((hf.mul_const B).indicator measurableSet_Ici),
      integral_indicator measurableSet_Iio, integral_indicator measurableSet_Ici,
      integral_mul_const, integral_mul_const, If, Jf, hfdef, hA, hB, ha, hb]
    field_simp
    ring
