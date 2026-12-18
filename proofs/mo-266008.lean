import OMAStatements.S_mo_266008
-- Upstream: lefttosolve statements/mo-266008.lean (declaration OMA.S_mo_266008.main)
-- Credit: @TataSatyaPratheek
-- Idea: termwise 0 < 1 - f p <= 1 - f p / p since p >= 1, so each inverse factor decreases; Finset.prod_le_prod.
theorem OMA.solution : type_of% @OMA.S_mo_266008.main := by
  intro S f Y hS hY
  refine le_trans (Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)) hY
  · obtain ⟨hp1, hf0, hf1⟩ := hS p hp
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp1.one_lt.le
    have h2 : f p / p ≤ f p := div_le_self hf0 h1
    apply inv_nonneg.mpr
    linarith
  · obtain ⟨hp1, hf0, hf1⟩ := hS p hp
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp1.one_lt.le
    have h2 : f p / p ≤ f p := div_le_self hf0 h1
    exact inv_anti₀ (by linarith) (by linarith)
