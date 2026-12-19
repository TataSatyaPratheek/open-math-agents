import OMAStatements.S_mo_270682
-- Upstream: lefttosolve statements/mo-270682.lean (declaration OMA.S_mo_270682.main)
-- Credit: @TataSatyaPratheek
-- Idea: in an ultrametric field integer casts have norm ≤ 1 and a null family is bounded by some C,
-- so the n-th series has norm ≤ C‖b‖^(2n), while it must equal b^n; this fails once C‖b‖^n < 1.
namespace OMA.AffinoidCoeff

open Filter Topology

theorem bound_contra {r C : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, r ^ n ≤ C * r ^ (2 * n)) : False := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (C + 1) by positivity) hr1
  have h1 := h n
  have hpos : 0 < r ^ n := pow_pos hr0 n
  have h2 : r ^ (2 * n) = r ^ n * r ^ n := by rw [two_mul, pow_add]
  rw [h2] at h1
  have h3 : 1 ≤ C * r ^ n := by
    have : r ^ n * 1 ≤ r ^ n * (C * r ^ n) := by nlinarith
    exact le_of_mul_le_mul_left this hpos
  have h4 : r ^ n * (C + 1) < 1 := by
    rwa [lt_div_iff₀ (by positivity)] at hn
  nlinarith

end OMA.AffinoidCoeff

open OMA.S_mo_270682 in
theorem OMA.solution : type_of% @OMA.S_mo_270682.main := by
  intro K _ _ _ _ b hb0 hb1 ⟨a, ha, hsum⟩
  have hn : Filter.Tendsto (fun i => ‖a i‖) Filter.cofinite (nhds 0) := by
    simpa using ha.norm
  obtain ⟨M, hM⟩ := hn.bddAbove_range_of_cofinite
  set C := max M 0 with hCdef
  have hC : 0 ≤ C := le_max_right _ _
  have haC : ∀ i, ‖a i‖ ≤ C := fun i => (hM ⟨i, rfl⟩).trans (le_max_left _ _)
  refine OMA.AffinoidCoeff.bound_contra (norm_pos_iff.mpr hb0) hb1 hC (fun n => ?_)
  have key : ‖b ^ n‖ ≤ C * ‖b‖ ^ (2 * n) := by
    rw [← (hsum n).tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) (fun i => ?_)
    rw [norm_mul, norm_mul, norm_pow, norm_pow, ← pow_mul]
    have h1 := IsUltrametricDist.norm_intCast_le_one K (coeffZ i n)
    have h2 : 0 ≤ ‖b‖ ^ (2 * n) := by positivity
    calc ‖a i‖ * ‖((coeffZ i n : ℤ) : K)‖ * ‖b‖ ^ (2 * n)
        ≤ C * 1 * ‖b‖ ^ (2 * n) := by gcongr; exact haC i
      _ = C * ‖b‖ ^ (2 * n) := by ring
  simpa [norm_pow] using key
