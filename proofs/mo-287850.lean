import OMAStatements.S_mo_287850
-- Upstream: lefttosolve statements/mo-287850.lean (declaration OMA.S_mo_287850.main)
-- Credit: @TataSatyaPratheek
-- Idea: (I - T)x agrees with x off coordinate 0 and equals a * x 0 there, so I - T is injective iff a is a
-- non-zero-divisor and its range is {y | y 0 ∈ aR}. Take a = p in ℤ_p, and a(n) = p^n (a(∞) = 0) in C(ℕ∞, ℚ_p).
namespace OMA.Sol287850

open OMA.S_mo_287850 Filter Topology OnePoint

lemma defect_apply {R : Type*} [NormedCommRing R] (a : R) (x : ℕ → R) (i : ℕ) :
    defect a x i = x i - x 0 * (Pi.single 0 (1 - a) : ℕ → R) i := by
  simp [defect, rankOne]

lemma defect_zero {R : Type*} [NormedCommRing R] (a : R) (x : ℕ → R) :
    defect a x 0 = a * x 0 := by
  rw [defect_apply]; simp; ring

lemma defect_ne {R : Type*} [NormedCommRing R] (a : R) (x : ℕ → R) {i : ℕ} (hi : i ≠ 0) :
    defect a x i = x i := by
  rw [defect_apply, Pi.single_eq_of_ne hi]; simp

lemma defect_inj {R : Type*} [NormedCommRing R] (a : R) (h : ∀ g : R, a * g = 0 → g = 0) :
    Function.Injective (defect a) := by
  intro x y hxy
  funext i
  by_cases hi : i = 0
  · subst hi
    have h0 := congrFun hxy 0
    rw [defect_zero, defect_zero] at h0
    have := h (x 0 - y 0) (by rw [mul_sub, h0, sub_self])
    exact sub_eq_zero.mp this
  · have := congrFun hxy i
    rwa [defect_ne a x hi, defect_ne a y hi] at this

lemma mem_range_iff {R : Type*} [NormedCommRing R] (a c : R) :
    Pi.single 0 c ∈ Set.range (defect a) ↔ ∃ g, a * g = c := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x 0, ?_⟩
    have := congrFun hx 0
    rw [defect_zero] at this
    simpa using this
  · rintro ⟨g, rfl⟩
    refine ⟨Pi.single 0 g, ?_⟩
    funext i
    by_cases hi : i = 0
    · subst hi; rw [defect_zero]; simp
    · rw [defect_ne _ _ hi]; simp [Pi.single_eq_of_ne hi]

variable (p : ℕ) [Fact p.Prime]

noncomputable def aa : C(OnePoint ℕ, ℚ_[p]) :=
  OnePoint.continuousMapMkNat (fun n => (p : ℚ_[p]) ^ n) 0
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one)

lemma tendsto_half :
    Tendsto (fun n : ℕ => (p : ℚ_[p]) ^ (n / 2)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one).comp
    (Nat.tendsto_div_const_atTop (by norm_num))

noncomputable def hh : C(OnePoint ℕ, ℚ_[p]) :=
  OnePoint.continuousMapMkNat (fun n => (p : ℚ_[p]) ^ (n / 2)) 0 (tendsto_half p)

noncomputable def kk (N : ℕ) : C(OnePoint ℕ, ℚ_[p]) :=
  OnePoint.continuousMapMkNat
    (fun n => if n ≤ N then (p : ℚ_[p]) ^ (n / 2) / (p : ℚ_[p]) ^ n else 0) 0 (by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop N] with n hn
      simp [not_le.mpr hn])

lemma p_ne : (p : ℚ_[p]) ≠ 0 := by
  exact_mod_cast (Fact.out : p.Prime).ne_zero

lemma aa_coe (n : ℕ) : aa p (n : OnePoint ℕ) = (p : ℚ_[p]) ^ n := rfl
lemma aa_inf : aa p ∞ = 0 := rfl
lemma hh_coe (n : ℕ) : hh p (n : OnePoint ℕ) = (p : ℚ_[p]) ^ (n / 2) := rfl
lemma hh_inf : hh p ∞ = 0 := rfl
lemma kk_coe (N n : ℕ) : kk p N (n : OnePoint ℕ) =
    if n ≤ N then (p : ℚ_[p]) ^ (n / 2) / (p : ℚ_[p]) ^ n else 0 := rfl
lemma kk_inf (N : ℕ) : kk p N ∞ = 0 := rfl

lemma aa_nzd (g : C(OnePoint ℕ, ℚ_[p])) (h : aa p * g = 0) : g = 0 := by
  have hn : ∀ n : ℕ, g n = 0 := by
    intro n
    have := congrArg (fun f : C(OnePoint ℕ, ℚ_[p]) => f n) h
    simp only [ContinuousMap.mul_apply, aa_coe, ContinuousMap.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (p_ne p))
  have hc := (OnePoint.continuous_iff_from_nat (g : OnePoint ℕ → ℚ_[p])).mp g.continuous
  have hinf : g ∞ = 0 := by
    refine tendsto_nhds_unique hc ?_
    simp only [hn]; exact tendsto_const_nhds
  ext x
  induction x using OnePoint.rec with
  | infty => simpa using hinf
  | coe n => simpa using hn n

lemma hh_not (g : C(OnePoint ℕ, ℚ_[p])) : aa p * g ≠ hh p := by
  intro h
  set r : ℝ := ‖(p : ℚ_[p])‖
  have hr0 : 0 < r := norm_pos_iff.mpr (p_ne p)
  have hr1 : r < 1 := Padic.norm_p_lt_one
  have key : ∀ m : ℕ, 1 ≤ r ^ m * ‖g‖ := by
    intro m
    have := congrArg (fun f : C(OnePoint ℕ, ℚ_[p]) => f ((2 * m : ℕ) : OnePoint ℕ)) h
    simp only [ContinuousMap.mul_apply, aa_coe, hh_coe] at this
    have e2 : 2 * m / 2 = m := by omega
    rw [e2] at this
    have hn := congrArg norm this
    rw [norm_mul, norm_pow, norm_pow] at hn
    have hb := g.norm_coe_le_norm ((2 * m : ℕ) : OnePoint ℕ)
    have hpos : 0 < r ^ m := pow_pos hr0 m
    have : r ^ m ≤ r ^ (2 * m) * ‖g‖ := by
      rw [← hn]; exact mul_le_mul_of_nonneg_left hb (pow_nonneg hr0.le _)
    rw [pow_mul', sq] at this
    nlinarith [mul_le_mul_of_nonneg_left this (le_of_lt hpos)]
  have ht : Tendsto (fun m : ℕ => r ^ m * ‖g‖) atTop (𝓝 (0 * ‖g‖)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).mul_const _
  rw [zero_mul] at ht
  obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
  linarith [key m]

lemma approx : Tendsto (fun N => aa p * kk p N) atTop (𝓝 (hh p)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (tendsto_half p) ε hε
  refine ⟨M, fun N hN => ?_⟩
  rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
  intro x
  induction x using OnePoint.rec with
  | infty => simp [ContinuousMap.mul_apply, aa_inf, hh_inf, kk_inf, hε]
  | coe n =>
    simp only [ContinuousMap.sub_apply, ContinuousMap.mul_apply, aa_coe, kk_coe, hh_coe]
    by_cases hn : n ≤ N
    · rw [if_pos hn, mul_div_cancel₀ _ (pow_ne_zero _ (p_ne p))]; simpa using hε
    · rw [if_neg hn]
      have := hM n (by omega)
      simpa [dist_eq_norm] using this

end OMA.Sol287850

open OMA.S_mo_287850 in
theorem OMA.solution : type_of% @OMA.S_mo_287850.main := by
  intro p _
  refine ⟨⟨OMA.Sol287850.aa p, OMA.Sol287850.defect_inj _ (OMA.Sol287850.aa_nzd p), ?_⟩,
    ⟨(p : ℤ_[p]), OMA.Sol287850.defect_inj _ ?_, ?_⟩⟩
  · intro hcl
    have hmem : Pi.single 0 (OMA.Sol287850.hh p) ∈ Set.range (defect (OMA.Sol287850.aa p)) := by
      refine hcl.mem_of_tendsto (((continuous_single (0 : ℕ)).tendsto _).comp
        (OMA.Sol287850.approx p)) (Filter.Eventually.of_forall fun N => ?_)
      exact (OMA.Sol287850.mem_range_iff _ _).mpr ⟨_, rfl⟩
    obtain ⟨g, hg⟩ := (OMA.Sol287850.mem_range_iff _ _).mp hmem
    exact OMA.Sol287850.hh_not p g hg
  · intro g hg
    exact (mul_eq_zero.mp hg).resolve_left (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  · intro hs
    obtain ⟨x, hx⟩ := hs (Pi.single 0 1)
    obtain ⟨g, hg⟩ := (OMA.Sol287850.mem_range_iff _ _).mp ⟨x, hx⟩
    have := congrArg norm hg
    rw [norm_mul, PadicInt.norm_p, norm_one] at this
    have h1 := PadicInt.norm_le_one g
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
    nlinarith [norm_nonneg g, inv_pos.mpr (by linarith : (0:ℝ) < p)]
