import OMAStatements.S_mo_412559

-- Upstream: lefttosolve statements/mo-412559.lean (declaration OMA.S_mo_412559.main)
-- Credit: @TataSatyaPratheek
-- Disproof of the radius-and-rotation normal form (guess 3 of MathOverflow 412559, asked by Andi Bauer). A collar
-- germ carries more data than a rotation. Counterexample: R = 10, outer collar z ↦ 10z, inner collar the
-- Blaschke-type Möbius map b(z) = (2z - 1)/(2 - z), which maps the unit circle onto itself and |z| > 1 into |w| > 1
-- (|2z - 1|² - |2 - z|² = 3(|z|² - 1)). If F intertwined this marking with a concentric one (collars cz and bz),
-- then F(w) = (b/10)w near the outer boundary, hence on the whole open annulus by the identity theorem, so
-- b(z)/z would be constant on the inner collar; it is not (compare z = 1 + d and z = 1 + d/2).

namespace OMA.MO412559

open Set OMA.S_mo_412559

noncomputable def bl (z : ℂ) : ℂ := (2 * z - 1) / (2 - z)

noncomputable def blInv (w : ℂ) : ℂ := (2 * w + 1) / (2 + w)

theorem two_sub_ne {z : ℂ} (hz : ‖z‖ ≤ 5 / 4) : (2 : ℂ) - z ≠ 0 := by
  intro h
  have h2 : z = 2 := by linear_combination -h
  rw [h2, Complex.norm_two] at hz
  norm_num at hz

theorem sq_identity (z : ℂ) : ‖2 * z - 1‖ ^ 2 = ‖2 - z‖ ^ 2 + 3 * (‖z‖ ^ 2 - 1) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply] <;> ring

theorem norm_bl (z : ℂ) : ‖bl z‖ = ‖2 * z - 1‖ / ‖2 - z‖ := norm_div _ _

theorem bl_circle {z : ℂ} (hz : ‖z‖ = 1) : ‖bl z‖ = 1 := by
  have hd : (2 : ℂ) - z ≠ 0 := two_sub_ne (by rw [hz]; norm_num)
  have hsq := sq_identity z
  rw [hz] at hsq
  have heq : ‖2 * z - 1‖ = ‖2 - z‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linear_combination hsq)
  rw [norm_bl, heq, div_self (norm_ne_zero_iff.2 hd)]

theorem bl_gt {z : ℂ} (hz1 : 1 < ‖z‖) (hz2 : ‖z‖ ≤ 5 / 4) : 1 < ‖bl z‖ := by
  have hpos : 0 < ‖2 - z‖ := norm_pos_iff.2 (two_sub_ne hz2)
  have hsq := sq_identity z
  have hlt : ‖2 - z‖ < ‖2 * z - 1‖ :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith)
  rw [norm_bl, one_lt_div hpos]
  exact hlt

theorem bl_le {z : ℂ} (hz : ‖z‖ ≤ 5 / 4) : ‖bl z‖ ≤ 14 / 3 := by
  have hpos : 0 < ‖2 - z‖ := norm_pos_iff.2 (two_sub_ne hz)
  have h1 : ‖2 * z - 1‖ ≤ 7 / 2 := by
    calc ‖2 * z - 1‖ ≤ ‖2 * z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 * ‖z‖ + 1 := by rw [norm_mul, Complex.norm_two, norm_one]
      _ ≤ 7 / 2 := by linarith
  have h2 : 3 / 4 ≤ ‖2 - z‖ := by
    have := norm_sub_norm_le (2 : ℂ) z
    rw [Complex.norm_two] at this
    linarith
  rw [norm_bl, div_le_iff₀ hpos]
  linarith

theorem blInv_bl {z : ℂ} (hz : (2 : ℂ) - z ≠ 0) : blInv (bl z) = z := by
  unfold blInv bl
  have h1 : 2 * ((2 * z - 1) / (2 - z)) + 1 = 3 * z / (2 - z) := by
    first | (field_simp; ring) | field_simp
  have h2 : 2 + (2 * z - 1) / (2 - z) = 3 / (2 - z) := by
    first | (field_simp; ring) | field_simp
  rw [h1, h2]
  first | (field_simp; ring) | field_simp

theorem bl_blInv {w : ℂ} (hw : (2 : ℂ) + w ≠ 0) : bl (blInv w) = w := by
  unfold blInv bl
  have h1 : 2 * ((2 * w + 1) / (2 + w)) - 1 = 3 * w / (2 + w) := by
    first | (field_simp; ring) | field_simp
  have h2 : 2 - (2 * w + 1) / (2 + w) = 3 / (2 + w) := by
    first | (field_simp; ring) | field_simp
  rw [h1, h2]
  first | (field_simp; ring) | field_simp

theorem two_add_bl_ne {z : ℂ} (hz : (2 : ℂ) - z ≠ 0) : (2 : ℂ) + bl z ≠ 0 := by
  unfold bl
  have h : (2 : ℂ) + (2 * z - 1) / (2 - z) = 3 / (2 - z) := by
    first | (field_simp; ring) | field_simp
  rw [h]
  exact div_ne_zero (by norm_num) hz

theorem blInv_eq (w : ℂ) : blInv w = -bl (-w) := by
  unfold blInv bl
  ring

theorem inner_collar : IsCollar 10 1 (innerBand (1 / 4)) bl := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, blInv, ?_, ?_⟩
  · intro z hz
    exact bl_circle hz
  · intro z1 hz1 z2 hz2 h
    have n1 : ‖z1‖ = 1 := hz1
    have n2 : ‖z2‖ = 1 := hz2
    have d1 : (2 : ℂ) - z1 ≠ 0 := two_sub_ne (by rw [n1]; norm_num)
    have d2 : (2 : ℂ) - z2 ≠ 0 := two_sub_ne (by rw [n2]; norm_num)
    calc z1 = blInv (bl z1) := (blInv_bl d1).symm
      _ = blInv (bl z2) := by rw [h]
      _ = z2 := blInv_bl d2
  · intro w hw
    have hw1 : ‖w‖ = 1 := hw
    have h2w : (2 : ℂ) + w ≠ 0 := by
      intro h
      have h' : w = -2 := by linear_combination h
      rw [h', norm_neg, Complex.norm_two] at hw1
      norm_num at hw1
    refine ⟨blInv w, ?_, bl_blInv h2w⟩
    show ‖blInv w‖ = 1
    rw [blInv_eq, norm_neg]
    exact bl_circle (by rw [norm_neg]; exact hw1)
  · rintro z ⟨⟨h1, h2⟩, h3⟩
    have h3' : ‖z‖ ≠ 1 := h3
    have hz1 : 1 < ‖z‖ := lt_of_le_of_ne h1 (Ne.symm h3')
    have hz2 : ‖z‖ ≤ 5 / 4 := by linarith
    exact ⟨bl_gt hz1 hz2, by linarith [bl_le hz2]⟩
  · intro z hz
    have hz2 : ‖z‖ ≤ 5 / 4 := by linarith [hz.2]
    show AnalyticAt ℂ (fun z => (2 * z - 1) / (2 - z)) z
    exact AnalyticAt.fun_div (by fun_prop) (by fun_prop) (two_sub_ne hz2)
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := hw
    have hz2 : ‖z‖ ≤ 5 / 4 := by linarith [hz.2]
    show AnalyticAt ℂ (fun w => (2 * w + 1) / (2 + w)) (bl z)
    exact AnalyticAt.fun_div (by fun_prop) (by fun_prop) (two_add_bl_ne (two_sub_ne hz2))
  · intro z hz
    exact blInv_bl (two_sub_ne (by linarith [hz.2]))

theorem outer_collar : IsCollar 10 10 (outerBand (1 / 2)) (fun z => 10 * z) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, fun w => w / 10, ?_, ?_⟩
  · intro z hz
    have n : ‖z‖ = 1 := hz
    show ‖10 * z‖ = 10
    rw [norm_mul, n, Complex.norm_ofNat]
    norm_num
  · intro z1 _ z2 _ h
    exact mul_left_cancel₀ (by norm_num : (10 : ℂ) ≠ 0) h
  · intro w hw
    have n : ‖w‖ = 10 := hw
    refine ⟨w / 10, ?_, ?_⟩
    · show ‖w / 10‖ = 1
      rw [norm_div, n, Complex.norm_ofNat]
      norm_num
    · show 10 * (w / 10) = w
      ring
  · rintro z ⟨⟨h1, h2⟩, h3⟩
    have h3' : ‖z‖ ≠ 1 := h3
    have hz : ‖z‖ < 1 := lt_of_le_of_ne h2 h3'
    show 1 < ‖10 * z‖ ∧ ‖10 * z‖ < 10
    rw [norm_mul, Complex.norm_ofNat]
    constructor <;> linarith
  · intro z _
    show AnalyticAt ℂ (fun z => 10 * z) z
    fun_prop
  · intro w _
    show AnalyticAt ℂ (fun w => w / 10) w
    exact AnalyticAt.fun_div (by fun_prop) (by fun_prop) (by norm_num)
  · intro z _
    show 10 * z / 10 = z
    ring

theorem disjoint_collars :
    Disjoint (bl '' innerBand (1 / 4)) ((fun z : ℂ => 10 * z) '' outerBand (1 / 2)) := by
  rw [Set.disjoint_left]
  rintro w ⟨z, hz, rfl⟩ ⟨z', hz', heq⟩
  have hb := bl_le (by linarith [hz.2] : ‖z‖ ≤ 5 / 4)
  have heq' : 10 * z' = bl z := heq
  have hn : ‖10 * z'‖ = ‖bl z‖ := by rw [heq']
  rw [norm_mul, Complex.norm_ofNat] at hn
  linarith [hz'.1]

noncomputable def A : MarkedAnnulus 10 where
  innerWidth := 1 / 4
  innerWidth_pos := by norm_num
  outerWidth := 1 / 2
  outerWidth_pos := by norm_num
  outerWidth_lt_one := by norm_num
  inner := bl
  outer := fun z => 10 * z
  inner_collar := inner_collar
  outer_collar := outer_collar
  disjoint_collars := disjoint_collars

theorem annulus_preconnected (R : ℝ) : IsPreconnected (openAnnulus R) := by
  have hset : openAnnulus R =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Set.Ioo 1 R ×ˢ Set.univ) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(‖z‖, Complex.arg z), ⟨⟨h1, h2⟩, Set.mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨r, θ⟩, hmem, rfl⟩
      have h1 : 1 < r := hmem.1.1
      have h2 : r < R := hmem.1.2
      have hn : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      show 1 < ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ ∧ ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ < R
      rw [hn]
      exact ⟨h1, h2⟩
  rw [hset]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _
    ((Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))).continuousOn

theorem poly_of_eq (x x' : ℂ) (h1 : (2 : ℂ) - x ≠ 0) (h2 : (2 : ℂ) - x' ≠ 0)
    (h : bl x * x' - bl x' * x = 0) : (x - x') * (2 * x * x' + 2 - x - x') = 0 := by
  unfold bl at h
  have e : (x - x') * (2 * x * x' + 2 - x - x') =
      ((2 - x) * (2 - x')) * ((2 * x - 1) / (2 - x) * x' - (2 * x' - 1) / (2 - x') * x) := by
    first | (field_simp; ring) | field_simp
  rw [e, h, mul_zero]

end OMA.MO412559

open Set OMA.S_mo_412559 OMA.MO412559 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412559.main) := by
  intro h
  obtain ⟨S, hS, B, ⟨c, b, hc, hb, hBi, hBo⟩, F, G, -, -, -, -, -, -, -, hFan, -, d, hd, hdAi, hdAo,
    hdBi, hdBo, hFi, hFo⟩ := h 10 (by norm_num) A
  change d ≤ 1 / 4 at hdAi
  change d ≤ 1 / 2 at hdAo
  have hb0 : b ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hb
    linarith
  have hnw0 : ‖((10 - 5 * d : ℝ) : ℂ)‖ = 10 - 5 * d := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hw0mem : ((10 - 5 * d : ℝ) : ℂ) ∈ openAnnulus 10 := by
    show 1 < ‖((10 - 5 * d : ℝ) : ℂ)‖ ∧ ‖((10 - 5 * d : ℝ) : ℂ)‖ < 10
    rw [hnw0]
    constructor <;> linarith
  have hloc : F =ᶠ[nhds ((10 - 5 * d : ℝ) : ℂ)] fun w => b / 10 * w := by
    filter_upwards [Metric.ball_mem_nhds ((10 - 5 * d : ℝ) : ℂ) (by linarith : (0 : ℝ) < 5 * d)]
      with w hw
    show F w = b / 10 * w
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have habs := abs_norm_sub_norm_le w ((10 - 5 * d : ℝ) : ℂ)
    rw [hnw0] at habs
    have hlo : 10 - 10 * d < ‖w‖ := by linarith [neg_abs_le (‖w‖ - (10 - 5 * d))]
    have hhi : ‖w‖ < 10 := by linarith [le_abs_self (‖w‖ - (10 - 5 * d))]
    have hn10 : ‖w / 10‖ = ‖w‖ / 10 := by rw [norm_div, Complex.norm_ofNat]
    have hmem : w / 10 ∈ outerBand d := by
      show 1 - d ≤ ‖w / 10‖ ∧ ‖w / 10‖ ≤ 1
      rw [hn10]
      constructor <;> linarith
    have hmemB : w / 10 ∈ outerBand B.outerWidth := by
      show 1 - B.outerWidth ≤ ‖w / 10‖ ∧ ‖w / 10‖ ≤ 1
      rw [hn10]
      constructor <;> linarith
    have e1 : F (10 * (w / 10)) = B.outer (w / 10) := hFo hmem
    have e2 : B.outer (w / 10) = b * (w / 10) := hBo hmemB
    rw [show (10 : ℂ) * (w / 10) = w by ring, e2] at e1
    rw [e1]
    ring
  have hlin : AnalyticOnNhd ℂ (fun w => b / 10 * w) (openAnnulus 10) := by
    intro w _
    fun_prop
  have hEq := hFan.eqOn_of_preconnected_of_eventuallyEq hlin (annulus_preconnected 10) hw0mem hloc
  have key : ∀ s : ℝ, 1 < s → s ≤ 1 + d → b / 10 * bl (s : ℂ) = c * s := by
    intro s hs1 hs2
    have hns : ‖(s : ℂ)‖ = s := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hmemA : (s : ℂ) ∈ innerBand d := by
      show 1 ≤ ‖(s : ℂ)‖ ∧ ‖(s : ℂ)‖ ≤ 1 + d
      rw [hns]
      constructor <;> linarith
    have hmemB : (s : ℂ) ∈ innerBand B.innerWidth := by
      show 1 ≤ ‖(s : ℂ)‖ ∧ ‖(s : ℂ)‖ ≤ 1 + B.innerWidth
      rw [hns]
      constructor <;> linarith
    have hs54 : ‖(s : ℂ)‖ ≤ 5 / 4 := by rw [hns]; linarith
    have hopen : bl (s : ℂ) ∈ openAnnulus 10 := by
      show 1 < ‖bl (s : ℂ)‖ ∧ ‖bl (s : ℂ)‖ < 10
      exact ⟨bl_gt (by rw [hns]; exact hs1) hs54, by linarith [bl_le hs54]⟩
    have e0 : F (bl (s : ℂ)) = b / 10 * bl (s : ℂ) := hEq hopen
    have e1 : F (bl (s : ℂ)) = B.inner (s : ℂ) := hFi hmemA
    have e2 : B.inner (s : ℂ) = c * s := hBi hmemB
    rw [← e0, e1, e2]
  have k1 := key (1 + d) (by linarith) le_rfl
  have k2 := key (1 + d / 2) (by linarith) (by linarith)
  have hx1 : (2 : ℂ) - ((1 + d : ℝ) : ℂ) ≠ 0 :=
    two_sub_ne (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith)
  have hx2 : (2 : ℂ) - ((1 + d / 2 : ℝ) : ℂ) ≠ 0 :=
    two_sub_ne (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith)
  have hcomb : b / 10 * (bl ((1 + d : ℝ) : ℂ) * ((1 + d / 2 : ℝ) : ℂ) -
      bl ((1 + d / 2 : ℝ) : ℂ) * ((1 + d : ℝ) : ℂ)) = 0 := by
    linear_combination ((1 + d / 2 : ℝ) : ℂ) * k1 - ((1 + d : ℝ) : ℂ) * k2
  rcases mul_eq_zero.1 hcomb with h0 | h0
  · exact hb0 (by simpa using h0)
  · have hp := poly_of_eq _ _ hx1 hx2 h0
    push_cast at hp
    have hreal : ((d / 2 * (2 + 3 * d / 2 + d ^ 2) : ℝ) : ℂ) = 0 := by
      push_cast
      linear_combination hp
    rw [Complex.ofReal_eq_zero] at hreal
    have hpos : 0 < d / 2 * (2 + 3 * d / 2 + d ^ 2) :=
      mul_pos (by linarith) (by nlinarith [sq_nonneg d])
    linarith
