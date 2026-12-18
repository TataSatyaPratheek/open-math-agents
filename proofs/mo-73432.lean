import OMAStatements.S_mo_73432
-- Upstream: lefttosolve statements/mo-73432.lean (declaration OMA.S_mo_73432.main)
-- Credit: @TataSatyaPratheek
-- Explicit crossed fixed point: Y = (±p, ±q) with the labelled pairs 01, 23 as diagonals solves the
-- Guttman (SMACOF) fixed-point equations exactly; Z = 2Y maps to Y since the update is scale invariant.

namespace OMA.Mo73432
open OMA.S_mo_73432

lemma pt_apply (m : ℕ) (x y : ℝ) (i : Fin (m + 2)) :
    pt m x y i = if i.val = 0 then x else if i.val = 1 then y else 0 := rfl

lemma pt_ext {m : ℕ} {x y x' y' : ℝ} (h1 : x = x') (h2 : y = y') : pt m x y = pt m x' y' := by
  subst h1; subst h2; rfl

lemma pt_add {m : ℕ} (x y x' y' : ℝ) : pt m x y + pt m x' y' = pt m (x + x') (y + y') := by
  ext i
  simp only [PiLp.add_apply, pt_apply]
  split_ifs <;> ring

lemma pt_sub {m : ℕ} (x y x' y' : ℝ) : pt m x y - pt m x' y' = pt m (x - x') (y - y') := by
  ext i
  simp only [PiLp.sub_apply, pt_apply]
  split_ifs <;> ring

lemma pt_smul {m : ℕ} (c x y : ℝ) : c • pt m x y = pt m (c * x) (c * y) := by
  ext i
  simp only [PiLp.smul_apply, pt_apply, smul_eq_mul]
  split_ifs <;> ring

lemma pt_zero {m : ℕ} : pt m 0 0 = 0 := by
  ext i
  simp only [PiLp.zero_apply, pt_apply]
  split_ifs <;> rfl

lemma pt_inj {m : ℕ} {x y x' y' : ℝ} (h : pt m x y = pt m x' y') : x = x' ∧ y = y' := by
  have h0 := congrArg (fun v : E m => v 0) h
  have h1 := congrArg (fun v : E m => v 1) h
  simp only [pt_apply, Fin.val_zero, Fin.val_one, if_true, one_ne_zero, if_false] at h0 h1
  exact ⟨h0, h1⟩

lemma dist_pt {m : ℕ} (x y x' y' : ℝ) :
    dist (pt m x y) (pt m x' y') = √((x - x') ^ 2 + (y - y') ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hz : ∑ i : Fin m, dist (pt m x y i.succ.succ) (pt m x' y' i.succ.succ) ^ 2 = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    simp [pt_apply]
  rw [hz]
  simp [pt_apply, Real.dist_eq, sq_abs]

lemma sqrt_eq' {s a : ℝ} (ha : 0 ≤ a) (h : s = a ^ 2) : √s = a := by
  rw [h, Real.sqrt_sq ha]

/-! Parameters. -/
noncomputable def rr (ε : ℝ) : ℝ := 1 + ε / 2
noncomputable def kk (ε : ℝ) : ℝ := 2 - 1 / rr ε
noncomputable def pp (ε : ℝ) : ℝ := √((rr ε ^ 2 - (kk ε ^ 2)⁻¹) / 2)
noncomputable def qq (ε : ℝ) : ℝ := √((rr ε ^ 2 + (kk ε ^ 2)⁻¹) / 2)
noncomputable def hh (ε : ℝ) : ℝ := pp ε * kk ε

section
variable {ε : ℝ} (hε : 0 < ε)
include hε

lemma rr_pos : 0 < rr ε := by unfold rr; linarith
lemma rr_ge : 1 ≤ rr ε := by unfold rr; linarith

lemma kk_ge : 1 ≤ kk ε := by
  have h := rr_ge hε
  have : 1 / rr ε ≤ 1 := (div_le_one (rr_pos hε)).mpr h
  unfold kk; linarith

lemma kk_pos : 0 < kk ε := by linarith [kk_ge hε]

lemma kk_sub_le : kk ε - 1 ≤ ε * kk ε := by
  have hr := rr_pos hε
  have h1 : 1 - ε / 2 ≤ 1 / rr ε := by
    rw [le_div_iff₀ hr]; unfold rr; nlinarith
  have hk := kk_ge hε
  have : ε ≤ ε * kk ε := by nlinarith
  unfold kk at *; linarith

lemma rk : rr ε * kk ε = 2 * rr ε - 1 := by
  have hr := (rr_pos hε).ne'
  unfold kk; field_simp

lemma inv_lt : (kk ε ^ 2)⁻¹ < rr ε ^ 2 := by
  have hk := kk_pos hε
  rw [inv_eq_one_div, div_lt_iff₀ (by positivity)]
  have e : rr ε ^ 2 * kk ε ^ 2 = (2 * rr ε - 1) ^ 2 := by rw [← rk hε]; ring
  rw [e]
  have : 1 < 2 * rr ε - 1 := by unfold rr; linarith
  nlinarith

lemma pp_sq : pp ε ^ 2 = (rr ε ^ 2 - (kk ε ^ 2)⁻¹) / 2 := by
  unfold pp; rw [Real.sq_sqrt]; linarith [inv_lt hε]

lemma qq_sq : qq ε ^ 2 = (rr ε ^ 2 + (kk ε ^ 2)⁻¹) / 2 := by
  have hk := kk_pos hε
  unfold qq; rw [Real.sq_sqrt]; positivity

lemma pp_pos : 0 < pp ε := by
  unfold pp; apply Real.sqrt_pos.mpr; linarith [inv_lt hε]

lemma qq_pos : 0 < qq ε := by
  have hk := kk_pos hε
  have hr := rr_pos hε
  unfold qq; apply Real.sqrt_pos.mpr; positivity

lemma hh_pos : 0 < hh ε := mul_pos (pp_pos hε) (kk_pos hε)

lemma pq_sum : pp ε ^ 2 + qq ε ^ 2 = rr ε ^ 2 := by
  rw [pp_sq hε, qq_sq hε]; ring

lemma key : (2 * qq ε * kk ε) ^ 2 = 4 + 4 * hh ε ^ 2 := by
  have hk := (kk_pos hε).ne'
  have e : qq ε ^ 2 - pp ε ^ 2 = (kk ε ^ 2)⁻¹ := by rw [pp_sq hε, qq_sq hε]; ring
  have e2 : kk ε ^ 2 * (qq ε ^ 2 - pp ε ^ 2) = 1 := by rw [e]; field_simp
  unfold hh; linear_combination 4 * e2

end

noncomputable def Ycl (ε : ℝ) (m : ℕ) : Cloud m :=
  ![pt m (pp ε) (qq ε), pt m (-pp ε) (-qq ε), pt m (pp ε) (-qq ε), pt m (-pp ε) (qq ε)]

lemma Y0 (ε : ℝ) (m : ℕ) : Ycl ε m 0 = pt m (pp ε) (qq ε) := rfl
lemma Y1 (ε : ℝ) (m : ℕ) : Ycl ε m 1 = pt m (-pp ε) (-qq ε) := rfl
lemma Y2 (ε : ℝ) (m : ℕ) : Ycl ε m 2 = pt m (pp ε) (-qq ε) := rfl
lemma Y3 (ε : ℝ) (m : ℕ) : Ycl ε m 3 = pt m (-pp ε) (qq ε) := rfl
lemma R0 (h : ℝ) : rectangle h 0 = pt 1 1 h := rfl
lemma R1 (h : ℝ) : rectangle h 1 = pt 1 (-1) h := rfl
lemma R2 (h : ℝ) : rectangle h 2 = pt 1 (-1) (-h) := rfl
lemma R3 (h : ℝ) : rectangle h 3 = pt 1 1 (-h) := rfl

section
variable {ε : ℝ} (hε : 0 < ε) (m : ℕ)
include hε

lemma dY01 : dist (Ycl ε m 0) (Ycl ε m 1) = 2 * rr ε := by
  rw [Y0, Y1, dist_pt]
  exact sqrt_eq' (by linarith [rr_pos hε]) (by linear_combination 4 * pq_sum hε)
lemma dY02 : dist (Ycl ε m 0) (Ycl ε m 2) = 2 * qq ε := by
  rw [Y0, Y2, dist_pt]
  exact sqrt_eq' (by linarith [qq_pos hε]) (by ring)
lemma dY03 : dist (Ycl ε m 0) (Ycl ε m 3) = 2 * pp ε := by
  rw [Y0, Y3, dist_pt]
  exact sqrt_eq' (by linarith [pp_pos hε]) (by ring)
lemma dY12 : dist (Ycl ε m 1) (Ycl ε m 2) = 2 * pp ε := by
  rw [Y1, Y2, dist_pt]
  exact sqrt_eq' (by linarith [pp_pos hε]) (by ring)
lemma dY13 : dist (Ycl ε m 1) (Ycl ε m 3) = 2 * qq ε := by
  rw [Y1, Y3, dist_pt]
  exact sqrt_eq' (by linarith [qq_pos hε]) (by ring)
lemma dY23 : dist (Ycl ε m 2) (Ycl ε m 3) = 2 * rr ε := by
  rw [Y2, Y3, dist_pt]
  exact sqrt_eq' (by linarith [rr_pos hε]) (by linear_combination 4 * pq_sum hε)
lemma dY10 : dist (Ycl ε m 1) (Ycl ε m 0) = 2 * rr ε := by rw [dist_comm]; exact dY01 hε m
lemma dY20 : dist (Ycl ε m 2) (Ycl ε m 0) = 2 * qq ε := by rw [dist_comm]; exact dY02 hε m
lemma dY30 : dist (Ycl ε m 3) (Ycl ε m 0) = 2 * pp ε := by rw [dist_comm]; exact dY03 hε m
lemma dY21 : dist (Ycl ε m 2) (Ycl ε m 1) = 2 * pp ε := by rw [dist_comm]; exact dY12 hε m
lemma dY31 : dist (Ycl ε m 3) (Ycl ε m 1) = 2 * qq ε := by rw [dist_comm]; exact dY13 hε m
lemma dY32 : dist (Ycl ε m 3) (Ycl ε m 2) = 2 * rr ε := by rw [dist_comm]; exact dY23 hε m

end

section
variable {ε : ℝ} (hε : 0 < ε)
include hε

lemma dR01 : dist (rectangle (hh ε) 0) (rectangle (hh ε) 1) = 2 := by
  rw [R0, R1, dist_pt]; exact sqrt_eq' (by norm_num) (by ring)
lemma dR02 : dist (rectangle (hh ε) 0) (rectangle (hh ε) 2) = 2 * qq ε * kk ε := by
  rw [R0, R2, dist_pt]
  exact sqrt_eq' (by have := qq_pos hε; have := kk_pos hε; positivity)
    (by rw [key hε]; ring)
lemma dR03 : dist (rectangle (hh ε) 0) (rectangle (hh ε) 3) = 2 * hh ε := by
  rw [R0, R3, dist_pt]; exact sqrt_eq' (by linarith [hh_pos hε]) (by ring)
lemma dR12 : dist (rectangle (hh ε) 1) (rectangle (hh ε) 2) = 2 * hh ε := by
  rw [R1, R2, dist_pt]; exact sqrt_eq' (by linarith [hh_pos hε]) (by ring)
lemma dR13 : dist (rectangle (hh ε) 1) (rectangle (hh ε) 3) = 2 * qq ε * kk ε := by
  rw [R1, R3, dist_pt]
  exact sqrt_eq' (by have := qq_pos hε; have := kk_pos hε; positivity)
    (by rw [key hε]; ring)
lemma dR23 : dist (rectangle (hh ε) 2) (rectangle (hh ε) 3) = 2 := by
  rw [R2, R3, dist_pt]; exact sqrt_eq' (by norm_num) (by ring)
lemma dR10 : dist (rectangle (hh ε) 1) (rectangle (hh ε) 0) = 2 := by
  rw [dist_comm]; exact dR01 hε
lemma dR20 : dist (rectangle (hh ε) 2) (rectangle (hh ε) 0) = 2 * qq ε * kk ε := by
  rw [dist_comm]; exact dR02 hε
lemma dR30 : dist (rectangle (hh ε) 3) (rectangle (hh ε) 0) = 2 * hh ε := by
  rw [dist_comm]; exact dR03 hε
lemma dR21 : dist (rectangle (hh ε) 2) (rectangle (hh ε) 1) = 2 * hh ε := by
  rw [dist_comm]; exact dR12 hε
lemma dR31 : dist (rectangle (hh ε) 3) (rectangle (hh ε) 1) = 2 * qq ε * kk ε := by
  rw [dist_comm]; exact dR13 hε
lemma dR32 : dist (rectangle (hh ε) 3) (rectangle (hh ε) 2) = 2 := by
  rw [dist_comm]; exact dR23 hε

/-- The fixed-point equations in each coordinate. -/
lemma eqx : (1 / 4 : ℝ) * (2 / (2 * rr ε) * (2 * pp ε) + 2 * hh ε / (2 * pp ε) * (2 * pp ε))
    = pp ε := by
  have hp := (pp_pos hε).ne'
  have hr := (rr_pos hε).ne'
  unfold hh kk; field_simp; ring

lemma eqy : (1 / 4 : ℝ) * (2 / (2 * rr ε) * (2 * qq ε) + 2 * qq ε * kk ε / (2 * qq ε) * (2 * qq ε))
    = qq ε := by
  have hq := (qq_pos hε).ne'
  have hr := (rr_pos hε).ne'
  unfold kk; field_simp; ring

lemma upd_fix (m : ℕ) : update (rectangle (hh ε)) (Ycl ε m) = Ycl ε m := by
  have ex := eqx hε
  have ey := eqy hε
  funext i
  fin_cases i
  · show (1 / 4 : ℝ) • ∑ j : Fin 4, (dist (rectangle (hh ε) 0) (rectangle (hh ε) j) /
      dist (Ycl ε m 0) (Ycl ε m j)) • (Ycl ε m 0 - Ycl ε m j) = Ycl ε m 0
    rw [Fin.sum_univ_four, dist_self, dist_self, sub_self, smul_zero, zero_add,
      dR01 hε, dR02 hε, dR03 hε, dY01 hε, dY02 hε, dY03 hε, Y0, Y1, Y2, Y3]
    simp only [pt_sub, pt_smul, pt_add]
    apply pt_ext
    · linear_combination ex
    · linear_combination ey
  · show (1 / 4 : ℝ) • ∑ j : Fin 4, (dist (rectangle (hh ε) 1) (rectangle (hh ε) j) /
      dist (Ycl ε m 1) (Ycl ε m j)) • (Ycl ε m 1 - Ycl ε m j) = Ycl ε m 1
    rw [Fin.sum_univ_four, dist_self, dist_self, sub_self, smul_zero, add_zero,
      dR10 hε, dR12 hε, dR13 hε, dY10 hε, dY12 hε, dY13 hε, Y0, Y1, Y2, Y3]
    simp only [pt_sub, pt_smul, pt_add]
    apply pt_ext
    · linear_combination (-1 : ℝ) * ex
    · linear_combination (-1 : ℝ) * ey
  · show (1 / 4 : ℝ) • ∑ j : Fin 4, (dist (rectangle (hh ε) 2) (rectangle (hh ε) j) /
      dist (Ycl ε m 2) (Ycl ε m j)) • (Ycl ε m 2 - Ycl ε m j) = Ycl ε m 2
    rw [Fin.sum_univ_four, dist_self, dist_self, sub_self, smul_zero, add_zero,
      dR20 hε, dR21 hε, dR23 hε, dY20 hε, dY21 hε, dY23 hε, Y0, Y1, Y2, Y3]
    simp only [pt_sub, pt_smul, pt_add]
    apply pt_ext
    · linear_combination ex
    · linear_combination (-1 : ℝ) * ey
  · show (1 / 4 : ℝ) • ∑ j : Fin 4, (dist (rectangle (hh ε) 3) (rectangle (hh ε) j) /
      dist (Ycl ε m 3) (Ycl ε m j)) • (Ycl ε m 3 - Ycl ε m j) = Ycl ε m 3
    rw [Fin.sum_univ_four, dist_self, dist_self, sub_self, smul_zero, add_zero,
      dR30 hε, dR31 hε, dR32 hε, dY30 hε, dY31 hε, dY32 hε, Y0, Y1, Y2, Y3]
    simp only [pt_sub, pt_smul, pt_add]
    apply pt_ext
    · linear_combination (-1 : ℝ) * ex
    · linear_combination ey

lemma B1 : |2 * rr ε - 2| ≤ ε * 2 := by
  unfold rr; rw [abs_le]; constructor <;> linarith

lemma B2 : |2 * qq ε - 2 * qq ε * kk ε| ≤ ε * (2 * qq ε * kk ε) := by
  have hq := qq_pos hε
  have hk := kk_ge hε
  have hb := kk_sub_le hε
  have h2 := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 2 * qq ε)
  rw [abs_le]; constructor <;> nlinarith

lemma B3 : |2 * pp ε - 2 * hh ε| ≤ ε * (2 * hh ε) := by
  have hp := pp_pos hε
  have hk := kk_ge hε
  have hb := kk_sub_le hε
  have h2 := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 2 * pp ε)
  unfold hh
  rw [abs_le]; constructor <;> nlinarith

lemma bounds (m : ℕ) : ∀ i j, |dist (Ycl ε m i) (Ycl ε m j) -
    dist (rectangle (hh ε) i) (rectangle (hh ε) j)| ≤
      ε * dist (rectangle (hh ε) i) (rectangle (hh ε) j) := by
  have b1 := B1 hε
  have b2 := B2 hε
  have b3 := B3 hε
  have b1' : |2 * rr ε - 2| ≤ ε * 2 := b1
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, dist_self, sub_self,
      abs_zero, mul_zero, le_refl,
      dY01 hε, dY02 hε, dY03 hε, dY12 hε, dY13 hε, dY23 hε,
      dY10 hε, dY20 hε, dY30 hε, dY21 hε, dY31 hε, dY32 hε,
      dR01 hε, dR02 hε, dR03 hε, dR12 hε, dR13 hε, dR23 hε,
      dR10 hε, dR20 hε, dR30 hε, dR21 hε, dR31 hε, dR32 hε] <;>
    first | exact b1 | exact b2 | exact b3

lemma Ycl_inj (m : ℕ) : Function.Injective (Ycl ε m) := by
  have hp := pp_pos hε
  have hq := qq_pos hε
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | (exfalso
       simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Y0, Y1, Y2, Y3] at hij
       obtain ⟨h1, h2⟩ := pt_inj hij
       first | linarith | nlinarith)

lemma Ycl_cross (m : ℕ) : crosses (Ycl ε m) := by
  refine ⟨0, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩⟩
  · rw [Y0, Y1, pt_smul, pt_smul, pt_add, ← pt_zero]
    apply pt_ext <;> ring
  · rw [Y2, Y3, pt_smul, pt_smul, pt_add, ← pt_zero]
    apply pt_ext <;> ring

end

lemma not_cross {h : ℝ} (hh : 0 < h) : ¬ crosses (rectangle h) := by
  rintro ⟨x, ⟨a, b, ha, hb, hab, rfl⟩, ⟨a', b', ha', hb', hab', h2⟩⟩
  rw [R0, R1, R2, R3, pt_smul, pt_smul, pt_add, pt_smul, pt_smul, pt_add] at h2
  obtain ⟨_, hy⟩ := pt_inj h2
  have e : -(a' + b') * h = (a + b) * h := by linarith [hy]
  rw [hab, hab'] at e
  linarith

lemma upd_smul {m : ℕ} (X : Cloud 1) (Y : Cloud m) {c : ℝ} (hc : 0 < c) :
    update X (fun i => c • Y i) = update X Y := by
  funext i
  unfold update
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hc, ← smul_sub, smul_smul]
  congr 1
  rw [div_mul_eq_mul_div, mul_comm (dist (X i) (X j)) c, mul_div_mul_left _ _ hc.ne']

end OMA.Mo73432

open OMA.S_mo_73432 in
theorem OMA.solution : type_of% @OMA.S_mo_73432.main := by
  intro ε hε
  refine ⟨OMA.Mo73432.hh ε, OMA.Mo73432.hh_pos hε, OMA.Mo73432.not_cross (OMA.Mo73432.hh_pos hε),
    fun m => ⟨fun i => (2 : ℝ) • OMA.Mo73432.Ycl ε m i, OMA.Mo73432.Ycl ε m, ?_,
      OMA.Mo73432.Ycl_inj hε m, ?_, ?_, OMA.Mo73432.upd_fix hε m, OMA.Mo73432.Ycl_cross hε m,
      OMA.Mo73432.bounds hε m⟩⟩
  · intro i j h
    exact OMA.Mo73432.Ycl_inj hε m (smul_right_injective _ two_ne_zero h)
  · intro h
    have h0 : (2 : ℝ) • OMA.Mo73432.Ycl ε m 0 = OMA.Mo73432.Ycl ε m 0 := congrFun h 0
    rw [OMA.Mo73432.Y0, OMA.Mo73432.pt_smul] at h0
    obtain ⟨h1, -⟩ := OMA.Mo73432.pt_inj h0
    have := OMA.Mo73432.pp_pos hε
    linarith
  · rw [OMA.Mo73432.upd_smul _ _ two_pos]
    exact OMA.Mo73432.upd_fix hε m
