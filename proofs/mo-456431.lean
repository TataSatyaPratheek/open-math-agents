import OMAStatements.S_mo_456431
-- Upstream: lefttosolve statements/mo-456431.lean (declaration OMA.S_mo_456431.main)
-- Credit: @TataSatyaPratheek
-- Idea: a 2×20×2 box and its quarter turn have identical inputs (rotation preserves squared distances) but only one
-- shares a 2×2 face with a box at x ∈ [10,12]; area via a 1-Lipschitz projection onto ℝ²; corner contact is one point.
namespace OMA.Mo456431

open OMA.S_mo_456431 MeasureTheory Set

noncomputable def boxA : Box := ⟨0, 1, 10, 1, by norm_num, true⟩
noncomputable def boxB : Box := ⟨0, 1, 10, 1, by norm_num, false⟩
noncomputable def boxC : Box := ⟨(11, 0, 0), 1, 1, 1, by norm_num, false⟩
noncomputable def boxD : Box := ⟨0, 1, 1, 1, by norm_num, false⟩
noncomputable def boxE : Box := ⟨(2, 2, 2), 1, 1, 1, by norm_num, false⟩

theorem data_eq : data boxA = data boxB := by
  unfold data
  congr 2
  funext v w
  simp [boxA, boxB, vertex, squaredDist]
  ring

theorem disj : Disjoint (surface boxB) (surface boxC) := by
  rw [Set.disjoint_left]
  intro p hB hC
  simp only [surface, boxB, boxC, Set.mem_setOf_eq] at hB hC
  simp at hB hC
  have h1 := (abs_le.mp hB.1).2
  have h2 := (abs_le.mp hC.1).1
  linarith

def proj (p : Point) : Fin 2 → ℝ := ![p.2.1, p.2.2]

theorem proj_lip : LipschitzWith 1 proj := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  fin_cases i
  · show dist p.2.1 q.2.1 ≤ dist p q
    rw [Prod.dist_eq, Prod.dist_eq]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · show dist p.2.2 q.2.2 ≤ dist p q
    rw [Prod.dist_eq, Prod.dist_eq]
    exact (le_max_right _ _).trans (le_max_right _ _)

theorem square_sub :
    Icc (fun _ : Fin 2 => (-1 : ℝ)) (fun _ => 1) ⊆ proj '' (surface boxA ∩ surface boxC) := by
  intro u hu
  have h0 : -1 ≤ u 0 ∧ u 0 ≤ 1 := ⟨hu.1 0, hu.2 0⟩
  have h1 : -1 ≤ u 1 ∧ u 1 ≤ 1 := ⟨hu.1 1, hu.2 1⟩
  have a0 : |u 0| ≤ 1 := abs_le.mpr h0
  have a1 : |u 1| ≤ 1 := abs_le.mpr h1
  refine ⟨(10, u 0, u 1), ⟨?_, ?_⟩, ?_⟩
  · simp only [surface, boxA, Set.mem_setOf_eq]
    refine ⟨?_, ?_, ?_, Or.inl ?_⟩ <;> norm_num <;> assumption
  · simp only [surface, boxC, Set.mem_setOf_eq]
    refine ⟨?_, ?_, ?_, Or.inl ?_⟩ <;> norm_num <;> assumption
  · funext i
    fin_cases i <;> rfl

theorem area_pos : 0 < μH[2] (surface boxA ∩ surface boxC) := by
  have hvol : (μH[2] : Measure (Fin 2 → ℝ)) = volume := by
    have := hausdorffMeasure_pi_real (ι := Fin 2)
    simpa using this
  have hQ : volume (Icc (fun _ : Fin 2 => (-1 : ℝ)) (fun _ => 1)) = 4 := by
    rw [Real.volume_Icc_pi]
    simp [Fin.prod_univ_two]
    norm_num
  have hle := (proj_lip.hausdorffMeasure_image_le (d := 2) (by norm_num)
    (surface boxA ∩ surface boxC))
  have hmono := measure_mono (μ := (μH[2] : Measure (Fin 2 → ℝ))) square_sub
  rw [hvol, hQ] at hmono
  simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hle
  have : (4 : ENNReal) ≤ μH[2] (surface boxA ∩ surface boxC) := by
    calc (4 : ENNReal) ≤ _ := hmono
      _ ≤ _ := by rw [← hvol] at *; exact hle
  exact lt_of_lt_of_le (by norm_num) this

theorem corner : (1, 1, 1) ∈ surface boxD ∩ surface boxE := by
  constructor
  · simp only [surface, boxD, Set.mem_setOf_eq]; norm_num
  · simp only [surface, boxE, Set.mem_setOf_eq]; norm_num

theorem inter_sub : surface boxD ∩ surface boxE ⊆ {((1 : ℝ), (1 : ℝ), (1 : ℝ))} := by
  rintro ⟨x, y, z⟩ ⟨hD, hE⟩
  simp only [surface, boxD, boxE, Set.mem_setOf_eq] at hD hE
  simp at hD hE
  obtain ⟨hx, hy, hz, -⟩ := hD
  obtain ⟨hx', hy', hz', -⟩ := hE
  rw [abs_le] at hx hy hz hx' hy' hz'
  have ex : x = 1 := by linarith [hx.2, hx'.1]
  have ey : y = 1 := by linarith [hy.2, hy'.1]
  have ez : z = 1 := by linarith [hz.2, hz'.1]
  simp [ex, ey, ez]

theorem point_null (q : Point) : μH[2] ({q} : Set Point) = 0 := by
  have h := (LipschitzWith.const (α := Point) q).hausdorffMeasure_image_le (d := 2) (by norm_num)
    ({q} : Set Point)
  rw [Set.image_singleton] at h
  simp only [ENNReal.coe_zero] at h
  rw [ENNReal.zero_rpow_of_pos (by norm_num), zero_mul] at h
  exact le_zero_iff.mp h

end OMA.Mo456431

open OMA.S_mo_456431 in
theorem OMA.solution : type_of% @OMA.S_mo_456431.main := by
  refine ⟨⟨OMA.Mo456431.boxA, OMA.Mo456431.boxB, OMA.Mo456431.boxC, OMA.Mo456431.data_eq,
    OMA.Mo456431.disj, OMA.Mo456431.area_pos⟩, ⟨OMA.Mo456431.boxD, OMA.Mo456431.boxE,
    ⟨_, OMA.Mo456431.corner⟩, ?_⟩⟩
  exact MeasureTheory.measure_mono_null OMA.Mo456431.inter_sub (OMA.Mo456431.point_null _)
