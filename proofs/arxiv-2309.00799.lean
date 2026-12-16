import OMAStatements.S_arxiv_2309_00799
-- Upstream: lefttosolve statements/arxiv-2309.00799.lean (declaration OMA.S_arxiv_2309_00799.main), statement PR #112322
-- Credit: @TataSatyaPratheek
open OMA.S_arxiv_2309_00799 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_00799.main := by
  intro w hw b1 b2 b3 b4
  have hw1 : w - 1 ≠ 0 := fun h => hw (by linear_combination (w + 1) * h)
  have hw2 : w + 1 ≠ 0 := fun h => hw (by linear_combination (w - 1) * h)
  refine ⟨fun p => ⟨⟨fun ⟨ha, hb⟩ => ?_, ?_⟩, ⟨fun ⟨ha, hb⟩ => ?_, ?_⟩,
    ⟨fun ⟨ha, hb⟩ => ?_, ?_⟩, ⟨fun ⟨ha, hb⟩ => ?_, ?_⟩⟩, ?_, ?_, ?_⟩
  · simp only [line41, line12] at ha hb
    have h : (w - 1) * (p.1 + 1) = 0 := by linear_combination ha - hb
    have h1 : p.1 = -1 := by
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hw1
      · linear_combination h
    refine Prod.ext h1 ?_
    simp only [b1]; linear_combination hb - h1
  · rintro rfl; simp only [b1, line41, line12]; constructor <;> ring
  · simp only [line12, line23] at ha hb
    have h : (w + 1) * (p.1 - 1) = 0 := by linear_combination ha - hb
    have h1 : p.1 = 1 := by
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hw2
      · linear_combination h
    refine Prod.ext h1 ?_
    simp only [b2]; linear_combination ha - h1
  · rintro rfl; simp only [b2, line12, line23]; constructor <;> ring
  · simp only [line23, line34] at ha hb
    have h : (w - 1) * (p.1 + 1) = 0 := by linear_combination hb - ha
    have h1 : p.1 = -1 := by
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hw1
      · linear_combination h
    refine Prod.ext h1 ?_
    simp only [b3]; linear_combination hb + h1
  · rintro rfl; simp only [b3, line23, line34]; constructor <;> ring
  · simp only [line34, line41] at ha hb
    have h : (w + 1) * (p.1 - 1) = 0 := by linear_combination hb - ha
    have h1 : p.1 = 1 := by
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hw2
      · linear_combination h
    refine Prod.ext h1 ?_
    simp only [b4]; linear_combination ha + h1
  · rintro rfl; simp only [b4, line34, line41]; constructor <;> ring
  · simp only [Indeterminate, forwardDen, forwardNumZ, forwardNumU, b1, b2, b3, b4]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> ring
  · rintro p q ⟨h1, h2⟩ hD hp hq
    have e1 : q.1 * forwardDen w p = forwardNumZ w p := by
      simp only [forwardDen, forwardNumZ]; linear_combination h1 + p.1 * h2
    have e2 : q.2 * forwardDen w p = forwardNumU w p := by
      simp only [forwardDen, forwardNumU]
      linear_combination (2 * p.1 - w) * h1 + (1 - p.2) * h2
    simp only [lineRatio]
    rw [div_eq_div_iff hq hp]
    apply mul_left_cancel₀ (pow_ne_zero 2 hD)
    simp only [lineDen, line12, line23, line34, line41]
    have k1 : forwardDen w p ^ 2 * ((q.2 + q.1 - w) * (q.2 - q.1 + w) *
        ((p.2 - w * p.1 + 1) * (p.2 + w * p.1 - 1))) =
        (q.2 * forwardDen w p + q.1 * forwardDen w p - w * forwardDen w p) *
        (q.2 * forwardDen w p - q.1 * forwardDen w p + w * forwardDen w p) *
        ((p.2 - w * p.1 + 1) * (p.2 + w * p.1 - 1)) := by ring
    have k2 : forwardDen w p ^ 2 * ((p.2 + p.1 - w) * (p.2 - p.1 + w) *
        ((q.2 - w * q.1 + 1) * (q.2 + w * q.1 - 1))) =
        (p.2 + p.1 - w) * (p.2 - p.1 + w) *
        ((q.2 * forwardDen w p - w * (q.1 * forwardDen w p) + forwardDen w p) *
         (q.2 * forwardDen w p + w * (q.1 * forwardDen w p) - forwardDen w p)) := by ring
    rw [k1, k2, e1, e2]
    simp only [forwardDen, forwardNumZ, forwardNumU]
    ring
  · refine ⟨(0, 0), (0, 2), ?_, ?_, ?_⟩
    · simp only [lineDen, line23, line41]; norm_num
    · simp only [lineDen, line23, line41]; norm_num
    · simp only [lineRatio, lineDen, line12, line23, line34, line41]
      intro h
      rw [div_eq_div_iff (by norm_num) (by norm_num)] at h
      apply hw
      linear_combination (-1/4 : ℂ) * h
