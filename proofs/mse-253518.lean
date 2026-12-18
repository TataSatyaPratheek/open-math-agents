import OMAStatements.S_mse_253518
-- Upstream: lefttosolve statements/mse-253518.lean (declaration OMA.S_mse_253518.main)
-- Credit: @TataSatyaPratheek
-- Idea: coordinatewise linear inequalities: lower and upper split the square along x + y = 1 and are swapped by the half turn; the four rotated triangles are the four closed quadrant pieces of |x| + |y| <= 1, and a point with nonzero coordinates lies in exactly one quadrant.
open OMA.S_mse_253518 in
theorem OMA.solution : type_of% @OMA.S_mse_253518.main := by
  refine ⟨?_, ?_, fun p => ?_, fun p i j hx hy hi hj => ?_⟩
  · ext ⟨x, y⟩
    simp only [Set.mem_union, lower, upper, square, Set.mem_setOf_eq]
    constructor
    · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
      · exact ⟨a, by linarith, b, by linarith⟩
      · exact ⟨by linarith, a, by linarith, b⟩
    · rintro ⟨a, b, c, d⟩
      by_cases h : x + y ≤ 1
      · exact Or.inl ⟨a, c, h⟩
      · exact Or.inr ⟨b, d, by linarith⟩
  · ext ⟨x, y⟩
    simp only [upper, lower, halfTurn, Set.mem_image, Set.mem_setOf_eq, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨a, b, c⟩
      exact ⟨1 - x, 1 - y, ⟨by linarith, by linarith, by linarith⟩, by ring, by ring⟩
    · rintro ⟨u, v, ⟨a, b, c⟩, rfl, rfl⟩
      exact ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨x, y⟩ := p
    simp only [diamond, lower, Set.mem_image, Set.mem_setOf_eq, Prod.exists]
    constructor
    · intro h
      rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hx, abs_of_nonneg hy] at h
        exact ⟨0, x, y, ⟨hx, hy, h⟩, by simp [rotate]⟩
      · rw [abs_of_nonneg hx, abs_of_nonpos hy] at h
        exact ⟨3, -y, x, ⟨by linarith, hx, by linarith⟩, by simp [rotate]⟩
      · rw [abs_of_nonpos hx, abs_of_nonneg hy] at h
        exact ⟨1, y, -x, ⟨hy, by linarith, by linarith⟩, by simp [rotate]⟩
      · rw [abs_of_nonpos hx, abs_of_nonpos hy] at h
        exact ⟨2, -x, -y, ⟨by linarith, by linarith, by linarith⟩, by simp [rotate]⟩
    · rintro ⟨i, u, v, ⟨a, b, c⟩, hrot⟩
      fin_cases i <;> simp [rotate, Prod.mk.injEq] at hrot <;> obtain ⟨rfl, rfl⟩ := hrot <;>
        simp only [abs_neg, abs_of_nonneg a, abs_of_nonneg b] <;> linarith
  · obtain ⟨⟨u, v⟩, ⟨a, b, c⟩, hq⟩ := hi
    obtain ⟨⟨u', v'⟩, ⟨a', b', c'⟩, hq'⟩ := hj
    obtain ⟨x, y⟩ := p
    simp only at a b c a' b' c' hx hy
    have hx' := lt_or_gt_of_ne hx
    have hy' := lt_or_gt_of_ne hy
    fin_cases i <;> fin_cases j <;> simp [rotate, Prod.ext_iff] at hq hq' ⊢ <;>
      (obtain ⟨e1, e2⟩ := hq
       obtain ⟨e3, e4⟩ := hq'
       rcases hx' with h | h <;> rcases hy' with h' | h' <;> linarith)
