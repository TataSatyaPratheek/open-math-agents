import OMAStatements.S_mo_126161
-- Upstream: lefttosolve statements/mo-126161.lean (declaration OMA.S_mo_126161.main)
-- Credit: @TataSatyaPratheek
-- Idea: take the box [1,m] x [1,n]: (2n+1)i + (2m+1)j <= 4mn + m + n < (2m+1)(2n+1).
theorem OMA.solution : type_of% @OMA.S_mo_126161.main := by
  intro m n
  refine ⟨Finset.Icc 1 m ×ˢ Finset.Icc 1 n, by simp, ?_⟩
  rintro ⟨i, j⟩ hz
  simp only [Finset.mem_product, Finset.mem_Icc] at hz
  obtain ⟨⟨hi1, hi2⟩, hj1, hj2⟩ := hz
  refine ⟨hi1, hj1, ?_⟩
  have h1 : (2*n+1)*i ≤ (2*n+1)*m := Nat.mul_le_mul_left _ hi2
  have h2 : (2*m+1)*j ≤ (2*m+1)*n := Nat.mul_le_mul_left _ hj2
  dsimp only
  nlinarith
