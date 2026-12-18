import OMAStatements.S_mo_381382
-- Upstream: lefttosolve statements/mo-381382.lean (declaration OMA.S_mo_381382.main)
-- Credit: @TataSatyaPratheek
-- Idea: u^2 + v^2 = w^2 (Pythagorean parametrisation), so the identity factors through ((1-s) a + s b)^2; the first two are field identities.
theorem OMA.solution : type_of% @OMA.S_mo_381382.main := by
  intro t s ht
  dsimp only
  have h1 : (1 + t ^ 2) ≠ 0 := by positivity
  have h2 : (1 + t) ^ 2 ≠ 0 := by positivity
  refine ⟨by field_simp, by field_simp; ring, by ring⟩
