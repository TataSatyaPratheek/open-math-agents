import OMAStatements.S_arxiv_2302_10044
-- Upstream: lefttosolve statements/arxiv-2302.10044.lean (declaration OMA.S_arxiv_2302_10044.main), statement PR #149649
-- Credit: @TataSatyaPratheek
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10044.main := by
  intro G _ _ x
  simp only [OMA.S_arxiv_2302_10044.characterIdempotent, Finset.smul_sum,
    MonoidAlgebra.smul_single']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum]
  show _ = MonoidAlgebra.singleAddHom g⁻¹ _
  rw [map_sum]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [MonoidAlgebra.singleAddHom_apply, mul_left_comm, mul_comm (x χ)]
