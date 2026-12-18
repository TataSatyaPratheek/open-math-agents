import OMAStatements.S_mo_100844
-- Upstream: lefttosolve statements/mo-100844.lean (declaration OMA.S_mo_100844.main)
-- Credit: @TataSatyaPratheek
-- Idea: the transvection adds t times row 2 to row 1; expanding B M B^T entrywise, the Pfaffian af - be + cd is unchanged (ring).
open OMA.S_mo_100844 in
theorem OMA.solution : type_of% @OMA.S_mo_100844.main := by
  intro a b c d e f t
  dsimp only
  have hB : Matrix.transvection (0 : Fin 4) 1 t = !![1, t, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.transvection, Matrix.one_apply, Matrix.single_apply]
  refine ⟨Matrix.det_transvection_of_ne _ _ (by decide) t, ?_⟩
  rw [hB]
  simp [pf, skew, Matrix.mul_apply, Fin.sum_univ_four]
  ring
