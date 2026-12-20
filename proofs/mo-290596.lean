import OMAStatements.S_mo_290596

-- Upstream: lefttosolve statements/mo-290596.lean (declaration OMA.S_mo_290596.main)
-- Credit: @TataSatyaPratheek
-- The statement is Mathlib's characterisation of conformality at a point through the Fréchet derivative
-- (`conformalAt_iff_isConformalMap_fderiv`, Mathlib.Analysis.Calculus.Conformal.NormedSpace).

theorem OMA.solution : type_of% @OMA.S_mo_290596.main :=
  fun _ _ _ _ _ _ _ _ => conformalAt_iff_isConformalMap_fderiv
