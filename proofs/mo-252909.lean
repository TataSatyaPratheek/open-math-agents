import OMAStatements.S_mo_252909
-- Upstream: lefttosolve statements/mo-252909.lean (declaration OMA.S_mo_252909.main), statement PR #306654
-- Credit: @TataSatyaPratheek
-- Idea: cyclicity of the trace, multiplicativity of the determinant, and the diagonal formulas
-- are standard Mathlib facts (`Matrix.trace_mul_comm`, `Matrix.det_mul`, `Matrix.det_diagonal`).
open OMA.S_mo_252909 in
theorem OMA.solution : type_of% @OMA.S_mo_252909.main := by
  intro n A B
  refine ⟨Matrix.trace_mul_comm A B, Matrix.det_mul A B, fun d => ⟨?_, Matrix.det_diagonal⟩⟩
  simp [Matrix.trace]
