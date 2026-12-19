import OMAStatements.S_mo_146002
-- Upstream: lefttosolve statements/mo-146002.lean (declaration OMA.S_mo_146002.main)
-- Credit: @TataSatyaPratheek
-- Idea: Mathlib MvPolynomial.mem_symmetricSubalgebra.
open OMA.S_mo_146002 in
theorem OMA.solution : type_of% @OMA.S_mo_146002.main := by
  intro σ R _ p
  exact MvPolynomial.mem_symmetricSubalgebra p
