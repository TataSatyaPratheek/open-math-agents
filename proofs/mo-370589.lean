import OMAStatements.S_mo_370589
-- Upstream: lefttosolve statements/mo-370589.lean (declaration OMA.S_mo_370589.main)
-- Credit: @TataSatyaPratheek
-- Idea: Mathlib Polynomial.cyclotomic.monic and Polynomial.natDegree_cyclotomic.
open OMA.S_mo_370589 in
theorem OMA.solution : type_of% @OMA.S_mo_370589.main := by
  intro n
  exact ⟨Polynomial.cyclotomic.monic n ℤ, Polynomial.natDegree_cyclotomic n ℤ⟩
