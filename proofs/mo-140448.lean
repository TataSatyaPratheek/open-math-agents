import OMAStatements.S_mo_140448
-- Upstream: lefttosolve statements/mo-140448.lean (declaration OMA.S_mo_140448.main)
-- Credit: @TataSatyaPratheek
-- A nonzero polynomial has finitely many roots (Mathlib Polynomial.finite_setOf_isRoot).

open OMA.S_mo_140448 in
theorem OMA.solution : type_of% @OMA.S_mo_140448.main := by
  intro p hp
  exact Polynomial.finite_setOf_isRoot hp
