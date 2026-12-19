import OMAStatements.S_mo_18932
-- Upstream: lefttosolve statements/mo-18932.lean (declaration OMA.S_mo_18932.main)
-- Credit: @TataSatyaPratheek
-- Multiplicativity of the absolute ideal norm (Mathlib Ideal.absNorm is a monoid hom).

open OMA.S_mo_18932 in
theorem OMA.solution : type_of% @OMA.S_mo_18932.main := by
  intro S _ _ _ _ I J
  exact map_mul Ideal.absNorm I J
