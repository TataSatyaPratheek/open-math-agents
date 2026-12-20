import OMAStatements.S_mo_135173
-- Upstream: lefttosolve statements/mo-135173.lean (declaration OMA.S_mo_135173.main), statement PR #307935
-- Credit: @TataSatyaPratheek
-- Idea: the singletons form an open cover of a discrete space; compactness gives a finite subcover
-- (Mathlib's `finite_of_compact_of_discrete`).
open OMA.S_mo_135173 in
theorem OMA.solution : type_of% @OMA.S_mo_135173.main := by
  intro G _ _ _
  exact finite_of_compact_of_discrete
