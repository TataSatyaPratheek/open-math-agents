import OMAStatements.S_mo_449300
-- Upstream: lefttosolve statements/mo-449300.lean (declaration OMA.S_mo_449300.main)
-- Credit: @TataSatyaPratheek
-- Idea: Cantor's theorem as in Mathlib (Cardinal.aleph0_lt_continuum, Cardinal.not_countable_real).
open OMA.S_mo_449300 in
theorem OMA.solution : type_of% @OMA.S_mo_449300.main := by
  exact ⟨Cardinal.aleph0_lt_continuum, Cardinal.not_countable_real⟩
