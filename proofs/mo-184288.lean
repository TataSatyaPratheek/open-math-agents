import OMAStatements.S_mo_184288
-- Upstream: lefttosolve statements/mo-184288.lean (declaration OMA.S_mo_184288.main), statement PR #307006
-- Credit: @TataSatyaPratheek
-- Idea: a complete subspace admits orthogonal projections (Hilbert projection theorem), hence
-- K ⊕ Kᗮ is the whole space (Mathlib's `Submodule.isCompl_orthogonal`).
open OMA.S_mo_184288 in
theorem OMA.solution : type_of% @OMA.S_mo_184288.main := by
  intro H _ _ K _
  exact K.isCompl_orthogonal
