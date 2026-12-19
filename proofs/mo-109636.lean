import OMAStatements.S_mo_109636
-- Upstream: lefttosolve statements/mo-109636.lean (declaration OMA.S_mo_109636.main)
-- Credit: @TataSatyaPratheek
-- Idea: on a well-order a strictly monotone self-map is inflationary (Mathlib StrictMono.le_apply).
open OMA.S_mo_109636 in
theorem OMA.solution : type_of% @OMA.S_mo_109636.main := by
  intro f hf a
  exact hf.le_apply
