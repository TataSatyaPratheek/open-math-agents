import OMAStatements.S_mo_262054
-- Upstream: lefttosolve statements/mo-262054.lean (declaration OMA.S_mo_262054.main)
-- Credit: @TataSatyaPratheek
-- Idea: clear t and t^-1 denominators and expand both sides.
theorem OMA.solution : type_of% @OMA.S_mo_262054.main := by
  intro a b c t ht
  field_simp
  ring
