import OMAStatements.S_oeis_a007478
-- Upstream: lefttosolve statements/oeis-a007478.lean (declaration OMA.S_oeis_a007478.main)
-- Credit: @TataSatyaPratheek
-- Idea: a is defined as the very list lookup on the right-hand side, so both sides agree by rfl.
theorem OMA.solution : type_of% @OMA.S_oeis_a007478.main := fun _ _ => rfl
