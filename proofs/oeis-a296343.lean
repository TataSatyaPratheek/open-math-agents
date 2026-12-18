import OMAStatements.S_oeis_a296343
-- Upstream: lefttosolve statements/oeis-a296343.lean (declaration OMA.S_oeis_a296343.main)
-- Credit: @TataSatyaPratheek
-- Idea: every value a n is in the range of a, witnessed by n itself.
theorem OMA.solution : type_of% @OMA.S_oeis_a296343.main := fun n => ⟨n, rfl⟩
