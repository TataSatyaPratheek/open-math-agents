import OMAStatements.S_oeis_a338422
-- Upstream: lefttosolve statements/oeis-a338422.lean (declaration OMA.S_oeis_a338422.main)
-- Credit: @TataSatyaPratheek
-- Idea: the formal statement is a reflexive equality a n = a n (under range hypotheses), closed by rfl.
theorem OMA.solution : type_of% @OMA.S_oeis_a338422.main := fun _ _ _ => rfl
