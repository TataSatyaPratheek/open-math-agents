import OMAStatements.S_oeis_a389614
-- Upstream: lefttosolve statements/oeis-a389614.lean (declaration OMA.S_oeis_a389614.main)
-- Credit: @TataSatyaPratheek
-- Idea: a is defined by exactly the closed form on the right-hand side, so the identity holds by rfl.
theorem OMA.solution : type_of% @OMA.S_oeis_a389614.main := fun _ => rfl
