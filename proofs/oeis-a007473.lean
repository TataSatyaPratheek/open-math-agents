import OMAStatements.S_oeis_a007473
-- Upstream: lefttosolve statements/oeis-a007473.lean (declaration OMA.S_oeis_a007473.main)
-- Credit: @TataSatyaPratheek
-- Idea: the formal statement is a reflexive equality a n = a n, closed by rfl.
theorem OMA.solution : type_of% @OMA.S_oeis_a007473.main := fun _ => rfl
