import OMAStatements.S_oeis_a396354
-- Upstream: lefttosolve statements/oeis-a396354.lean (declaration OMA.S_oeis_a396354.main)
-- Credit: @TataSatyaPratheek
-- Idea: a is defined by exactly the polynomial expression on the right-hand side, so the identity holds by rfl.
theorem OMA.solution : type_of% @OMA.S_oeis_a396354.main := fun _ _ => rfl
