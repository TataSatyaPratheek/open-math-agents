import OMAStatements.S_oeis_a194441
-- Upstream: lefttosolve statements/oeis-a194441.lean (declaration OMA.S_oeis_a194441.main)
-- Credit: @TataSatyaPratheek
-- Idea: a m is in the range of a for every m, witnessed by m itself; the hypotheses are not needed.
theorem OMA.solution : type_of% @OMA.S_oeis_a194441.main := fun _ _ _ _ _ => ⟨_, rfl⟩
