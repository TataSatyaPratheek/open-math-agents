import OMAStatements.S_oeis_a271673
-- Upstream: lefttosolve statements/oeis-a271673.lean (declaration OMA.S_oeis_a271673.main)
-- Credit: @TataSatyaPratheek
-- Idea: a takes values in the natural numbers, so 0 ≤ a n holds for every n.
theorem OMA.solution : type_of% @OMA.S_oeis_a271673.main := fun _ => Nat.zero_le _
