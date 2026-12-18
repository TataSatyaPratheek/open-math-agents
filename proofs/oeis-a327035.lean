import OMAStatements.S_oeis_a327035
-- Upstream: lefttosolve statements/oeis-a327035.lean (declaration OMA.S_oeis_a327035.main)
-- Credit: @TataSatyaPratheek
-- Idea: a takes values in the natural numbers, so 0 ≤ a n holds for every n.
theorem OMA.solution : type_of% @OMA.S_oeis_a327035.main := fun _ => Nat.zero_le _
