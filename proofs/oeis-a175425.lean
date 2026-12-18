import OMAStatements.S_oeis_a175425
-- Upstream: lefttosolve statements/oeis-a175425.lean (declaration OMA.S_oeis_a175425.main)
-- Credit: @TataSatyaPratheek
-- Idea: a is a five-way case split with values 0, 10, 24, 27, 33, each at most 33.
open OMA.S_oeis_a175425 in
theorem OMA.solution : type_of% @OMA.S_oeis_a175425.main := by
  intro n
  unfold a
  split_ifs <;> omega
