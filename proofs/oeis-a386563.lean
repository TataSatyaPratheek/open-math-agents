import OMAStatements.S_oeis_a386563
-- Upstream: lefttosolve statements/oeis-a386563.lean (declaration OMA.S_oeis_a386563.main)
-- Credit: @TataSatyaPratheek
-- Idea: a n is the entry of a 14-element digit list at index (n - 1) % 14 < 14; every entry is below 10.
open OMA.S_oeis_a386563 in
theorem OMA.solution : type_of% @OMA.S_oeis_a386563.main := by
  intro n
  have hm : (n - 1) % 14 < 14 := Nat.mod_lt _ (by decide)
  unfold a
  generalize (n - 1) % 14 = m at hm ⊢
  revert m
  decide
