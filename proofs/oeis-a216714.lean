import OMAStatements.S_oeis_a216714
-- Upstream: lefttosolve statements/oeis-a216714.lean (declaration OMA.S_oeis_a216714.main)
-- Credit: @TataSatyaPratheek
-- Idea: both sides unfold to 2^(n-2) - padovan (n+3), since n + 3 - 5 = n - 2 in the natural numbers.
open OMA.S_oeis_a216714 in
theorem OMA.solution : type_of% @OMA.S_oeis_a216714.main := by
  intro n _
  unfold a038360 a216714
  rw [show n + 3 - 5 = n - 2 by omega]
