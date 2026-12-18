import OMAStatements.S_oeis_a202055
-- Upstream: lefttosolve statements/oeis-a202055.lean (declaration OMA.S_oeis_a202055.main)
-- Credit: @TataSatyaPratheek
-- Idea: a is defined by the same finite case table as the right-hand side; split on n and close each case by rfl.
theorem OMA.solution : type_of% @OMA.S_oeis_a202055.main := by
  intro n
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | _ + 9 => rfl
