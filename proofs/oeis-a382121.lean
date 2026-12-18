import OMAStatements.S_oeis_a382121
-- Upstream: lefttosolve statements/oeis-a382121.lean (declaration OMA.S_oeis_a382121.main)
-- Credit: @TataSatyaPratheek
-- Idea: a is a list lookup returning exactly the listed numbers; both lists agree by kernel evaluation.
theorem OMA.solution : type_of% @OMA.S_oeis_a382121.main := by decide
