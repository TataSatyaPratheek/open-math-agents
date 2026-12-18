import OMAStatements.S_oeis_a350417
-- Upstream: lefttosolve statements/oeis-a350417.lean (declaration OMA.S_oeis_a350417.main)
-- Credit: @TataSatyaPratheek
-- Idea: a is a finite list lookup; the five values are checked by kernel evaluation.
theorem OMA.solution : type_of% @OMA.S_oeis_a350417.main := by decide
