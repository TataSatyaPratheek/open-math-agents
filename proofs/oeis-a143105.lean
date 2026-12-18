import OMAStatements.S_oeis_a143105
-- Upstream: lefttosolve statements/oeis-a143105.lean (declaration OMA.S_oeis_a143105.main)
-- Credit: @TataSatyaPratheek
-- Idea: a is a finite list lookup; all entries at indices below 54 are odd, checked by kernel evaluation.
theorem OMA.solution : type_of% @OMA.S_oeis_a143105.main := by decide
