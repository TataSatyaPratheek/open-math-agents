import OMAStatements.S_mse_298217
-- Upstream: lefttosolve statements/mse-298217.lean (declaration OMA.S_mse_298217.main)
-- Credit: @TataSatyaPratheek
-- Idea: the three snapshots are finite computations, checked by kernel evaluation (decide +kernel).
open OMA.S_mse_298217 in
theorem OMA.solution : type_of% @OMA.S_mse_298217.main := by
  decide +kernel
