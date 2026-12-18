import OMAStatements.S_mse_3626640
-- Upstream: lefttosolve statements/mse-3626640.lean (declaration OMA.S_mse_3626640.main)
-- Credit: @TataSatyaPratheek
-- Idea: direct numerical verification of the five identities and coprimality conditions (norm_num).
open OMA.S_mse_3626640 in
theorem OMA.solution : type_of% @OMA.S_mse_3626640.main := by
  unfold IsSolution
  norm_num
