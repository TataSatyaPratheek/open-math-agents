import OMAStatements.S_mo_160588
-- Upstream: lefttosolve statements/mo-160588.lean (declaration OMA.S_mo_160588.main)
-- Credit: @TataSatyaPratheek
-- Operator norm bound for bilinear maps (Mathlib ContinuousLinearMap.le_opNorm₂).

open OMA.S_mo_160588 in
theorem OMA.solution : type_of% @OMA.S_mo_160588.main := by
  intro E F G _ _ _ _ _ _ B x y
  exact B.le_opNorm₂ x y
