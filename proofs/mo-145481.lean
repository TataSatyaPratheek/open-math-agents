import OMAStatements.S_mo_145481
-- Upstream: lefttosolve statements/mo-145481.lean (declaration OMA.S_mo_145481.main)
-- Credit: @TataSatyaPratheek
-- Maximum modulus principle, Mathlib Complex.exists_mem_frontier_isMaxOn_norm.

open OMA.S_mo_145481 in
theorem OMA.solution : type_of% @OMA.S_mo_145481.main := by
  intro f U hb hne hd
  exact Complex.exists_mem_frontier_isMaxOn_norm hb hne hd
