import OMAStatements.S_mo_438546
-- Upstream: lefttosolve statements/mo-438546.lean (declaration OMA.S_mo_438546.main)
-- Credit: @TataSatyaPratheek
-- Idea: the product of a mapped list is multiplicative over append.
theorem OMA.solution : type_of% @OMA.S_mo_438546.main := by
  intro n d M a b x y ha hb
  constructor
  · simp [List.map_append, List.prod_append, ha, hb]
  · simp [List.map_append, List.prod_append, ha, mul_assoc]
