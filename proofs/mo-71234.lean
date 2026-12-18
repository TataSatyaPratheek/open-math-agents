import OMAStatements.S_mo_71234
-- Upstream: lefttosolve statements/mo-71234.lean (declaration OMA.S_mo_71234.main)
-- Credit: @TataSatyaPratheek
-- Idea: expand the four-term sum (binomials 1,3,3,1) and compare polynomials.
theorem OMA.solution : type_of% @OMA.S_mo_71234.main := by
  intro a x
  simp [Finset.sum_range_succ, Nat.choose]
  ring
