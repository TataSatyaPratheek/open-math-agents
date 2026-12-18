import OMAStatements.S_mo_307567
-- Upstream: lefttosolve statements/mo-307567.lean (declaration OMA.S_mo_307567.main)
-- Credit: @TataSatyaPratheek
-- Idea: adding the two constraints and using the third gives (a+b)(1-3e) <= -2, while a+b > 0 and 1-3e >= 0.
theorem OMA.solution : type_of% @OMA.S_mo_307567.main := by
  intro ε a b c hε hε3 hc h1 h2 h3
  have hs : 0 < a + b := by
    by_contra hneg
    replace hneg := not_lt.mp hneg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hε.le hneg]
  nlinarith [mul_nonneg hs.le (show (0:ℝ) ≤ 1 - 3 * ε by linarith)]
