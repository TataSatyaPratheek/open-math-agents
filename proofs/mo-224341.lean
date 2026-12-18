import OMAStatements.S_mo_224341
-- Upstream: lefttosolve statements/mo-224341.lean (declaration OMA.S_mo_224341.main)
-- Credit: @TataSatyaPratheek
-- Idea: since sign^2 = 1 the form equals 2 b s1 s2, which takes the values 2b, -2b, -2b, 2b; count by the sign of b.
open OMA.S_mo_224341 in
theorem OMA.solution : type_of% @OMA.S_mo_224341.main := by
  intro a b
  have hc : count a b = (if 0 ≤ 2 * b then 1 else 0) + (if 0 ≤ -(2 * b) then 1 else 0)
      + ((if 0 ≤ -(2 * b) then 1 else 0) + (if 0 ≤ 2 * b then 1 else 0)) := by
    simp only [count, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [form, sign]
  rw [hc]
  rcases lt_trichotomy b 0 with h | h | h
  · have h1 : ¬ (0 ≤ 2 * b) := by linarith
    have h2 : 0 ≤ -(2 * b) := by linarith
    simp [h1, h2]
  · subst h
    simp
  · have h1 : 0 ≤ 2 * b := by linarith
    have h2 : ¬ (0 ≤ -(2 * b)) := by linarith
    simp [h1, h2]
