import OMAStatements.S_wp_simple_continued_fraction
-- Upstream: lefttosolve statements/wp-simple-continued-fraction.lean (declaration OMA.S_wp_simple_continued_fraction.main)
-- Credit: @TataSatyaPratheek
-- Idea: induction: (p,q) -> (p+2q, p+q) matches c -> 1 + 1/(c+1) and flips the sign of p^2 - 2q^2; then |p/q - sqrt 2| (p/q + sqrt 2) = 1/q^2 with p/q + sqrt 2 > 1.
open OMA.S_wp_simple_continued_fraction in
theorem OMA.solution : type_of% @OMA.S_wp_simple_continued_fraction.main := by
  have key : ∀ n : ℕ, 0 < (pair n).1 ∧ 0 < (pair n).2 ∧
      convergent n = ((pair n).1 : ℝ) / ((pair n).2 : ℝ) ∧
      (pair n).1 ^ 2 - 2 * (pair n).2 ^ 2 = (-1 : ℤ) ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp [pair, convergent]
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      simp only [pair, convergent]
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [h3]
        have hq : (0 : ℝ) < (pair n).2 := by exact_mod_cast h2
        have hp : (0 : ℝ) < (pair n).1 := by exact_mod_cast h1
        push_cast
        field_simp
        ring
      · rw [pow_succ (-1 : ℤ) (n + 1), ← h4]
        ring
  intro n
  obtain ⟨h1, h2, h3, h4⟩ := key n
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [h3]
  have hP : (0 : ℝ) < (pair n).1 := by exact_mod_cast h1
  have hQ : (0 : ℝ) < (pair n).2 := by exact_mod_cast h2
  have hcast : (((pair n).1 ^ 2 - 2 * (pair n).2 ^ 2 : ℤ) : ℝ) = ((pair n).1 : ℝ) ^ 2 - 2 * ((pair n).2 : ℝ) ^ 2 := by
    push_cast
    ring
  have habs : |((pair n).1 : ℝ) ^ 2 - 2 * ((pair n).2 : ℝ) ^ 2| = 1 := by
    rw [← hcast, h4]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  generalize ((pair n).1 : ℝ) = P at *
  generalize ((pair n).2 : ℝ) = Q at *
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  have hd : (P / Q - Real.sqrt 2) * (P / Q + Real.sqrt 2) = (P ^ 2 - 2 * Q ^ 2) / Q ^ 2 := by
    have e1 : (P / Q - Real.sqrt 2) * (P / Q + Real.sqrt 2) = (P / Q) ^ 2 - 2 := by
      linear_combination (-1 : ℝ) * hs
    rw [e1]
    field_simp
  have hT : 1 < P / Q + Real.sqrt 2 := by
    have : 0 < P / Q := div_pos hP hQ
    linarith
  have hm : |P / Q - Real.sqrt 2| * (P / Q + Real.sqrt 2) = 1 / Q ^ 2 := by
    rw [← abs_of_pos (show 0 < P / Q + Real.sqrt 2 by linarith), ← abs_mul, hd, abs_div, habs,
      abs_of_pos (by positivity)]
  have hc : 0 < 1 / Q ^ 2 := by positivity
  have hdpos : 0 < |P / Q - Real.sqrt 2| := by
    by_contra h
    push_neg at h
    have h0 : |P / Q - Real.sqrt 2| = 0 := le_antisymm h (abs_nonneg _)
    rw [h0, zero_mul] at hm
    linarith
  nlinarith [mul_pos hdpos (sub_pos.2 hT)]
