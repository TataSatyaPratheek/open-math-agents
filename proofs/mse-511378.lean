import OMAStatements.S_mse_511378
-- Upstream: lefttosolve statements/mse-511378.lean (declaration OMA.S_mse_511378.main)
-- Credit: @TataSatyaPratheek
-- Idea: partial sums: S_20 > 6/5, and for i >= 20, 1/(i+1)^3 <= (1/21)(1/i - 1/(i+1)), so every partial sum <= S_20 + 1/420 < 11/9;
-- Idea: 6/5 and 11/9 are Farey neighbours (55 - 54 = 1), so no a/b with b <= 10 lies strictly between them.
open OMA.S_mse_511378 in
theorem OMA.solution : type_of% @OMA.S_mse_511378.main := by
  obtain ⟨f, hfdef⟩ : ∃ f : ℕ → ℝ, ∀ n : ℕ, f n = 1 / ((n : ℝ) + 1) ^ 3 :=
    ⟨fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 3, fun n => rfl⟩
  have hz : zetaThree = ∑' n, f n := by unfold zetaThree; simp only [hfdef]
  have hf : ∀ n, 0 ≤ f n := fun n => by rw [hfdef]; positivity
  have hstep : ∀ n : ℕ, 20 ≤ n → f n ≤ (1 / 21) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
    intro n hn
    have hn' : (20 : ℝ) ≤ n := by exact_mod_cast hn
    have e : (1 / 21) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) = 1 / (21 * (n : ℝ) * ((n : ℝ) + 1)) := by
      field_simp
      ring
    rw [e, hfdef]
    apply one_div_le_one_div_of_le (by positivity)
    have h0 : 0 ≤ ((n : ℝ) - 20) * ((n : ℝ) + 1) := mul_nonneg (by linarith) (by positivity)
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) h0]
  have hclaim : ∀ n : ℕ, 20 ≤ n → ∑ i ∈ Finset.range n, f i ≤
      (∑ i ∈ Finset.range 20, f i) + (1 / 21) * (1 / 20 - 1 / (n : ℝ)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [Finset.sum_range_succ]
      have := hstep n hn
      push_cast
      linarith
  have hbound : ∀ n, ∑ i ∈ Finset.range n, f i ≤ (∑ i ∈ Finset.range 20, f i) + 1 / 420 := by
    intro n
    rcases Nat.lt_or_ge n 20 with h | h
    · have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h.le)
        (fun i _ _ => hf i) (f := f)
      exact this.trans (le_add_of_nonneg_right (by norm_num))
    · have := hclaim n h
      have hn : (0 : ℝ) < 1 / (n : ℝ) := by
        have : (20 : ℝ) ≤ n := by exact_mod_cast h
        positivity
      linarith
  have hsum : Summable f := summable_of_sum_range_le hf hbound
  have hup : ∑' n, f n ≤ (∑ i ∈ Finset.range 20, f i) + 1 / 420 := Real.tsum_le_of_sum_range_le hf hbound
  have hlow : ∑ i ∈ Finset.range 20, f i ≤ ∑' n, f n := hsum.sum_le_tsum _ (fun i _ => hf i)
  rw [← hz] at hup hlow
  have hS : (6 : ℝ) / 5 < ∑ i ∈ Finset.range 20, f i ∧ ∑ i ∈ Finset.range 20, f i + 1 / 420 < 11 / 9 := by
    simp only [hfdef]
    norm_num [Finset.sum_range_succ]
  have h1 : (6 : ℝ) / 5 < zetaThree := by linarith [hS.1]
  have h2 : zetaThree < (11 : ℝ) / 9 := by linarith [hS.2]
  refine ⟨h1, h2, fun a b hb hb10 heq => ?_⟩
  rw [heq] at h1 h2
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_lt_div_iff₀ (by norm_num) hb'] at h1
  rw [div_lt_div_iff₀ hb' (by norm_num)] at h2
  have i1 : 6 * (b : ℤ) < a * 5 := by exact_mod_cast h1
  have i2 : a * 9 < 11 * (b : ℤ) := by exact_mod_cast h2
  interval_cases b <;> omega
