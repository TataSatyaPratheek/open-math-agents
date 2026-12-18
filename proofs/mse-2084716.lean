import OMAStatements.S_mse_2084716
-- Upstream: lefttosolve statements/mse-2084716.lean (declaration OMA.S_mse_2084716.main)
-- Credit: @TataSatyaPratheek
-- Idea: induction on n using (k+1)! = (k+1) k! for the ratio of consecutive terms; the binomial form via C(3n+3,n+1)(n+1)!(2n+2)! = (3n+3)!.
open OMA.S_mse_2084716 in
theorem OMA.solution : type_of% @OMA.S_mse_2084716.main := by
  have ha : ∀ n : ℕ, aTerm n = 2 * (n.factorial : ℚ) * ((2 * n).factorial : ℚ) / ((3 * n + 2).factorial : ℚ) := by
    intro n
    induction n with
    | zero => simp [aTerm]
    | succ n ih =>
      rw [aTerm, ih, show 2 * (n + 1) = (2 * n + 1) + 1 by ring,
        show 3 * (n + 1) + 2 = ((3 * n + 2) + 1 + 1) + 1 by ring]
      simp only [Nat.factorial_succ]
      push_cast
      have h1 := Nat.factorial_pos n
      have h2 := Nat.factorial_pos (2 * n)
      have h3 := Nat.factorial_pos (3 * n + 2)
      field_simp
      ring
  have hb : ∀ n : ℕ, bTerm n = 3 * (n.factorial : ℚ) * ((2 * n + 2).factorial : ℚ) / ((3 * n + 3).factorial : ℚ) := by
    intro n
    induction n with
    | zero => simp [bTerm, Nat.factorial]; norm_num
    | succ n ih =>
      rw [bTerm, ih, show 2 * (n + 1) + 2 = (2 * n + 2 + 1) + 1 by ring,
        show 3 * (n + 1) + 3 = ((3 * n + 3) + 1 + 1) + 1 by ring]
      simp only [Nat.factorial_succ]
      push_cast
      have h1 := Nat.factorial_pos n
      have h2 := Nat.factorial_pos (2 * n + 2)
      have h3 := Nat.factorial_pos (3 * n + 3)
      field_simp
      ring
  intro n
  refine ⟨ha n, ?_⟩
  rw [hb n]
  have hc := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ 3 * (n + 1) by omega)
  rw [show 3 * (n + 1) - (n + 1) = 2 * n + 2 by omega, show 3 * (n + 1) = 3 * n + 3 by ring] at hc
  rw [show 3 * (n + 1) = 3 * n + 3 by ring]
  have hc' : ((Nat.choose (3 * n + 3) (n + 1) : ℕ) : ℚ) * ((n + 1).factorial : ℚ) * ((2 * n + 2).factorial : ℚ)
      = ((3 * n + 3).factorial : ℚ) := by exact_mod_cast hc
  rw [← hc', Nat.factorial_succ]
  have h1 := Nat.factorial_pos n
  have h2 := Nat.factorial_pos (2 * n + 2)
  have h4 : 0 < Nat.choose (3 * n + 3) (n + 1) := Nat.choose_pos (by omega)
  push_cast
  field_simp
  rw [Nat.factorial_succ]
  push_cast
  ring
