import OMAStatements.S_mo_381308
-- Upstream: lefttosolve statements/mo-381308.lean (declaration OMA.S_mo_381308.main)
-- Credit: @TataSatyaPratheek
-- Idea: (n+1) + sqrt(n+1) >= (n + sqrt n) + 1, and floor(a+1) = floor a + 1.
theorem OMA.solution : type_of% @OMA.S_mo_381308.main := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h0 : (0:ℝ) ≤ (n:ℝ) + Real.sqrt n := by positivity
  have h1 : (n:ℝ) + Real.sqrt n + 1 ≤ ((n+1:ℕ):ℝ) + Real.sqrt ((n+1:ℕ):ℝ) := by
    push_cast
    have := Real.sqrt_le_sqrt (show (n:ℝ) ≤ n + 1 by linarith)
    linarith
  calc ⌊(n:ℝ) + Real.sqrt n⌋₊ < ⌊(n:ℝ) + Real.sqrt n⌋₊ + 1 := Nat.lt_succ_self _
    _ = ⌊(n:ℝ) + Real.sqrt n + 1⌋₊ := (Nat.floor_add_one h0).symm
    _ ≤ _ := Nat.floor_mono h1
