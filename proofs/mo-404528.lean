import OMAStatements.S_mo_404528
-- Upstream: lefttosolve statements/mo-404528.lean (declaration OMA.S_mo_404528.main)
-- Credit: @TataSatyaPratheek
-- Idea: (a+b) mod n is a+b when a+b < n and a+b-n otherwise (as a, b < n).
theorem OMA.solution : type_of% @OMA.S_mo_404528.main := by
  intro n a b hn ha hb
  have hn' : (n : ℝ) ≠ 0 := by positivity
  split_ifs with h
  · rw [Nat.mod_eq_of_lt h]
    push_cast
    ring
  · have hm : (a + b) % n = a + b - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hm, Nat.cast_sub (by omega)]
    push_cast
    field_simp
