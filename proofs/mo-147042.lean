import OMAStatements.S_mo_147042
-- Upstream: lefttosolve statements/mo-147042.lean (declaration OMA.S_mo_147042.main)
-- Credit: @TataSatyaPratheek
-- Idea: multinomial theorem (Finset.sum_pow_eq_sum_piAntidiag) applied to the constant function 1 on Fin s.
theorem OMA.solution : type_of% @OMA.S_mo_147042.main := by
  intro s n
  have h := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin s)) (fun _ => (1 : ℕ)) n
  simp only [one_pow, Finset.prod_const_one, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Nat.cast_id] at h
  exact h.symm
