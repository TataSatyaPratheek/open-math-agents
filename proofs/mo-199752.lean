import OMAStatements.S_mo_199752
-- Upstream: lefttosolve statements/mo-199752.lean (declaration OMA.S_mo_199752.main), statement PR #105179
-- Credit: @TataSatyaPratheek
theorem OMA.solution : type_of% @OMA.S_mo_199752.main := by
  intro F
  refine ⟨?_, ?_, fun H => ?_⟩
  · have hF : F.map (Int.castRingHom ℚ) = Polynomial.X ^ 2 + 1 := by simp [F]
    rw [hF]
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · have hd : (Polynomial.X ^ 2 + 1 : Polynomial ℚ).natDegree = 2 := by compute_degree!
      rw [hd]; simp
    · intro x hx
      simp [Polynomial.IsRoot] at hx
      nlinarith [sq_nonneg x]
  · have h : (Polynomial.X + Polynomial.C Complex.I) * (Polynomial.X - Polynomial.C Complex.I) =
        (Polynomial.X ^ 2 + 1 : Polynomial ℂ) := by
      have h' : (Polynomial.X + Polynomial.C Complex.I) * (Polynomial.X - Polynomial.C Complex.I) =
          (Polynomial.X ^ 2 - Polynomial.C (Complex.I ^ 2) : Polynomial ℂ) := by
        rw [Polynomial.C_pow]; ring
      rw [h', Complex.I_sq, Polynomial.C_neg, Polynomial.C_1, sub_neg_eq_add]
    rw [h]; simp [F]
  · have hH : (H : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero H
    have e1 : (((H : ℤ) + 1 : ℤ) : ℂ) = (H : ℂ) + 1 := by push_cast; ring
    refine ⟨(H : ℤ) + 1, 0, 0, (H : ℤ) + 1, 1 / ((H : ℂ) + 1), Complex.I / ((H : ℂ) + 1),
      ?_, ?_, ?_, ?_, ?_⟩
    · simp; omega
    · simp; omega
    · intro r s hrs
      have h2 : ((r : ℂ) + (s : ℂ) * Complex.I) =
          ((r : ℂ) * (1 / ((H : ℂ) + 1)) + (s : ℂ) * (Complex.I / ((H : ℂ) + 1))) * ((H : ℂ) + 1) := by
        rw [add_mul, mul_assoc, mul_assoc, one_div_mul_cancel hH, div_mul_cancel₀ _ hH, mul_one]
      rw [hrs, zero_mul] at h2
      have h3 := congrArg Complex.re h2
      have h4 := congrArg Complex.im h2
      simp at h3 h4
      exact ⟨h3, h4⟩
    · rw [e1]
      simp only [Int.cast_zero, Polynomial.C_0, zero_mul, add_zero, zero_add, ← mul_assoc,
        ← Polynomial.C_mul]
      rw [one_div_mul_cancel hH, div_mul_cancel₀ _ hH, Polynomial.C_1, one_mul]
    · have s1 : star (1 / ((H : ℂ) + 1)) = 1 / ((H : ℂ) + 1) := by
        rw [Complex.star_def, map_div₀, map_one, map_add, map_one, map_natCast]
      have s2 : star (Complex.I / ((H : ℂ) + 1)) = -Complex.I / ((H : ℂ) + 1) := by
        rw [Complex.star_def, map_div₀, Complex.conj_I, map_add, map_one, map_natCast]
      rw [s1, s2, e1]
      simp only [Int.cast_zero, Polynomial.C_0, zero_mul, add_zero, zero_add, ← mul_assoc,
        ← Polynomial.C_mul]
      rw [one_div_mul_cancel hH, div_mul_cancel₀ _ hH, Polynomial.C_1, one_mul, Polynomial.C_neg,
        sub_eq_add_neg]
