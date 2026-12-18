import OMAStatements.S_mo_164983
-- Upstream: lefttosolve statements/mo-164983.lean (declaration OMA.S_mo_164983.main)
-- Credit: @TataSatyaPratheek
-- Idea: a non-cyclic group of order 4 has no element of order 4, so x^2 = 1 for all x, exponent 2: Klein four; Klein four is never cyclic.
theorem OMA.solution : type_of% @OMA.S_mo_164983.main := by
  intro G _ _ h
  refine ⟨?_, fun hb => by have := hb.2; exact IsKleinFour.not_isCyclic hb.1⟩
  by_cases hc : IsCyclic G
  · exact Or.inl hc
  · right
    have hx : ∀ x : G, x ^ 2 = 1 := by
      intro x
      have hd : orderOf x ∣ 4 := h ▸ orderOf_dvd_natCard x
      have h4 : orderOf x ≠ 4 := fun h4 => hc (isCyclic_of_orderOf_eq_card x (h4.trans h.symm))
      have h2 : orderOf x ∣ 2 := by
        have hm : orderOf x ∈ Nat.divisors 4 := Nat.mem_divisors.2 ⟨hd, by norm_num⟩
        have hdiv : Nat.divisors 4 = {1, 2, 4} := by decide
        rw [hdiv] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h1 | h1
        · rw [h1]; norm_num
        · rw [h1]
        · exact absurd h1 h4
      exact orderOf_dvd_iff_pow_eq_one.mp h2
    have hd2 : Monoid.exponent G ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one hx
    have hne1 : Monoid.exponent G ≠ 1 := by
      intro h1
      rw [Monoid.exp_eq_one_iff] at h1
      have := (Finite.card_le_one_iff_subsingleton (α := G)).mpr h1
      omega
    refine ⟨h, ?_⟩
    rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with h' | h'
    · exact absurd h' hne1
    · exact h'
