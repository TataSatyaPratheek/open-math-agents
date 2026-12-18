import OMAStatements.S_mo_48669
-- Upstream: lefttosolve statements/mo-48669.lean (declaration OMA.S_mo_48669.main)
-- Credit: @TataSatyaPratheek
-- Idea: f(p) - f(1) is divisible by p - 1, which is even for odd p, so 2 | f(p) = q and q = 2.
theorem OMA.solution : type_of% @OMA.S_mo_48669.main := by
  intro f he p q hp hq h
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  · right
    have hodd : Odd p := hp.odd_of_ne_two hp2
    have h1 : ((p:ℤ) - 1) ∣ f.eval (p:ℤ) - f.eval 1 := Polynomial.sub_dvd_eval_sub _ _ _
    have h2 : (2:ℤ) ∣ (p:ℤ) - 1 := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k, by rw [hk]; push_cast; ring⟩
    have h3 : (2:ℤ) ∣ f.eval (p:ℤ) := by
      have h4 := dvd_add (dvd_trans h2 h1) he
      simpa using h4
    rw [h] at h3
    have h4 : 2 ∣ q := by exact_mod_cast h3
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h4).symm
