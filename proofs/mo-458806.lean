import OMAStatements.S_mo_458806
-- Upstream: lefttosolve statements/mo-458806.lean (declaration OMA.S_mo_458806.main)
-- Credit: @TataSatyaPratheek
-- Idea: |z| /= 1 has a prime factor (Nat.exists_prime_and_dvd on natAbs); a prime cannot divide +-1.
theorem OMA.solution : type_of% @OMA.S_mo_458806.main := by
  intro z
  constructor
  · intro h
    by_contra hz
    have hne : z.natAbs ≠ 1 := by
      intro h1
      rcases Int.natAbs_eq_iff.mp h1 with h2 | h2
      · exact hz (Or.inl (by simpa using h2))
      · exact hz (Or.inr (by simpa using h2))
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    exact h p hp (Int.natCast_dvd.mpr hpd)
  · intro h p hp hd
    have h1 : z.natAbs = 1 := by rcases h with rfl | rfl <;> rfl
    have h2 := Int.natCast_dvd.mp hd
    rw [h1, Nat.dvd_one] at h2
    exact hp.one_lt.ne' h2
