import OMAStatements.S_mo_187699
-- Upstream: lefttosolve statements/mo-187699.lean (declaration OMA.S_mo_187699.main)
-- Credit: @TataSatyaPratheek
-- Idea: divisors of a prime; a + p b = p forces b <= 1, giving the two cases.
theorem OMA.solution : type_of% @OMA.S_mo_187699.main := by
  intro p hp
  refine ⟨fun d hd => (Nat.dvd_prime hp).mp hd, fun a b => ?_⟩
  have h2 := hp.two_le
  constructor
  · intro h
    rcases Nat.lt_or_ge b 1 with hb | hb
    · left
      have hb0 : b = 0 := by omega
      subst hb0
      simp at h
      exact ⟨h, rfl⟩
    · right
      have hb1 : b = 1 := by
        by_contra hne
        have : p * 2 ≤ p * b := Nat.mul_le_mul_left p (by omega)
        omega
      subst hb1
      exact ⟨by omega, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
