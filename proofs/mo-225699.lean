import OMAStatements.S_mo_225699
-- Upstream: lefttosolve statements/mo-225699.lean (declaration OMA.S_mo_225699.main)
-- Credit: @TataSatyaPratheek
-- Idea: 9 = 1 + 8, and with p = 2j+3: (3 * 2^j)^2 = 2^(2j+3) + 2^(2j).
theorem OMA.solution : type_of% @OMA.S_mo_225699.main := by
  intro p hp h7
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by omega, ?_⟩⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  subst hk
  have e1 : (2*(j+1)+1 - 3)/2 = j := by omega
  have e2 : 2*(j+1)+1 - 3 = 2*j := by omega
  rw [e1, e2]
  simp only [one_pow, mul_one]
  ring
