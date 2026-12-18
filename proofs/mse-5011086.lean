import OMAStatements.S_mse_5011086
-- Upstream: lefttosolve statements/mse-5011086.lean (declaration OMA.S_mse_5011086.main)
-- Credit: @TataSatyaPratheek
-- Idea: 4^j = 1 mod 3, so 3n+1 = 2^k forces k even (odd k gives 2 mod 3); then n = (4^j-1)/3 with j > 1 as n > 1.
open OMA.S_mse_5011086 in
theorem OMA.solution : type_of% @OMA.S_mse_5011086.main := by
  intro n hn
  have h4 : ∀ j : ℕ, 4 ^ j % 3 = 1 := fun j => by rw [Nat.pow_mod]; norm_num
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [pow_mul] at hk
      norm_num at hk
      refine ⟨j, ?_, ?_⟩
      · by_contra hj
        push_neg at hj
        interval_cases j <;> omega
      · omega
    · exfalso
      rw [pow_succ, pow_mul] at hk
      norm_num at hk
      have := h4 j
      omega
  · rintro ⟨j, hj, rfl⟩
    refine ⟨2 * j, ?_⟩
    rw [pow_mul]
    norm_num
    have := h4 j
    omega
