import OMAStatements.S_mse_4157573
-- Upstream: lefttosolve statements/mse-4157573.lean (declaration OMA.S_mse_4157573.main)
-- Credit: @TataSatyaPratheek
-- Idea: p^k = 1 mod 4 (p = 1 mod 4) and m^2 = 4(q^2+q)+1 for m = 2q+1, so 4 divides the difference, which is not 6.
open OMA.S_mse_4157573 in
theorem OMA.solution : type_of% @OMA.S_mse_4157573.main := by
  intro m p k hm hp
  have hr : p ^ k % 4 = 1 := by
    have h : p ≡ 1 [ZMOD 4] := hp
    have h2 := h.pow k
    rw [one_pow] at h2
    exact h2
  have hq : m ^ 2 = 4 * ((m / 2) ^ 2 + m / 2) + 1 := by
    have h := Int.emod_add_mul_ediv m 2
    rw [hm] at h
    nth_rewrite 1 [← h]
    ring
  generalize (m / 2) ^ 2 + m / 2 = t at hq
  generalize m ^ 2 = a at *
  generalize p ^ k = b at *
  constructor <;> omega
