import OMAStatements.S_mse_3131506
-- Upstream: lefttosolve statements/mse-3131506.lean (declaration OMA.S_mse_3131506.main)
-- Credit: @TataSatyaPratheek
-- Idea: Bertrand for n-1 gives a prime in [n, 2n-2], equal to n only if n is prime; second part: q <= r < (n+2)^2 and n^2 <= p.
open OMA.S_mse_3131506 in
theorem OMA.solution : type_of% @OMA.S_mse_3131506.main := by
  constructor
  · intro n a b ha hb hab
    have h2 := ha.two_le
    have h2' := hb.two_le
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n - 1) (by omega)
    refine ⟨p, hp, by omega, by omega, fun hn => ?_⟩
    rcases Nat.lt_or_ge n p with h | h
    · exact h
    · exfalso
      have : p = n := by omega
      exact hn (this ▸ hp)
  · intro n p q r hn hp1 hp2 hr1 hr2 hr hgap
    have hq : q ≤ r := by
      by_contra hc
      push_neg at hc
      exact hgap r (by nlinarith) hc hr
    have hn2 : 0 < n ^ 2 := by positivity
    have hpp : n ^ 2 ≤ p := hp1
    nlinarith [Nat.mul_le_mul_right (n ^ 2) hq, Nat.mul_le_mul hpp (le_refl ((n + 2) ^ 2))]
