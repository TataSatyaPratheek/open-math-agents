import OMAStatements.S_mse_1971626
-- Upstream: lefttosolve statements/mse-1971626.lean (declaration OMA.S_mse_1971626.main)
-- Credit: @TataSatyaPratheek
-- Idea: odd n: phi(2n) = phi(n); n = 2m with m odd: phi(m) = phi(n); either way a second preimage.
open OMA.S_mse_1971626 in
theorem OMA.solution : type_of% @OMA.S_mse_1971626.main := by
  intro n hn h
  by_contra h4
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
  · have hmodd : Odd m := by
      rcases Nat.even_or_odd m with ⟨c, hc⟩ | hc
      · exfalso; apply h4; exact ⟨c, by omega⟩
      · exact hc
    have ht : m.totient = n.totient := by
      rw [hm, ← two_mul, Nat.totient_mul (Nat.coprime_two_left.2 hmodd), Nat.totient_two, one_mul]
    have := h m ht
    omega
  · have ht : (2 * n).totient = n.totient := by
      rw [Nat.totient_mul (Nat.coprime_two_left.2 hodd), Nat.totient_two, one_mul]
    have := h (2 * n) ht
    omega
