import OMAStatements.S_mse_1697145
-- Upstream: lefttosolve statements/mse-1697145.lean (declaration OMA.S_mse_1697145.main)
-- Credit: @TataSatyaPratheek
-- Idea: 78557 + 140100870 j is congruent to 78557 mod each of 3,5,7,13,19,37,73 (140100870 = 2*3*5*7*13*19*37*73);
-- Idea: 2^36 = 1 mod each, so k 2^n + 1 = 78557 2^(n mod 36) + 1 mod p, and the classic covering of residues mod 36 gives a small prime factor.

namespace OMA.Aux_mse_1697145
open OMA.S_mse_1697145
theorem cover (p j q r : ℕ) (h36 : (2 : ZMod p) ^ 36 = 1) (hc : (140100870 : ZMod p) = 0)
    (hr : (78557 : ZMod p) * 2 ^ r + 1 = 0) : p ∣ coefficient j * 2 ^ (36 * q + r) + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  unfold coefficient
  push_cast
  rw [pow_add, pow_mul, h36, one_pow, one_mul, hc, zero_mul, add_zero]
  exact hr

theorem notPrime (p j n : ℕ) (hp : 2 ≤ p) (hp2 : p ≤ 73) (hd : p ∣ coefficient j * 2 ^ n + 1) :
    ¬ (coefficient j * 2 ^ n + 1).Prime := by
  intro h
  have hk : 78557 ≤ coefficient j * 2 ^ n := by
    unfold coefficient
    have := Nat.one_le_two_pow (n := n)
    nlinarith
  rcases h.eq_one_or_self_of_dvd p hd with h1 | h1 <;> omega
end OMA.Aux_mse_1697145

open OMA.S_mse_1697145 OMA.Aux_mse_1697145 in
theorem OMA.solution : type_of% @OMA.S_mse_1697145.main := by
  intro j
  refine ⟨⟨39278 + 70050435 * j, by unfold coefficient; ring⟩, fun n => ?_⟩
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 36 ∧ n = 36 * q + r :=
    ⟨n / 36, n % 36, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 36).symm⟩
  interval_cases r
  · exact notPrime 3 j _ (by norm_num) (by norm_num) (cover 3 j q 0 (by decide) (by decide) (by decide))
  · exact notPrime 5 j _ (by norm_num) (by norm_num) (cover 5 j q 1 (by decide) (by decide) (by decide))
  · exact notPrime 3 j _ (by norm_num) (by norm_num) (cover 3 j q 2 (by decide) (by decide) (by decide))
  · exact notPrime 73 j _ (by norm_num) (by norm_num) (cover 73 j q 3 (by decide) (by decide) (by decide))
  · exact notPrime 3 j _ (by norm_num) (by norm_num) (cover 3 j q 4 (by decide) (by decide) (by decide))
  · exact notPrime 5 j _ (by norm_num) (by norm_num) (cover 5 j q 5 (by decide) (by decide) (by decide))
  · exact notPrime 3 j _ (by norm_num) (by norm_num) (cover 3 j q 6 (by decide) (by decide) (by decide))
  · exact notPrime 7 j _ (by norm_num) (by norm_num) (cover 7 j q 7 (by decide) (by decide) (by decide))
  · exact notPrime 3 j _ (by norm_num) (by norm_num) (cover 3 j q 8 (by decide) (by decide) (by decide))
  · exact notPrime 5 j _ (by norm_num) (by norm_num) (cover 5 j q 9 (by decide) (by decide) (by decide))
  · exact notPrime 3 j _ (by norm_num) (by norm_num) (cover 3 j q 10 (by decide) (by decide) (by decide))
  · exact notPrime 13 j _ (by norm_num) (by norm_num) (cover 13 j q 11 (by decide) (by decide) (by decide))
  · exact notPrime 3 j _ (by norm_num) (by norm_num) (cover 3 j q 12 (by decide) (by decide) (by decide))
  · exact notPrime 5 j _ (by norm_num) (by norm_num) (cover 5 j q 13 (by decide) (by decide) (by decide))
  · exact notPrime 3 j _ (by norm_num) (by norm_num) (cover 3 j q 14 (by decide) (by decide) (by decide))
  · exact notPrime 19 j _ (by norm_num) (by norm_num) (cover 19 j q 15 (by decide) (by decide) (by decide))
  · exact notPrime 3 j _ (by norm_num) (by norm_num) (cover 3 j q 16 (by decide) (by decide) (by decide))
  · exact notPrime 5 j _ (by norm_num) (by norm_num) (cover 5 j q 17 (by decide) (by decide) (by decide))
  · exact notPrime 3 j _ (by norm_num) (by norm_num) (cover 3 j q 18 (by decide) (by decide) (by decide))
  · exact notPrime 7 j _ (by norm_num) (by norm_num) (cover 7 j q 19 (by decide) (by decide) (by decide))
  · exact notPrime 3 j _ (by norm_num) (by norm_num) (cover 3 j q 20 (by decide) (by decide) (by decide))
  · exact notPrime 5 j _ (by norm_num) (by norm_num) (cover 5 j q 21 (by decide) (by decide) (by decide))
  · exact notPrime 3 j _ (by norm_num) (by norm_num) (cover 3 j q 22 (by decide) (by decide) (by decide))
  · exact notPrime 13 j _ (by norm_num) (by norm_num) (cover 13 j q 23 (by decide) (by decide) (by decide))
  · exact notPrime 3 j _ (by norm_num) (by norm_num) (cover 3 j q 24 (by decide) (by decide) (by decide))
  · exact notPrime 5 j _ (by norm_num) (by norm_num) (cover 5 j q 25 (by decide) (by decide) (by decide))
  · exact notPrime 3 j _ (by norm_num) (by norm_num) (cover 3 j q 26 (by decide) (by decide) (by decide))
  · exact notPrime 37 j _ (by norm_num) (by norm_num) (cover 37 j q 27 (by decide) (by decide) (by decide))
  · exact notPrime 3 j _ (by norm_num) (by norm_num) (cover 3 j q 28 (by decide) (by decide) (by decide))
  · exact notPrime 5 j _ (by norm_num) (by norm_num) (cover 5 j q 29 (by decide) (by decide) (by decide))
  · exact notPrime 3 j _ (by norm_num) (by norm_num) (cover 3 j q 30 (by decide) (by decide) (by decide))
  · exact notPrime 7 j _ (by norm_num) (by norm_num) (cover 7 j q 31 (by decide) (by decide) (by decide))
  · exact notPrime 3 j _ (by norm_num) (by norm_num) (cover 3 j q 32 (by decide) (by decide) (by decide))
  · exact notPrime 5 j _ (by norm_num) (by norm_num) (cover 5 j q 33 (by decide) (by decide) (by decide))
  · exact notPrime 3 j _ (by norm_num) (by norm_num) (cover 3 j q 34 (by decide) (by decide) (by decide))
  · exact notPrime 13 j _ (by norm_num) (by norm_num) (cover 13 j q 35 (by decide) (by decide) (by decide))
