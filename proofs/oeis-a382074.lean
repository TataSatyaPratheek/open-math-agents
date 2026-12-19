import OMAStatements.S_oeis_a382074

-- Upstream: lefttosolve statements/oeis-a382074.lean (declaration OMA.S_oeis_a382074.main)
-- Credit: @TataSatyaPratheek
-- Disproof of the conjecture of OEIS A382074 (Felix Huber): a(2*A065381(n)) = 0 for n > 1.
-- Counterexample: 3697 is a term of A065381 other than its first term 2 (3697 is prime and
-- 3697 - 2^k is composite for k = 0..11, while 2^12 > 3697), and a(2*3697) = a(7394) > 0 because
-- x = 959 solves phi(959) + phi(6435) = phi(7394): 816 + 2880 = 3696. The totients come from
-- multiplicativity: 959 = 7 * 137, 6435 = 3^2 * 5 * 11 * 13, 7394 = 2 * 3697. The failure at 3697
-- (the 51st term of A065381) is visible in the entry's own b-file.
-- Prior work: the counterexample 3697 (x = 959) was first exhibited by @agchua's proof of the earlier,
-- mis-stated version (lefttosolve commit 0eaf748, 2026-11-28); this is an independent Lean proof of the
-- corrected statement.

namespace OMA.S_oeis_a382074

open Classical in
private theorem mem3697 : IsA065381 3697 := by
  refine ⟨by norm_num, fun q k hq h => ?_⟩
  have hk : k < 12 := by
    by_contra hk
    have h12 : 4096 ≤ 2 ^ k :=
      calc (4096 : ℕ) = 2 ^ 12 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hq' : q = 3697 - 2 ^ k := by omega
  subst hq'
  interval_cases k <;> norm_num at hq

private theorem mem2 : IsA065381 2 := by
  refine ⟨Nat.prime_two, fun q k hq h => ?_⟩
  have := hq.two_le
  have := Nat.one_le_two_pow (n := k)
  omega

private theorem phi959 : Nat.totient 959 = 816 := by
  have h7 : Nat.Prime 7 := by norm_num
  have h137 : Nat.Prime 137 := by norm_num
  have hc : Nat.Coprime 7 137 := by norm_num
  rw [show (959 : ℕ) = 7 * 137 by norm_num, Nat.totient_mul hc, Nat.totient_prime h7,
    Nat.totient_prime h137]

private theorem phi6435 : Nat.totient 6435 = 2880 := by
  have h3 : Nat.Prime 3 := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have h11 : Nat.Prime 11 := by norm_num
  have h13 : Nat.Prime 13 := by norm_num
  have c1 : Nat.Coprime (3 ^ 2) (5 * (11 * 13)) := by norm_num
  have c2 : Nat.Coprime 5 (11 * 13) := by norm_num
  have c3 : Nat.Coprime 11 13 := by norm_num
  rw [show (6435 : ℕ) = 3 ^ 2 * (5 * (11 * 13)) by norm_num, Nat.totient_mul c1,
    Nat.totient_mul c2, Nat.totient_mul c3, Nat.totient_prime_pow h3 (by norm_num : 0 < 2),
    Nat.totient_prime h5, Nat.totient_prime h11, Nat.totient_prime h13]
  norm_num

private theorem phi7394 : Nat.totient 7394 = 3696 := by
  have h2 : Nat.Prime 2 := Nat.prime_two
  have hp : Nat.Prime 3697 := by norm_num
  have hc : Nat.Coprime 2 3697 := by norm_num
  rw [show (7394 : ℕ) = 2 * 3697 by norm_num, Nat.totient_mul hc, Nat.totient_prime h2,
    Nat.totient_prime hp]

private theorem a7394 : a (2 * 3697) ≠ 0 := by
  unfold a
  rw [← Nat.pos_iff_ne_zero, Finset.card_pos]
  refine ⟨959, ?_⟩
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨by norm_num, ?_⟩
  rw [show 2 * 3697 - 959 = 6435 by norm_num, show 2 * 3697 = 7394 by norm_num,
    phi959, phi6435, phi7394]

end OMA.S_oeis_a382074

open OMA.S_oeis_a382074 in
open Classical in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a382074.main) := by
  intro h
  have hpos : 0 < Nat.count IsA065381 3697 :=
    lt_of_le_of_lt (Nat.zero_le _) (Nat.count_strict_mono mem2 (by norm_num))
  have hval : A065381 (Nat.count IsA065381 3697 + 1) = 3697 := by
    unfold A065381
    rw [Nat.add_sub_cancel]
    exact Nat.nth_count mem3697
  have := h (Nat.count IsA065381 3697 + 1) (by omega)
  rw [hval] at this
  exact a7394 this
