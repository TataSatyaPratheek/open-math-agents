import OMAStatements.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers
-- Upstream: lefttosolve statements/wp-gillies-conjecture-on-the-distribution-of-prime-divisors-of-mersenne-numbers.lean (declaration OMA.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers.main)
-- Credit: @TataSatyaPratheek
-- Idea: 2 has order p modulo q (p prime, 2^p = 1, 2 /= 1), so p | q - 1 by Fermat; q is odd and p is odd, hence 2p | q - 1 and q >= 2p + 1.
open OMA.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers in
theorem OMA.solution : type_of% @OMA.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers.main := by
  intro p q hp hp2 hq hdiv
  haveI := Fact.mk hq
  haveI := Fact.mk hp
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ p := dvd_pow_self 2 hp.ne_zero
    unfold mersenne at hdiv
    omega
  have hpow : (2 : ZMod q) ^ p = 1 := by
    have h := (ZMod.natCast_eq_zero_iff (2 ^ p - 1) q).2 hdiv
    push_cast [Nat.cast_sub h1] at h
    linear_combination h
  have hne1 : (2 : ZMod q) ≠ 1 := by
    intro h
    have : (1 : ZMod q) = 0 := by linear_combination h
    exact one_ne_zero this
  have hne0 : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    have := hq.two_le
    omega
  have hord : orderOf (2 : ZMod q) = p := orderOf_eq_prime hpow hne1
  have hpq : p ∣ q - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne0)
  have hodd : Odd q := hq.odd_of_ne_two hq2
  have h2q : 2 ∣ q - 1 := by
    obtain ⟨r, hr⟩ := hodd
    exact ⟨r, by omega⟩
  have hcop : Nat.Coprime 2 p := Nat.coprime_two_left.2 (hp.odd_of_ne_two hp2)
  have hdvd : 2 * p ∣ q - 1 := hcop.mul_dvd_of_dvd_of_dvd h2q hpq
  refine ⟨hdvd, ?_⟩
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have := Nat.le_of_dvd (by omega) hdvd
  omega
