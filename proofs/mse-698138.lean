import OMAStatements.S_mse_698138
-- Upstream: lefttosolve statements/mse-698138.lean (declaration OMA.S_mse_698138.main)
-- Credit: @TataSatyaPratheek
-- Idea: the four forms of k factor 6k+1 as (6a+1)(6b+1), (6a-1)(6b-1) and 6k-1 as (6a-1)(6b+1), (6a+1)(6b-1);
-- Idea: conversely a nontrivial factorisation of 6k+-1 has both factors = +-1 mod 6, which yields one of the four forms.

namespace OMA.Aux_mse_698138
open OMA.S_mse_698138
theorem notPrime_of_mul (m n : ℤ) (hm : 1 < m) (hn : 1 < n) : ¬ Prime (m * n) := by
  intro h
  rcases h.irreducible.isUnit_or_isUnit rfl with h1 | h1 <;> rw [Int.isUnit_iff] at h1 <;> omega

theorem factor_of_not_prime (N : ℤ) (hN : 2 ≤ N) (h : ¬ Prime N) :
    ∃ m n : ℤ, 1 < m ∧ 1 < n ∧ N = m * n := by
  lift N to ℕ using (by omega)
  rw [← Nat.prime_iff_prime_int] at h
  have hN' : (2 : ℕ) ≤ N := by exact_mod_cast hN
  have hmp := Nat.minFac_prime (show N ≠ 1 by omega)
  have hlt : N.minFac < N := by
    rcases lt_or_eq_of_le (Nat.minFac_le (by omega : 0 < N)) with h' | h'
    · exact h'
    · exact absurd (h' ▸ hmp) h
  obtain ⟨c, hc⟩ := Nat.minFac_dvd N
  have h2 := hmp.two_le
  have hc2 : 2 ≤ c := by
    by_contra hc2
    have : N.minFac * c ≤ N.minFac * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  exact ⟨N.minFac, c, by exact_mod_cast hmp.one_lt, by exact_mod_cast hc2, by exact_mod_cast hc⟩

theorem residues (m n : ℤ) : ∃ r t a b : ℤ, 0 ≤ r ∧ r < 6 ∧ 0 ≤ t ∧ t < 6 ∧ m = 6 * a + r ∧ n = 6 * b + t ∧
    (m * n) % 6 = (r * t) % 6 := by
  refine ⟨m % 6, n % 6, m / 6, n / 6, Int.emod_nonneg m (by norm_num), Int.emod_lt_of_pos m (by norm_num),
    Int.emod_nonneg n (by norm_num), Int.emod_lt_of_pos n (by norm_num), ?_, ?_, Int.mul_emod m n 6⟩
  · have := Int.emod_add_mul_ediv m 6; omega
  · have := Int.emod_add_mul_ediv n 6; omega
end OMA.Aux_mse_698138

open OMA.S_mse_698138 OMA.Aux_mse_698138 in
theorem OMA.solution : type_of% @OMA.S_mse_698138.main := by
  intro k hk
  constructor
  · rintro ⟨h1, h2⟩ ⟨a, b, ha, hb, h | h | h | h⟩
    · rw [show 6 * k + 1 = (6 * a + 1) * (6 * b + 1) by rw [h]; ring] at h2
      exact notPrime_of_mul _ _ (by omega) (by omega) h2
    · rw [show 6 * k + 1 = (6 * a - 1) * (6 * b - 1) by rw [h]; ring] at h2
      exact notPrime_of_mul _ _ (by omega) (by omega) h2
    · rw [show 6 * k - 1 = (6 * a - 1) * (6 * b + 1) by rw [h]; ring] at h1
      exact notPrime_of_mul _ _ (by omega) (by omega) h1
    · rw [show 6 * k - 1 = (6 * a + 1) * (6 * b - 1) by rw [h]; ring] at h1
      exact notPrime_of_mul _ _ (by omega) (by omega) h1
  · intro hex
    by_contra hcon
    apply hex
    rcases not_and_or.1 hcon with h | h
    · obtain ⟨m, n, hm, hn, hmn⟩ := factor_of_not_prime (6 * k - 1) (by omega) h
      obtain ⟨r, t, a, b, hr0, hr6, ht0, ht6, rfl, rfl, hmod⟩ := residues m n
      rw [← hmn] at hmod
      have hrt : (r = 1 ∧ t = 5) ∨ (r = 5 ∧ t = 1) := by
        interval_cases r <;> interval_cases t <;> omega
      rcases hrt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨a, b + 1, by omega, by omega, Or.inr (Or.inr (Or.inr ?_))⟩
        linarith
      · refine ⟨a + 1, b, by omega, by omega, Or.inr (Or.inr (Or.inl ?_))⟩
        linarith
    · obtain ⟨m, n, hm, hn, hmn⟩ := factor_of_not_prime (6 * k + 1) (by omega) h
      obtain ⟨r, t, a, b, hr0, hr6, ht0, ht6, rfl, rfl, hmod⟩ := residues m n
      rw [← hmn] at hmod
      have hrt : (r = 1 ∧ t = 1) ∨ (r = 5 ∧ t = 5) := by
        interval_cases r <;> interval_cases t <;> omega
      rcases hrt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨a, b, by omega, by omega, Or.inl ?_⟩
        linarith
      · refine ⟨a + 1, b + 1, by omega, by omega, Or.inr (Or.inl ?_)⟩
        linarith
