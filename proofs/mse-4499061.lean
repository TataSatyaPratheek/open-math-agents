import OMAStatements.S_mse_4499061
-- Upstream: lefttosolve statements/mse-4499061.lean (declaration OMA.S_mse_4499061.main)
-- Credit: @TataSatyaPratheek
-- Idea: p = 2m+1, x = 2^m even: 2x^2 - 1 - x^2 = (x+1)(x-1); gcd(x+1, x-1) divides 2 and x-1 is odd.
open OMA.S_mse_4499061 in
theorem OMA.solution : type_of% @OMA.S_mse_4499061.main := by
  intro p hp h2
  obtain ⟨m, rfl⟩ := hp.odd_of_ne_two h2
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; exact absurd hp (by norm_num)
    · exact h
  simp only [show 2 * m + 1 - 1 = 2 * m by omega, show 2 * m / 2 = m by omega]
  have hx : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
  have he : 2 ^ m % 2 = 0 := by
    obtain ⟨c, hc⟩ : ∃ c, m = c + 1 := ⟨m - 1, by omega⟩
    rw [hc, pow_succ]; omega
  have h1 : 2 ^ (2 * m + 1) = 2 * (2 ^ m * 2 ^ m) := by ring
  have h3 : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by ring
  rw [h1, h3]
  generalize 2 ^ m = x at *
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 2 := ⟨x - 2, by omega⟩
  refine ⟨?_, by omega, ?_⟩
  · have e1 : 2 * ((y + 2) * (y + 2)) - 1 - (y + 2) * (y + 2) = (y + 2) * (y + 2) - 1 := by omega
    rw [e1, show y + 2 + 1 = y + 3 by omega, show y + 2 - 1 = y + 1 by omega]
    have e2 : (y + 2) * (y + 2) = (y + 3) * (y + 1) + 1 := by ring
    omega
  · rw [show y + 2 + 1 = y + 3 by omega, show y + 2 - 1 = y + 1 by omega]
    have hg : Nat.gcd (y + 3) (y + 1) ∣ 2 := by
      have d1 := Nat.gcd_dvd_left (y + 3) (y + 1)
      have d2 := Nat.gcd_dvd_right (y + 3) (y + 1)
      have := (Nat.dvd_add_right d2).1 (show Nat.gcd (y + 3) (y + 1) ∣ (y + 1) + 2 by
        rw [show y + 1 + 2 = y + 3 by omega]; exact d1)
      exact this
    have hodd : ¬ 2 ∣ Nat.gcd (y + 3) (y + 1) := fun h => by
      have := h.trans (Nat.gcd_dvd_right _ _)
      omega
    have hle := Nat.le_of_dvd (by norm_num) hg
    have hpos : 0 < Nat.gcd (y + 3) (y + 1) := Nat.gcd_pos_of_pos_right _ (by omega)
    unfold Nat.Coprime
    interval_cases h : Nat.gcd (y + 3) (y + 1)
    · rfl
    · exact absurd (dvd_refl 2) hodd
