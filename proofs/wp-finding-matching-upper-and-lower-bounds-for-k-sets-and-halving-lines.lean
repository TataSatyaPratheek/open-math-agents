import OMAStatements.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines
-- Upstream: lefttosolve statements/wp-finding-matching-upper-and-lower-bounds-for-k-sets-and-halving-lines.lean (declaration OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.main)
-- Credit: @TataSatyaPratheek
-- Idea: orient i j k = (j-i)(k-i)(k-j), so for i < j it is negative exactly for i < k < j and positive for k < i or k > j; count the intervals.
open OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines in
theorem OMA.solution : type_of% @OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.main := by
  intro n i j hij hj
  have hor : ∀ k : ℕ, orient i j k = ((j : ℤ) - i) * (((k : ℤ) - i) * ((k : ℤ) - j)) := by
    intro k
    unfold orient
    ring
  have hji : (0 : ℤ) < (j : ℤ) - i := by omega
  have hneg : ∀ k : ℕ, orient i j k < 0 ↔ i < k ∧ k < j := by
    intro k
    rw [hor]
    constructor
    · intro h
      have h' : ((k : ℤ) - i) * ((k : ℤ) - j) < 0 := by
        by_contra hc
        push_neg at hc
        have := mul_nonneg hji.le hc
        linarith
      rcases mul_neg_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · rintro ⟨h1, h2⟩
      exact mul_neg_of_pos_of_neg hji (mul_neg_of_pos_of_neg (by omega) (by omega))
  have hpos : ∀ k : ℕ, 0 < orient i j k ↔ k < i ∨ j < k := by
    intro k
    rw [hor]
    constructor
    · intro h
      have h' : 0 < ((k : ℤ) - i) * ((k : ℤ) - j) := pos_of_mul_pos_right h hji.le
      rcases mul_pos_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · rintro (h | h)
      · exact mul_pos hji (mul_pos_of_neg_of_neg (by omega) (by omega))
      · exact mul_pos hji (mul_pos (by omega) (by omega))
  have hb : below n i j = Finset.Ioo i j := by
    ext k
    simp only [below, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo, hneg]
    omega
  have ha : above n i j = Finset.range i ∪ Finset.Ioo j (2 * n) := by
    ext k
    simp only [above, Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ioo, hpos]
    omega
  have hdisj : Disjoint (Finset.range i) (Finset.Ioo j (2 * n)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ioo] at hk1 hk2
    omega
  rw [hb, ha, Finset.card_union_of_disjoint hdisj, Finset.card_range, Nat.card_Ioo, Nat.card_Ioo]
  refine ⟨rfl, by omega, by omega⟩
