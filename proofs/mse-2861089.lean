import OMAStatements.S_mse_2861089
-- Upstream: lefttosolve statements/mse-2861089.lean (declaration OMA.S_mse_2861089.main)
-- Credit: @TataSatyaPratheek
-- Idea: Erdos-Szekeres induction: pick x, split the rest by colour to x; Pascal C(a+b,a) = C(a+b-1,a-1) + C(a+b-1,a) forces one side large enough; then C(2n,n) <= 4^n.
open OMA.S_mse_2861089 in
theorem OMA.solution : type_of% @OMA.S_mse_2861089.main := by
  intro V _ colour hsym
  have single : ∀ (s : Finset V) (c : Bool), 1 ≤ s.card →
      ∃ t ⊆ s, 1 ≤ t.card ∧ monochromatic colour c t := by
    intro s c hs
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hs
    refine ⟨{x}, Finset.singleton_subset_iff.2 hx, by simp, ?_⟩
    intro y hy z hz hyz
    rw [Finset.mem_singleton] at hy hz
    exact absurd (hy.trans hz.symm) hyz
  have ext : ∀ (s : Finset V) (x : V) (c : Bool) (t : Finset V), x ∈ s →
      t ⊆ (s.erase x).filter (fun y => colour x y = c) → monochromatic colour c t →
      ∃ t' ⊆ s, t.card + 1 ≤ t'.card ∧ monochromatic colour c t' := by
    intro s x c t hx ht hmono
    have hxt : x ∉ t := fun h => by
      have := ht h
      simp at this
    refine ⟨insert x t, ?_, by rw [Finset.card_insert_of_notMem hxt], ?_⟩
    · intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hx
      · have := ht hy
        simp only [Finset.mem_filter, Finset.mem_erase] at this
        exact this.1.2
    · intro y hy z hz hyz
      rw [Finset.mem_insert] at hy hz
      have memt : ∀ w ∈ t, colour x w = c := fun w hw => by
        have := ht hw
        simp only [Finset.mem_filter, Finset.mem_erase] at this
        exact this.2
      rcases hy with hy | hy <;> rcases hz with hz | hz
      · exact absurd (hy.trans hz.symm) hyz
      · rw [hy]; exact memt z hz
      · rw [hz, hsym]; exact memt y hy
      · exact hmono y hy z hz hyz
  have key : ∀ a b : ℕ, ∀ s : Finset V, (a + b).choose a ≤ s.card →
      (∃ t ⊆ s, a + 1 ≤ t.card ∧ monochromatic colour true t) ∨
      (∃ t ⊆ s, b + 1 ≤ t.card ∧ monochromatic colour false t) := by
    intro a
    induction a with
    | zero =>
      intro b s hs
      rw [Nat.choose_zero_right] at hs
      exact Or.inl (single s true hs)
    | succ a iha =>
      intro b
      induction b with
      | zero =>
        intro s hs
        rw [add_zero, Nat.choose_self] at hs
        exact Or.inr (single s false hs)
      | succ b ihb =>
        intro s hs
        have hpos : 0 < s.card := lt_of_lt_of_le (Nat.choose_pos (by omega)) hs
        obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
        have hRB : ((s.erase x).filter (fun y => colour x y = true)).card +
            ((s.erase x).filter (fun y => colour x y = false)).card = s.card - 1 := by
          rw [← Finset.card_erase_of_mem hx]
          have := Finset.card_filter_add_card_filter_not (s := s.erase x) (fun y => colour x y = true)
          simp only [Bool.not_eq_true] at this
          exact this
        have hpas : (a + 1 + (b + 1)).choose (a + 1) =
            (a + (b + 1)).choose a + (a + 1 + b).choose (a + 1) := by
          rw [show a + 1 + (b + 1) = (a + b + 1) + 1 by ring, Nat.choose_succ_succ,
            show a + (b + 1) = a + b + 1 by ring, show a + 1 + b = a + b + 1 by ring]
        rcases le_or_gt ((a + (b + 1)).choose a) ((s.erase x).filter (fun y => colour x y = true)).card
          with hR | hR
        · rcases iha (b + 1) _ hR with ⟨t, ht, hcard, hmono⟩ | ⟨t, ht, hcard, hmono⟩
          · obtain ⟨t', ht', hc', hm'⟩ := ext s x true t hx ht hmono
            exact Or.inl ⟨t', ht', by omega, hm'⟩
          · exact Or.inr ⟨t, ht.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)),
              hcard, hmono⟩
        · have hB : (a + 1 + b).choose (a + 1) ≤
              ((s.erase x).filter (fun y => colour x y = false)).card := by omega
          rcases ihb _ hB with ⟨t, ht, hcard, hmono⟩ | ⟨t, ht, hcard, hmono⟩
          · exact Or.inl ⟨t, ht.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)),
              hcard, hmono⟩
          · obtain ⟨t', ht', hc', hm'⟩ := ext s x false t hx ht hmono
            exact Or.inr ⟨t', ht', by omega, hm'⟩
  refine ⟨key, fun n s hs => ?_⟩
  have hc : (n + n).choose n ≤ 4 ^ n := by
    have := Nat.centralBinom_le_four_pow n
    rwa [Nat.centralBinom_eq_two_mul_choose, two_mul] at this
  rcases key n n s (hc.trans hs) with ⟨t, ht, hcard, hm⟩ | ⟨t, ht, hcard, hm⟩
  · exact ⟨true, t, ht, hcard, hm⟩
  · exact ⟨false, t, ht, hcard, hm⟩
