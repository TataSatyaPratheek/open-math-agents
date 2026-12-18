import OMAStatements.S_wp_square_packing_in_a_square
-- Upstream: lefttosolve statements/wp-square-packing-in-a-square.lean (declaration OMA.S_wp_square_packing_in_a_square.main)
-- Credit: @TataSatyaPratheek
-- Idea: a 4 x 3 grid fits for a >= 4; if a < 4 every corner has integer parts in {0,1,2}^2 (9 cells) so two of the 12 squares share a cell and overlap (pigeonhole).
open OMA.S_wp_square_packing_in_a_square in
theorem OMA.solution : type_of% @OMA.S_wp_square_packing_in_a_square.main := by
  intro a
  constructor
  · rintro ⟨p, hbox, hsep⟩
    by_contra ha
    push_neg at ha
    let f : Fin 12 → ℤ × ℤ := fun i => (⌊(p i).1⌋, ⌊(p i).2⌋)
    have hmaps : Set.MapsTo f (Finset.univ : Finset (Fin 12))
        ((Finset.Icc (0 : ℤ) 2 ×ˢ Finset.Icc (0 : ℤ) 2 : Finset (ℤ × ℤ))) := by
      intro i _
      obtain ⟨h1, h2, h3, h4⟩ := hbox i
      have e1 : (⌊(p i).1⌋ : ℝ) ≤ (p i).1 := Int.floor_le _
      have e2 : (⌊(p i).2⌋ : ℝ) ≤ (p i).2 := Int.floor_le _
      have g1 : ⌊(p i).1⌋ < 3 := by
        have : (⌊(p i).1⌋ : ℝ) < 3 := by linarith
        exact_mod_cast this
      have g2 : ⌊(p i).2⌋ < 3 := by
        have : (⌊(p i).2⌋ : ℝ) < 3 := by linarith
        exact_mod_cast this
      have z1 : 0 ≤ ⌊(p i).1⌋ := Int.floor_nonneg.2 h1
      have z2 : 0 ≤ ⌊(p i).2⌋ := Int.floor_nonneg.2 h3
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc, f]
      omega
    have hcard : ((Finset.Icc (0 : ℤ) 2) ×ˢ (Finset.Icc (0 : ℤ) 2)).card < (Finset.univ : Finset (Fin 12)).card := by
      decide
    obtain ⟨i, -, j, -, hij, hfij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
    simp only [f, Prod.mk.injEq] at hfij
    have d1 := Int.abs_sub_lt_one_of_floor_eq_floor hfij.1
    have d2 := Int.abs_sub_lt_one_of_floor_eq_floor hfij.2
    rcases hsep i j hij with h | h <;> linarith
  · intro ha
    refine ⟨fun i => (((i.val % 4 : ℕ) : ℝ), ((i.val / 4 : ℕ) : ℝ)), fun i => ?_, fun i j hij => ?_⟩
    · have h1 : i.val % 4 ≤ 3 := by omega
      have h2 : i.val / 4 ≤ 2 := by omega
      have h1' : ((i.val % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast h1
      have h2' : ((i.val / 4 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast h2
      refine ⟨by positivity, by linarith, by positivity, by linarith⟩
    · have key : ∀ m k : ℕ, m ≠ k → 1 ≤ |(m : ℝ) - (k : ℝ)| := by
        intro m k hmk
        rcases Nat.lt_or_gt_of_ne hmk with h | h
        · have : (m : ℝ) + 1 ≤ k := by exact_mod_cast h
          rw [abs_sub_comm]
          exact le_trans (by linarith) (le_abs_self _)
        · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast h
          exact le_trans (by linarith) (le_abs_self _)
      by_cases hm : i.val % 4 = j.val % 4
      · right
        apply key
        intro hd
        apply hij
        apply Fin.ext
        have := Nat.div_add_mod i.val 4
        have := Nat.div_add_mod j.val 4
        omega
      · left
        exact key _ _ hm
