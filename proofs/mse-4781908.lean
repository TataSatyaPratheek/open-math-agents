import OMAStatements.S_mse_4781908
-- Upstream: lefttosolve statements/mse-4781908.lean (declaration OMA.S_mse_4781908.main)
-- Credit: @TataSatyaPratheek
-- Idea: S x {true} and S x {false} dominate the doubled graph and are disjoint; conversely the first-coordinate projection of a dominating set dominates G, and the smaller of A, B has size <= k.
open OMA.S_mse_4781908 in
theorem OMA.solution : type_of% @OMA.S_mse_4781908.main := by
  intro V _ G k
  constructor
  · rintro ⟨S, hS, hk⟩
    have dom : ∀ b : Bool, dominates (doubled G) (S.image fun v => (v, b)) := by
      intro b w
      obtain ⟨v, c⟩ := w
      obtain ⟨u, hu, h⟩ := hS v
      refine ⟨(u, b), Finset.mem_image_of_mem _ hu, ?_⟩
      rcases h with rfl | h
      · by_cases hbc : b = c
        · left; rw [hbc]
        · right; exact Or.inr ⟨rfl, hbc⟩
      · right; exact Or.inl h
    have hcard : ∀ b : Bool, (S.image fun v => (v, b)).card = S.card := fun b =>
      Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)
    have hint : ((S.image fun v => (v, true)) ∩ (S.image fun v => (v, false))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      rintro ⟨v, c⟩ h
      simp only [Finset.mem_inter, Finset.mem_image, Prod.mk.injEq] at h
      obtain ⟨⟨a, -, -, h1⟩, ⟨b, -, -, h2⟩⟩ := h
      rw [← h1] at h2
      exact Bool.false_ne_true h2
    refine ⟨_, _, dom true, dom false, ?_⟩
    rw [hcard, hcard, hint]
    omega
  · rintro ⟨A, B, hA, hB, hk⟩
    have proj : ∀ C : Finset (V × Bool), dominates (doubled G) C → dominates G (C.image Prod.fst) := by
      intro C hC v
      obtain ⟨u, hu, h⟩ := hC (v, true)
      refine ⟨u.1, Finset.mem_image_of_mem _ hu, ?_⟩
      rcases h with rfl | h
      · left; rfl
      · rcases h with h | ⟨h, -⟩
        · right; exact h
        · left; exact h
    rcases le_total A.card B.card with h | h
    · exact ⟨_, proj A hA, Finset.card_image_le.trans (by omega)⟩
    · exact ⟨_, proj B hB, Finset.card_image_le.trans (by omega)⟩
