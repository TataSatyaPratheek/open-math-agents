import OMAStatements.S_mo_75325
-- Upstream: lefttosolve statements/mo-75325.lean (declaration OMA.S_mo_75325.main)
-- Credit: @TataSatyaPratheek
-- Idea: choose s a as a lift of a of least length (Nat.find); invariance of R under left translation by the kernel
-- moves any lifted pair (x, y) to (s a, k * s b), and the shortest-lift length is a symmetric subadditive norm on Q.
namespace OMA.Sol75325

open OMA.S_mo_75325

theorem solve : ∀ (G Q : Type) [Group G] [Group Q] (π : G →* Q), Function.Surjective π →
    ∀ L : G → ℕ, (∀ g, L g = 0 ↔ g = 1) → (∀ g, L g⁻¹ = L g) →
    (∀ g h, L (g * h) ≤ L g + L h) →
    ∃ s : Q → G, (∀ a, π (s a) = a) ∧ (∀ g, L (s (π g)) ≤ L g) ∧
      (∀ R : G → G → Prop, (∀ k, π k = 1 → ∀ x y, R (k * x) (k * y) ↔ R x y) →
        (∀ a b, (∃ x y, π x = a ∧ π y = b ∧ R x y) ↔ (labels π s R a b).Nonempty) ∧
        (∀ a b u v, π u = 1 → π v = 1 →
          (R (u * s a) (v * s b) ↔ u⁻¹ * v ∈ labels π s R a b))) ∧
      (∀ a b, lee L s a b = 0 ↔ a = b) ∧
      (∀ a b, lee L s a b = lee L s b a) ∧
      (∀ a b c, lee L s a c ≤ lee L s a b + lee L s b c) ∧
      (∀ t : Q → G, (∀ a, π (t a) = a) → (∀ g, L (t (π g)) ≤ L g) → lee L t = lee L s) := by
  intro G Q _ _ π hπ L hL0 hLinv hLmul
  classical
  have hwf : WellFounded (measure L).rel := (measure L).wf
  have hne : ∀ a : Q, ({g | π g = a} : Set G).Nonempty := fun a => hπ a
  let s : Q → G := fun a => hwf.min {g | π g = a} (hne a)
  have hs1 : ∀ a, π (s a) = a := fun a => hwf.min_mem {g | π g = a} (hne a)
  have hsmin : ∀ a g, π g = a → L (s a) ≤ L g := by
    intro a g hg
    have := hwf.not_lt_min {g | π g = a} (x := g) hg
    exact Nat.le_of_not_lt this
  refine ⟨s, hs1, fun g => hsmin _ g rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro R hR
    constructor
    · intro a b
      constructor
      · rintro ⟨x, y, hx, hy, hxy⟩
        refine ⟨s a * x⁻¹ * y * (s b)⁻¹, ?_, ?_⟩
        · simp [map_mul, map_inv, hs1, hx, hy]
        · have h := hR (s a * x⁻¹) (by simp [hs1, hx]) x y
          simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] at h ⊢
          exact h.mpr hxy
      · rintro ⟨k, hk, hR'⟩
        exact ⟨s a, k * s b, hs1 a, by simp [hk, hs1], hR'⟩
    · intro a b u v hu hv
      have h := hR u⁻¹ (by simp [hu]) (u * s a) (v * s b)
      simp only [inv_mul_cancel_left] at h
      constructor
      · intro hr
        refine ⟨by simp [hu, hv], ?_⟩
        rw [mul_assoc]; exact h.mpr hr
      · rintro ⟨_, hk⟩
        rw [mul_assoc] at hk; exact h.mp hk
  · intro a b
    unfold lee
    rw [hL0]
    constructor
    · intro h
      have := hs1 (a⁻¹ * b)
      rw [h, map_one] at this
      exact (inv_mul_eq_one.mp this.symm)
    · rintro rfl
      rw [inv_mul_cancel]
      have := hsmin 1 1 (map_one π)
      have h1 : L 1 = 0 := (hL0 1).mpr rfl
      exact (hL0 _).mp (Nat.le_zero.mp (h1 ▸ this))
  · have key : ∀ c, L (s c⁻¹) ≤ L (s c) := fun c => by
      have := hsmin c⁻¹ (s c)⁻¹ (by simp [hs1])
      rwa [hLinv] at this
    intro a b
    unfold lee
    apply le_antisymm
    · have := key (b⁻¹ * a); simpa using this
    · have := key (a⁻¹ * b); simpa using this
  · intro a b c
    unfold lee
    calc L (s (a⁻¹ * c)) ≤ L (s (a⁻¹ * b) * s (b⁻¹ * c)) :=
          hsmin _ _ (by simp [hs1, mul_assoc])
      _ ≤ _ := hLmul _ _
  · intro t ht1 htmin
    funext a b
    unfold lee
    apply le_antisymm
    · have := htmin (s (a⁻¹ * b)); rwa [hs1] at this
    · exact hsmin _ _ (ht1 _)

end OMA.Sol75325

open OMA.S_mo_75325 in
theorem OMA.solution : type_of% @OMA.S_mo_75325.main := OMA.Sol75325.solve
