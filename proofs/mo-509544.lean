import OMAStatements.S_mo_509544

-- Upstream: lefttosolve statements/mo-509544.lean (declaration OMA.S_mo_509544.main)
-- Credit: @TataSatyaPratheek
-- Proof of the equivalence (MathOverflow 509544, asked by Vertvolt): facewise smooth extendibility on the coordinate
-- faces of the orthant boundary S_n agrees with local ambient smooth extendibility. Ambient ⇒ facewise is
-- restriction. Facewise ⇒ ambient glues face by face with the inclusion-exclusion formula F + G_i ∘ P_i - F ∘ P_i
-- (P_i sets coordinate i to zero), exactly the gluing recorded in the statement's notes; faces missing the centre
-- are discarded because they are closed. This is the standard inclusion-exclusion extension argument for functions
-- on unions of coordinate faces.

namespace OMA.MO509544

open OMA.S_mo_509544
open scoped ContDiff

/-- The linear projection setting coordinate `i` to zero. -/
def P {n : ℕ} (i : Fin n) (y : Fin n → ℝ) : Fin n → ℝ := fun j => if j = i then 0 else y j

theorem P_contDiff {n : ℕ} (i : Fin n) : ContDiff ℝ ∞ (P i) := by
  refine contDiff_pi.2 fun j => ?_
  dsimp only [P]
  split_ifs with h
  · exact contDiff_const
  · exact contDiff_apply ℝ ℝ j

theorem P_self {n : ℕ} {i : Fin n} {y : Fin n → ℝ} (hy : y i = 0) : P i y = y := by
  funext j
  dsimp only [P]
  split_ifs with h
  · subst h
    exact hy.symm
  · rfl

theorem P_nonneg {n : ℕ} (i : Fin n) {y : Fin n → ℝ} (hy : ∀ j, 0 ≤ y j) (j : Fin n) :
    0 ≤ P i y j := by
  dsimp only [P]
  split_ifs
  · exact le_rfl
  · exact hy j

theorem P_face_self {n : ℕ} (i : Fin n) {y : Fin n → ℝ} (hy : ∀ j, 0 ≤ y j) :
    P i y ∈ face n i :=
  ⟨P_nonneg i hy, by simp [P]⟩

theorem P_face {n : ℕ} (i : Fin n) {k : Fin n} {y : Fin n → ℝ} (hy : y ∈ face n k) :
    P i y ∈ face n k := by
  refine ⟨P_nonneg i hy.1, ?_⟩
  dsimp only [P]
  split_ifs
  · rfl
  · exact hy.2

end OMA.MO509544

open scoped ContDiff in
open OMA.S_mo_509544 OMA.MO509544 in
theorem OMA.solution : type_of% @OMA.S_mo_509544.main := by
  classical
  intro n U hU f
  constructor
  · intro h x _
    obtain ⟨i0, hi0⟩ := x.2.2
    have hxnn : ∀ j, 0 ≤ x.val j := hi0.1
    set I : Finset (Fin n) := Finset.univ.filter (fun i => x.val ∈ face n i) with hI
    have claim : ∀ T : Finset (Fin n), T ⊆ I → ∃ (W : Set (Fin n → ℝ)) (G : (Fin n → ℝ) → ℝ),
        IsOpen W ∧ x.val ∈ W ∧ ContDiffOn ℝ ∞ G W ∧
        ∀ y : (U ∩ boundary n : Set (Fin n → ℝ)), y.val ∈ W → (∃ k ∈ T, y.val ∈ face n k) →
          G y.val = f y := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        refine ⟨Set.univ, fun _ => 0, isOpen_univ, Set.mem_univ _, contDiffOn_const, ?_⟩
        rintro y _ ⟨k, hk, _⟩
        simp at hk
      | insert i T hiT IH =>
        intro hTI
        obtain ⟨W, G, hW, hxW, hG, hGa⟩ := IH ((Finset.subset_insert i T).trans hTI)
        have hiI : x.val ∈ face n i := (Finset.mem_filter.1 (hTI (Finset.mem_insert_self i T))).2
        obtain ⟨V, g, hV, hxV, hg, hga⟩ := h i x hiI
        refine ⟨W ∩ V ∩ (P i ⁻¹' (W ∩ V ∩ U)), fun z => G z + g (P i z) - G (P i z),
          ?_, ?_, ?_, ?_⟩
        · exact (hW.inter hV).inter (((hW.inter hV).inter hU).preimage (P_contDiff i).continuous)
        · refine ⟨⟨hxW, hxV⟩, ?_⟩
          show P i x.val ∈ W ∩ V ∩ U
          rw [P_self hiI.2]
          exact ⟨⟨hxW, hxV⟩, x.2.1⟩
        · have h1 : ContDiffOn ℝ ∞ G (W ∩ V ∩ (P i ⁻¹' (W ∩ V ∩ U))) :=
            hG.mono (fun z hz => hz.1.1)
          have h2 : ContDiffOn ℝ ∞ (g ∘ P i) (W ∩ V ∩ (P i ⁻¹' (W ∩ V ∩ U))) :=
            hg.comp (P_contDiff i).contDiffOn (fun z hz => hz.2.1.2)
          have h3 : ContDiffOn ℝ ∞ (G ∘ P i) (W ∩ V ∩ (P i ⁻¹' (W ∩ V ∩ U))) :=
            hG.comp (P_contDiff i).contDiffOn (fun z hz => hz.2.1.1)
          exact (h1.add h2).sub h3
        · rintro y hy ⟨k, hk, hyk⟩
          show G y.val + g (P i y.val) - G (P i y.val) = f y
          rcases Finset.mem_insert.1 hk with hki | hkT
          · rw [hki] at hyk
            rw [P_self hyk.2, hga y hy.1.2 hyk]
            ring
          · have hyn : ∀ j, 0 ≤ y.val j := hyk.1
            have hPmem : P i y.val ∈ U ∩ boundary n := ⟨hy.2.2, ⟨i, P_face_self i hyn⟩⟩
            have e1 : g (P i y.val) = f ⟨P i y.val, hPmem⟩ :=
              hga ⟨P i y.val, hPmem⟩ hy.2.1.2 (P_face_self i hyn)
            have e2 : G (P i y.val) = f ⟨P i y.val, hPmem⟩ :=
              hGa ⟨P i y.val, hPmem⟩ hy.2.1.1 ⟨k, hkT, P_face i hyk⟩
            have e3 : G y.val = f y := hGa y hy.1.1 ⟨k, hkT, hyk⟩
            rw [e1, e2, e3]
            ring
    obtain ⟨W, G, hW, hxW, hG, hGa⟩ := claim I (Finset.Subset.refl I)
    set O : Set (Fin n → ℝ) := ⋂ j, {z | x.val ∈ face n j ∨ 0 < z j} with hO
    have hOopen : IsOpen O := by
      refine isOpen_iInter_of_finite fun j => ?_
      by_cases hj : x.val ∈ face n j
      · simp [hj]
      · simp only [hj, false_or]
        exact isOpen_lt continuous_const (continuous_apply j)
    have hxO : x.val ∈ O := by
      refine Set.mem_iInter.2 fun j => ?_
      by_cases hj : x.val ∈ face n j
      · exact Or.inl hj
      · right
        refine lt_of_le_of_ne (hxnn j) ?_
        intro h0
        exact hj ⟨hxnn, h0.symm⟩
    refine ⟨W ∩ O, G, hW.inter hOopen, ⟨hxW, hxO⟩, hG.mono Set.inter_subset_left, ?_⟩
    intro y hy _
    obtain ⟨j, hj⟩ := y.2.2
    by_cases hxj : x.val ∈ face n j
    · exact hGa y hy.1 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxj⟩, hj⟩
    · rcases Set.mem_iInter.1 hy.2 j with h' | h'
      · exact absurd h' hxj
      · have := hj.2
        linarith
  · intro h i x _
    obtain ⟨V, g, hV, hxV, hg, hga⟩ := h x trivial
    exact ⟨V, g, hV, hxV, hg, fun y hy _ => hga y hy trivial⟩
