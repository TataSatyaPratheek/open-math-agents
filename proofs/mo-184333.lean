import OMAStatements.S_mo_184333
-- Upstream: lefttosolve statements/mo-184333.lean (declaration OMA.S_mo_184333.main)
-- Credit: @TataSatyaPratheek
-- Idea: the mixed CAR with A f Ω = 0 gives A (f,0) (C (g,0) Ω) = ⟪L f, L g⟫ Ω, so T g = 0 forces ‖L g‖ = 0;
-- representing operators are forced to be T ∘ B ∘ T⁻¹, and [x_i, -∂_j] = δ_ij by the product rule.

namespace OMA.P_mo_184333
open OMA.S_mo_184333 SchwartzMap MeasureTheory
open scoped SchwartzMap InnerProductSpace

lemma L_inj : Function.Injective L := by
  intro f g h
  have h' : f.toLp 2 volume = g.toLp 2 volume := h
  exact SchwartzMap.injective_toLp 2 volume h'

lemma L_eq_zero {h : Pauli} (hh : ⟪L h, L h⟫_ℂ = 0) : h = 0 := by
  have : L h = 0 := inner_self_eq_zero.1 hh
  exact L_inj (by rw [this, map_zero])

section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (C : Dirac →ₗ[ℂ] Module.End ℂ V) (A : Dirac → Module.End ℂ V) (Ω : V)

lemma createPlus_apply (g : Pauli) : createPlus C Ω g = C (g, 0) Ω := rfl

lemma car_T (hA0 : ∀ f, A f Ω = 0)
    (hCAR : ∀ f g v, A f (C g v) + C g (A f v) = pairing f g • v) (f g : Pauli) :
    A (f, 0) (createPlus C Ω g) = ⟪L f, L g⟫_ℂ • Ω := by
  have h := hCAR (f, 0) (g, 0) Ω
  rw [hA0 (f, 0), map_zero (C (g, 0)), add_zero] at h
  have hp : pairing (f, 0) (g, 0) = ⟪L f, L g⟫_ℂ := by
    rw [show pairing (f, 0) (g, 0) = ⟪L f, L g⟫_ℂ + ⟪L 0, L 0⟫_ℂ from rfl]
    simp
  rw [hp] at h
  rw [createPlus_apply]
  exact h

lemma T_inj (hΩ : Ω ≠ 0) (hA0 : ∀ f, A f Ω = 0)
    (hCAR : ∀ f g v, A f (C g v) + C g (A f v) = pairing f g • v) :
    Function.Injective (createPlus C Ω) := by
  intro g g' h
  have h0 : createPlus C Ω (g - g') = 0 := by rw [map_sub, h, sub_self]
  have h1 := car_T C A Ω hA0 hCAR (g - g') (g - g')
  rw [h0, map_zero (A (g - g', 0))] at h1
  have hz : ⟪L (g - g'), L (g - g')⟫_ℂ = 0 := by
    rcases smul_eq_zero.1 h1.symm with h2 | h2
    · exact h2
    · exact absurd h2 hΩ
  exact sub_eq_zero.1 (L_eq_zero hz)

lemma rep_of (hΩ : Ω ≠ 0) (hA0 : ∀ f, A f Ω = 0)
    (hCAR : ∀ f g v, A f (C g v) + C g (A f v) = pairing f g • v)
    {B : Module.End ℂ Pauli} {D : Module.End ℂ (LinearMap.range (createPlus C Ω))}
    (hD : represents A Ω (createPlus C Ω) B D) (g : Pauli) :
    D ((createPlus C Ω).rangeRestrict g) = (createPlus C Ω).rangeRestrict (B g) := by
  obtain ⟨h, hh⟩ := LinearMap.mem_range.1 (D ((createPlus C Ω).rangeRestrict g)).2
  have key : ∀ f, ⟪L f, L h⟫_ℂ = ⟪L f, L (B g)⟫_ℂ := by
    intro f
    have e1 := hD f g
    rw [← hh, car_T C A Ω hA0 hCAR] at e1
    exact smul_left_injective ℂ hΩ e1
  have hz : ⟪L (h - B g), L (h - B g)⟫_ℂ = 0 := by
    have e2 : ⟪L (h - B g), L (h - B g)⟫_ℂ =
        ⟪L (h - B g), L h⟫_ℂ - ⟪L (h - B g), L (B g)⟫_ℂ := by
      rw [map_sub L h (B g), inner_sub_right]
    rw [e2, key, sub_self]
  have hhB : h = B g := sub_eq_zero.1 (L_eq_zero hz)
  apply Subtype.ext
  rw [← hh, hhB]
  rfl

lemma rep_of_eq (hA0 : ∀ f, A f Ω = 0)
    (hCAR : ∀ f g v, A f (C g v) + C g (A f v) = pairing f g • v)
    {B : Module.End ℂ Pauli} {D : Module.End ℂ (LinearMap.range (createPlus C Ω))}
    (hD : ∀ g, D ((createPlus C Ω).rangeRestrict g) = (createPlus C Ω).rangeRestrict (B g)) :
    represents A Ω (createPlus C Ω) B D := by
  intro f g
  rw [hD g]
  exact car_T C A Ω hA0 hCAR f (B g)

end

lemma coord_single (i j : Fin 3) :
    coord i (Pi.single j (1 : ℝ)) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [coord]
  · simp [coord, h, Pi.single_apply]

lemma pos_fun (i : Fin 3) (g : Pauli) : ⇑(position i g) = fun x => coord i x • g x := by
  funext x
  exact SchwartzMap.smulLeftCLM_apply_apply (coord i).hasTemperateGrowth g x

lemma pos_apply (i : Fin 3) (g : Pauli) (x : Space) : position i g x = coord i x • g x := by
  rw [pos_fun]

lemma mom_apply (j : Fin 3) (g : Pauli) (x : Space) :
    momentum j g x = -(fderiv ℝ (⇑g) x (Pi.single j (1 : ℝ))) := by
  simp [momentum]

lemma comm_id (i j : Fin 3) (g : Pauli) :
    position i (momentum j g) - momentum j (position i g) = if i = j then g else 0 := by
  ext x
  rw [SchwartzMap.sub_apply, pos_apply, mom_apply, mom_apply, pos_fun]
  rw [fderiv_fun_smul (coord i).differentiableAt (g.differentiableAt), ContinuousLinearMap.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, coord_single]
  split_ifs with hij
  · simp only [one_smul, smul_neg, sub_neg_eq_add, neg_add_cancel_left]
  · simp only [zero_smul, add_zero, smul_neg, sub_neg_eq_add, neg_add_cancel,
      SchwartzMap.zero_apply]

section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem key (C : Dirac →ₗ[ℂ] Module.End ℂ V) (A : Dirac → Module.End ℂ V) (Ω : V)
    (hΩ : Ω ≠ 0) (hA0 : ∀ f, A f Ω = 0)
    (hCAR : ∀ f g v, A f (C g v) + C g (A f v) = pairing f g • v) :
    Function.Injective (createPlus C Ω) ∧
    (∀ B : Module.End ℂ Pauli, ∃! D, represents A Ω (createPlus C Ω) B D) ∧
    ∀ (i j : Fin 3) (X P : Module.End ℂ (LinearMap.range (createPlus C Ω))),
      represents A Ω (createPlus C Ω) (position i) X →
      represents A Ω (createPlus C Ω) (momentum j) P →
      ∀ v, X (P v) - P (X v) = if i = j then v else 0 := by
  have hinj := T_inj C A Ω hΩ hA0 hCAR
  have surj := LinearMap.surjective_rangeRestrict (createPlus C Ω)
  refine ⟨hinj, ?_, ?_⟩
  · intro B
    let e := LinearEquiv.ofInjective (createPlus C Ω) hinj
    have he : ∀ x, e x = (createPlus C Ω).rangeRestrict x := fun x =>
      Subtype.ext (LinearEquiv.ofInjective_apply _ x)
    have hspec : ∀ g, (e.toLinearMap ∘ₗ B ∘ₗ e.symm.toLinearMap) ((createPlus C Ω).rangeRestrict g)
        = (createPlus C Ω).rangeRestrict (B g) := by
      intro g
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [← he g, LinearEquiv.symm_apply_apply, he]
    refine ⟨e.toLinearMap ∘ₗ B ∘ₗ e.symm.toLinearMap, rep_of_eq C A Ω hA0 hCAR hspec, ?_⟩
    intro D hD
    apply LinearMap.ext
    intro v
    obtain ⟨g, rfl⟩ := surj v
    rw [rep_of C A Ω hΩ hA0 hCAR hD g, hspec g]
  · intro i j X P hX hP v
    obtain ⟨g, rfl⟩ := surj v
    rw [rep_of C A Ω hΩ hA0 hCAR hP g, rep_of C A Ω hΩ hA0 hCAR hX (momentum j g),
      rep_of C A Ω hΩ hA0 hCAR hX g, rep_of C A Ω hΩ hA0 hCAR hP (position i g),
      ← map_sub, comm_id i j g]
    split_ifs <;> simp

end

end OMA.P_mo_184333

open OMA.S_mo_184333 in
theorem OMA.solution : type_of% @OMA.S_mo_184333.main := by
  intro V _ _ C A Ω hΩ hA0 hCAR T
  exact OMA.P_mo_184333.key C A Ω hΩ hA0 hCAR
