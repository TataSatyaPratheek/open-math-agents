import OMAStatements.S_mo_154174
-- Upstream: lefttosolve statements/mo-154174.lean (declaration OMA.S_mo_154174.main)
-- Credit: @TataSatyaPratheek
-- Idea: S has trivial center, so s ↦ conj s is injective and τ conj a τ⁻¹ = conj (τ a). Take H = image of the
-- centralizer C(σ) in Out(S); the kernel of C(σ) → H is conj of the σ-fixed points, and the section clauses hold
-- in any group extension (kernel = range of inl).
namespace OMA.Sol154174

open OMA.S_mo_154174

section generic

variable {N X G : Type*} [Group N] [Group X] [Group G]

lemma ext_bij (E : GroupExtension N X G) (t : E.Section) :
    Function.Bijective (fun p : N × G => E.inl p.1 * t p.2) := by
  constructor
  · rintro ⟨x, h⟩ ⟨y, k⟩ heq
    have h1 := congrArg E.rightHom heq
    simp only [map_mul, E.rightHom_inl, GroupExtension.Section.rightHom_section, one_mul] at h1
    subst h1
    have h2 : E.inl x = E.inl y := mul_right_cancel heq
    rw [E.inl_injective h2]
  · intro e
    have hk : e * (t (E.rightHom e))⁻¹ ∈ E.rightHom.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, GroupExtension.Section.rightHom_section,
        mul_inv_cancel]
    rw [← E.range_inl_eq_ker_rightHom] at hk
    obtain ⟨x, hx⟩ := hk
    exact ⟨(x, E.rightHom e), by simp only [hx, inv_mul_cancel_right]⟩

lemma ext_cocycle (E : GroupExtension N X G) (t : E.Section) (h k : G) :
    ∃ z : N, E.inl z = t h * t k * (t (h * k))⁻¹ ∧ ∀ x y : N, (E.inl x * t h) * (E.inl y * t k) =
      E.inl (x * E.conjAct (t h) y * z) * t (h * k) := by
  have hk : t h * t k * (t (h * k))⁻¹ ∈ E.rightHom.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, GroupExtension.Section.rightHom_section,
      GroupExtension.Section.rightHom_section, GroupExtension.Section.rightHom_section,
      mul_inv_cancel]
  rw [← E.range_inl_eq_ker_rightHom] at hk
  obtain ⟨z, hz⟩ := hk
  refine ⟨z, hz, fun x y => ?_⟩
  rw [map_mul, map_mul, E.inl_conjAct_comm, hz]
  simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

end generic

variable {S : Type} [Group S]

lemma conj_conj (τ : MulAut S) (a : S) : τ * MulAut.conj a * τ⁻¹ = MulAut.conj (τ a) := by
  ext x
  simp [MulAut.mul_apply, MulAut.conj_apply, MulAut.inv_apply]

lemma center_triv [IsSimpleGroup S] (hnc : ¬ IsMulCommutative S) (s : S)
    (hs : ∀ x, s * x = x * s) : s = 1 := by
  rcases Subgroup.Normal.eq_bot_or_eq_top (H := Subgroup.center S) inferInstance with h | h
  · have : s ∈ Subgroup.center S := Subgroup.mem_center_iff.mpr fun g => (hs g).symm
    rw [h] at this
    exact Subgroup.mem_bot.mp this
  · exfalso
    apply hnc
    refine ⟨⟨fun a b => ?_⟩⟩
    have : a ∈ Subgroup.center S := by rw [h]; trivial
    exact (Subgroup.mem_center_iff.mp this b).symm

lemma conj_inj [IsSimpleGroup S] (hnc : ¬ IsMulCommutative S) {a b : S}
    (hab : MulAut.conj a = MulAut.conj b) : a = b := by
  have hc : ∀ x, (b⁻¹ * a) * x = x * (b⁻¹ * a) := by
    intro x
    have h := DFunLike.congr_fun hab x
    simp only [MulAut.conj_apply] at h
    calc b⁻¹ * a * x = b⁻¹ * (a * x * a⁻¹) * a := by simp [mul_assoc]
      _ = b⁻¹ * (b * x * b⁻¹) * a := by rw [h]
      _ = x * (b⁻¹ * a) := by simp [mul_assoc]
  have := center_triv hnc _ hc
  rw [inv_mul_eq_one] at this
  exact this.symm

theorem solve : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
    ∀ σ : MulAut S, ∃ H : Subgroup (MulAut S ⧸ innerAut S),
      (∀ τ : MulAut S, outerMap S τ ∈ H ↔
        ∃ s : S, τ * σ * τ⁻¹ = MulAut.conj s * σ * (MulAut.conj s)⁻¹) ∧
      (∀ a : S, σ = MulAut.conj a → ∀ τ : MulAut S,
        outerMap S τ ∈ H ↔ IsConj a (τ a)) ∧
      ∃ E : GroupExtension (fixed σ) (Subgroup.centralizer {σ}) H,
        (∀ x : fixed σ, (E.inl x : MulAut S) = MulAut.conj (x : S)) ∧
        (∀ τ : Subgroup.centralizer {σ}, (E.rightHom τ : MulAut S ⧸ innerAut S) = outerMap S τ) ∧
        ∀ t : E.Section,
          Function.Bijective (fun p : fixed σ × H => E.inl p.1 * t p.2) ∧
          (∀ h : H, ∀ y : fixed σ, (E.conjAct (t h) y : S) = (t h : MulAut S) y) ∧
          ∀ h k : H, ∃ z : fixed σ, E.inl z = t h * t k * (t (h * k))⁻¹ ∧
            ∀ x y : fixed σ, (E.inl x * t h) * (E.inl y * t k) =
              E.inl (x * E.conjAct (t h) y * z) * t (h * k) := by
  intro S _ _ _ hnc σ
  let C := Subgroup.centralizer ({σ} : Set (MulAut S))
  let H : Subgroup (MulAut S ⧸ innerAut S) := C.map (outerMap S)
  have hout1 : ∀ s : S, outerMap S (MulAut.conj s) = 1 := fun s =>
    (QuotientGroup.eq_one_iff _).mpr ⟨s, rfl⟩
  have hH : ∀ τ : MulAut S, outerMap S τ ∈ H ↔
      ∃ s : S, τ * σ * τ⁻¹ = MulAut.conj s * σ * (MulAut.conj s)⁻¹ := by
    intro τ
    constructor
    · rintro ⟨τ', hτ', heq⟩
      have hc : τ' * σ = σ * τ' := Subgroup.mem_centralizer_singleton_iff.mp hτ'
      have hmem : τ'⁻¹ * τ ∈ innerAut S := QuotientGroup.eq.mp heq
      obtain ⟨u, hu⟩ := hmem
      have hτ : τ = τ' * MulAut.conj u := by rw [hu, mul_inv_cancel_left]
      refine ⟨τ' u, ?_⟩
      rw [← conj_conj, hτ]
      simp only [mul_inv_rev, inv_inv, mul_assoc]
      rw [show σ * (τ' * ((MulAut.conj u)⁻¹ * τ'⁻¹)) = τ' * (σ * ((MulAut.conj u)⁻¹ * τ'⁻¹)) by
        rw [← mul_assoc, ← hc, mul_assoc], inv_mul_cancel_left]
    · rintro ⟨s, hs⟩
      have hs' : τ * σ = MulAut.conj s * σ * (MulAut.conj s)⁻¹ * τ := mul_inv_eq_iff_eq_mul.mp hs
      refine ⟨(MulAut.conj s)⁻¹ * τ, ?_, ?_⟩
      · show (MulAut.conj s)⁻¹ * τ ∈ Subgroup.centralizer ({σ} : Set (MulAut S))
        rw [Subgroup.mem_centralizer_singleton_iff, mul_assoc, hs']
        simp only [mul_assoc, inv_mul_cancel_left]
      · rw [map_mul, map_inv, hout1, inv_one, one_mul]
  have hσfix : ∀ x : fixed σ, σ (x : S) = x := fun x => x.2
  have hinlmem : ∀ x : fixed σ, MulAut.conj (x : S) ∈ C := by
    intro x
    rw [Subgroup.mem_centralizer_singleton_iff]
    have := conj_conj σ (x : S)
    rw [hσfix] at this
    calc MulAut.conj (x : S) * σ = (σ * MulAut.conj (x : S) * σ⁻¹) * σ := by rw [this]
      _ = σ * MulAut.conj (x : S) := by simp [mul_assoc]
  let inl : fixed σ →* C :=
    MonoidHom.codRestrict ((MulAut.conj).comp (fixed σ).subtype) C hinlmem
  let rH : C →* H := MonoidHom.codRestrict ((outerMap S).comp C.subtype) H
    (fun τ => Subgroup.mem_map_of_mem _ τ.2)
  let E : GroupExtension (fixed σ) C H :=
    { inl := inl
      rightHom := rH
      inl_injective := by
        intro x y hxy
        exact Subtype.ext (conj_inj hnc (congrArg Subtype.val hxy))
      range_inl_eq_ker_rightHom := by
        ext τ
        constructor
        · rintro ⟨x, rfl⟩
          rw [MonoidHom.mem_ker]
          exact Subtype.ext (hout1 _)
        · intro hτ
          rw [MonoidHom.mem_ker] at hτ
          have h1 : outerMap S (τ : MulAut S) = 1 := congrArg Subtype.val hτ
          obtain ⟨s, hs⟩ := (QuotientGroup.eq_one_iff _).mp h1
          have hc : (τ : MulAut S) * σ = σ * τ :=
            Subgroup.mem_centralizer_singleton_iff.mp τ.2
          have hfix : σ s = s := by
            apply conj_inj hnc
            rw [← conj_conj, hs, ← hc, mul_inv_cancel_right]
          exact ⟨⟨s, hfix⟩, Subtype.ext hs⟩
      rightHom_surjective := by
        rintro ⟨q, hq⟩
        obtain ⟨τ, hτ, rfl⟩ := Subgroup.mem_map.mp hq
        exact ⟨⟨τ, hτ⟩, rfl⟩ }
  refine ⟨H, hH, ?_, E, fun x => rfl, fun τ => rfl, fun t => ⟨ext_bij E t, ?_, ext_cocycle E t⟩⟩
  · intro a ha τ
    rw [hH, ha, isConj_iff]
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨s, conj_inj hnc ?_⟩
      rw [map_mul, map_mul, map_inv, ← hs, conj_conj]
    · rintro ⟨s, hs⟩
      refine ⟨s, ?_⟩
      rw [conj_conj, ← hs, map_mul, map_mul, map_inv]
  · intro h y
    have h1 := congrArg Subtype.val (E.inl_conjAct_comm (e := t h) (n := y))
    apply conj_inj hnc
    rw [← conj_conj]
    exact h1

end OMA.Sol154174

open OMA.S_mo_154174 in
theorem OMA.solution : type_of% @OMA.S_mo_154174.main := OMA.Sol154174.solve
