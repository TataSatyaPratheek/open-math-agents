import OMAStatements.S_mo_438458
-- Upstream: lefttosolve statements/mo-438458.lean (declaration OMA.S_mo_438458.main)
-- Credit: @TataSatyaPratheek
-- Idea: γ(n₁,n₂)γ⁻¹ is unipotent, so its restriction to L is 1 + nilpotent; over the reduced adele ring the reverse
-- characteristic polynomial of a nilpotent matrix is a unit, hence 1, so det = 1; then Fubini for a product integrand.
namespace OMA.Mo438458

open OMA.S_mo_438458 MeasureTheory

theorem det_one_sub {n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommRing R] [IsReduced R]
    (A : Matrix n n R) (hA : IsNilpotent A) : (1 - A).det = 1 := by
  have hu := Matrix.isUnit_charpolyRev_of_isNilpotent hA
  rw [Polynomial.isUnit_iff'] at hu
  have h0 : A.charpolyRev /ₘ Polynomial.X = 0 := by
    have := Polynomial.isNilpotent_iff.mp hu.2
    ext i
    simpa using (this i).eq_zero
  have hp : A.charpolyRev = 1 := by
    have := Polynomial.modByMonic_add_div A.charpolyRev Polynomial.X
    rw [h0, mul_zero, add_zero, Polynomial.modByMonic_X, Matrix.eval_charpolyRev, map_one] at this
    exact this.symm
  have he : Polynomial.eval 1 A.charpolyRev = (1 - A).det := by
    rw [Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    rcases eq_or_ne i j with hij | hij <;> simp [hij, Matrix.one_apply]
  rw [← he, hp, Polynomial.eval_one]

theorem det_unipotent {R W : Type} [CommRing R] [IsReduced R] [AddCommGroup W] [Module R W]
    [Module.Free R W] [Module.Finite R W] (f : Module.End R W) (hf : IsNilpotent (f - 1)) :
    LinearMap.det f = 1 := by
  classical
  let b := Module.Free.chooseBasis R W
  rw [← LinearMap.det_toMatrix b]
  have hA : IsNilpotent (LinearMap.toMatrixAlgEquiv b (1 - f)) := by
    have : IsNilpotent (1 - f) := by rw [← neg_sub]; exact hf.neg
    exact this.map _
  have := det_one_sub _ hA
  have hm : LinearMap.toMatrixAlgEquiv b f = LinearMap.toMatrix b b f := by
    ext i j; rw [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]
  rwa [map_sub, map_one, sub_sub_cancel, hm] at this

theorem nil_prod {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (a b : V ≃ₗ[R] V)
    (ha : Unipotent a) (hb : Unipotent b) :
    IsNilpotent ((LinearEquiv.prodCongr a b).toLinearMap - 1 : Module.End R (V × V)) := by
  obtain ⟨m1, h1⟩ := ha
  obtain ⟨m2, h2⟩ := hb
  refine ⟨m1 + m2, ?_⟩
  have e : ((LinearEquiv.prodCongr a b).toLinearMap - 1 : Module.End R (V × V)) =
      LinearMap.prodMap (a.toLinearMap - 1) (b.toLinearMap - 1) := by
    ext x <;> simp
  have pw : ∀ m : ℕ, (LinearMap.prodMap (a.toLinearMap - 1) (b.toLinearMap - 1)) ^ m =
      LinearMap.prodMap ((a.toLinearMap - 1) ^ m) ((b.toLinearMap - 1) ^ m) := by
    intro m
    induction m with
    | zero => ext x <;> simp
    | succ m ih => rw [pow_succ, ih, LinearMap.prodMap_mul, pow_succ, pow_succ]
  rw [e, pw, pow_eq_zero_of_le (by omega) h1, pow_eq_zero_of_le (by omega) h2]
  ext x <;> simp

theorem nil_conj {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] (g u : W ≃ₗ[R] W)
    (hu : IsNilpotent (u.toLinearMap - 1 : Module.End R W)) :
    IsNilpotent ((g * u * g⁻¹).toLinearMap - 1 : Module.End R W) := by
  obtain ⟨m, hm⟩ := hu
  refine ⟨m, ?_⟩
  have key : ∀ (k : ℕ) (x : W), (((g * u * g⁻¹).toLinearMap - 1 : Module.End R W) ^ k) x =
      g (((u.toLinearMap - 1 : Module.End R W) ^ k) (g.symm x)) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
      congr 2
      simp
  ext x
  rw [key, hm]
  simp

theorem nil_restrict {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]
    (P : Module.End R W) (L : Submodule R W) (hp : ∀ v ∈ L, P v ∈ L)
    (hP : IsNilpotent (P - 1)) : IsNilpotent (P.restrict hp - 1) := by
  obtain ⟨m, hm⟩ := hP
  refine ⟨m, ?_⟩
  have key : ∀ (k : ℕ) (x : L), (((P.restrict hp - 1) ^ k) x : W) = ((P - 1) ^ k) x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
      congr 1
  ext x
  rw [key, hm]
  simp

instance finReduced (k : Type) [Field k] [NumberField k] :
    IsReduced (IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers k) k) :=
  ⟨fun x ⟨n, hn⟩ => Subtype.ext (funext fun v =>
    IsReduced.eq_zero (x.1 v) ⟨n, (congrArg (fun y : IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers k) k =>
      y.1 v) hn : _)⟩)⟩

instance infReduced (k : Type) [Field k] [NumberField k] :
    IsReduced (NumberField.InfiniteAdeleRing k) :=
  inferInstanceAs (IsReduced ((v : NumberField.InfinitePlace k) → v.Completion))

instance adeleReduced (k : Type) [Field k] [NumberField k] : IsReduced (Adeles k) :=
  inferInstanceAs (IsReduced (NumberField.InfiniteAdeleRing k ×
    IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers k) k))

end OMA.Mo438458

open OMA.S_mo_438458 in
theorem OMA.solution : type_of% @OMA.S_mo_438458.main := by
  intro k _ _ V _ _ G H embed hEmbed L _ _ γ N₁ N₂ M N₁k N₂k Mk h₁ h₂ hStab modulus hModulus ω hω
    f hSection φ₁ φ₂ g₁ g₂ _ _ _ μ₁ μ₂ μM _ _
  have hdet : ∀ (n₁ : N₁) (n₂ : N₂), detOn L (γ * embed (n₁.val, n₂.val) * γ⁻¹).val
      (hStab n₁ n₂) = 1 := by
    intro n₁ n₂
    unfold detOn
    apply OMA.Mo438458.det_unipotent
    apply OMA.Mo438458.nil_restrict
    have hu := OMA.Mo438458.nil_prod _ _ (h₁ n₁) (h₂ n₂)
    rw [← hEmbed] at hu
    have := OMA.Mo438458.nil_conj γ.val _ hu
    simpa using this
  have part1 : ∀ (n₁ : N₁) (n₂ : N₂), modulus (detOn L (γ * embed (n₁.val, n₂.val) * γ⁻¹).val
      (hStab n₁ n₂)) = 1 := fun n₁ n₂ => by rw [hdet, hModulus]
  have part2 : ∀ (n₁ : N₁) (n₂ : N₂) (x : H),
      f (γ * embed (n₁.val, n₂.val) * x) = f (γ * x) := by
    intro n₁ n₂ x
    have hs := hSection (γ * embed (n₁.val, n₂.val) * γ⁻¹) (γ * x) (hStab n₁ n₂)
    rw [part1, hω, one_mul] at hs
    rw [← hs]
    congr 1
    group
  refine ⟨part1, part2, ?_⟩
  congr 1
  funext m
  have hf : ∀ n : LeftQuot N₁k × LeftQuot N₂k,
      f (γ * embed (n.1.out.val, n.2.out.val) * embed m.out.val * embed (g₁, g₂)) =
        f (γ * embed m.out.val * embed (g₁, g₂)) := by
    intro n
    rw [mul_assoc (γ * _), part2, mul_assoc]
  simp_rw [hf]
  rw [MeasureTheory.integral_const_mul]
  congr 1
  exact MeasureTheory.integral_prod_mul (fun n₁ : LeftQuot N₁k => φ₁ (n₁.out.val * m.out.val.1 * g₁))
    (fun n₂ : LeftQuot N₂k => φ₂ (n₂.out.val * m.out.val.2 * g₂))
