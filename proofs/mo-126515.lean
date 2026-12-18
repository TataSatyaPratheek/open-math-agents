import OMAStatements.S_mo_126515
-- Upstream: lefttosolve statements/mo-126515.lean (declaration OMA.S_mo_126515.main)
-- Credit: @TataSatyaPratheek
-- Idea: both Proj are empty. In a limit of finite-dim algebras, x - z is a unit for all z outside a countable
-- set; if x has positive degree d and (x - z)y = 1 with z ≠ 0, the degree-kd parts of y are -z^-(k+1) x^k, so x is
-- nilpotent. Hence the irrelevant ideal lies in every prime, and two empty schemes are isomorphic.
namespace OMA.Sol126515

open AlgebraicGeometry CategoryTheory DirectSum OMA.S_mo_126515

/-- Nested trisection: a countable set of reals misses some real. -/
lemma real_exists_not_mem (c : ℕ → ℝ) : ∃ r : ℝ, ∀ n, r ≠ c n := by
  let step : ℕ → ℝ × ℝ → ℝ × ℝ := fun n I =>
    if c n ≤ (I.1 + I.2) / 2 then (I.2 - (I.2 - I.1) / 3, I.2) else (I.1, I.1 + (I.2 - I.1) / 3)
  let seq : ℕ → ℝ × ℝ := fun n => Nat.rec (0, 1) (fun k I => step k I) n
  have hs : ∀ n, seq (n + 1) = step n (seq n) := fun n => rfl
  have hlt : ∀ n, (seq n).1 < (seq n).2 := by
    intro n
    induction n with
    | zero => show (0 : ℝ) < 1; norm_num
    | succ k ih =>
      rw [hs]; simp only [step]; split_ifs <;> simp <;> linarith
  have hmono : ∀ n, (seq n).1 ≤ (seq (n + 1)).1 := by
    intro n; rw [hs]; simp only [step]; split_ifs <;> simp <;> linarith [hlt n]
  have hanti : ∀ n, (seq (n + 1)).2 ≤ (seq n).2 := by
    intro n; rw [hs]; simp only [step]; split_ifs <;> simp <;> linarith [hlt n]
  have hmiss : ∀ n r, (seq (n + 1)).1 ≤ r → r ≤ (seq (n + 1)).2 → r ≠ c n := by
    intro n r h1 h2 hr
    rw [hs] at h1 h2; simp only [step] at h1 h2
    have := hlt n
    split_ifs at h1 h2 with h <;> simp at h1 h2 <;> linarith
  have hA : Monotone (fun n => (seq n).1) := monotone_nat_of_le_succ hmono
  have hB : Antitone (fun n => (seq n).2) := antitone_nat_of_succ_le hanti
  have hAB : ∀ n m, (seq n).1 ≤ (seq m).2 := by
    intro n m
    calc (seq n).1 ≤ (seq (max n m)).1 := hA (le_max_left _ _)
      _ ≤ (seq (max n m)).2 := (hlt _).le
      _ ≤ (seq m).2 := hB (le_max_right _ _)
  have hbdd : BddAbove (Set.range fun n => (seq n).1) := ⟨(seq 0).2, by
    rintro _ ⟨n, rfl⟩; exact hAB n 0⟩
  refine ⟨⨆ n, (seq n).1, fun n => hmiss n _ (le_ciSup hbdd (n + 1))
    (ciSup_le fun m => hAB m (n + 1))⟩

lemma complex_exists_not_mem (S : Set ℂ) (hS : S.Countable) : ∃ z : ℂ, z ∉ S := by
  have hC : ((fun r : ℝ => (r : ℂ)) ⁻¹' S).Countable := hS.preimage Complex.ofReal_injective
  obtain ⟨c, hc⟩ := Set.countable_iff_exists_subset_range.mp hC
  obtain ⟨r, hr⟩ := real_exists_not_mem c
  refine ⟨r, fun hm => ?_⟩
  obtain ⟨n, hn⟩ := hc hm
  exact hr n hn.symm

lemma spec_finite {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A] (a : A) :
    {z : ℂ | ¬ IsUnit (a - algebraMap ℂ A z)}.Finite := by
  obtain ⟨P, hmon, hP⟩ := IsIntegral.of_finite ℂ a
  refine (P.roots.toFinset.finite_toSet).subset ?_
  intro z hz
  simp only [Set.mem_setOf_eq] at hz
  simp only [Multiset.mem_toFinset, Finset.mem_coe]
  rw [Polynomial.mem_roots hmon.ne_zero]
  by_contra hne
  apply hz
  have hroot : (P - Polynomial.C (P.eval z)).IsRoot z := by simp
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have h2 := congrArg (Polynomial.aeval a) hq
  rw [map_sub, Polynomial.aeval_C, Polynomial.aeval_def, hP, map_mul, map_sub, Polynomial.aeval_X,
    Polynomial.aeval_C, zero_sub] at h2
  have hu : IsUnit (-(algebraMap ℂ A (P.eval z))) :=
    ((isUnit_iff_ne_zero.mpr hne).map (algebraMap ℂ A)).neg
  rw [h2] at hu
  exact isUnit_of_mul_isUnit_left hu

lemma unit_of_tower {A : ℕ → Type u} [∀ n, CommRing (A n)] [∀ n, Algebra ℂ (A n)]
    {R : Type u} [CommRing R] [Algebra ℂ R]
    (f : ∀ n, A (n + 1) →ₐ[ℂ] A n) (p : ∀ n, R →ₐ[ℂ] A n) (hT : IsTowerLimit f p)
    (u : R) (hu : ∀ n, IsUnit (p n u)) : IsUnit u := by
  obtain ⟨h1, h2, h3⟩ := hT
  let a : ∀ n, A n := fun n => ((hu n).unit⁻¹ : (A n)ˣ)
  have ha : ∀ n, p n u * a n = 1 := fun n => (hu n).mul_val_inv
  have hcomp : ∀ n, f n (a (n + 1)) = a n := by
    intro n
    have e : p n u * f n (a (n + 1)) = 1 := by
      rw [← h1 u n, ← map_mul, ha, map_one]
    calc f n (a (n + 1)) = (a n * p n u) * f n (a (n + 1)) := by rw [mul_comm (a n), ha, one_mul]
      _ = a n := by rw [mul_assoc, e, mul_one]
  obtain ⟨y, hy⟩ := h3 a hcomp
  have huy : u * y = 1 := h2 _ _ fun n => by rw [map_mul, hy, ha, map_one]
  exact ⟨⟨u, y, huy, by rw [mul_comm]; exact huy⟩, rfl⟩

lemma nilpotent_of_unit {R : Type u} [CommRing R] [Algebra ℂ R]
    (𝒜 : ℕ → Submodule ℂ R) [GradedAlgebra 𝒜] {d : ℕ} (hd : 0 < d) {x : R} (hx : x ∈ 𝒜 d)
    {z : ℂ} (hz : z ≠ 0) (hu : IsUnit (x - algebraMap ℂ R z)) : IsNilpotent x := by
  classical
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  set c := algebraMap ℂ R z with hcdef
  set μ := algebraMap ℂ R z⁻¹ with hμdef
  have hμ : μ * c = 1 := by rw [hμdef, hcdef, ← map_mul, inv_mul_cancel₀ hz, map_one]
  have hc0 : c ∈ 𝒜 0 := SetLike.algebraMap_mem_graded 𝒜 z
  have hE : x * y - c * y = 1 := by rw [← sub_mul, hy]
  have hcomp : ∀ m, (if d ≤ m then x * (decompose 𝒜 y (m - d) : R) else 0)
      - c * (decompose 𝒜 y m : R) = (decompose 𝒜 (1 : R) m : R) := by
    intro m
    have := congrArg (GradedRing.proj 𝒜 m) hE
    rw [map_sub, GradedRing.proj_apply, GradedRing.proj_apply, GradedRing.proj_apply,
      coe_decompose_mul_of_left_mem 𝒜 m hx, coe_decompose_mul_of_left_mem_zero 𝒜 hc0] at this
    exact this
  have hone0 : (decompose 𝒜 (1 : R) 0 : R) = 1 :=
    decompose_of_mem_same 𝒜 SetLike.GradedOne.one_mem
  have hone : ∀ m, m ≠ 0 → (decompose 𝒜 (1 : R) m : R) = 0 := fun m hm =>
    decompose_of_mem_ne 𝒜 SetLike.GradedOne.one_mem (Ne.symm hm)
  have hform : ∀ k m, m = k * d → (decompose 𝒜 y m : R) = -(μ ^ (k + 1) * x ^ k) := by
    intro k
    induction k with
    | zero =>
      intro m hm
      rw [zero_mul] at hm
      subst hm
      have h0 := hcomp 0
      rw [if_neg (by omega), hone0] at h0
      linear_combination (-(decompose 𝒜 y 0 : R)) * hμ - μ * h0
    | succ k ih =>
      intro m hm
      subst hm
      have h1 := hcomp ((k + 1) * d)
      rw [if_pos (by nlinarith), hone _ (by positivity),
        show (k + 1) * d - d = k * d by rw [add_mul, one_mul, Nat.add_sub_cancel]] at h1
      rw [ih (k * d) rfl] at h1
      linear_combination (-(decompose 𝒜 y ((k + 1) * d) : R)) * hμ - μ * h1
  set N := (decompose 𝒜 y).support.sup id + 1
  have hzero : decompose 𝒜 y (N * d) = 0 := by
    by_contra hne
    have hmem : N * d ∈ (decompose 𝒜 y).support := DFinsupp.mem_support_iff.mpr hne
    have hle := Finset.le_sup (f := id) hmem
    have : N ≤ N * d := Nat.le_mul_of_pos_right N hd
    simp only [id] at hle
    omega
  have hf := hform N (N * d) rfl
  rw [hzero, ZeroMemClass.coe_zero] at hf
  refine ⟨N, ?_⟩
  have hcμ : (c * μ) ^ (N + 1) = 1 := by rw [mul_comm, hμ, one_pow]
  calc x ^ N = (c * μ) ^ (N + 1) * x ^ N := by rw [hcμ, one_mul]
    _ = - (c ^ (N + 1) * -(μ ^ (N + 1) * x ^ N)) := by ring
    _ = 0 := by rw [← hf, mul_zero, neg_zero]

lemma proj_empty {R : Type u} [CommRing R] [Algebra ℂ R]
    (𝒜 : ℕ → Submodule ℂ R) [GradedAlgebra 𝒜]
    (hnil : ∀ d, 0 < d → ∀ x ∈ 𝒜 d, IsNilpotent x) : IsEmpty (ProjectiveSpectrum 𝒜) := by
  classical
  refine ⟨fun P => P.not_irrelevant_le ?_⟩
  intro a ha
  rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply] at ha
  rw [← sum_support_decompose 𝒜 a]
  refine Ideal.sum_mem _ fun i _ => ?_
  by_cases hi : i = 0
  · subst hi; rw [ha]; exact Ideal.zero_mem _
  · obtain ⟨n, hn⟩ := hnil i (Nat.pos_of_ne_zero hi) _ (SetLike.coe_mem (decompose 𝒜 a i))
    exact P.isPrime.mem_of_pow_mem n (by rw [hn]; exact Ideal.zero_mem _)

/-- A morphism of schemes out of a scheme with empty underlying space. -/
noncomputable def fromEmpty (X Y : Scheme.{u}) [IsEmpty X] : X ⟶ Y :=
  ⟨{ base := TopCat.ofHom ⟨fun x => isEmptyElim x,
        ⟨fun s _ => by convert isOpen_empty; ext x; exact isEmptyElim x⟩⟩
     c := { app := fun U => (X.sheaf.isTerminalOfEqEmpty (by ext x; exact isEmptyElim x)).from _
            naturality := fun _ _ _ =>
              (X.sheaf.isTerminalOfEqEmpty (by ext x; exact isEmptyElim x)).hom_ext _ _ } },
    fun x => isEmptyElim x⟩

noncomputable def isoOfEmpty (X Y : Scheme.{u}) [IsEmpty X] [IsEmpty Y] : X ≅ Y := by
  let f := fromEmpty X Y
  haveI : ∀ x, IsIso (f.stalkMap x) := fun x => isEmptyElim x
  haveI : IsOpenImmersion f := IsOpenImmersion.of_isIso_stalkMap f (.of_isEmpty _)
  haveI : Epi f.base := by
    rw [TopCat.epi_iff_surjective]; intro y; exact isEmptyElim (y : Y)
  haveI : IsIso f := IsOpenImmersion.isIso f
  exact asIso f

lemma all_nil {A : ℕ → Type u} [∀ n, CommRing (A n)] [∀ n, Algebra ℂ (A n)]
    [∀ n, FiniteDimensional ℂ (A n)]
    {R : Type u} [CommRing R] [Algebra ℂ R]
    (f : ∀ n, A (n + 1) →ₐ[ℂ] A n) (p : ∀ n, R →ₐ[ℂ] A n) (hT : IsTowerLimit f p)
    (𝒜 : ℕ → Submodule ℂ R) [GradedAlgebra 𝒜] :
    ∀ d, 0 < d → ∀ x ∈ 𝒜 d, IsNilpotent x := by
  intro d hd x hx
  let S : Set ℂ := {0} ∪ ⋃ n, {z : ℂ | ¬ IsUnit (p n x - algebraMap ℂ (A n) z)}
  have hS : S.Countable :=
    (Set.countable_singleton 0).union (Set.countable_iUnion fun n => (spec_finite _).countable)
  obtain ⟨z, hz⟩ := complex_exists_not_mem S hS
  have hz0 : z ≠ 0 := fun h => hz (Or.inl h)
  have hzn : ∀ n, IsUnit (p n x - algebraMap ℂ (A n) z) := by
    intro n; by_contra h; exact hz (Or.inr (Set.mem_iUnion.mpr ⟨n, h⟩))
  refine nilpotent_of_unit 𝒜 hd hx hz0 (unit_of_tower f p hT _ fun n => ?_)
  rw [map_sub, AlgHom.commutes]; exact hzn n

end OMA.Sol126515

open OMA.S_mo_126515 in
theorem OMA.solution : type_of% @OMA.S_mo_126515.main := by
  intro A B _ _ _ _ _ _ f g R S _ _ _ _ p q T e 𝒜 _ ℬ _ hA hB _ _ _ _ _
  haveI : IsEmpty (ProjectiveSpectrum 𝒜) := OMA.Sol126515.proj_empty 𝒜 (OMA.Sol126515.all_nil f p hA 𝒜)
  haveI : IsEmpty (ProjectiveSpectrum ℬ) := OMA.Sol126515.proj_empty ℬ (OMA.Sol126515.all_nil g q hB ℬ)
  haveI : IsEmpty (AlgebraicGeometry.Proj 𝒜) := inferInstanceAs (IsEmpty (ProjectiveSpectrum 𝒜))
  haveI : IsEmpty (AlgebraicGeometry.Proj ℬ) := inferInstanceAs (IsEmpty (ProjectiveSpectrum ℬ))
  exact ⟨OMA.Sol126515.isoOfEmpty _ _⟩
