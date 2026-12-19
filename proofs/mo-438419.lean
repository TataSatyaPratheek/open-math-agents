import OMAStatements.S_mo_438419

-- Upstream: lefttosolve statements/mo-438419.lean (declaration OMA.S_mo_438419.main)
-- Credit: @TataSatyaPratheek
-- Disproof of the strict "Condition 3" for Kan–Quillen simplicial sets (MathOverflow 438419, asked by Zach
-- Goldthorpe): strict pullback along an arbitrary map does not preserve anodyne extensions. Take X = Δ[1], the horn
-- inclusion Λ[1,0] → Δ[1] (anodyne) as a map over Δ[1], and pull back along the vertex 1 : Δ[0] → Δ[1]. The source
-- pulls back to the empty simplicial set and the target to Δ[0]. An anodyne extension with empty source has empty
-- target: any map out of an empty simplicial set is a Kan fibration (every horn is nonempty), so the extension
-- lifts against itself and splits. This is the standard fact that pullback preserves trivial cofibrations only along
-- fibrations (right properness), not along arbitrary maps.

namespace OMA.MO438419

open CategoryTheory CategoryTheory.Limits Simplicial SSet HomotopicalAlgebra Opposite
open SSet.modelCategoryQuillen

universe u

theorem horn_nonempty (n : ℕ) (j : Fin (n + 2)) : (Λ[n + 1, j] : SSet.{u}).Nonempty := by
  obtain ⟨i, hi⟩ := exists_ne j
  have h1 : stdSimplex.obj₀Equiv.{u}.symm j ∈ (stdSimplex.face.{u} {i}ᶜ).obj (op ⦋0⦌) :=
    (stdSimplex.obj₀Equiv_symm_mem_face_iff _ _).2 (by simpa using hi.symm)
  exact ⟨⟨stdSimplex.obj₀Equiv.symm j, (Subfunctor.le_def _ _).1 (face_le_horn i j hi) _ h1⟩⟩

theorem fibration_of_empty {K L : SSet.{u}} (hK : ¬ K.Nonempty) (g : K ⟶ L) :
    fibrations SSet.{u} g := by
  rw [fibrations_eq]
  intro A B f hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨j⟩⟩ := hf
  constructor
  intro t b sq
  haveI := horn_nonempty.{u} n j
  exact absurd (nonempty_of_hom t) hK

theorem empty_of_anodyne {K L : SSet.{u}} (g : K ⟶ L) (hg : anodyneExtensions g)
    (hK : ¬ K.Nonempty) : ¬ L.Nonempty := by
  intro hL
  have hlp : HasLiftingProperty g g := hg g (fibration_of_empty hK g)
  have sq : CommSq (𝟙 K) g g (𝟙 L) := ⟨by simp⟩
  have := hlp.sq_hasLift sq
  exact hK (nonempty_of_hom sq.lift)

theorem pullback_horn_empty :
    ¬ (pullback (Λ[1, 0].ι : (Λ[1, 0] : SSet.{u}) ⟶ Δ[1]) (stdSimplex.δ.{u} (0 : Fin 2))).Nonempty := by
  rintro ⟨x⟩
  have e := congr_arg (fun k => k.app (op ⦋0⦌) x)
    (pullback.condition (f := (Λ[1, 0].ι : (Λ[1, 0] : SSet.{u}) ⟶ Δ[1]))
      (g := stdSimplex.δ.{u} (0 : Fin 2)))
  simp only [FunctorToTypes.comp] at e
  set a := (pullback.fst (Λ[1, 0].ι : (Λ[1, 0] : SSet.{u}) ⟶ Δ[1])
    (stdSimplex.δ.{u} (0 : Fin 2))).app (op ⦋0⦌) x with ha
  have hδ : ∀ y : (Δ[0] : SSet.{u}) _⦋0⦌,
      ((stdSimplex.δ.{u} (0 : Fin 2)).app (op ⦋0⦌) y : (Δ[1] : SSet.{u}) _⦋0⦌) 0 = 1 := by
    intro y
    rw [stdSimplex.δ_zero_eq_const]
    first | rfl | simp [SSet.const] | decide
  have h0 : (a.val : Δ[1] _⦋0⦌) 0 = 1 := by
    have e' := congrArg (fun s : (Δ[1] : SSet.{u}) _⦋0⦌ => s 0) e
    exact e'.trans (hδ _)
  obtain ⟨j, hj0, hjr⟩ := (mem_horn_iff_notMem_range _ _).1 a.2
  have key : ∀ j : Fin 2, j ≠ 0 → j = 1 := by decide
  rw [key j hj0] at hjr
  exact hjr ⟨0, h0⟩

end OMA.MO438419

open CategoryTheory CategoryTheory.Limits Simplicial SSet OMA.MO438419 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438419.main) := by
  intro h
  let A : Over (Δ[1] : SSet) := Over.mk (Λ[1, 0].ι)
  let B : Over (Δ[1] : SSet) := Over.mk (𝟙 _)
  let f : A ⟶ B := Over.homMk (Λ[1, 0].ι) (by simp [A, B])
  have hf : anodyneExtensions f.left := anodyneExtensions.horn_ι 0
  have h2 := h _ _ (stdSimplex.δ (0 : Fin 2)) f hf
  refine empty_of_anodyne _ h2 pullback_horn_empty ?_
  exact nonempty_of_hom (Y := Δ[0]) (pullback.lift (stdSimplex.δ (0 : Fin 2)) (𝟙 _) (by simp [B]))
