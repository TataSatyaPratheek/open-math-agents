import OMAStatements.S_mo_346975
-- Upstream: lefttosolve statements/mo-346975.lean (declaration OMA.S_mo_346975.main)
-- Credit: @TataSatyaPratheek
-- Idea: take the trivial topology ⊥ (subcanonical since ⊥ ≤ canonical). Its sheaves are all presheaves, so an
-- epimorphism p is surjective on sections over A; a preimage r of 𝟙_A gives s = yoneda(r) with U = A, i = 𝟙.
namespace OMA.Sol346975

open CategoryTheory Opposite OMA.S_mo_346975

instance botSub : (⊥ : GrothendieckTopology TopCat.{0}).Subcanonical := ⟨bot_le⟩

lemma covering : CoveringAxiom (⊥ : GrothendieckTopology TopCat.{0}) := by
  unfold CoveringAxiom
  dsimp only
  intro A B R p q _ hp x
  haveI : (sheafToPresheaf (⊥ : GrothendieckTopology TopCat.{0}) (Type 1)).IsEquivalence :=
    (sheafBotEquivalence (C := TopCat.{0}) (Type 1)).isEquivalence_functor
  have h1 : Epi p.hom := (sheafToPresheaf (⊥ : GrothendieckTopology TopCat.{0}) (Type 1)).map_epi p
  have h2 : Epi (p.hom.app (op A)) := inferInstance
  obtain ⟨r, hr⟩ := (epi_iff_surjective _).mp h2 ⟨𝟙 A⟩
  refine ⟨A, 𝟙 A, (q.hom.app (op A) r).down,
    (GrothendieckTopology.uliftYonedaEquiv _).symm r, ?_, ⟨x, rfl⟩, ?_, ?_⟩
  · exact Topology.IsOpenEmbedding.id
  · apply (GrothendieckTopology.uliftYonedaEquiv _).injective
    rw [GrothendieckTopology.uliftYonedaEquiv_comp, Equiv.apply_symm_apply, hr,
      GrothendieckTopology.uliftYonedaEquiv_uliftYoneda_map]
  · apply (GrothendieckTopology.uliftYonedaEquiv _).injective
    rw [GrothendieckTopology.uliftYonedaEquiv_comp, Equiv.apply_symm_apply,
      GrothendieckTopology.uliftYonedaEquiv_uliftYoneda_map]
    rfl

end OMA.Sol346975

open OMA.S_mo_346975 in
theorem OMA.solution : type_of% @OMA.S_mo_346975.main :=
  ⟨⊥, OMA.Sol346975.botSub, OMA.Sol346975.covering⟩
