import OMAStatements.S_mo_218026
-- Upstream: lefttosolve statements/mo-218026.lean (declaration OMA.S_mo_218026.main)
-- Credit: @TataSatyaPratheek
-- Idea: the strict equation s ⋙ p = b breaks cancellation: with codiscrete D = *, E = {0 ≅ 1}, B = *, both p and
-- q ⋙ p are GCF (all hom-sets are singletons), but q = 0 has no strict lift of the object 1, so q is not GCF.
namespace OMA.Mo218026

open CategoryTheory OMA.S_mo_218026

universe u

structure Cod (α : Type u) where
  as : α

instance (α : Type u) : SmallCategory (Cod α) where
  Hom _ _ := PUnit.{u + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

theorem cod_eq : ∀ x y : Cod PUnit.{u + 1}, x = y
  | ⟨PUnit.unit⟩, ⟨PUnit.unit⟩ => rfl

theorem gcf_triv {α : Type u} (p : Cod α ⥤ Cod PUnit.{u + 1}) : GCF p := by
  intro X _ e b α
  refine ⟨e, CategoryTheory.Functor.ext (fun _ => cod_eq _ _) (fun _ _ _ => rfl), 𝟙 e,
    NatTrans.ext (funext fun _ => rfl), ?_⟩
  intro t k ψ _
  refine ⟨NatIso.ofComponents (fun _ => ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩) (fun _ => rfl),
    NatTrans.ext (funext fun _ => rfl), NatTrans.ext (funext fun _ => rfl)⟩

def q : Cod PUnit.{u + 1} ⥤ Cod (ULift.{u} Bool) where
  obj _ := ⟨ULift.up false⟩
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

def bt : Cod PUnit.{u + 1} ⥤ Cod (ULift.{u} Bool) where
  obj _ := ⟨ULift.up true⟩
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

def pr : Cod (ULift.{u} Bool) ⥤ Cod PUnit.{u + 1} where
  obj _ := ⟨PUnit.unit⟩
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

theorem not_gcf_q : ¬ GCF q.{u} := by
  intro h
  obtain ⟨s, hs, -⟩ := h (Cod PUnit.{u + 1}) (𝟭 _) bt
    { app := fun _ => PUnit.unit, naturality := fun _ _ _ => rfl }
  have := congrArg (fun F => (F.obj ⟨PUnit.unit⟩).as.down) hs
  simp [q, bt] at this

end OMA.Mo218026

open OMA.S_mo_218026 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218026.main) := by
  intro h
  exact OMA.Mo218026.not_gcf_q
    (h _ _ _ OMA.Mo218026.q OMA.Mo218026.pr (OMA.Mo218026.gcf_triv _) (OMA.Mo218026.gcf_triv _))
