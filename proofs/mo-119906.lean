import OMAStatements.S_mo_119906
-- Upstream: lefttosolve statements/mo-119906.lean (declaration OMA.S_mo_119906.main), statement PR #169644
-- Credit: @TataSatyaPratheek
namespace OMA.P_mo_119906

theorem orbit {K : Type*} [NormedAddCommGroup K] (x y : K) :
    OMA.S_mo_119906.SameBallTreeOrbit K x y := by
  refine ⟨(IsometryEquiv.addRight (y - x)).toEquiv, by simp, ?_, ?_⟩
  · intro c r
    exact (IsometryEquiv.addRight (y - x)).image_closedBall c r
  · intro A B
    exact Set.image_subset_image_iff (Equiv.injective _)

end OMA.P_mo_119906

theorem OMA.solution : type_of% @OMA.S_mo_119906.main :=
  ⟨fun _ _ x y => OMA.P_mo_119906.orbit x y, fun _ _ x y _ _ => OMA.P_mo_119906.orbit x y⟩
