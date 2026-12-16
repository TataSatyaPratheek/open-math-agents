import OMAStatements.S_arxiv_2006_03013
-- Upstream: lefttosolve statements/arxiv-2006.03013.lean (declaration OMA.S_arxiv_2006_03013.main), statement PR #149047
-- Credit: @TataSatyaPratheek
open OMA.S_arxiv_2006_03013 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_03013.main := by
  intro H M _ _ _ e he
  let ê : (rightMul e).range := ⟨e, ⟨1, one_mul e⟩⟩
  have hee : e • ê = ê := Subtype.ext (by simp [ê, he])
  have key : ∀ (g : (rightMul e).range →ₗ[H] M) (x : (rightMul e).range),
      g x = (x : H) • g ê := by
    intro g x
    obtain ⟨y, hy⟩ := x.2
    have hx : x = y • ê := Subtype.ext (by rw [← hy]; rfl)
    rw [hx]
    calc g (y • ê) = y • g ê := map_smul g y ê
      _ = y • g (e • ê) := by rw [hee]
      _ = ((y • ê : (rightMul e).range) : H) • g ê := by rw [map_smul, smul_smul]; rfl
  have hmem : ∀ m ∈ idemImage (M := M) e, e • m = m := by
    rintro m ⟨m0, rfl⟩
    show e • e • m0 = e • m0
    rw [smul_smul, he]
  refine ⟨{ toFun := fun g => ⟨g ê, ⟨g ê, by
                show e • g ê = g ê
                rw [← map_smul, hee]⟩⟩
            map_add' := fun g g' => Subtype.ext rfl
            map_smul' := fun n g => Subtype.ext (by simp)
            invFun := fun m =>
              { toFun := fun x => (x : H) • (m : M)
                map_add' := fun x y => by simp [add_smul]
                map_smul' := fun c x => by simp [mul_smul] }
            left_inv := fun g => LinearMap.ext fun x => (key g x).symm
            right_inv := fun m => Subtype.ext (hmem m m.2) }, fun g => rfl⟩
