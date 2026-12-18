import OMAStatements.S_wp_babai_s_problem
-- Upstream: lefttosolve statements/wp-babai-s-problem.lean (declaration OMA.S_wp_babai_s_problem.main)
-- Credit: @TataSatyaPratheek
-- Idea: the Cayley graph isomorphism maps S bijectively onto T (y -> f y - f 0), so |S| = |T|; the symmetric 0-free subsets of ZMod 5 of equal size are related by a unit (finite check by decide).
open OMA.S_wp_babai_s_problem in
theorem OMA.solution : type_of% @OMA.S_wp_babai_s_problem.main := by
  have key : ∀ S T : Finset (Fin 5), 0 ∉ S → 0 ∉ T → symmetric S → symmetric T → S.card = T.card →
      ∃ u : Fin 5, u ≠ 0 ∧ ∀ x : Fin 5, x ∈ S ↔ u * x ∈ T := by
    decide +kernel
  intro S T hS hT sS sT f hf
  apply key S T hS hT sS sT
  have himg : S.image (fun y => f y - f 0) = T := by
    ext z
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hf 0 y).1 (by simpa using hy)
    · intro hz
      refine ⟨f.symm (z + f 0), ?_, by simp⟩
      have := (hf 0 (f.symm (z + f 0))).2 (by simpa using hz)
      simpa using this
  rw [← himg, Finset.card_image_of_injective]
  intro a b h
  simpa using h
