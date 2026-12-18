import OMAStatements.S_opg_circular_choosability_of_planar_graphs
-- Upstream: lefttosolve statements/opg-circular-choosability-of-planar-graphs.lean (declaration OMA.S_opg_circular_choosability_of_planar_graphs.main)
-- Credit: @TataSatyaPratheek
-- Idea: greedy choice: lists of size >= 4 always leave a fresh colour for each of the 4 vertices; no injection Fin 4 -> Fin 3 by cardinality.
open OMA.S_opg_circular_choosability_of_planar_graphs in
theorem OMA.solution : type_of% @OMA.S_opg_circular_choosability_of_planar_graphs.main := by
  refine ⟨fun p L hL => ?_, fun ⟨c, hc⟩ => ?_⟩
  · have pick : ∀ (v : Fin 4) (s : Finset (Fin p)), s.card < 4 → ∃ x ∈ L v, x ∉ s := by
      intro v s hs
      by_contra h
      push_neg at h
      have h1 := Finset.card_le_card (show L v ⊆ s from h)
      have h2 := hL v
      omega
    obtain ⟨c0, h0, -⟩ := pick 0 ∅ (by simp)
    obtain ⟨c1, h1, h1'⟩ := pick 1 {c0} (by simp)
    obtain ⟨c2, h2, h2'⟩ := pick 2 {c0, c1} (Finset.card_le_two.trans_lt (by norm_num))
    obtain ⟨c3, h3, h3'⟩ := pick 3 {c0, c1, c2} (Finset.card_le_three.trans_lt (by norm_num))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1' h2' h3'
    refine ⟨![c0, c1, c2, c3], fun v => by fin_cases v <;> assumption, ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> simp_all
  · have := Fintype.card_le_of_injective c hc
    simp at this
