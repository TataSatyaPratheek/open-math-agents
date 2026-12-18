import OMAStatements.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24
-- Upstream: lefttosolve statements/wp-tammes-problem-for-numbers-of-nodes-greater-than-14-except-24.lean (declaration OMA.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24.main)
-- Credit: @TataSatyaPratheek
-- Idea: the 6 octahedron vertices and the 12 normalised edge midpoints (+-1,+-1,0)/sqrt 2 etc. of the cube: all unit, pairwise squared chords >= 2 - sqrt 2 (checked case by case with s = sqrt 2/2, s^2 = 1/2).
set_option maxHeartbeats 2000000 in
open OMA.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24 in
theorem OMA.solution : type_of% @OMA.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24.main := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt 2 / 2 := ⟨_, rfl⟩
  have hsq : Real.sqrt 2 = 2 * s := by rw [hs]; ring
  have h2 : s ^ 2 = 1 / 2 := by
    rw [hs, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hpos : 0 < s := by rw [hs]; positivity
  have hlo : 7 / 10 < s := by nlinarith
  have hhi : s < 71 / 100 := by nlinarith
  let f : Fin 18 → Point := ![(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1),
    (s, s, 0), (s, -s, 0), (-s, s, 0), (-s, -s, 0), (s, 0, s), (s, 0, -s), (-s, 0, s), (-s, 0, -s),
    (0, s, s), (0, s, -s), (0, -s, s), (0, -s, -s)]
  have hchord : ∀ i j : Fin 18, i ≠ j → 2 - 2 * s ≤ chordSq (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f, chordSq] at hij ⊢ <;> linarith [h2, hlo, hhi]
  have hinj : Function.Injective f := by
    intro i j h
    by_contra hij
    have := hchord i j hij
    rw [h] at this
    simp [chordSq] at this
    linarith
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    simp
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro a ⟨i, rfl⟩
    fin_cases i <;> simp [f, dot] <;> linarith [h2]
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ hab
    rw [hsq]
    exact hchord i j (fun h => hab (h ▸ rfl))
