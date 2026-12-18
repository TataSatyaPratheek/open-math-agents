import OMAStatements.S_wp_hilbert_s_12th_problem
-- Upstream: lefttosolve statements/wp-hilbert-s-12th-problem.lean (declaration OMA.S_wp_hilbert_s_12th_problem.main)
-- Credit: @TataSatyaPratheek
-- Idea: cyclotomic extensions are abelian (Mathlib IsCyclotomicExtension.isAbelianGalois).
open OMA.S_wp_hilbert_s_12th_problem in
theorem OMA.solution : type_of% @OMA.S_wp_hilbert_s_12th_problem.main := by
  intro L _ _ n _ _
  exact IsCyclotomicExtension.isAbelianGalois {n} ℚ L
