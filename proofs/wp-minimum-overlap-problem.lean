import OMAStatements.S_wp_minimum_overlap_problem
-- Upstream: lefttosolve statements/wp-minimum-overlap-problem.lean (declaration OMA.S_wp_minimum_overlap_problem.main)
-- Credit: @TataSatyaPratheek
-- Idea: finite check over the 70 four-element subsets of Fin 8 (decide +kernel).
open OMA.S_wp_minimum_overlap_problem in
theorem OMA.solution : type_of% @OMA.S_wp_minimum_overlap_problem.main := by
  decide +kernel
