import OMAStatements.S_mo_376076
-- Upstream: lefttosolve statements/mo-376076.lean (declaration OMA.S_mo_376076.main)
-- Credit: @TataSatyaPratheek
-- Idea: l = -c with u = 1, du = 0: u'' = 0 = (-l - c) u, trivially 2 pi periodic.
theorem OMA.solution : type_of% @OMA.S_mo_376076.main := by
  intro c hc
  refine ⟨-c, by linarith, fun _ => 1, fun _ => 0, rfl, fun x => ⟨hasDerivAt_const x 1, ?_⟩, rfl, rfl⟩
  exact (hasDerivAt_const x (0:ℝ)).congr_deriv (by simp)
