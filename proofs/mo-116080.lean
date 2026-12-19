import OMAStatements.S_mo_116080
-- Upstream: lefttosolve statements/mo-116080.lean (declaration OMA.S_mo_116080.main), statement PR #169635
-- Credit: @TataSatyaPratheek
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_116080.main) := by
  intro h
  obtain ⟨A, B, C, D, hAll⟩ := h 2 (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hAll
  obtain ⟨⟨-, -, -, -, hB0, hB1, -, -, hC0, -, hC2, -, -, -, -, -⟩, -, -, -, -, hBC, -, -⟩ := hAll
  have h3 := congrArg (fun T : Module.End ℂ OMA.S_mo_116080.V => T (OMA.S_mo_116080.e 0) 3) hBC
  simp only [Module.End.mul_apply, hC0, hB0, map_smul, hB1, hC2] at h3
  simp [OMA.S_mo_116080.e] at h3
  norm_num at h3
