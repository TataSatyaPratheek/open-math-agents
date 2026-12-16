import OMAStatements.S_arxiv_2609_17321
-- Upstream: lefttosolve statements/arxiv-2609.17321.lean (declaration OMA.S_arxiv_2609_17321.main), statement PR #149447
-- Credit: @TataSatyaPratheek
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_17321.main := by
  intro q α β i j hq hα hβ
  have hs : 0 < α + β := by linarith
  have hw : α / (α + β) + β / (α + β) = 1 := by
    rw [← add_div, div_self hs.ne']
  have key := convexOn_exp.2 (Set.mem_univ (Real.log q * (i / α)))
    (Set.mem_univ (Real.log q * (j / β))) (div_pos hα hs).le (div_pos hβ hs).le hw
  simp only [smul_eq_mul] at key
  rw [Real.rpow_def_of_pos hq, Real.rpow_def_of_pos hq, Real.rpow_def_of_pos hq]
  have e : Real.log q * ((i + j) / (α + β)) =
      α / (α + β) * (Real.log q * (i / α)) + β / (α + β) * (Real.log q * (j / β)) := by
    field_simp
  rw [e]
  calc (α + β) * Real.exp (α / (α + β) * (Real.log q * (i / α)) + β / (α + β) * (Real.log q * (j / β)))
      ≤ (α + β) * (α / (α + β) * Real.exp (Real.log q * (i / α))
          + β / (α + β) * Real.exp (Real.log q * (j / β))) := by gcongr
    _ = α * Real.exp (Real.log q * (i / α)) + β * Real.exp (Real.log q * (j / β)) := by
      field_simp
