import OMAStatements.S_mo_187535
-- Upstream: lefttosolve statements/mo-187535.lean (declaration OMA.S_mo_187535.main), statement PR #228959
-- Credit: @TataSatyaPratheek
theorem OMA.solution : type_of% @OMA.S_mo_187535.main := by
  refine ⟨fun X ρ σ τ => ⟨?_, ?_⟩,
    ⟨fun a c => a = false ∧ c = false, fun _ _ => False, fun _ b => b = false, ?_⟩⟩
  · simp only [OMA.S_mo_187535.comp, OMA.S_mo_187535.star]
    rintro a b ⟨c, hac, hc⟩ d
    rcases hc d with h | h
    · exact Or.inl ⟨c, hac, h⟩
    · exact Or.inr h
  · simp only [OMA.S_mo_187535.comp, OMA.S_mo_187535.star]
    rintro a b ⟨c, hc, hcb⟩ d
    rcases hc d with h | h
    · exact Or.inl h
    · exact Or.inr ⟨c, h, hcb⟩
  · simp only [OMA.S_mo_187535.comp, OMA.S_mo_187535.star]
    intro h
    have := h false false ⟨false, ⟨rfl, rfl⟩, fun d => Or.inr rfl⟩ true
    simp at this
