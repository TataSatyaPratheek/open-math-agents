import OMAStatements.S_mo_263535
-- Upstream: lefttosolve statements/mo-263535.lean (declaration OMA.S_mo_263535.main)
-- Credit: @TataSatyaPratheek
-- Idea: handshake lemma: 3n = sum of degrees = 2|E|, so n is even.
theorem OMA.solution : type_of% @OMA.S_mo_263535.main := by
  intro n G _ h
  have hs := G.sum_degrees_eq_twice_card_edges
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  rcases Nat.even_or_odd n with he | ho
  · exact he
  · exfalso
    obtain ⟨k, rfl⟩ := ho
    omega
