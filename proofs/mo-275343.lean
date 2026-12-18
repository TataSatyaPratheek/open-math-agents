import OMAStatements.S_mo_275343
-- Upstream: lefttosolve statements/mo-275343.lean (declaration OMA.S_mo_275343.main)
-- Credit: @TataSatyaPratheek
-- Idea: mod 2 the all-ones row vector kills A (even column sums), so det A is even.
theorem OMA.solution : type_of% @OMA.S_mo_275343.main := by
  intro n hn A hA
  have h0 : (A.map (Int.castRingHom (ZMod 2))).det = 0 := by
    rw [← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h
      have := congrFun h ⟨0, hn⟩
      simp at this
    · ext j
      have hj := (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ i, A i j) 2).mpr (even_iff_two_dvd.mp (hA j))
      push_cast at hj
      simpa [Matrix.vecMul, dotProduct] using hj
  have hdet : ((A.det : ℤ) : ZMod 2) = 0 := by
    rw [← h0, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  constructor
  · intro h
    rw [h] at hdet
    exact absurd hdet (by decide)
  · intro h
    rw [h] at hdet
    exact absurd hdet (by decide)
