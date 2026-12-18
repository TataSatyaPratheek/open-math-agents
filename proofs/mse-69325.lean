import OMAStatements.S_mse_69325
-- Upstream: lefttosolve statements/mse-69325.lean (declaration OMA.S_mse_69325.main)
-- Credit: @TataSatyaPratheek
-- Idea: existence: the six parallel classes of lines of the affine plane over ZMod 5 (checked by decide); bound: the four partners of (0,0) on each day are disjoint across days, and only 24 golfers are available.
open OMA.S_mse_69325 in
theorem OMA.solution : type_of% @OMA.S_mse_69325.main := by
  constructor
  · refine ⟨fun d p => match d with
      | none => p.1
      | some m => p.2 - m * p.1, ?_⟩
    unfold valid
    decide +kernel
  · intro D _ g hg
    obtain ⟨hcard, hdisj⟩ := hg
    classical
    let p0 : Golfer := (0, 0)
    let S : D → Finset Golfer := fun d => (Finset.univ.filter fun q => g d q = g d p0).erase p0
    have hS : ∀ d, (S d).card = 4 := by
      intro d
      simp only [S]
      rw [Finset.card_erase_of_mem (by simp), hcard d (g d p0)]
    have hU : (Finset.univ.biUnion S).card ≤ 24 := by
      calc (Finset.univ.biUnion S).card ≤ (Finset.univ.erase p0).card := by
            apply Finset.card_le_card
            intro q hq
            simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase,
              Finset.mem_filter] at hq
            obtain ⟨d, hd, -⟩ := hq
            exact Finset.mem_erase.2 ⟨hd, Finset.mem_univ _⟩
        _ = 24 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
            rfl
    have hD : (Finset.univ.biUnion S).card = Fintype.card D * 4 := by
      rw [Finset.card_biUnion]
      · simp [hS]
      · intro d _ e _ hde
        show Disjoint (S d) (S e)
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
        exact hq1.1 (hdisj d e hde q p0 hq1.2 hq2.2)
    omega
