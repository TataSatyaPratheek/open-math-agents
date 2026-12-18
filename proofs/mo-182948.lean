import OMAStatements.S_mo_182948
-- Upstream: lefttosolve statements/mo-182948.lean (declaration OMA.S_mo_182948.main)
-- Credit: @TataSatyaPratheek
-- Idea: induction on n: if f m = f (m+1) the true and false witnesses move into [0, m].
theorem OMA.solution : type_of% @OMA.S_mo_182948.main := by
  intro n
  induction n with
  | zero =>
    intro f hi hj
    obtain ⟨i, hi, hfi⟩ := hi
    obtain ⟨j, hj, hfj⟩ := hj
    have h1 : i = 0 := by omega
    have h2 : j = 0 := by omega
    subst h1 h2
    rw [hfi] at hfj
    exact absurd hfj (by decide)
  | succ m ih =>
    intro f hi hj
    by_cases h : f m = f (m + 1)
    · have key : ∀ b : Bool, (∃ i ≤ m + 1, f i = b) → ∃ i ≤ m, f i = b := by
        intro b hb
        obtain ⟨i, hi, hfi⟩ := hb
        rcases Nat.lt_or_ge i (m + 1) with h' | h'
        · exact ⟨i, by omega, hfi⟩
        · have : i = m + 1 := by omega
          subst this
          exact ⟨m, le_refl _, by rw [h]; exact hfi⟩
      obtain ⟨k, hk, hk'⟩ := ih f (key true hi) (key false hj)
      exact ⟨k, by omega, hk'⟩
    · exact ⟨m, by omega, h⟩
