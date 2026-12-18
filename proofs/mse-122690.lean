import OMAStatements.S_mse_122690
-- Upstream: lefttosolve statements/mse-122690.lean (declaration OMA.S_mse_122690.main)
-- Credit: @TataSatyaPratheek
-- Idea: a certificate (a, u) accepted by A forces a = [L x] (by the two verifier hypotheses), and one exists for a = [L x]; same for M; so the combined certificate exists exactly when answer = [L x] xor [M x].
open OMA.S_mse_122690 in
theorem OMA.solution : type_of% @OMA.S_mse_122690.main := by
  intro L M P Q A B a₁ a₀ b₁ b₀ x answer
  classical
  have hev : (P + Q + Polynomial.C 2).eval x.length = P.eval x.length + Q.eval x.length + 2 := by
    simp [Polynomial.eval_add, Polynomial.eval_C]
  have hA : ∀ a u, A a x u = true → u.length ≤ P.eval x.length → (a = true ↔ L x) := by
    intro a u h hu
    cases a
    · have hn : ¬ L x := (a₀ x).2 ⟨u, hu, h⟩
      simp [hn]
    · have hy : L x := (a₁ x).2 ⟨u, hu, h⟩
      simp [hy]
  have hB : ∀ b v, B b x v = true → v.length ≤ Q.eval x.length → (b = true ↔ M x) := by
    intro b v h hv
    cases b
    · have hn : ¬ M x := (b₀ x).2 ⟨v, hv, h⟩
      simp [hn]
    · have hy : M x := (b₁ x).2 ⟨v, hv, h⟩
      simp [hy]
  have eA : ∃ u : Bits, u.length ≤ P.eval x.length ∧ A (decide (L x)) x u = true := by
    by_cases hL : L x
    · simpa [hL] using (a₁ x).1 hL
    · simpa [hL] using (a₀ x).1 hL
  have eB : ∃ v : Bits, v.length ≤ Q.eval x.length ∧ B (decide (M x)) x v = true := by
    by_cases hM : M x
    · simpa [hM] using (b₁ x).1 hM
    · simpa [hM] using (b₀ x).1 hM
  constructor
  · intro h
    obtain ⟨u, hu, hAu⟩ := eA
    obtain ⟨v, hv, hBv⟩ := eB
    refine ⟨u, v, decide (L x), decide (M x), hu, hv, by rw [hev]; omega, ?_⟩
    simp only [combine, hAu, hBv, Bool.and_true]
    clear hA hB a₁ a₀ b₁ b₀ hAu hBv hev
    by_cases hL : L x <;> by_cases hM : M x <;> cases answer <;> simp_all
  · rintro ⟨u, v, a, b, hu, hv, -, hc⟩
    simp only [combine, Bool.and_eq_true] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    have ia := hA a u h2 hu
    have ib := hB b v h3 hv
    clear hA hB a₁ a₀ b₁ b₀ eA eB hev h2 h3
    cases a <;> cases b <;> cases answer <;> simp_all
