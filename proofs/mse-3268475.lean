import OMAStatements.S_mse_3268475
-- Upstream: lefttosolve statements/mse-3268475.lean (declaration OMA.S_mse_3268475.main)
-- Credit: @TataSatyaPratheek
-- Idea: induction on the exponent list: 2^(e+S) m = 2^e (3^L n' + c) = 3^L (3n+1) + 2^e c.
open OMA.S_mse_3268475 in
theorem OMA.solution : type_of% @OMA.S_mse_3268475.main := by
  have key : ∀ (es : List ℕ) (n m : ℕ), follows es n m →
      2 ^ es.sum * m = 3 ^ es.length * n + correction es := by
    intro es
    induction es with
    | nil =>
      intro n m h
      simp only [follows] at h
      simp [correction, h]
    | cons e es ih =>
      intro n m h
      simp only [follows] at h
      obtain ⟨n', hn', hf⟩ := h
      have h1 := ih n' m hf
      simp only [List.sum_cons, List.length_cons, correction, pow_add, pow_succ]
      calc 2 ^ e * 2 ^ es.sum * m = 2 ^ e * (2 ^ es.sum * m) := by ring
        _ = 2 ^ e * (3 ^ es.length * n' + correction es) := by rw [h1]
        _ = 3 ^ es.length * (2 ^ e * n') + 2 ^ e * correction es := by ring
        _ = 3 ^ es.length * 3 * n + (3 ^ es.length + 2 ^ e * correction es) := by rw [hn']; ring
  intro es n m h
  refine ⟨key es n m h, ?_⟩
  rw [key es n m h]
  unfold Nat.ModEq
  rw [Nat.mul_add_mod']
