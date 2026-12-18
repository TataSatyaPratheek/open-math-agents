import OMAStatements.S_arxiv_2609_02346
-- Upstream: lefttosolve statements/arxiv-2609.02346.lean (declaration OMA.S_arxiv_2609_02346.main)
-- Credit: @TataSatyaPratheek
-- Idea: the Lean statement is the infinitude of primes (Nat.exists_infinite_primes).
open OMA.S_arxiv_2609_02346 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_02346.main := by
  unfold UnboundedPrimes
  intro n
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (n + 1)
  exact ⟨p, hp, hpp⟩
