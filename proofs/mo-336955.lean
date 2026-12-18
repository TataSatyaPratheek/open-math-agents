import OMAStatements.S_mo_336955
-- Upstream: lefttosolve statements/mo-336955.lean (declaration OMA.S_mo_336955.main)
-- Credit: @TataSatyaPratheek
-- Idea: the divisors of p^k are exactly p^0, ..., p^k (Nat.divisors_prime_pow).
theorem OMA.solution : type_of% @OMA.S_mo_336955.main := by
  intro p k hp
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
