import OMAStatements.S_mo_401078
-- Upstream: lefttosolve statements/mo-401078.lean (declaration OMA.S_mo_401078.main)
-- Credit: @TataSatyaPratheek
-- Idea: p q >= (x+1)^2 > x^2 + 1 >= n^2 + 1 > 0, so p q cannot divide n^2 + 1.
theorem OMA.solution : type_of% @OMA.S_mo_401078.main := by
  intro x n p q hx hn hp hq hd
  have h1 : 0 < n ^ 2 + 1 := by positivity
  have h2 := Nat.le_of_dvd h1 hd
  have h3 : (x + 1) * (x + 1) ≤ p * q := Nat.mul_le_mul hp hq
  have h4 : n ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hn 2
  nlinarith
