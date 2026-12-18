import OMAStatements.S_mo_380192
-- Upstream: lefttosolve statements/mo-380192.lean (declaration OMA.S_mo_380192.main)
-- Credit: @TataSatyaPratheek
-- Idea: j! divides k!, so k! a^j / j! = a^j (k!/j!) is an integer.
theorem OMA.solution : type_of% @OMA.S_mo_380192.main := by
  intro a k j hjk
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hjk
  refine ⟨a ^ j * c, ?_⟩
  rw [hc]
  push_cast
  have : (j.factorial : ℚ) ≠ 0 := by positivity
  field_simp
  try ring
