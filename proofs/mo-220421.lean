import OMAStatements.S_mo_220421
-- Upstream: lefttosolve statements/mo-220421.lean (declaration OMA.S_mo_220421.main)
-- Credit: @TataSatyaPratheek
-- Idea: Mathlib Matrix.det_vandermonde and det_vandermonde_ne_zero_iff; for class functions f (g h) = f (g (h g) g⁻¹) = f (h g).
open OMA.S_mo_220421 in
theorem OMA.solution : type_of% @OMA.S_mo_220421.main := by
  refine ⟨fun n z => Matrix.det_vandermonde z, fun n z hz => Matrix.det_vandermonde_ne_zero_iff.mpr hz, ?_⟩
  intro G _ f hf g h
  have := hf g (h * g)
  rw [show g * (h * g) * g⁻¹ = g * h by group] at this
  exact this
