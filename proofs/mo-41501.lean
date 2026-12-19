import OMAStatements.S_mo_41501
-- Upstream: lefttosolve statements/mo-41501.lean (declaration OMA.S_mo_41501.main)
-- Credit: @TataSatyaPratheek
-- Idea: Mathlib Metric.hausdorffDist_nonneg, hausdorffDist_comm, hausdorffDist_triangle.
open OMA.S_mo_41501 in
theorem OMA.solution : type_of% @OMA.S_mo_41501.main := by
  intro X _ s t u
  exact ⟨Metric.hausdorffDist_nonneg, Metric.hausdorffDist_comm,
    fun h _ => Metric.hausdorffDist_triangle h⟩
