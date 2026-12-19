import OMAStatements.S_mo_442646
-- Upstream: lefttosolve statements/mo-442646.lean (declaration OMA.S_mo_442646.main)
-- Credit: @TataSatyaPratheek
-- Fields of the Mathlib C*-algebra structure: norm_star, star_smul, star_star, CStarRing.norm_star_mul_self.

open OMA.S_mo_442646 in
theorem OMA.solution : type_of% @OMA.S_mo_442646.main := by
  intro A _
  refine ⟨fun a => norm_star a, fun r a => star_smul r a, fun a => star_star a,
    fun a => CStarRing.norm_star_mul_self⟩
