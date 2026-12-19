import OMAStatements.S_mo_483607
-- Upstream: lefttosolve statements/mo-483607.lean (declaration OMA.S_mo_483607.main)
-- Credit: @TataSatyaPratheek
-- Idea: every point of the upper half plane, in particular g • z, has positive imaginary part (UpperHalfPlane.im_pos).
open OMA.S_mo_483607 in
theorem OMA.solution : type_of% @OMA.S_mo_483607.main := by
  intro z g
  exact ⟨z.im_pos, (g • z).im_pos⟩
