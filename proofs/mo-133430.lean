import OMAStatements.S_mo_133430
-- Upstream: lefttosolve statements/mo-133430.lean (declaration OMA.S_mo_133430.main)
-- Credit: @TataSatyaPratheek
-- Idea: a tree is by definition (SimpleGraph.IsTree) a connected acyclic graph; project the two fields.
open OMA.S_mo_133430 in
theorem OMA.solution : type_of% @OMA.S_mo_133430.main := by
  intro V G h
  exact ⟨h.connected, h.isAcyclic⟩
