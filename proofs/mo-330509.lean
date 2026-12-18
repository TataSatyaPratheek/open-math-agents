import OMAStatements.S_mo_330509
-- Upstream: lefttosolve statements/mo-330509.lean (declaration OMA.S_mo_330509.main)
-- Credit: @TataSatyaPratheek
-- Idea: handshake lemma: the degree sum n equals twice the number of edges.
open OMA.S_mo_330509 in
theorem OMA.solution : type_of% @OMA.S_mo_330509.main := by
  intro n G h
  classical
  unfold edgeCount
  unfold vertexDegree at h
  rw [← G.sum_degrees_eq_twice_card_edges]
  simp [h]
