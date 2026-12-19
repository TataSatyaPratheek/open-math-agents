import OMAStatements.S_mo_287711
-- Upstream: lefttosolve statements/mo-287711.lean (declaration OMA.S_mo_287711.main)
-- Credit: @TataSatyaPratheek
-- Idea: Mathlib isSeqClosed_iff_isClosed, mem_closure_iff_seq_limit and the instances FrechetUrysohn -> Sequential, FirstCountable -> FrechetUrysohn.
open OMA.S_mo_287711 in
theorem OMA.solution : type_of% @OMA.S_mo_287711.main := by
  intro X _
  refine ⟨fun s => isSeqClosed_iff_isClosed, fun s a => mem_closure_iff_seq_limit,
    fun s hs => hs.isClosed, fun s a ha => mem_closure_iff_seq_limit.mp ha⟩
