import OMAStatements.S_mo_234713
-- Upstream: lefttosolve statements/mo-234713.lean (declaration OMA.S_mo_234713.main)
-- Credit: @TataSatyaPratheek
-- card roots ≤ natDegree (Polynomial.card_roots'); a vanishing set sits inside roots.toFinset.

namespace OMA.PMo234713
end OMA.PMo234713

open OMA.S_mo_234713 in
theorem OMA.solution : type_of% @OMA.S_mo_234713.main := by
  intro K _ p
  refine ⟨Polynomial.card_roots' p, fun s hs hp => ?_⟩
  classical
  have hsub : s ⊆ p.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hs x hx
  exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p))
