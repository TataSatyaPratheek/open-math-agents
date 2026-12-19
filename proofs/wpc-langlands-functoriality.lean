import OMAStatements.S_wpc_langlands_functoriality
-- Upstream: lefttosolve statements/wpc-langlands-functoriality.lean (declaration OMA.S_wpc_langlands_functoriality.main)
-- Credit: @TataSatyaPratheek
-- Disproof: the abstract data `FunctorialityData` lets the type of automorphic representations of
-- `G(𝔸_F)` be empty while that of `H(𝔸_F)` is inhabited, so no transfer can exist (over `F = ℚ`).
namespace OMA.LanglandsSlip

/-- Functoriality data over `ℚ` with no automorphic representations of `G`. -/
def emptyData : OMA.S_wpc_langlands_functoriality.FunctorialityData ℚ where
  Place := Unit
  AutomorphicH := Unit
  AutomorphicG := Empty
  DualH := Unit
  DualG := Unit
  lHom := fun _ => ()
  unramifiedH := fun _ _ => True
  unramifiedG := fun _ _ => True
  satakeH := fun _ _ => ()
  satakeG := fun _ _ => ()

end OMA.LanglandsSlip

open OMA.S_wpc_langlands_functoriality in
theorem OMA.disproof : ¬ (type_of% @OMA.S_wpc_langlands_functoriality.main) := by
  intro h
  obtain ⟨Pi, _⟩ := @h ℚ _ _ OMA.LanglandsSlip.emptyData ()
  exact Pi.elim
