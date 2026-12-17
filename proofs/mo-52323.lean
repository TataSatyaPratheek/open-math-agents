import OMAStatements.S_mo_52323
-- Upstream: lefttosolve statements/mo-52323.lean (declaration OMA.S_mo_52323.main), statement PR #294583
-- Credit: @TataSatyaPratheek
open CartanMatrix in
theorem OMA.solution : type_of% @OMA.S_mo_52323.main :=
  ⟨B_one, C_one, ⟨Equiv.swap 0 1, by decide⟩, ⟨Equiv.swap 0 1, by decide⟩,
    fun ℓ => B_transpose ℓ⟩
