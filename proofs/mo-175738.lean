import OMAStatements.S_mo_175738
-- Upstream: lefttosolve statements/mo-175738.lean (declaration OMA.S_mo_175738.main)
-- Credit: @TataSatyaPratheek
-- Idea: (2,0) = 2.(1,0), so f(2,0) = 2.f(1,0) lies in 2G = {0,(2,0)}, and f(2,0) /= 0 by injectivity (finite check).
theorem OMA.solution : type_of% @OMA.S_mo_175738.main := by
  intro f
  have h : ((2 : ZMod 4), (0 : ZMod 2)) = (2 : ℕ) • ((1 : ZMod 4), (0 : ZMod 2)) := by decide
  have hne : f ((2 : ZMod 4), (0 : ZMod 2)) ≠ 0 := by
    intro h0
    have h1 := f.injective (h0.trans (map_zero f).symm)
    exact absurd h1 (by decide)
  rw [h, map_nsmul] at hne ⊢
  generalize f ((1 : ZMod 4), (0 : ZMod 2)) = y at hne ⊢
  revert y
  decide
