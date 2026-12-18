import OMAStatements.S_mse_100293
-- Upstream: lefttosolve statements/mse-100293.lean (declaration OMA.S_mse_100293.main)
-- Credit: @TataSatyaPratheek
-- Idea: pointwise check is linear (omega); the translate is unique since q = (x div 3n, y div 2n) (Int.ediv_emod_unique).
open OMA.S_mse_100293 in
theorem OMA.solution : type_of% @OMA.S_mse_100293.main := by
  intro n hn
  refine ⟨fun x y => by unfold inRectangle inL; omega, fun x y => ?_⟩
  have h3 : (0 : ℤ) < 3 * n := by omega
  have h2 : (0 : ℤ) < 2 * n := by omega
  refine ⟨(x / (3 * n), y / (2 * n)), ?_, ?_⟩
  · unfold inRectangle
    have a1 := Int.emod_nonneg x h3.ne'
    have a2 := Int.emod_lt_of_pos x h3
    have b1 := Int.emod_nonneg y h2.ne'
    have b2 := Int.emod_lt_of_pos y h2
    have e1 := Int.emod_add_mul_ediv x (3 * n)
    have e2 := Int.emod_add_mul_ediv y (2 * n)
    simp only
    generalize x / (3 * n) = a at *
    generalize y / (2 * n) = b at *
    generalize x % (3 * n) = c at *
    generalize y % (2 * n) = d at *
    generalize 3 * n * a = A at *
    generalize 2 * n * b = B at *
    omega
  · rintro ⟨a, b⟩ ⟨h1, h1', h2', h2''⟩
    simp only at h1 h1' h2' h2''
    have ea := ((Int.ediv_emod_unique (a := x) (r := x - 3 * n * a) (q := a) h3).2 ⟨by ring, h1, h1'⟩).1
    have eb := ((Int.ediv_emod_unique (a := y) (r := y - 2 * n * b) (q := b) h2).2 ⟨by ring, h2', h2''⟩).1
    rw [ea, eb]
