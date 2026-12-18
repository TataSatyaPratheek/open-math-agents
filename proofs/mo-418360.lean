import OMAStatements.S_mo_418360
-- Upstream: lefttosolve statements/mo-418360.lean (declaration OMA.S_mo_418360.main)
-- Credit: @TataSatyaPratheek
-- Idea: B₂ = -J/3, so tr(B₂²) = tr(J²)/9 and 5 tr B₄ = -tr(J²)/9 - tr D/2, i.e. tr B₄ = -(9 tr D + 2 tr(J²))/90;
-- the identity then pins q = tr(J²) = sharp R R x (direct linear algebra, no prior result used).
namespace OMA.Mo418360

open OMA.S_mo_418360

theorem trace_eq {n : ℕ} (R : Tensor n) (x : Fin n → ℝ)
    (D B₂ B₄ : Matrix (Fin n) (Fin n) ℝ)
    (h2 : ∀ i j, 3 * B₂ i j = -jacobi R x i j)
    (h4 : ∀ i j, 5 * B₄ i j = -(B₂ * B₂) i j - D i j / 2) :
    B₄.trace = -(9 * D.trace + 2 * sharp R R x) / 90 := by
  have key : 90 * B₄.trace = -(9 * D.trace + 2 * sharp R R x) := by
    simp only [Matrix.trace, Matrix.diag, sharp]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : 90 * B₄ i i = 18 * (5 * B₄ i i) := by ring
    rw [e1, h4 i i, Matrix.mul_apply]
    have e2 : 2 * ∑ j, jacobi R x i j * jacobi R x j i = 18 * ∑ j, B₂ i j * B₂ j i := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show jacobi R x i j = -(3 * B₂ i j) by linarith [h2 i j],
        show jacobi R x j i = -(3 * B₂ j i) by linarith [h2 j i]]; ring
    rw [e2]; ring
  linarith

end OMA.Mo418360

open OMA.S_mo_418360 in
theorem OMA.solution : type_of% @OMA.S_mo_418360.main := by
  intro n R x D B₂ B₄ h2 h4 q
  rw [OMA.Mo418360.trace_eq R x D B₂ B₄ h2 h4]
  constructor
  · intro h; linarith
  · intro h; rw [h]
