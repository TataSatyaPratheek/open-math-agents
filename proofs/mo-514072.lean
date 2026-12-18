import OMAStatements.S_mo_514072
-- Upstream: lefttosolve statements/mo-514072.lean (declaration OMA.S_mo_514072.main)
-- Credit: @TataSatyaPratheek
-- Idea: transitivity of the different for ℤ_p ⊆ ℤ_p ⊆ ℤ_p gives D = D², and D ≠ 0 in a Dedekind domain, so D = ⊤;
-- every finite factor is then 1, and the remaining identity is Mathlib's riemannZeta_one_sub with cos = sin shift.
namespace OMA.Mo514072

theorem diff_top (p : ℕ) [Fact p.Prime] : differentIdeal ℤ_[p] ℤ_[p] = ⊤ := by
  letI : Algebra (FractionRing ℤ_[p]) (FractionRing ℤ_[p]) :=
    FractionRing.liftAlgebra ℤ_[p] (FractionRing ℤ_[p])
  haveI hfin := Module.Finite.of_isLocalization ℤ_[p] ℤ_[p] (Rₚ := FractionRing ℤ_[p])
      (Sₚ := FractionRing ℤ_[p]) (nonZeroDivisors ℤ_[p])
  haveI : Algebra.IsIntegral (FractionRing ℤ_[p]) (FractionRing ℤ_[p]) :=
    Algebra.IsIntegral.of_finite _ _
  haveI : Algebra.IsSeparable (FractionRing ℤ_[p]) (FractionRing ℤ_[p]) :=
    Algebra.IsSeparable.of_integral (FractionRing ℤ_[p]) (FractionRing ℤ_[p])
  have h := differentIdeal_eq_differentIdeal_mul_differentIdeal (A := ℤ_[p]) (B := ℤ_[p]) ℤ_[p]
  rw [Algebra.algebraMap_self, Ideal.map_id] at h
  have hne : differentIdeal ℤ_[p] ℤ_[p] ≠ ⊥ := differentIdeal_ne_bot
  have h1 : differentIdeal ℤ_[p] ℤ_[p] * 1 = differentIdeal ℤ_[p] ℤ_[p] * differentIdeal ℤ_[p] ℤ_[p] := by
    rw [mul_one]; exact h
  have := mul_left_cancel₀ hne h1
  rw [← this, Ideal.one_eq_top]

end OMA.Mo514072

open OMA.S_mo_514072 in
theorem OMA.solution : type_of% @OMA.S_mo_514072.main := by
  refine ⟨fun p _ => OMA.Mo514072.diff_top p, ?_, ?_⟩
  · intro s
    have hf : finiteFactor s = fun _ => 1 := by
      funext q
      have : Fact (Nat.Prime q.val) := ⟨q.property⟩
      simp [finiteFactor, OMA.Mo514072.diff_top q.val, Submodule.cardQuot_top]
    rw [hf]
    exact hasProd_one
  · intro s hs hs1
    have hf : finiteFactor s = fun _ => 1 := by
      funext q
      have : Fact (Nat.Prime q.val) := ⟨q.property⟩
      simp [finiteFactor, OMA.Mo514072.diff_top q.val, Submodule.cardQuot_top]
    have hz := riemannZeta_one_sub hs hs1
    have key : riemannZeta (1 - s) = (2 : ℂ) ^ (1 - s) * (Real.pi : ℂ) ^ (-s) *
        Complex.cos (Real.pi * s / 2) * Complex.Gamma s * riemannZeta s := by
      have e2 : (2 : ℂ) * (Real.pi : ℂ) = ((2 : ℝ) : ℂ) * (Real.pi : ℂ) := by push_cast; ring
      rw [hz, e2, Complex.mul_cpow_ofReal_nonneg (by norm_num) Real.pi_pos.le]
      push_cast
      rw [Complex.cpow_sub _ _ (two_ne_zero), Complex.cpow_one, Complex.cpow_neg]
      have h2 : (2 : ℂ) ^ s ≠ 0 := by simp
      field_simp
    simp only [hf, tprod_one, mul_one]
    exact ⟨key, key⟩
