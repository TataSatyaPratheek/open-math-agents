import OMAStatements.S_mo_200816
import Mathlib.NumberTheory.Padics.PadicNumbers
-- Upstream: lefttosolve statements/mo-200816.lean (declaration OMA.S_mo_200816.main)
-- Credit: @TataSatyaPratheek
-- Counterexample in two variables over ℚ_2: f = 1/(1 - x₀) on the unit polydisc is algebraic, and
-- every boundary point (1, m), m ∈ ℕ, is a pole (h = 1 - x₀, g = 1), so the pole set is infinite.

namespace OMA.Mo200816
open Metric

noncomputable def u : (Fin 2 → ℚ_[2]) →L[ℚ_[2]] ℚ_[2] := ContinuousLinearMap.proj 0

noncomputable def f : (Fin 2 → ℚ_[2]) → ℚ_[2] := fun x => Ring.inverse (1 - x 0)

noncomputable def hh : (Fin 2 → ℚ_[2]) → ℚ_[2] := fun x => 1 - u x

lemma u_apply (x : Fin 2 → ℚ_[2]) : u x = x 0 := rfl

lemma u_enorm_le : ‖u‖ₑ ≤ 1 := by
  have h : ‖u‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro x
    rw [u_apply, one_mul]
    exact norm_le_pi_norm x 0
  have h' : ‖u‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe]; simpa using h
  rw [enorm_eq_nnnorm]
  exact ENNReal.coe_le_one_iff.mpr h'

lemma f_series : ∃ p : FormalMultilinearSeries ℚ_[2] (Fin 2 → ℚ_[2]) ℚ_[2],
    HasFPowerSeriesOnBall f p 0 (ENNReal.ofReal 1) := by
  have h1 := hasFPowerSeriesOnBall_inverse_one_sub ℚ_[2] ℚ_[2]
  have h2 : HasFPowerSeriesOnBall (fun x : ℚ_[2] => Ring.inverse (1 - x))
      (formalMultilinearSeries_geometric ℚ_[2] ℚ_[2]) (u 0) 1 := by
    rw [map_zero]; exact h1
  have h3 := h2.compContinuousLinearMap
  have hle : (1 : ENNReal) ≤ 1 / ‖u‖ₑ := by
    rw [one_div]
    exact ENNReal.one_le_inv.mpr u_enorm_le
  have h4 := h3.mono one_pos hle
  rw [ENNReal.ofReal_one]
  exact ⟨_, h4⟩

lemma ne_one_of_mem_ball {x : Fin 2 → ℚ_[2]} (hx : x ∈ ball (0 : Fin 2 → ℚ_[2]) 1) :
    1 - x 0 ≠ 0 := by
  intro h
  have h0 : x 0 = 1 := by rw [sub_eq_zero] at h; exact h.symm
  rw [mem_ball, dist_zero_right] at hx
  have := norm_le_pi_norm x 0
  rw [h0, norm_one] at this
  linarith

lemma hh_mul_f {x : Fin 2 → ℚ_[2]} (hx : x ∈ ball (0 : Fin 2 → ℚ_[2]) 1) :
    hh x * f x = 1 := by
  simp only [hh, f, u_apply, Ring.inverse_eq_inv']
  exact mul_inv_cancel₀ (ne_one_of_mem_ball hx)

noncomputable def z (m : ℕ) : Fin 2 → ℚ_[2] := ![1, (m : ℚ_[2])]

lemma z_injective : Function.Injective z := by
  intro a b h
  have := congrFun h 1
  simpa [z] using this

lemma z_dist (m : ℕ) : dist (z m) 0 = 1 := by
  rw [dist_zero_right]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_
    intro i
    fin_cases i
    · simp [z]
    · simpa [z] using Padic.norm_int_le_one (p := 2) (m : ℤ)
  · have := norm_le_pi_norm (z m) 0
    simpa [z] using this

lemma z_mem (m : ℕ) : z m ∈ OMA.S_mo_200816.boundaryPoles f (0 : Fin 2 → ℚ_[2]) 1 := by
  refine ⟨z_dist m, ⊤, fun _ => 1, hh, ENNReal.ofReal_lt_top,
    ⟨_, hasFPowerSeriesOnBall_const⟩,
    ⟨_, (hasFPowerSeriesOnBall_const (c := (1 : ℚ_[2]))).sub (u.hasFPowerSeriesOnBall 0)⟩,
    ⟨0, mem_ball_self one_pos, by simp [hh, u_apply]⟩,
    fun x hx => hh_mul_f hx, by simp [hh, u_apply, z], one_ne_zero⟩

end OMA.Mo200816

open OMA.S_mo_200816 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_200816.main) := by
  intro H
  obtain ⟨p, hp⟩ := OMA.Mo200816.f_series
  have hP : ∃ P : MvPolynomial (Option (Fin 2)) ℚ_[2], P ≠ 0 ∧
      ∀ x ∈ Metric.ball (0 : Fin 2 → ℚ_[2]) 1,
        MvPolynomial.eval (fun i => i.elim (OMA.Mo200816.f x) x) P = 0 := by
    refine ⟨(1 - MvPolynomial.X (some 0)) * MvPolynomial.X none - 1, ?_, ?_⟩
    · intro h0
      have := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ_[2]))) h0
      simp at this
    · intro x hx
      have := OMA.Mo200816.hh_mul_f hx
      simp only [OMA.Mo200816.hh, OMA.Mo200816.u_apply] at this
      simp [this]
  have hfin := H ℚ_[2] 2 0 1 one_pos OMA.Mo200816.f p hp hP
  exact (Set.infinite_of_injective_forall_mem OMA.Mo200816.z_injective OMA.Mo200816.z_mem) hfin
