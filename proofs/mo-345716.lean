import OMAStatements.S_mo_345716
-- Upstream: lefttosolve statements/mo-345716.lean (declaration OMA.S_mo_345716.main)
-- Credit: @TataSatyaPratheek

/-!
Proof of the corrected statement of MathOverflow 345716 (question by Wenbo Sun).

The "no" direction is Fedor Petrov's argument from his comment on the question: `M` is
unchanged when the sign of one coordinate is flipped, but `L` changes by `2 aᵢ xᵢ`, so a zero
of `M` with `xᵢ ≠ 0` (where `aᵢ ≠ 0`) refutes `M ∣ L`. Such zeros exist outside the corner
case, because every element of `𝔽_p` is a sum of two squares (`ZMod.sq_add_sq`), and `-1` is
a square when `p ≢ 3 (mod 4)` (`ZMod.exists_sq_eq_neg_one_iff`). If `L` is a nonzero
constant, any zero of `M` refutes `M ∣ L`. In the corner case `d = 2`, `c = 0`,
`p ≡ 3 (mod 4)`, the only zero of `x₁² + x₂²` is the origin, so `L = x₁` works.
-/

open OMA.S_mo_345716 MvPolynomial

namespace OMA.P_mo_345716

theorem eval_quadratic {p d : ℕ} (c : ZMod p) (x : Fin d → ZMod p) :
    eval x (quadratic p d c) = ∑ i, x i ^ 2 - c := by
  simp [quadratic]

theorem eval_linear {p d : ℕ} (a : Fin d → ZMod p) (a₀ : ZMod p) (x : Fin d → ZMod p) :
    eval x (linear p d a a₀) = ∑ i, a i * x i + a₀ := by
  simp [linear]

theorem two_ne_zero_of_ne_two {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h')

/-- Fedor Petrov's sign flip: a zero of `M` with `xᵢ ≠ 0` and `aᵢ ≠ 0` refutes `M ∣ L`. -/
theorem sign_flip {p d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (c : ZMod p) (a : Fin d → ZMod p)
    (a₀ : ZMod p) (hdiv : Divides p d c a a₀) (i : Fin d) (hai : a i ≠ 0)
    (x : Fin d → ZMod p) (hx : ∑ j, x j ^ 2 - c = 0) (hxi : x i ≠ 0) : False := by
  let y : Fin d → ZMod p := fun j => if j = i then -x j else x j
  have hy2 : ∑ j, y j ^ 2 = ∑ j, x j ^ 2 :=
    Finset.sum_congr rfl fun j _ => by
      simp only [y]
      split_ifs <;> ring
  have h1 := hdiv x (by rw [eval_quadratic]; exact hx)
  have h2 := hdiv y (by rw [eval_quadratic, hy2]; exact hx)
  rw [eval_linear] at h1 h2
  have hterm : ∀ j, a j * x j - a j * y j = if j = i then 2 * a i * x i else 0 := by
    intro j
    simp only [y]
    split_ifs with h
    · subst h; ring
    · ring
  have hdiff : ∑ j, a j * x j - ∑ j, a j * y j = 2 * a i * x i := by
    rw [← Finset.sum_sub_distrib]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h0 : (2 : ZMod p) * a i * x i = 0 := by
    rw [← hdiff]
    linear_combination h1 - h2
  exact mul_ne_zero (mul_ne_zero (two_ne_zero_of_ne_two hp2) hai) hxi h0

/-- For `d ≥ 3` there is a zero of `M` with any prescribed coordinate nonzero. -/
theorem root_of_three_le {p d : ℕ} [Fact p.Prime] (hd : 3 ≤ d) (c : ZMod p) (i : Fin d) :
    ∃ x : Fin d → ZMod p, ∑ j, x j ^ 2 - c = 0 ∧ x i ≠ 0 := by
  have hcard : 1 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, k, hj, hk, hjk⟩ := Finset.one_lt_card_iff.1 hcard
  rw [Finset.mem_erase] at hj hk
  obtain ⟨u, v, huv⟩ := ZMod.sq_add_sq p (c - 1)
  refine ⟨fun m => if m = i then 1 else if m = j then u else if m = k then v else 0, ?_,
    by simp⟩
  have hsq : ∀ m : Fin d,
      (if m = i then (1 : ZMod p) else if m = j then u else if m = k then v else 0) ^ 2 =
        ((if m = i then 1 else 0) + (if m = j then u ^ 2 else 0)) +
          (if m = k then v ^ 2 else 0) := by
    intro m
    by_cases hmi : m = i
    · subst hmi
      simp [hj.1, hj.1.symm, hk.1, hk.1.symm]
    · by_cases hmj : m = j
      · subst hmj
        simp [hmi, hjk, hjk.symm]
      · by_cases hmk : m = k
        · subst hmk
          simp [hmi, hmj]
        · simp [hmi, hmj, hmk]
  simp only [hsq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  linear_combination huv

/-- For `d = 2`, outside the corner case, there is a zero of `M` with any prescribed
coordinate nonzero. -/
theorem root_of_two {p : ℕ} [Fact p.Prime] (c : ZMod p) (h : ¬ (c = 0 ∧ p % 4 = 3))
    (i : Fin 2) : ∃ x : Fin 2 → ZMod p, ∑ j, x j ^ 2 - c = 0 ∧ x i ≠ 0 := by
  by_cases hc : c = 0
  · have h4 : p % 4 ≠ 3 := fun h4 => h ⟨hc, h4⟩
    obtain ⟨s, hs⟩ := ZMod.exists_sq_eq_neg_one_iff.2 h4
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    refine ⟨![1, s], ?_, ?_⟩
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hc]
      linear_combination -hs
    · fin_cases i <;> simp [hs0]
  · obtain ⟨u, v, huv⟩ := ZMod.sq_add_sq p c
    have huv0 : u ≠ 0 ∨ v ≠ 0 := by
      by_contra hh
      push_neg at hh
      apply hc
      rw [← huv, hh.1, hh.2]
      ring
    have r1 : ∑ j, (![u, v] : Fin 2 → ZMod p) j ^ 2 - c = 0 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination huv
    have r2 : ∑ j, (![v, u] : Fin 2 → ZMod p) j ^ 2 - c = 0 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination huv
    fin_cases i
    · by_cases hu : u = 0
      · exact ⟨![v, u], r2, by simpa [hu] using huv0⟩
      · exact ⟨![u, v], r1, by simpa using hu⟩
    · by_cases hv : v = 0
      · exact ⟨![v, u], r2, by simpa [hv] using huv0⟩
      · exact ⟨![u, v], r1, by simpa using hv⟩

end OMA.P_mo_345716

open OMA.P_mo_345716 in
theorem OMA.solution : type_of% @OMA.S_mo_345716.main := by
  intro p d c hp hp2 hd
  haveI := Fact.mk hp
  constructor
  · rintro ⟨a, a₀, hL, hdiv⟩
    by_contra hne
    have hroot : ∀ i : Fin d, ∃ x : Fin d → ZMod p, ∑ j, x j ^ 2 - c = 0 ∧ x i ≠ 0 := by
      intro i
      rcases Nat.lt_or_ge d 3 with h3 | h3
      · obtain rfl : d = 2 := by omega
        exact root_of_two c (fun h => hne ⟨rfl, h⟩) i
      · exact root_of_three_le h3 c i
    by_cases ha : ∃ i, a i ≠ 0
    · obtain ⟨i, hai⟩ := ha
      obtain ⟨x, hx, hxi⟩ := hroot i
      exact sign_flip hp2 c a a₀ hdiv i hai x hx hxi
    · push_neg at ha
      have ha₀ : a₀ ≠ 0 := by
        rintro rfl
        apply hL
        simp [linear, ha]
      obtain ⟨x, hx, -⟩ := hroot ⟨0, by omega⟩
      have hLx := hdiv x (by rw [eval_quadratic]; exact hx)
      rw [eval_linear] at hLx
      simp [ha] at hLx
      exact ha₀ hLx
  · rintro ⟨rfl, rfl, h4⟩
    refine ⟨![1, 0], 0, ?_, ?_⟩
    · intro h0
      have h1 := congrArg (eval ![(1 : ZMod p), 0]) h0
      simp [linear, Fin.sum_univ_two] at h1
    · intro x hx
      rw [eval_quadratic, Fin.sum_univ_two] at hx
      rw [eval_linear, Fin.sum_univ_two]
      have hx0 : x 0 = 0 := by
        by_contra h0
        exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq h0
          (show x 0 ^ 2 = -(x 1) ^ 2 by linear_combination hx) h4
      simp [hx0]
