import OMAStatements.S_mo_486019
import Mathlib
-- Upstream: lefttosolve statements/mo-486019.lean (declaration OMA.S_mo_486019.main)
-- Credit: @TataSatyaPratheek

/-!
Disproof of the corrected statement of MathOverflow 486019, following the counterexample in
Matt F.'s answer on the question page:
`f = x²(x² - 4)² + y²` (degree 6) and `g = y(y - 1 - x)(y - 1 + x)(y - 3 - x)(y - 3 + x)`
(degree 5, nonzero), with `V(f) = {(-2, 0), (0, 0), (2, 0)} ⊆ V(g)`.

If `V(f) = V(g) ∩ V(h)`, then `h` has no zero on `V(g) \ V(f)`. For `a ∈ {-2, 0, 2}` the
polygonal path in `V(g)` that goes from `(a - ε, 0)` round the "trapezoid" of `g` above `a`
back to `(a + ε, 0)` avoids `V(f)`, so by the intermediate value theorem `h(a - ε, 0)` and
`h(a + ε, 0)` have the same sign. Hence `x ↦ h(x, 0)` has a zero of even order, so at least a
double zero, at each of `-2, 0, 2`. It is not identically zero (`h(1, 0) ≠ 0`), so its degree is
at least `6 = deg f`, and `deg h ≥ 6`, contradicting `deg h < deg f`.
-/

open OMA.S_mo_486019 MvPolynomial

namespace OMA.P_mo_486019

/-- `f = x²(x² - 4)² + y²`. -/
noncomputable def F : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 * (X 0 ^ 2 - C 4) ^ 2 + X 1 ^ 2

/-- `g = y(y - 1 - x)(y - 1 + x)(y - 3 - x)(y - 3 + x)`. -/
noncomputable def G : MvPolynomial (Fin 2) ℝ :=
  X 1 * (X 1 - C 1 - X 0) * (X 1 - C 1 + X 0) * (X 1 - C 3 - X 0) * (X 1 - C 3 + X 0)

/-- `f` as a real function. -/
def ff (x y : ℝ) : ℝ := x ^ 2 * (x ^ 2 - 4) ^ 2 + y ^ 2

/-- `g` as a real function. -/
def gg (x y : ℝ) : ℝ := y * (y - 1 - x) * (y - 1 + x) * (y - 3 - x) * (y - 3 + x)

theorem eval_F (x y : ℝ) : eval ![x, y] F = ff x y := by
  simp [F, ff]

theorem eval_G (x y : ℝ) : eval ![x, y] G = gg x y := by
  simp [G, gg]

theorem ff_ne_of_y {x y : ℝ} (hy : 0 < y) : ff x y ≠ 0 := by
  unfold ff
  have h1 : 0 < y ^ 2 := by positivity
  have h2 : 0 ≤ x ^ 2 * (x ^ 2 - 4) ^ 2 := by positivity
  linarith

theorem ff_ne_of_x {x y : ℝ} (h0 : x ≠ 0) (h2 : x ≠ 2) (h2' : x ≠ -2) : ff x y ≠ 0 := by
  unfold ff
  have hx : 0 < x ^ 2 := by positivity
  have hx4 : x ^ 2 - 4 ≠ 0 := by
    intro h
    have : (x - 2) * (x + 2) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h | h
    · exact h2 (by linarith)
    · exact h2' (by linarith)
  have h3 : 0 < (x ^ 2 - 4) ^ 2 := by positivity
  have h4 : 0 ≤ y ^ 2 := by positivity
  have := mul_pos hx h3
  linarith

/-- The restriction `x ↦ p(x, 0)` as a one-variable polynomial. -/
noncomputable def restr (p : MvPolynomial (Fin 2) ℝ) : Polynomial ℝ :=
  Polynomial.map (eval (fun _ : Fin 1 => (0 : ℝ))) (finSuccEquiv ℝ 1 p)

theorem eval_restr (p : MvPolynomial (Fin 2) ℝ) (x : ℝ) :
    (restr p).eval x = eval ![x, 0] p := by
  have hv : (Fin.cons x (fun _ : Fin 1 => (0 : ℝ)) : Fin 2 → ℝ) = ![x, 0] := by
    funext i
    fin_cases i <;> rfl
  rw [restr, ← eval_eq_eval_mv_eval', hv]

theorem natDegree_restr_le (p : MvPolynomial (Fin 2) ℝ) :
    (restr p).natDegree ≤ p.totalDegree :=
  Polynomial.natDegree_map_le.trans
    ((natDegree_finSuccEquiv p).le.trans (degreeOf_le_totalDegree p 0))

theorem le_totalDegree_F : 6 ≤ F.totalDegree := by
  have hr : restr F = Polynomial.X ^ 2 * (Polynomial.X ^ 2 - Polynomial.C 4) ^ 2 := by
    apply Polynomial.funext
    intro x
    rw [eval_restr, eval_F]
    simp [ff]
  have h6 : (restr F).natDegree = 6 := by
    rw [hr]
    compute_degree!
  rw [← h6]
  exact natDegree_restr_le F

theorem td_X (i : Fin 2) : (X i : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
  (totalDegree_X i).le

theorem td_C (c : ℝ) : (C c : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 0 :=
  (totalDegree_C c).le

theorem td_add {a b : MvPolynomial (Fin 2) ℝ} {k : ℕ} (ha : a.totalDegree ≤ k)
    (hb : b.totalDegree ≤ k) : (a + b).totalDegree ≤ k :=
  (totalDegree_add a b).trans (max_le ha hb)

theorem td_sub {a b : MvPolynomial (Fin 2) ℝ} {k : ℕ} (ha : a.totalDegree ≤ k)
    (hb : b.totalDegree ≤ k) : (a - b).totalDegree ≤ k :=
  (totalDegree_sub a b).trans (max_le ha hb)

theorem td_mul {a b : MvPolynomial (Fin 2) ℝ} {m n : ℕ} (ha : a.totalDegree ≤ m)
    (hb : b.totalDegree ≤ n) : (a * b).totalDegree ≤ m + n :=
  (totalDegree_mul a b).trans (add_le_add ha hb)

theorem td_pow {a : MvPolynomial (Fin 2) ℝ} {m : ℕ} (ha : a.totalDegree ≤ m) (n : ℕ) :
    (a ^ n).totalDegree ≤ n * m :=
  (totalDegree_pow a n).trans (Nat.mul_le_mul_left n ha)

theorem totalDegree_F_le : F.totalDegree ≤ 6 := by
  have h1 : (X 0 ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := td_pow (td_X 0) 2
  have h2 : (X 0 ^ 2 - C 4 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 :=
    td_sub h1 ((td_C 4).trans (by norm_num))
  have h3 := td_mul h1 (td_pow h2 2)
  have h4 : (X 1 ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 6 :=
    (td_pow (td_X 1) 2).trans (by norm_num)
  exact td_add h3 h4

theorem td_lin (c : ℝ) :
    (X 1 - C c - X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 ∧
      (X 1 - C c + X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
  have h : (X 1 - C c : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    td_sub (td_X 1) ((td_C c).trans zero_le_one)
  exact ⟨td_sub h (td_X 0), td_add h (td_X 0)⟩

theorem totalDegree_G_le : G.totalDegree ≤ 5 := by
  unfold G
  exact td_mul (td_mul (td_mul (td_mul (td_X 1) (td_lin 1).1) (td_lin 1).2) (td_lin 3).1)
    (td_lin 3).2

/-- Same strict sign at the two ends of a segment on which `h` does not vanish. -/
theorem seg_sign (h : MvPolynomial (Fin 2) ℝ) (x0 y0 x1 y1 : ℝ)
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      eval ![x0 + t * (x1 - x0), y0 + t * (y1 - y0)] h ≠ 0) :
    0 < eval ![x0, y0] h * eval ![x1, y1] h := by
  let φ : ℝ → ℝ := fun t => eval ![x0 + t * (x1 - x0), y0 + t * (y1 - y0)] h
  have hφc : Continuous φ := by
    have hv : Continuous fun t : ℝ =>
        (![x0 + t * (x1 - x0), y0 + t * (y1 - y0)] : Fin 2 → ℝ) := by
      fun_prop
    exact (MvPolynomial.continuous_eval (p := h)).comp hv
  have h0 : φ 0 = eval ![x0, y0] h := by simp [φ]
  have h1 : φ 1 = eval ![x1, y1] h := by simp [φ]
  by_contra hneg
  push_neg at hneg
  have hmem : (0 : ℝ) ∈ Set.uIcc (φ 0) (φ 1) := by
    rw [h0, h1, Set.mem_uIcc]
    rcases lt_trichotomy (eval ![x0, y0] h) 0 with ha | ha | ha
    · left
      refine ⟨ha.le, ?_⟩
      by_contra hb
      push_neg at hb
      have := mul_pos_of_neg_of_neg ha hb
      linarith
    · exfalso
      apply hne 0 ⟨le_refl _, zero_le_one⟩
      simpa using ha
    · right
      refine ⟨?_, ha.le⟩
      by_contra hb
      push_neg at hb
      have := mul_pos ha hb
      linarith
  obtain ⟨t, ht, htz⟩ := intermediate_value_uIcc hφc.continuousOn hmem
  rw [Set.uIcc_of_le zero_le_one] at ht
  exact hne t ht htz

theorem sign_trans {a b c : ℝ} (hab : 0 < a * b) (hbc : 0 < b * c) : 0 < a * c := by
  have hb : b ≠ 0 := by rintro rfl; simp at hab
  have hb2 : 0 < b * b := mul_self_pos.2 hb
  by_contra hac
  push_neg at hac
  have h1 := mul_pos hab hbc
  have h2 : a * b * (b * c) = a * c * (b * b) := by ring
  have h3 := mul_le_mul_of_nonneg_right hac hb2.le
  rw [h2] at h1
  linarith

/-- A root at which a real polynomial does not change sign has multiplicity at least two. -/
theorem sq_dvd_of_no_sign_change (P : Polynomial ℝ) (a : ℝ) (ha : P.eval a = 0)
    (hs : ∀ ε : ℝ, 0 < ε → ε < 1 → 0 < P.eval (a - ε) * P.eval (a + ε)) :
    (Polynomial.X - Polynomial.C a) ^ 2 ∣ P := by
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.2 ha
  by_cases hQa : Q.eval a = 0
  · obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.2 hQa
    exact ⟨R, by rw [hQ, hR]; ring⟩
  · exfalso
    have hcont : Continuous fun x => Q.eval x * Q.eval a :=
      Q.continuous.mul continuous_const
    have hpos : 0 < Q.eval a * Q.eval a := mul_self_pos.2 hQa
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.eventually_nhds_iff.1 (hcont.continuousAt.eventually (lt_mem_nhds hpos))
    set ε : ℝ := min (δ / 2) (1 / 2) with hε
    have hε0 : 0 < ε := lt_min (half_pos hδ) (by norm_num)
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hεδ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hm : 0 < Q.eval (a - ε) * Q.eval a := hball (by
      rw [Real.dist_eq, show a - ε - a = -ε by ring, abs_neg, abs_of_pos hε0]
      exact hεδ)
    have hp : 0 < Q.eval (a + ε) * Q.eval a := hball (by
      rw [Real.dist_eq, show a + ε - a = ε by ring, abs_of_pos hε0]
      exact hεδ)
    have h4 : 0 < Q.eval (a - ε) * Q.eval (a + ε) :=
      sign_trans hm (by rw [mul_comm] at hp ⊢; linarith [hp, mul_comm (Q.eval a) (Q.eval (a + ε))])
    have h3 := hs ε hε0 hε1
    rw [hQ] at h3
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at h3
    have h5 : (a - ε - a) * Q.eval (a - ε) * ((a + ε - a) * Q.eval (a + ε)) =
        -(ε * ε) * (Q.eval (a - ε) * Q.eval (a + ε)) := by ring
    rw [h5] at h3
    have h6 := mul_pos (mul_pos hε0 hε0) h4
    linarith

end OMA.P_mo_486019

open OMA.P_mo_486019 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486019.main) := by
  intro hmain
  have hG0 : G ≠ 0 := by
    intro h
    have := congrArg (eval ![(0 : ℝ), 2]) h
    rw [eval_G] at this
    norm_num [gg] at this
  have hsub : zeroSet F ⊆ zeroSet G := by
    intro v hv
    have hv' : v = ![v 0, v 1] := by
      funext i
      fin_cases i <;> rfl
    simp only [zeroSet, Set.mem_setOf_eq] at hv ⊢
    rw [hv', eval_F] at hv
    rw [hv', eval_G]
    unfold ff at hv
    unfold gg
    have h2 : v 1 ^ 2 = 0 := by
      nlinarith [sq_nonneg (v 0 * (v 0 ^ 2 - 4)), sq_nonneg (v 1)]
    have hv1 : v 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h2
    rw [hv1]
    ring
  obtain ⟨h, hdeg, hset⟩ :=
    hmain F G hG0 (by have := totalDegree_G_le; have := le_totalDegree_F; omega) hsub
  -- `h` does not vanish on `V(g) \ V(f)`
  have key : ∀ x y : ℝ, gg x y = 0 → ff x y ≠ 0 → eval ![x, y] h ≠ 0 := by
    intro x y hg hf hh
    have hmem : ![x, y] ∈ zeroSet G ∩ zeroSet h := by
      refine ⟨?_, hh⟩
      show eval ![x, y] G = 0
      rw [eval_G]
      exact hg
    rw [← hset] at hmem
    apply hf
    have : eval ![x, y] F = 0 := hmem
    rwa [eval_F] at this
  -- `h` vanishes on `V(f)`
  have hzero : ∀ x : ℝ, ff x 0 = 0 → eval ![x, 0] h = 0 := by
    intro x hx
    have hmem : ![x, (0 : ℝ)] ∈ zeroSet F := by
      show eval ![x, 0] F = 0
      rw [eval_F]
      exact hx
    rw [hset] at hmem
    exact hmem.2
  -- a segment inside `V(g) \ V(f)`
  have seg : ∀ x0 y0 x1 y1 : ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, gg (x0 + t * (x1 - x0)) (y0 + t * (y1 - y0)) = 0) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ff (x0 + t * (x1 - x0)) (y0 + t * (y1 - y0)) ≠ 0) →
      0 < eval ![x0, y0] h * eval ![x1, y1] h := by
    intro x0 y0 x1 y1 hg hf
    exact seg_sign h x0 y0 x1 y1 fun t ht => key _ _ (hg t ht) (hf t ht)
  -- the segments of the three paths
  have base : ∀ x0 x1 : ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, x0 + t * (x1 - x0) ≠ 0 ∧ x0 + t * (x1 - x0) ≠ 2 ∧
        x0 + t * (x1 - x0) ≠ -2) →
      0 < eval ![x0, 0] h * eval ![x1, 0] h := by
    intro x0 x1 hx
    refine seg x0 0 x1 0 (fun t _ => by unfold gg; ring) fun t ht => ?_
    obtain ⟨a, b, c⟩ := hx t ht
    exact ff_ne_of_x a b c
  have s1 : 0 < eval ![(-3 : ℝ), 0] h * eval ![(-1 : ℝ), 2] h := by
    refine seg (-3) 0 (-1) 2 (fun t _ => by unfold gg; ring) fun t ht => ?_
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0; norm_num [ff]
    · exact ff_ne_of_y (by linarith)
  have s2 : 0 < eval ![(-1 : ℝ), 2] h * eval ![(0 : ℝ), 1] h := by
    refine seg (-1) 2 0 1 (fun t _ => by unfold gg; ring) fun t ht => ?_
    exact ff_ne_of_y (by linarith [ht.2])
  have s3 : 0 < eval ![(0 : ℝ), 1] h * eval ![(-1 : ℝ), 0] h := by
    refine seg 0 1 (-1) 0 (fun t _ => by unfold gg; ring) fun t ht => ?_
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · subst h1; norm_num [ff]
    · exact ff_ne_of_y (by linarith)
  have s4 : 0 < eval ![(-1 : ℝ), 0] h * eval ![(0 : ℝ), 1] h := by
    refine seg (-1) 0 0 1 (fun t _ => by unfold gg; ring) fun t ht => ?_
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0; norm_num [ff]
    · exact ff_ne_of_y (by linarith)
  have s5 : 0 < eval ![(0 : ℝ), 1] h * eval ![(1 : ℝ), 0] h := by
    refine seg 0 1 1 0 (fun t _ => by unfold gg; ring) fun t ht => ?_
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · subst h1; norm_num [ff]
    · exact ff_ne_of_y (by linarith)
  have s6 : 0 < eval ![(1 : ℝ), 0] h * eval ![(0 : ℝ), 1] h := by
    refine seg 1 0 0 1 (fun t _ => by unfold gg; ring) fun t ht => ?_
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0; norm_num [ff]
    · exact ff_ne_of_y (by linarith)
  have s7 : 0 < eval ![(0 : ℝ), 1] h * eval ![(1 : ℝ), 2] h := by
    refine seg 0 1 1 2 (fun t _ => by unfold gg; ring) fun t ht => ?_
    exact ff_ne_of_y (by linarith [ht.1])
  have s8 : 0 < eval ![(1 : ℝ), 2] h * eval ![(3 : ℝ), 0] h := by
    refine seg 1 2 3 0 (fun t _ => by unfold gg; ring) fun t ht => ?_
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · subst h1; norm_num [ff]
    · exact ff_ne_of_y (by linarith)
  -- no sign change of `x ↦ h(x, 0)` at `-2`, `0`, `2`
  have side : ∀ (u v x : ℝ), u ≤ x → x ≤ v →
      ((v < -2 ∨ (-2 < u ∧ v < 0) ∨ (0 < u ∧ v < 2) ∨ 2 < u)) →
      x ≠ 0 ∧ x ≠ 2 ∧ x ≠ -2 := by
    intro u v x hu hv hc
    rcases hc with hc | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | hc <;>
      exact ⟨by intro e; subst e; linarith, by intro e; subst e; linarith,
        by intro e; subst e; linarith⟩
  have between : ∀ x0 x1 t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
      min x0 x1 ≤ x0 + t * (x1 - x0) ∧ x0 + t * (x1 - x0) ≤ max x0 x1 := by
    intro x0 x1 t ht
    rcases le_total x0 x1 with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      constructor <;> nlinarith [ht.1, ht.2]
    · rw [min_eq_right hle, max_eq_left hle]
      constructor <;> nlinarith [ht.1, ht.2]
  have hP : ∀ x, (restr h).eval x = eval ![x, 0] h := eval_restr h
  have dvd_m2 : (Polynomial.X - Polynomial.C (-2 : ℝ)) ^ 2 ∣ restr h := by
    refine sq_dvd_of_no_sign_change _ _ (by rw [hP]; exact hzero _ (by norm_num [ff]))
      fun ε hε0 hε1 => ?_
    rw [hP, hP]
    have b1 : 0 < eval ![-2 - ε, 0] h * eval ![(-3 : ℝ), 0] h :=
      base _ _ fun t ht => by
        have := between (-2 - ε) (-3) t ht
        rw [min_eq_right (by linarith), max_eq_left (by linarith)] at this
        exact side (-3) (-2 - ε) _ this.1 this.2 (Or.inl (by linarith))
    have b2 : 0 < eval ![(-1 : ℝ), 0] h * eval ![-2 + ε, 0] h :=
      base _ _ fun t ht => by
        have := between (-1) (-2 + ε) t ht
        rw [min_eq_right (by linarith), max_eq_left (by linarith)] at this
        exact side (-2 + ε) (-1) _ this.1 this.2 (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
    exact sign_trans (sign_trans (sign_trans (sign_trans b1 s1) s2) s3) b2
  have dvd_0 : (Polynomial.X - Polynomial.C (0 : ℝ)) ^ 2 ∣ restr h := by
    refine sq_dvd_of_no_sign_change _ _ (by rw [hP]; exact hzero _ (by norm_num [ff]))
      fun ε hε0 hε1 => ?_
    rw [hP, hP]
    have b1 : 0 < eval ![0 - ε, 0] h * eval ![(-1 : ℝ), 0] h :=
      base _ _ fun t ht => by
        have := between (0 - ε) (-1) t ht
        rw [min_eq_right (by linarith), max_eq_left (by linarith)] at this
        exact side (-1) (0 - ε) _ this.1 this.2 (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
    have b2 : 0 < eval ![(1 : ℝ), 0] h * eval ![0 + ε, 0] h :=
      base _ _ fun t ht => by
        have := between 1 (0 + ε) t ht
        rw [min_eq_right (by linarith), max_eq_left (by linarith)] at this
        exact side (0 + ε) 1 _ this.1 this.2
          (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩)))
    exact sign_trans (sign_trans (sign_trans b1 s4) s5) b2
  have dvd_2 : (Polynomial.X - Polynomial.C (2 : ℝ)) ^ 2 ∣ restr h := by
    refine sq_dvd_of_no_sign_change _ _ (by rw [hP]; exact hzero _ (by norm_num [ff]))
      fun ε hε0 hε1 => ?_
    rw [hP, hP]
    have b1 : 0 < eval ![2 - ε, 0] h * eval ![(1 : ℝ), 0] h :=
      base _ _ fun t ht => by
        have := between (2 - ε) 1 t ht
        rw [min_eq_right (by linarith), max_eq_left (by linarith)] at this
        exact side 1 (2 - ε) _ this.1 this.2
          (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩)))
    have b2 : 0 < eval ![(3 : ℝ), 0] h * eval ![2 + ε, 0] h :=
      base _ _ fun t ht => by
        have := between 3 (2 + ε) t ht
        rw [min_eq_right (by linarith), max_eq_left (by linarith)] at this
        exact side (2 + ε) 3 _ this.1 this.2 (Or.inr (Or.inr (Or.inr (by linarith))))
    exact sign_trans (sign_trans (sign_trans (sign_trans b1 s6) s7) s8) b2
  -- the restriction is nonzero, so its degree is at least six
  have hP0 : restr h ≠ 0 := by
    intro h0
    have := hP 1
    rw [h0, Polynomial.eval_zero] at this
    exact key 1 0 (by unfold gg; ring) (by norm_num [ff]) this.symm
  have cop : ∀ a b : ℝ, a ≠ b →
      IsCoprime ((Polynomial.X - Polynomial.C a) ^ 2) ((Polynomial.X - Polynomial.C b) ^ 2) :=
    fun a b hab => (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hab).isUnit).pow
  have hD : (Polynomial.X - Polynomial.C (-2 : ℝ)) ^ 2 * (Polynomial.X - Polynomial.C (0 : ℝ)) ^ 2 *
      (Polynomial.X - Polynomial.C (2 : ℝ)) ^ 2 ∣ restr h := by
    refine IsCoprime.mul_dvd ?_ ((cop (-2) 0 (by norm_num)).mul_dvd dvd_m2 dvd_0) dvd_2
    exact IsCoprime.mul_left (cop (-2) 2 (by norm_num)) (cop 0 2 (by norm_num))
  have hdegD : ((Polynomial.X - Polynomial.C (-2 : ℝ)) ^ 2 *
      (Polynomial.X - Polynomial.C (0 : ℝ)) ^ 2 *
      (Polynomial.X - Polynomial.C (2 : ℝ)) ^ 2).natDegree = 6 := by
    compute_degree!
  have h6 := Polynomial.natDegree_le_of_dvd hD hP0
  have := natDegree_restr_le h
  have := totalDegree_F_le
  omega
