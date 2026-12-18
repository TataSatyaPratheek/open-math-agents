import OMAStatements.S_mo_107947
-- Upstream: lefttosolve statements/mo-107947.lean (declaration OMA.S_mo_107947.main)
-- Credit: @TataSatyaPratheek
-- Idea: the displayed terms stay ≥ 10C (no decay); for the corrected sum, 1/d+1/e+1/f < 1 forces α ≤ -1/42
-- (classical (2,3,7) bound, checked by cases), and 2^max ≤ 10^k ≤ 2^(4k) gives d+e+f+k ≤ 13k, so r = 10^(-1/546).
namespace OMA.Mo107947

open OMA.S_mo_107947

theorem key3 (a b c : ℝ)
    (ha : a = 1 ∨ a = 1/2 ∨ a = 1/3 ∨ a = 1/4 ∨ a = 1/5 ∨ a = 1/6 ∨ (0 < a ∧ a ≤ 1/7))
    (hb : b = 1 ∨ b = 1/2 ∨ b = 1/3 ∨ b = 1/4 ∨ b = 1/5 ∨ b = 1/6 ∨ (0 < b ∧ b ≤ 1/7))
    (hc : c = 1 ∨ c = 1/2 ∨ c = 1/3 ∨ c = 1/4 ∨ c = 1/5 ∨ c = 1/6 ∨ (0 < c ∧ c ≤ 1/7))
    (h : a + b + c < 1) : a + b + c ≤ 41/42 := by
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|⟨ha1, ha2⟩ <;>
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|⟨hb1, hb2⟩ <;>
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|⟨hc1, hc2⟩ <;>
  linarith

theorem recip_cases (d : ℕ) (hd : 0 < d) :
    (1 / (d : ℝ)) = 1 ∨ 1 / (d : ℝ) = 1/2 ∨ 1 / (d : ℝ) = 1/3 ∨ 1 / (d : ℝ) = 1/4 ∨
      1 / (d : ℝ) = 1/5 ∨ 1 / (d : ℝ) = 1/6 ∨ (0 < 1 / (d : ℝ) ∧ 1 / (d : ℝ) ≤ 1/7) := by
  rcases Nat.lt_or_ge d 7 with h | h
  · have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · right; right; right; right; right; right
    have h7 : (7 : ℝ) ≤ d := by exact_mod_cast h
    refine ⟨by positivity, ?_⟩
    exact one_div_le_one_div_of_le (by norm_num) h7

theorem alpha_le (d e f : ℕ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (h : alpha d e f < 0) :
    alpha d e f ≤ -1/42 := by
  unfold alpha at *
  have := key3 _ _ _ (recip_cases d hd) (recip_cases e he) (recip_cases f hf) (by linarith)
  linarith

theorem le_four_mul (d k : ℕ) (h : 2 ^ d ≤ 10 ^ k) : d ≤ 4 * k := by
  have h1 : 10 ^ k ≤ 2 ^ (4 * k) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) k
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (h.trans h1)

noncomputable def r : ℝ := (10 : ℝ) ^ (-(1 : ℝ) / 546)

theorem r_pos : 0 < r := by unfold r; positivity

theorem r_pow (n : ℕ) : r ^ n = (10 : ℝ) ^ (-(n : ℝ) / 546) := by
  unfold r
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1; ring

theorem bound (C : ℝ) (hC : 0 < C) (d e f k : ℕ) :
    estimate C d e f k ≤ C * r ^ (d + e + f + k) := by
  unfold estimate
  split_ifs with h
  · obtain ⟨hd, he, hf, hα, hk⟩ := h
    have ha := alpha_le d e f hd he hf hα
    have hd4 := le_four_mul d k ((Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)).trans hk)
    have he4 := le_four_mul e k ((Nat.pow_le_pow_right (by norm_num)
      ((le_max_left _ _).trans (le_max_right _ _))).trans hk)
    have hf4 := le_four_mul f k ((Nat.pow_le_pow_right (by norm_num)
      ((le_max_right _ _).trans (le_max_right _ _))).trans hk)
    rw [r_pow]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hn : ((d + e + f + k : ℕ) : ℝ) ≤ 13 * (k : ℝ) := by
      have : d + e + f + k ≤ 13 * k := by omega
      exact_mod_cast this
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : (k : ℝ) * alpha d e f ≤ (k : ℝ) * (-1/42) := mul_le_mul_of_nonneg_left ha hk0
    linarith
  · exact mul_nonneg hC.le (pow_nonneg r_pos.le _)

theorem nonneg (C : ℝ) (hC : 0 < C) (d e f k : ℕ) : 0 ≤ estimate C d e f k := by
  unfold estimate
  split_ifs
  · exact mul_nonneg hC.le (by positivity)
  · exact le_rfl

theorem geom : Summable (fun n : ℕ => r ^ n) :=
  summable_geometric_of_lt_one r_pos.le (by
    unfold r; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))

end OMA.Mo107947

open OMA.S_mo_107947 in
theorem OMA.solution : type_of% @OMA.S_mo_107947.main := by
  intro C hC
  refine ⟨?_, ⟨OMA.Mo107947.r, OMA.Mo107947.r_pos, ?_, OMA.Mo107947.bound C hC⟩, ?_⟩
  · intro hs
    have ht := hs.tendsto_atTop_zero
    have hge : ∀ n : ℕ, 10 * C ≤ 10 * C / (1 - (10 : ℝ) ^ alpha 4 4 (n + 3)) := by
      intro n
      have hneg : alpha 4 4 (n + 3) < 0 := by
        unfold alpha
        have : (3 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 3)
        have : 1 / ((n + 3 : ℕ) : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) this
        norm_num at this ⊢
        linarith
      have h1 : (10 : ℝ) ^ alpha 4 4 (n + 3) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hneg
      have h0 : 0 < (10 : ℝ) ^ alpha 4 4 (n + 3) := by positivity
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have hev : ∀ᶠ n in Filter.atTop, 10 * C / (1 - (10 : ℝ) ^ alpha 4 4 (n + 3)) ∈ Set.Ici (10 * C) :=
      Filter.Eventually.of_forall hge
    have := ge_of_tendsto ht hev
    have h' : 10 * C ≤ 0 := this
    linarith
  · unfold OMA.Mo107947.r; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  · have hg := OMA.Mo107947.geom
    have hr0 : ∀ n, 0 ≤ OMA.Mo107947.r ^ n := fun n => pow_nonneg OMA.Mo107947.r_pos.le n
    have s2 := hg.mul_of_nonneg hg (fun n => hr0 n) (fun n => hr0 n)
    have s3 := hg.mul_of_nonneg s2 (fun n => hr0 n) (fun q => mul_nonneg (hr0 _) (hr0 _))
    have s4 := hg.mul_of_nonneg s3 (fun n => hr0 n)
      (fun q => mul_nonneg (hr0 _) (mul_nonneg (hr0 _) (hr0 _)))
    have s5 := s4.mul_left C
    refine Summable.of_nonneg_of_le (fun p => OMA.Mo107947.nonneg C hC _ _ _ _) (fun p => ?_) s5
    refine (OMA.Mo107947.bound C hC _ _ _ _).trans (le_of_eq ?_)
    simp only [pow_add]
    ring
