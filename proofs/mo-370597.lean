import OMAStatements.S_mo_370597
-- Upstream: lefttosolve statements/mo-370597.lean (declaration OMA.S_mo_370597.main)
-- Credit: @TataSatyaPratheek
-- Transfer-matrix powers count iterates; pigeonhole on the N configurations makes every surviving
-- orbit eventually periodic, so survival for N steps is survival forever and a first return is ≤ N.

namespace OMA.Mo370597
open OMA.S_mo_370597

section generic
variable {α : Type} [Fintype α] [DecidableEq α]

lemma transfer_pow {β : Type} [Fintype β] [DecidableEq β] (f : β → β) (k : ℕ) (x y : β) :
    (transfer f ^ k) x y = if f^[k] x = y then 1 else 0 := by
  induction k generalizing y with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Function.iterate_zero, id]
    all_goals (split_ifs <;> simp_all)
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single (f^[k] x)]
    · rw [ih, if_pos rfl, one_mul, Function.iterate_succ_apply']
      simp only [transfer, Matrix.of_apply]
      all_goals (split_ifs <;> simp_all)
    · intro b _ hb
      simp [ih, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h

variable (G : Option α → Option α) (hG : G none = none)
include hG

lemma iter_none (m : ℕ) : G^[m] none = none := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, hG]

lemma iter_mono {x : Option α} {m m' : ℕ} (h : G^[m] x = none) (hm : m ≤ m') :
    G^[m'] x = none := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm, Function.iterate_add_apply, h, iter_none G hG]

/-- Pigeonhole: if the orbit survives `card α` steps, it repeats at two times `i < j ≤ card α`. -/
lemma repeat_of_live {s : α} (hl : G^[Fintype.card α] (some s) ≠ none) :
    ∃ i j, i < j ∧ j ≤ Fintype.card α ∧ G^[i] (some s) = G^[j] (some s) := by
  have hall : ∀ i, i ≤ Fintype.card α → G^[i] (some s) ≠ none :=
    fun i hi h => hl (iter_mono G hG h hi)
  let φ : Fin (Fintype.card α + 1) → α := fun i => (G^[i.val] (some s)).getD s
  have hφ : ∀ i : Fin (Fintype.card α + 1), G^[i.val] (some s) = some (φ i) := by
    intro i
    have := hall i.val (Nat.lt_succ_iff.mp i.isLt)
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp this
    simp [φ, ha]
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt φ (by simp)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact ⟨i.val, j.val, h, Nat.lt_succ_iff.mp j.isLt, by rw [hφ, hφ, he]⟩
  · exact ⟨j.val, i.val, h, Nat.lt_succ_iff.mp i.isLt, by rw [hφ, hφ, he]⟩

omit hG in
lemma periodic {x : Option α} {i j : ℕ} (hij : i < j) (he : G^[i] x = G^[j] x) :
    ∀ m, i ≤ m → G^[m] x = G^[i + (m - i) % (j - i)] x := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hmj : m < j
    · rw [Nat.mod_eq_of_lt (by omega)]
      congr 1; omega
    · have hd : m = (m - (j - i)) + (j - i) := by omega
      have h1 : G^[m] x = G^[m - (j - i)] x := by
        have e : G^[m - (j - i) + (j - i)] x = G^[m - (j - i)] x := by
          rw [show m - (j - i) + (j - i) = (m - (j - i) - i) + j by omega,
            Function.iterate_add_apply, ← he, ← Function.iterate_add_apply]
          congr 1; omega
        rw [← e, ← hd]
      rw [h1, ih (m - (j - i)) (by omega) (by omega)]
      congr 2
      rw [show m - i = (m - (j - i) - i) + (j - i) by omega, Nat.add_mod_right]

lemma survive_of_live {s : α} (hl : G^[Fintype.card α] (some s) ≠ none) :
    ∀ m, G^[m] (some s) ≠ none := by
  obtain ⟨i, j, hij, hj, he⟩ := repeat_of_live G hG hl
  have hall : ∀ i, i ≤ Fintype.card α → G^[i] (some s) ≠ none :=
    fun i hi h => hl (iter_mono G hG h hi)
  intro m
  by_cases hm : i ≤ m
  · rw [periodic G hij he m hm]
    apply hall
    have := Nat.mod_lt (m - i) (show 0 < j - i by omega)
    omega
  · exact hall m (by omega)

variable (R : α → α → Bool) (hR : ∀ s, R s s = true)

/-- `ret s r`: the orbit of `s` is at a configuration returned to `s` at time `r`. -/
def ret (s : α) (r : ℕ) : Prop := ∃ t, G^[r] (some s) = some t ∧ R s t = true

include hR in
lemma first_return_le {s : α} (hl : G^[Fintype.card α] (some s) ≠ none) {r : ℕ} (hr : 0 < r)
    (hret : ret G R s r) : ∃ r', 0 < r' ∧ r' ≤ Fintype.card α ∧ ret G R s r' := by
  by_cases hrN : r ≤ Fintype.card α
  · exact ⟨r, hr, hrN, hret⟩
  obtain ⟨i, j, hij, hj, he⟩ := repeat_of_live G hG hl
  have hmod := Nat.mod_lt (r - i) (show 0 < j - i by omega)
  by_cases h0 : i + (r - i) % (j - i) = 0
  · refine ⟨j, by omega, hj, s, ?_, hR s⟩
    have : i = 0 := by omega
    rw [← he, this]; rfl
  · refine ⟨i + (r - i) % (j - i), by omega, by omega, ?_⟩
    obtain ⟨t, ht, hR'⟩ := hret
    exact ⟨t, by rw [← periodic G hij he r (by omega), ht], hR'⟩

/-- The stopped step. -/
def stp (s : α) (x : Option α) : Option α := (G x).filter fun t => !(R s t)

lemma stp_dich {s : α} (hs : ∀ m, G^[m] (some s) ≠ none) (k : ℕ) :
    ((stp G R s)^[k] (some s) = none ∧ ∃ r, 0 < r ∧ r ≤ k ∧ ret G R s r) ∨
    ((stp G R s)^[k] (some s) = G^[k] (some s) ∧ ∀ r, 0 < r → r ≤ k → ¬ ret G R s r) := by
  induction k with
  | zero => right; exact ⟨rfl, fun r h1 h2 => by omega⟩
  | succ k ih =>
    rcases ih with ⟨h1, r, hr0, hrk, hr⟩ | ⟨h1, h2⟩
    · left
      refine ⟨?_, r, hr0, by omega, hr⟩
      rw [Function.iterate_succ_apply', h1]
      simp [stp, hG]
    · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp (hs (k + 1))
      have hstep : (stp G R s)^[k + 1] (some s) = (G^[k + 1] (some s)).filter fun t => !(R s t) := by
        rw [Function.iterate_succ_apply', h1, stp, ← Function.iterate_succ_apply' G]
      by_cases hRt : R s t = true
      · left
        refine ⟨?_, k + 1, by omega, le_rfl, t, ht, hRt⟩
        rw [hstep, ht]; simp [hRt]
      · right
        refine ⟨?_, ?_⟩
        · rw [hstep, ht]; simp [hRt]
        · intro r hr0 hrk hret
          rcases Nat.lt_or_ge r (k + 1) with h | h
          · exact h2 r hr0 (by omega) hret
          · have : r = k + 1 := by omega
            subst this
            obtain ⟨t', ht', hR'⟩ := hret
            rw [ht] at ht'
            cases ht'
            exact hRt hR'

lemma stp_ne_none_iff {s : α} (hs : ∀ m, G^[m] (some s) ≠ none) (k : ℕ) :
    (stp G R s)^[k] (some s) ≠ none ↔ ∀ r, 0 < r → r ≤ k → ¬ ret G R s r := by
  rcases stp_dich G hG R hs k with ⟨h1, r, hr0, hrk, hr⟩ | ⟨h1, h2⟩
  · constructor
    · intro h; exact absurd h1 h
    · intro h; exact absurd hr (h r hr0 hrk)
  · constructor
    · intro _; exact h2
    · intro _; rw [h1]; exact hs k

include hR in
lemma generic (k : ℕ) :
    (Finset.univ.filter fun s : α => (transfer G ^ Fintype.card α) (some s) none = 0).sup
      (fun s => (Finset.range (Fintype.card α + 1)).sup fun k' =>
        if (transfer (stp G R s) ^ k') (some s) none = 0 then k' + 1 else 0)
      ≤ min k (Fintype.card α) ↔
    ∀ s : α, (∀ m : ℕ, G^[m] (some s) ≠ none) →
      ∃ r : ℕ, 0 < r ∧ r ≤ k ∧ ∃ t, G^[r] (some s) = some t ∧ R s t = true := by
  simp only [Finset.sup_le_iff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
    transfer_pow]
  constructor
  · intro H s hs
    by_contra hno
    push Not at hno
    have hl : G^[Fintype.card α] (some s) ≠ none := hs _
    have hl' : (if G^[Fintype.card α] (some s) = none then 1 else 0) = 0 := by simp [hl]
    have := H s hl' (min k (Fintype.card α)) (by omega)
    have hne : (stp G R s)^[min k (Fintype.card α)] (some s) ≠ none := by
      rw [stp_ne_none_iff G hG R hs]
      intro r hr0 hrk ⟨t, ht, hRt⟩
      exact absurd hRt (by
        have := hno r hr0 (le_trans hrk (min_le_left _ _)) t ht
        simp [this])
    simp [hne] at this
    omega
  · intro H s hl k' hk'
    have hl2 : G^[Fintype.card α] (some s) ≠ none := by
      intro h; simp [h] at hl
    have hs := survive_of_live G hG hl2
    obtain ⟨r, hr0, hrk, t, ht, hRt⟩ := H s hs
    obtain ⟨r', hr'0, hr'N, hr'⟩ := first_return_le G hG R hR hl2 hr0 ⟨t, ht, hRt⟩
    by_cases hz : (stp G R s)^[k'] (some s) = none
    · simp [hz]
    · have hnr := (stp_ne_none_iff G hG R hs k').mp hz
      have h1 : k' < r := by
        by_contra hc; exact hnr r hr0 (by omega) ⟨t, ht, hRt⟩
      have h2 : k' < r' := by
        by_contra hc; exact hnr r' hr'0 (by omega) hr'
      simp only [hz, if_false]
      simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_false_eq_true, if_true]
      omega

end generic

end OMA.Mo370597

open OMA.S_mo_370597 in
theorem OMA.solution : type_of% @OMA.S_mo_370597.main := by
  intro a b n full k
  exact OMA.Mo370597.generic (step (a := a) (b := b) (n := n)) rfl (returned full)
    (fun s => by simp [returned]) k
