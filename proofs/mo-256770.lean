import OMAStatements.S_mo_256770
-- Problem: Dyadic Calderón–Zygmund decomposition via a stopping time (https://mathoverflow.net/questions/256770)
-- Upstream: lefttosolve statements/mo-256770.lean (declaration OMA.S_mo_256770.main), statement PR #288585
-- Credit: @TataSatyaPratheek
namespace OMA.P_mo_256770
open OMA.S_mo_256770
open Finset

variable {N : ℕ}

theorem mem_cyl {k : ℕ} {ω ω' : Fin N → Bool} :
    ω' ∈ cylinder k ω ↔ ∀ i : Fin N, i.val < k → ω' i = ω i := by
  simp [cylinder]

theorem self_mem_cyl (k : ℕ) (ω : Fin N → Bool) : ω ∈ cylinder k ω :=
  mem_cyl.2 fun _ _ => rfl

theorem cyl_card_pos (k : ℕ) (ω : Fin N → Bool) : (0 : ℝ) < ((cylinder k ω).card : ℝ) := by
  exact_mod_cast Finset.card_pos.2 ⟨ω, self_mem_cyl k ω⟩

theorem cyl_symm {k : ℕ} {ω ω' : Fin N → Bool} (h : ω' ∈ cylinder k ω) : ω ∈ cylinder k ω' :=
  mem_cyl.2 fun i hi => (mem_cyl.1 h i hi).symm

theorem cyl_eq {j k : ℕ} {ω ω' : Fin N → Bool} (h : ω' ∈ cylinder k ω) (hj : j ≤ k) :
    cylinder j ω' = cylinder j ω := by
  ext x
  rw [mem_cyl, mem_cyl]
  constructor
  · intro hx i hi; exact (hx i hi).trans (mem_cyl.1 h i (by omega))
  · intro hx i hi; exact (hx i hi).trans (mem_cyl.1 h i (by omega)).symm

theorem condExp_congr (h' : (Fin N → Bool) → ℝ) {j k : ℕ} {ω ω' : Fin N → Bool}
    (h : ω' ∈ cylinder k ω) (hj : j ≤ k) : condExp h' j ω' = condExp h' j ω := by
  unfold condExp; rw [cyl_eq h hj]

theorem cyl_zero (ω : Fin N → Bool) : cylinder 0 ω = univ := by
  ext x; simp [cylinder]

theorem cyl_top {k : ℕ} (hk : N ≤ k) (ω : Fin N → Bool) : cylinder k ω = {ω} := by
  ext x
  rw [mem_cyl, mem_singleton]
  constructor
  · intro h; funext i; exact h i (by omega)
  · rintro rfl _ _; rfl

theorem condExp_zero (h : (Fin N → Bool) → ℝ) (ω : Fin N → Bool) :
    condExp h 0 ω = expectation h := by
  unfold condExp expectation; rw [cyl_zero, card_univ]

theorem condExp_top (h : (Fin N → Bool) → ℝ) {k : ℕ} (hk : N ≤ k) (ω : Fin N → Bool) :
    condExp h k ω = h ω := by
  unfold condExp; rw [cyl_top hk]; simp

theorem abs_condExp_le (h : (Fin N → Bool) → ℝ) (k : ℕ) (ω : Fin N → Bool) :
    |condExp h k ω| ≤ condExp (fun x => |h x|) k ω := by
  unfold condExp
  rw [abs_div, abs_of_pos (cyl_card_pos k ω)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (cyl_card_pos k ω).le

theorem cyl_succ_subset {k : ℕ} (ω : Fin N → Bool) : cylinder (k+1) ω ⊆ cylinder k ω := by
  intro x hx; rw [mem_cyl] at hx ⊢; intro i hi; exact hx i (by omega)

theorem bool_key : ∀ a b : Bool, a ≠ b → (!a) = b := by decide

theorem card_cyl_le {k : ℕ} (hk : k < N) (ω : Fin N → Bool) :
    (cylinder k ω).card ≤ 2 * (cylinder (k+1) ω).card := by
  classical
  let i : Fin N := ⟨k, hk⟩
  have hiv : i.val = k := rfl
  let φ : (Fin N → Bool) → (Fin N → Bool) := fun x => Function.update x i (!x i)
  have hsub : cylinder k ω ⊆ cylinder (k+1) ω ∪ (cylinder (k+1) ω).image φ := by
    intro x hx
    rw [mem_cyl] at hx
    rw [mem_union, mem_image]
    by_cases hxi : x i = ω i
    · left
      rw [mem_cyl]
      intro j hj
      by_cases hjk : j.val < k
      · exact hx j hjk
      · have : j = i := Fin.ext (by omega)
        rw [this]; exact hxi
    · right
      refine ⟨φ x, ?_, ?_⟩
      · rw [mem_cyl]
        intro j hj
        by_cases hji : j = i
        · rw [hji]
          simp only [φ, Function.update_self]
          exact bool_key _ _ hxi
        · simp only [φ]
          rw [Function.update_of_ne hji]
          have : j.val ≠ k := fun h => hji (Fin.ext (by omega))
          exact hx j (by omega)
      · funext j
        by_cases hji : j = i
        · rw [hji]; simp [φ]
        · simp only [φ]
          rw [Function.update_of_ne hji, Function.update_of_ne hji]
  calc (cylinder k ω).card ≤ (cylinder (k+1) ω ∪ (cylinder (k+1) ω).image φ).card :=
        card_le_card hsub
    _ ≤ (cylinder (k+1) ω).card + ((cylinder (k+1) ω).image φ).card := card_union_le _ _
    _ ≤ (cylinder (k+1) ω).card + (cylinder (k+1) ω).card :=
        Nat.add_le_add_left card_image_le _
    _ = 2 * (cylinder (k+1) ω).card := by ring

theorem condExp_succ_le (f : (Fin N → Bool) → ℝ) {k : ℕ} (hk : k < N) (ω : Fin N → Bool) :
    condExp (fun x => |f x|) (k+1) ω ≤ 2 * condExp (fun x => |f x|) k ω := by
  unfold condExp
  have c0 := cyl_card_pos k ω
  have c1 := cyl_card_pos (k+1) ω
  have hc : ((cylinder k ω).card : ℝ) ≤ 2 * ((cylinder (k+1) ω).card : ℝ) := by
    exact_mod_cast card_cyl_le hk ω
  have hS : ∑ x ∈ cylinder (k+1) ω, |f x| ≤ ∑ x ∈ cylinder k ω, |f x| :=
    sum_le_sum_of_subset_of_nonneg (cyl_succ_subset ω) (fun _ _ _ => abs_nonneg _)
  have hS0 : 0 ≤ ∑ x ∈ cylinder k ω, |f x| := sum_nonneg (fun _ _ => abs_nonneg _)
  rw [div_le_iff₀ c1]
  calc ∑ x ∈ cylinder (k+1) ω, |f x| ≤ ∑ x ∈ cylinder k ω, |f x| := hS
    _ = (∑ x ∈ cylinder k ω, |f x|) / (cylinder k ω).card * (cylinder k ω).card :=
        (div_mul_cancel₀ _ c0.ne').symm
    _ ≤ (∑ x ∈ cylinder k ω, |f x|) / (cylinder k ω).card * (2 * (cylinder (k+1) ω).card) :=
        mul_le_mul_of_nonneg_left hc (div_nonneg hS0 c0.le)
    _ = 2 * ((∑ x ∈ cylinder k ω, |f x|) / (cylinder k ω).card) * (cylinder (k+1) ω).card := by
        ring

section
variable (f : (Fin N → Bool) → ℝ) (lam : ℝ)

theorem tau_spec {ω : Fin N → Bool} (h : stoppingTime f lam ω ≤ N) :
    lam < condExp (fun x => |f x|) (stoppingTime f lam ω) ω := by
  unfold stoppingTime at h ⊢
  split_ifs at h ⊢ with hex
  · exact (Nat.find_spec hex).2
  · omega

theorem tau_min {ω : Fin N → Bool} {j : ℕ} (hj : j < stoppingTime f lam ω) (hjN : j ≤ N) :
    condExp (fun x => |f x|) j ω ≤ lam := by
  unfold stoppingTime at hj
  split_ifs at hj with hex
  · have := Nat.find_min hex hj
    exact not_lt.1 fun h => this ⟨hjN, h⟩
  · exact not_lt.1 fun h => hex ⟨j, hjN, h⟩

theorem tau_le_of {ω : Fin N → Bool} {k : ℕ} (hk : k ≤ N)
    (hp : lam < condExp (fun x => |f x|) k ω) : stoppingTime f lam ω ≤ k := by
  unfold stoppingTime
  split_ifs with hex
  · exact Nat.find_min' hex ⟨hk, hp⟩
  · exact absurd ⟨k, hk, hp⟩ hex

theorem tau_pos (hE : expectation (fun x => |f x|) ≤ lam) (ω : Fin N → Bool)
    (h : stoppingTime f lam ω ≤ N) : 1 ≤ stoppingTime f lam ω := by
  by_contra h0
  have h0' : stoppingTime f lam ω = 0 := by omega
  have := tau_spec f lam h
  rw [h0', condExp_zero] at this
  linarith

theorem tau_const {ω ω' : Fin N → Bool} (hB : stoppingTime f lam ω ≤ N)
    (h : ω' ∈ cylinder (stoppingTime f lam ω) ω) :
    stoppingTime f lam ω' = stoppingTime f lam ω := by
  apply le_antisymm
  · apply tau_le_of f lam hB
    rw [condExp_congr _ h le_rfl]
    exact tau_spec f lam hB
  · by_contra hlt
    rw [not_le] at hlt
    have h1 : stoppingTime f lam ω' ≤ N := by omega
    have h2 := tau_spec f lam h1
    rw [condExp_congr _ h hlt.le] at h2
    have h3 := tau_min f lam hlt h1
    linarith

theorem good_of_not_mem {ω : Fin N → Bool} (h : ¬ stoppingTime f lam ω ≤ N) :
    goodPart f lam ω = f ω := by
  unfold goodPart
  rw [min_eq_right (by omega), condExp_top f le_rfl]

theorem good_of_mem {ω : Fin N → Bool} (h : stoppingTime f lam ω ≤ N) :
    goodPart f lam ω = condExp f (stoppingTime f lam ω) ω := by
  unfold goodPart; rw [min_eq_left h]

theorem rel {x y : Fin N → Bool} (hx : stoppingTime f lam x ≤ N)
    (hy : y ∈ cylinder (stoppingTime f lam x) x) :
    stoppingTime f lam y ≤ N ∧ x ∈ cylinder (stoppingTime f lam y) y := by
  rw [tau_const f lam hx hy]; exact ⟨hx, cyl_symm hy⟩

theorem double_count (h : (Fin N → Bool) → ℝ) :
    ∑ ω ∈ univ.filter (fun ω => stoppingTime f lam ω ≤ N), condExp h (stoppingTime f lam ω) ω
      = ∑ ω ∈ univ.filter (fun ω => stoppingTime f lam ω ≤ N), h ω := by
  have memB : ∀ ω, ω ∈ univ.filter (fun ω => stoppingTime f lam ω ≤ N) ↔
      stoppingTime f lam ω ≤ N := fun ω => by simp
  calc ∑ x ∈ univ.filter (fun ω => stoppingTime f lam ω ≤ N), condExp h (stoppingTime f lam x) x
      = ∑ x ∈ univ.filter (fun ω => stoppingTime f lam ω ≤ N),
          ∑ y ∈ cylinder (stoppingTime f lam x) x,
          h y / ((cylinder (stoppingTime f lam y) y).card : ℝ) := by
        apply sum_congr rfl
        intro x hx
        unfold condExp
        rw [sum_div]
        apply sum_congr rfl
        intro y hy
        rw [tau_const f lam ((memB x).1 hx) hy, cyl_eq hy le_rfl]
    _ = ∑ y ∈ univ.filter (fun ω => stoppingTime f lam ω ≤ N),
          ∑ x ∈ cylinder (stoppingTime f lam y) y,
          h y / ((cylinder (stoppingTime f lam y) y).card : ℝ) := by
        apply sum_comm'
        intro x y
        constructor
        · rintro ⟨hx, hy⟩
          obtain ⟨h1, h2⟩ := rel f lam ((memB x).1 hx) hy
          exact ⟨h2, (memB y).2 h1⟩
        · rintro ⟨hx, hy⟩
          obtain ⟨h1, h2⟩ := rel f lam ((memB y).1 hy) hx
          exact ⟨(memB x).2 h1, h2⟩
    _ = ∑ y ∈ univ.filter (fun ω => stoppingTime f lam ω ≤ N), h y := by
        apply sum_congr rfl
        intro y _
        rw [sum_const, nsmul_eq_mul]
        exact mul_div_cancel₀ _ (cyl_card_pos _ _).ne'

theorem main' (hlam : 0 < lam) (hE : expectation (fun ω => |f ω|) ≤ lam) :
    (∀ ω, f ω = goodPart f lam ω + badPart f lam ω) ∧
    (∀ ω, |goodPart f lam ω| ≤ 2 * lam) ∧
    (∀ ω, ω ∉ univ.filter (fun ω => stoppingTime f lam ω ≤ N) → badPart f lam ω = 0) ∧
    lam * (((univ.filter (fun ω => stoppingTime f lam ω ≤ N)).card : ℝ) /
      (Fintype.card (Fin N → Bool) : ℝ)) ≤ expectation (fun ω => |f ω|) ∧
    (∀ ω ∈ univ.filter (fun ω => stoppingTime f lam ω ≤ N),
      condExp (badPart f lam) (stoppingTime f lam ω) ω = 0) ∧
    expectation (fun ω => |goodPart f lam ω|) ≤ expectation (fun ω => |f ω|) ∧
    expectation (fun ω => |badPart f lam ω|) ≤ 2 * expectation (fun ω => |f ω|) := by
  have memB : ∀ ω, ω ∈ univ.filter (fun ω => stoppingTime f lam ω ≤ N) ↔
      stoppingTime f lam ω ≤ N := fun ω => by simp
  have hcard : (0 : ℝ) ≤ (Fintype.card (Fin N → Bool) : ℝ) := Nat.cast_nonneg _
  -- E|g| ≤ E|f| at the level of sums
  have hg_sum : ∑ ω, |goodPart f lam ω| ≤ ∑ ω, |f ω| := by
    have e1 : ∑ ω ∈ univ.filter (fun ω => stoppingTime f lam ω ≤ N), |goodPart f lam ω|
        + ∑ ω ∈ univ.filter (fun ω => ¬ stoppingTime f lam ω ≤ N), |goodPart f lam ω|
        = ∑ ω, |goodPart f lam ω| := sum_filter_add_sum_filter_not _ _ _
    have e2 : ∑ ω ∈ univ.filter (fun ω => stoppingTime f lam ω ≤ N), |f ω|
        + ∑ ω ∈ univ.filter (fun ω => ¬ stoppingTime f lam ω ≤ N), |f ω|
        = ∑ ω, |f ω| := sum_filter_add_sum_filter_not _ _ _
    have hB : ∑ ω ∈ univ.filter (fun ω => stoppingTime f lam ω ≤ N), |goodPart f lam ω|
        ≤ ∑ ω ∈ univ.filter (fun ω => stoppingTime f lam ω ≤ N), |f ω| := by
      calc ∑ ω ∈ univ.filter (fun ω => stoppingTime f lam ω ≤ N), |goodPart f lam ω|
          ≤ ∑ ω ∈ univ.filter (fun ω => stoppingTime f lam ω ≤ N),
              condExp (fun x => |f x|) (stoppingTime f lam ω) ω := by
            apply sum_le_sum
            intro ω hω
            rw [good_of_mem f lam ((memB ω).1 hω)]
            exact abs_condExp_le f _ ω
        _ = _ := double_count f lam _
    have hBc : ∑ ω ∈ univ.filter (fun ω => ¬ stoppingTime f lam ω ≤ N), |goodPart f lam ω|
        = ∑ ω ∈ univ.filter (fun ω => ¬ stoppingTime f lam ω ≤ N), |f ω| := by
      apply sum_congr rfl
      intro ω hω
      rw [good_of_not_mem f lam (mem_filter.1 hω).2]
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω; unfold badPart; ring
  · intro ω
    by_cases hB : stoppingTime f lam ω ≤ N
    · rw [good_of_mem f lam hB]
      obtain ⟨m, hm⟩ : ∃ m, stoppingTime f lam ω = m + 1 :=
        ⟨stoppingTime f lam ω - 1, by have := tau_pos f lam hE ω hB; omega⟩
      have hmN : m < N := by omega
      have hmin := tau_min f lam (ω := ω) (j := m) (by omega) (by omega)
      calc |condExp f (stoppingTime f lam ω) ω|
          ≤ condExp (fun x => |f x|) (stoppingTime f lam ω) ω := abs_condExp_le f _ ω
        _ = condExp (fun x => |f x|) (m+1) ω := by rw [hm]
        _ ≤ 2 * condExp (fun x => |f x|) m ω := condExp_succ_le f hmN ω
        _ ≤ 2 * lam := by linarith
    · rw [good_of_not_mem f lam hB]
      have h1 := tau_min f lam (ω := ω) (j := N) (by omega) le_rfl
      have h2 : |f ω| ≤ lam := by rw [condExp_top _ le_rfl] at h1; exact h1
      linarith
  · intro ω hω
    have hB : ¬ stoppingTime f lam ω ≤ N := fun h => hω ((memB ω).2 h)
    unfold badPart; rw [good_of_not_mem f lam hB]; ring
  · have key : lam * ((univ.filter (fun ω => stoppingTime f lam ω ≤ N)).card : ℝ)
        ≤ ∑ ω, |f ω| := by
      calc lam * ((univ.filter (fun ω => stoppingTime f lam ω ≤ N)).card : ℝ)
          = ∑ ω ∈ univ.filter (fun ω => stoppingTime f lam ω ≤ N), lam := by
            rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ ω ∈ univ.filter (fun ω => stoppingTime f lam ω ≤ N),
              condExp (fun x => |f x|) (stoppingTime f lam ω) ω := by
            apply sum_le_sum; intro ω hω; exact (tau_spec f lam ((memB ω).1 hω)).le
        _ = ∑ ω ∈ univ.filter (fun ω => stoppingTime f lam ω ≤ N), |f ω| :=
            double_count f lam _
        _ ≤ ∑ ω, |f ω| :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
    unfold expectation
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right key hcard
  · intro ω hω
    have hB := (memB ω).1 hω
    have hg : ∀ y ∈ cylinder (stoppingTime f lam ω) ω,
        goodPart f lam y = condExp f (stoppingTime f lam ω) ω := by
      intro y hy
      rw [good_of_mem f lam (rel f lam hB hy).1, tau_const f lam hB hy,
        condExp_congr f hy le_rfl]
    have hsum : ∑ y ∈ cylinder (stoppingTime f lam ω) ω, badPart f lam y = 0 := by
      unfold badPart
      rw [sum_sub_distrib, sum_congr rfl hg, sum_const, nsmul_eq_mul]
      unfold condExp
      rw [mul_div_cancel₀ _ (cyl_card_pos _ _).ne', sub_self]
    unfold condExp
    rw [hsum, zero_div]
  · unfold expectation
    exact div_le_div_of_nonneg_right hg_sum hcard
  · have hb_sum : ∑ ω, |badPart f lam ω| ≤ 2 * ∑ ω, |f ω| := by
      calc ∑ ω, |badPart f lam ω| ≤ ∑ ω, (|f ω| + |goodPart f lam ω|) := by
            apply sum_le_sum; intro ω _; unfold badPart
            exact abs_sub_le_iff.2 ⟨by linarith [le_abs_self (f ω), neg_abs_le (goodPart f lam ω)],
              by linarith [neg_abs_le (f ω), le_abs_self (goodPart f lam ω)]⟩
        _ = ∑ ω, |f ω| + ∑ ω, |goodPart f lam ω| := sum_add_distrib
        _ ≤ 2 * ∑ ω, |f ω| := by linarith
    unfold expectation
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hb_sum hcard

end

end OMA.P_mo_256770
theorem OMA.solution : type_of% @OMA.S_mo_256770.main :=
  fun _ f lam hlam hE => OMA.P_mo_256770.main' f lam hlam hE
