import OMAStatements.S_mo_413074
-- Problem: Non-commutative Fourier–Plancherel transform on finite Heisenberg groups (https://mathoverflow.net/questions/413074)
-- Upstream: lefttosolve statements/mo-413074.lean (declaration OMA.S_mo_413074.main), statement PR #294776
-- Credit: @TataSatyaPratheek
namespace OMA.P_mo_413074
open OMA.S_mo_413074

variable {p : ℕ} [Fact p.Prime]

lemma e_eq (k : ZMod p) : addChar k = ZMod.stdAddChar k := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, addChar]

lemma e_add (a b : ZMod p) : addChar (a + b) = addChar a * addChar b := by
  rw [e_eq, e_eq, e_eq, AddChar.map_add_eq_mul]

lemma e_zero : addChar (0 : ZMod p) = 1 := by
  rw [e_eq, AddChar.map_zero_eq_one]

lemma e_star (a : ZMod p) : star (addChar a) = addChar (-a) := by
  rw [e_eq, e_eq, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]
  rfl

lemma e_sum (c : ZMod p) :
    ∑ k : ZMod p, addChar (c * k) = if c = 0 then (p : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp [e_zero]
  · have h1 := ZMod.isPrimitive_stdAddChar p h
    have h2 := AddChar.sum_eq_zero_of_ne_one h1
    simpa [AddChar.mulShift_apply, e_eq] using h2

lemma conv_sum {M : Type*} [AddCommMonoid M] [Module ℂ M] (f g : Heis p → ℂ)
    (F : Heis p → M) :
    ∑ x, conv f g x • F x = ∑ u, ∑ v, (f u * g v) • F (hMul u v) := by
  simp only [conv, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [ite_smul]

lemma char1D_mul (a b : ZMod p) (u v : Heis p) :
    char1D a b (hMul u v) = char1D a b u * char1D a b v := by
  simp only [char1D, hMul]
  rw [← e_add]
  congr 1
  ring

theorem part1 (f g : Heis p → ℂ) (a b : ZMod p) :
    fourier1D (conv f g) a b = fourier1D f a b * fourier1D g a b := by
  have h := conv_sum f g (char1D a b)
  simp only [smul_eq_mul] at h
  simp only [fourier1D, h, Finset.sum_mul_sum, char1D_mul]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

lemma schrod_mul (l : ZMod p) (u v : Heis p) :
    schrod l u * schrod l v = schrod l (hMul u v) := by
  ext i k
  simp only [schrod, hMul, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.sum_eq_single (i + u.1)]
  · rw [if_pos rfl]
    split_ifs with h1 h2 h2
    · rw [← e_add]
      refine Eq.trans ?_ (if_pos h2).symm
      congr 1
      ring
    · exact (h2 (by rw [h1]; simp only [add_assoc])).elim
    · exact (h1 (by rw [h2]; simp only [add_assoc])).elim
    · rw [mul_zero]
      exact (if_neg h2).symm
  · intro j hj
    simp [hj]

theorem part2 (f g : Heis p → ℂ) (l : ZMod p) :
    fourierSchrod (conv f g) l = fourierSchrod f l * fourierSchrod g l := by
  simp only [fourierSchrod, conv_sum, Finset.sum_mul_sum, smul_mul_smul_comm, schrod_mul]


lemma conv_delta (u v x : Heis p) :
    conv (fun a => if a = u then (1:ℂ) else 0) (fun b => if b = v then (1:ℂ) else 0) x
      = if hMul u v = x then 1 else 0 := by
  unfold conv
  rw [Fintype.sum_eq_single u, Fintype.sum_eq_single v]
  · simp
  · intro b hb
    simp [hb]
  · intro a ha
    simp [ha]

theorem part4 (R : Type) [CommRing R] (Φ : (Heis p → ℂ) → R) (hΦ : Function.Injective Φ) :
    ¬ (∀ f g, Φ (conv f g) = Φ f * Φ g) := by
  intro h
  have hc := hΦ (show Φ (conv (fun a => if a = ((1, 0, 0) : Heis p) then (1:ℂ) else 0)
      (fun b => if b = ((0, 1, 0) : Heis p) then (1:ℂ) else 0)) =
      Φ (conv (fun b => if b = ((0, 1, 0) : Heis p) then (1:ℂ) else 0)
      (fun a => if a = ((1, 0, 0) : Heis p) then (1:ℂ) else 0)) by rw [h, h, mul_comm])
  have := congrFun hc ((1, 1, 1) : Heis p)
  rw [conv_delta, conv_delta] at this
  simp [hMul] at this

lemma swap4 {A B C D : Type*} (s : Finset A) (t : Finset B) (r : Finset C) (q : Finset D)
    (h : A → B → C → D → ℂ) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ r, ∑ d ∈ q, h a b c d =
      ∑ c ∈ r, ∑ d ∈ q, ∑ a ∈ s, ∑ b ∈ t, h a b c d := by
  calc _ = ∑ a ∈ s, ∑ c ∈ r, ∑ b ∈ t, ∑ d ∈ q, h a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a ∈ s, ∑ c ∈ r, ∑ d ∈ q, ∑ b ∈ t, h a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c ∈ r, ∑ a ∈ s, ∑ d ∈ q, ∑ b ∈ t, h a b c d := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_comm

lemma rhs1 (f g : Heis p → ℂ) :
    ∑ a : ZMod p, ∑ b : ZMod p, star (fourier1D f a b) * fourier1D g a b =
      ∑ u, ∑ v, star (f u) * g v *
        ∑ a : ZMod p, ∑ b : ZMod p, star (char1D a b u) * char1D a b v := by
  simp only [fourier1D, star_sum, star_mul', Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [swap4]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma rhs2 (f g : Heis p → ℂ) (s : Finset (ZMod p)) :
    ∑ l ∈ s, Matrix.trace ((fourierSchrod f l).conjTranspose * fourierSchrod g l) =
      ∑ u, ∑ v, star (f u) * g v *
        ∑ l ∈ s, Matrix.trace ((schrod l u).conjTranspose * schrod l v) := by
  simp only [fourierSchrod, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Finset.sum_mul_sum, smul_mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact Finset.sum_comm

lemma S1_eq (u v : Heis p) :
    ∑ a : ZMod p, ∑ b : ZMod p, star (char1D a b u) * char1D a b v =
      (if v.1 - u.1 = 0 then (p:ℂ) else 0) * (if v.2.1 - u.2.1 = 0 then (p:ℂ) else 0) := by
  have h : ∀ a b : ZMod p, star (char1D a b u) * char1D a b v =
      addChar ((v.1 - u.1) * a) * addChar ((v.2.1 - u.2.1) * b) := by
    intro a b
    simp only [char1D]
    rw [e_star, ← e_add, ← e_add]
    congr 1
    ring
  simp only [h, ← Finset.mul_sum, ← Finset.sum_mul, e_sum]

lemma T_eq (l : ZMod p) (u v : Heis p) :
    Matrix.trace ((schrod l u).conjTranspose * schrod l v) =
      if u.1 = v.1 then addChar (l * (v.2.2 - u.2.2)) *
        (if l * (v.2.1 - u.2.1) = 0 then (p:ℂ) else 0) else 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, schrod,
    Matrix.of_apply]
  rw [Finset.sum_comm]
  simp only [apply_ite (star : ℂ → ℂ), star_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, mul_ite, mul_zero, add_right_inj]
  by_cases h : u.1 = v.1
  · simp only [h, if_true]
    rw [show (if l * (v.2.1 - u.2.1) = 0 then addChar (l * (v.2.2 - u.2.2)) * (p:ℂ) else 0) =
        addChar (l * (v.2.2 - u.2.2)) * (if l * (v.2.1 - u.2.1) = 0 then (p:ℂ) else 0) by
          split_ifs <;> simp, ← e_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [e_star, ← e_add, ← e_add]
    congr 1
    ring
  · have h' : ¬ v.1 = u.1 := fun e => h e.symm
    simp [h, h']

lemma sum_filter_e (c : ZMod p) :
    ∑ l ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0), addChar (l * c) =
      (if c = 0 then (p:ℂ) else 0) - 1 := by
  rw [Finset.filter_ne', Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  simp_rw [mul_comm _ c]
  rw [e_sum, mul_zero, e_zero]

lemma kernel (u v : Heis p) :
    (1 / (p:ℂ) ^ 3) * ((if v.1 - u.1 = 0 then (p:ℂ) else 0) *
        (if v.2.1 - u.2.1 = 0 then (p:ℂ) else 0)) +
      (1 / (p:ℂ) ^ 2) * ∑ l ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        (if u.1 = v.1 then addChar (l * (v.2.2 - u.2.2)) *
          (if l * (v.2.1 - u.2.1) = 0 then (p:ℂ) else 0) else 0)
      = if u = v then 1 else 0 := by
  obtain ⟨x1, y1, z1⟩ := u
  obtain ⟨x2, y2, z2⟩ := v
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  dsimp only
  by_cases hx : x1 = x2
  · subst hx
    by_cases hy : y1 = y2
    · subst hy
      simp only [sub_self, mul_zero, if_true, ← Finset.sum_mul, sum_filter_e, sub_eq_zero]
      by_cases hz : z1 = z2
      · subst hz
        simp only [if_true]
        field_simp
        ring
      · simp only [Ne.symm hz, hz, if_false, Prod.mk.injEq, and_false, zero_sub]
        field_simp
        ring
    · have hs : ∀ l ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
          (if x1 = x1 then addChar (l * (z2 - z1)) *
            (if l * (y2 - y1) = 0 then (p:ℂ) else 0) else 0) = 0 := by
        intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        have : l * (y2 - y1) ≠ 0 := mul_ne_zero hl (sub_ne_zero.mpr (Ne.symm hy))
        simp [this]
      rw [Finset.sum_eq_zero hs]
      simp [sub_eq_zero, Ne.symm hy, hy]
  · simp [hx, sub_eq_zero, Ne.symm hx]

theorem part3 (f g : Heis p → ℂ) :
    ∑ x : Heis p, star (f x) * g x =
      (1 / (p : ℂ) ^ 3) * (∑ a : ZMod p, ∑ b : ZMod p,
        star (fourier1D f a b) * fourier1D g a b) +
      (1 / (p : ℂ) ^ 2) * (∑ l ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        Matrix.trace ((fourierSchrod f l).conjTranspose * fourierSchrod g l)) := by
  rw [rhs1, rhs2]
  simp only [S1_eq, T_eq]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Fintype.sum_eq_single u]
  · have hk := kernel u u
    rw [if_pos rfl] at hk
    linear_combination (-(star (f u) * g u)) * hk
  · intro v hv
    have hk := kernel u v
    rw [if_neg (Ne.symm hv)] at hk
    linear_combination (star (f u) * g v) * hk

theorem main_proof : ∀ (p : ℕ) [Fact p.Prime],
      (∀ (f g : Heis p → ℂ) (a b : ZMod p),
        fourier1D (conv f g) a b = fourier1D f a b * fourier1D g a b) ∧
      (∀ (f g : Heis p → ℂ) (l : ZMod p),
        fourierSchrod (conv f g) l = fourierSchrod f l * fourierSchrod g l) ∧
      (∀ (f g : Heis p → ℂ),
        ∑ x : Heis p, star (f x) * g x =
          (1 / (p : ℂ) ^ 3) * (∑ a : ZMod p, ∑ b : ZMod p,
            star (fourier1D f a b) * fourier1D g a b) +
          (1 / (p : ℂ) ^ 2) * (∑ l ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
            Matrix.trace ((fourierSchrod f l).conjTranspose * fourierSchrod g l))) ∧
      (∀ (R : Type) [CommRing R] (Φ : (Heis p → ℂ) → R),
        Function.Injective Φ →
        ¬ (∀ f g, Φ (conv f g) = Φ f * Φ g)) :=
  fun _ _ => ⟨part1, part2, part3, part4⟩

end OMA.P_mo_413074

theorem OMA.solution : type_of% @OMA.S_mo_413074.main := OMA.P_mo_413074.main_proof
