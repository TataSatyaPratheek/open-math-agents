import OMAStatements.S_mo_477685
-- Upstream: lefttosolve statements/mo-477685.lean (declaration OMA.S_mo_477685.main)
-- Credit: @TataSatyaPratheek
-- Idea: exponents compose since (p^n-1)/(p^m-1) * (p^m-1)/(p^l-1) = (p^n-1)/(p^l-1). The isomorphism sends
-- (x_n) to y_d = x_N^((p^N-1)/d) for any N with d | p^N - 1 (Euler: N = φ(d)); its inverse is x_n = y_(p^n-1).
namespace OMA.NormLimit

open OMA.S_mo_477685

theorem ndiv (A B d : ℕ) (hd : 0 < d) (hB : 0 < B) (hdB : d ∣ B) (hBA : B ∣ A) :
    A / B * (B / d) = A / d := by
  obtain ⟨v, rfl⟩ := hdB
  obtain ⟨u, rfl⟩ := hBA
  rw [Nat.mul_div_cancel_left u hB, Nat.mul_div_cancel_left v hd, mul_assoc,
    Nat.mul_div_cancel_left _ hd, mul_comm]

variable (p : ℕ) [hp : Fact p.Prime]

theorem ppos (n : ℕ) (hn : 0 < n) : 0 < p ^ n - 1 := by
  have := Nat.one_lt_pow hn.ne' hp.out.one_lt
  omega

theorem pdvd (n k : ℕ) : p ^ n - 1 ∣ p ^ (n * k) - 1 := by
  rw [pow_mul]
  simpa using Nat.sub_dvd_pow_sub_pow (p ^ n) 1 k

theorem pdvd' (m n : ℕ) (h : m ∣ n) : p ^ m - 1 ∣ p ^ n - 1 := by
  obtain ⟨k, rfl⟩ := h
  exact pdvd p m k

theorem coprime_p (n : ℕ) (hn : 0 < n) : Nat.Coprime (p ^ n - 1) p := by
  have h1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.out.pos
  have h2 : Nat.Coprime (p ^ n - 1) (p ^ n) := (Nat.coprime_self_sub_left h1).mpr (Nat.coprime_one_left _)
  exact Nat.Coprime.coprime_dvd_right (dvd_pow_self p hn.ne') h2

abbrev K := (AlgebraicClosure (ZMod p))ˣ

theorem pow_sub_one_eq_one {x : K p} {n : ℕ} (hx : x ∈ Fq p n) : x ^ (p ^ n - 1) = 1 := by
  have hx' : x ^ (p ^ n) = x := hx
  have h1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.out.pos
  have : x ^ (p ^ n - 1) * x = 1 * x := by
    rw [← pow_succ, Nat.sub_add_cancel h1, hx', one_mul]
  exact mul_right_cancel this

theorem mem_normLimit {X : ℕ+ → K p} (hX : X ∈ normLimit p) :
    (∀ n : ℕ+, X n ∈ Fq p n) ∧ ∀ m n : ℕ+, (m : ℕ) ∣ n → normMap p m n (X n) = X m := hX

theorem mem_rootLimit {Y : {d : ℕ // 0 < d ∧ Nat.Coprime d p} → K p} (hY : Y ∈ rootLimit p) :
    (∀ d, Y d ^ (d : ℕ) = 1) ∧
      ∀ d d' : {d : ℕ // 0 < d ∧ Nat.Coprime d p}, (d : ℕ) ∣ d' → Y d' ^ ((d' : ℕ) / d) = Y d := hY

theorem indep {X : ℕ+ → K p} (hX : X ∈ normLimit p) (n n' : ℕ+) (d : ℕ) (hd : 0 < d)
    (h1 : d ∣ p ^ (n : ℕ) - 1) (h2 : d ∣ p ^ (n' : ℕ) - 1) :
    X n ^ ((p ^ (n : ℕ) - 1) / d) = X n' ^ ((p ^ (n' : ℕ) - 1) / d) := by
  have hc := (mem_normLimit p hX).2
  have key : ∀ m : ℕ+, d ∣ p ^ (m : ℕ) - 1 → ∀ k : ℕ+, (m : ℕ) ∣ k →
      X m ^ ((p ^ (m : ℕ) - 1) / d) = X k ^ ((p ^ (k : ℕ) - 1) / d) := by
    intro m hm k hmk
    rw [← hc m k hmk, normMap, ← pow_mul,
      ndiv _ _ _ hd (ppos p m m.pos) hm (pdvd' p m k hmk)]
  rw [key n h1 (n * n') (by simp), key n' h2 (n * n') (by simp)]

/-- The exponent `φ(d)`, a positive integer with `d ∣ p^φ(d) - 1`. -/
def Nd (d : {d : ℕ // 0 < d ∧ Nat.Coprime d p}) : ℕ+ :=
  ⟨Nat.totient d, Nat.totient_pos.mpr d.2.1⟩

theorem Nd_dvd (d : {d : ℕ // 0 < d ∧ Nat.Coprime d p}) : (d : ℕ) ∣ p ^ ((Nd p d : ℕ)) - 1 := by
  have h := Nat.ModEq.pow_totient (Nat.Coprime.symm d.2.2)
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.out.pos)).mp h.symm

/-- The forward map. -/
noncomputable def phi (X : ℕ+ → K p) (d : {d : ℕ // 0 < d ∧ Nat.Coprime d p}) : K p :=
  X (Nd p d) ^ ((p ^ ((Nd p d : ℕ)) - 1) / d)

theorem phi_eq {X : ℕ+ → K p} (hX : X ∈ normLimit p) (d : {d : ℕ // 0 < d ∧ Nat.Coprime d p})
    (n : ℕ+) (hn : (d : ℕ) ∣ p ^ (n : ℕ) - 1) : phi p X d = X n ^ ((p ^ (n : ℕ) - 1) / d) :=
  indep p hX _ _ d d.2.1 (Nd_dvd p d) hn

theorem phi_mem {X : ℕ+ → K p} (hX : X ∈ normLimit p) : phi p X ∈ rootLimit p := by
  refine ⟨fun d => ?_, fun d d' hdd' => ?_⟩
  · rw [phi, ← pow_mul, Nat.div_mul_cancel (Nd_dvd p d)]
    exact pow_sub_one_eq_one p ((mem_normLimit p hX).1 _)
  · rw [phi, ← pow_mul, ndiv _ _ _ d.2.1 d'.2.1 hdd' (Nd_dvd p d'),
      phi_eq p hX d (Nd p d') (dvd_trans hdd' (Nd_dvd p d'))]

/-- The index `p^n - 1`. -/
def idx (n : ℕ+) : {d : ℕ // 0 < d ∧ Nat.Coprime d p} :=
  ⟨p ^ (n : ℕ) - 1, ppos p n n.pos, coprime_p p n n.pos⟩

/-- The inverse map. -/
def psi (Y : {d : ℕ // 0 < d ∧ Nat.Coprime d p} → K p) (n : ℕ+) : K p := Y (idx p n)

theorem psi_mem {Y : {d : ℕ // 0 < d ∧ Nat.Coprime d p} → K p} (hY : Y ∈ rootLimit p) :
    psi p Y ∈ normLimit p := by
  refine ⟨fun n => ?_, fun m n hmn => ?_⟩
  · show psi p Y n ^ (p ^ (n : ℕ)) = psi p Y n
    have h1 : 1 ≤ p ^ (n : ℕ) := Nat.one_le_pow _ _ hp.out.pos
    have h := (mem_rootLimit p hY).1 (idx p n)
    have : p ^ (n : ℕ) = (p ^ (n : ℕ) - 1) + 1 := (Nat.sub_add_cancel h1).symm
    rw [this, pow_succ]
    simp only [psi]
    rw [show ((idx p n : ℕ)) = p ^ (n : ℕ) - 1 from rfl] at h
    rw [h, one_mul]
  · simp only [normMap, psi]
    exact (mem_rootLimit p hY).2 (idx p m) (idx p n) (pdvd' p m n hmn)

theorem phi_mul (X X' : ℕ+ → K p) : phi p (X * X') = phi p X * phi p X' := by
  funext d
  simp [phi, mul_pow]

end OMA.NormLimit

open OMA.S_mo_477685 OMA.NormLimit in
theorem OMA.solution : type_of% @OMA.S_mo_477685.main := by
  intro p _
  refine ⟨fun l m n hlm hmn x _ => ?_, ⟨?_⟩⟩
  · simp only [normMap]
    rw [← pow_mul,
      ndiv _ _ _ (ppos p l l.pos) (ppos p m m.pos) (pdvd' p l m hlm) (pdvd' p m n hmn)]
  · exact
      { toFun := fun x => ⟨phi p x.1, phi_mem p x.2⟩
        invFun := fun y => ⟨psi p y.1, psi_mem p y.2⟩
        left_inv := fun x => by
          apply Subtype.ext
          funext n
          show phi p x.1 (idx p n) = x.1 n
          rw [phi_eq p x.2 (idx p n) n dvd_rfl,
            show ((idx p n : ℕ)) = p ^ (n : ℕ) - 1 from rfl, Nat.div_self (ppos p n n.pos), pow_one]
        right_inv := fun y => by
          apply Subtype.ext
          funext d
          show psi p y.1 (Nd p d) ^ ((p ^ ((Nd p d : ℕ)) - 1) / d) = y.1 d
          exact (mem_rootLimit p y.2).2 d (idx p (Nd p d)) (Nd_dvd p d)
        map_mul' := fun x x' => by
          apply Subtype.ext
          exact phi_mul p x.1 x'.1 }
