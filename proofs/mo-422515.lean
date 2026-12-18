import OMAStatements.S_mo_422515
-- Upstream: lefttosolve statements/mo-422515.lean (declaration OMA.S_mo_422515.main)
-- Credit: @TataSatyaPratheek
-- Idea: Dedekind's categoricity of full second-order Peano arithmetic: in any model the numerals give a
-- bijection ℕ ≃ D respecting 0, S, +, ×; truth is invariant under it (induction on formulas), so validity = truth in ℕ.
namespace OMA.Mo422515

open OMA.S_mo_422515

variable {D : Type} (M : Arithmetic D)

theorem numeral_succ (n : ℕ) : numeral M (n + 1) = M.succ (numeral M n) := rfl

theorem numeral_add (hP : Peano M) (a b : ℕ) :
    M.add (numeral M a) (numeral M b) = numeral M (a + b) := by
  obtain ⟨-, -, h0, hs, -, -, -⟩ := hP
  induction b with
  | zero => exact h0 _
  | succ b ih => rw [numeral_succ, hs, ih, ← Nat.add_assoc, numeral_succ]

theorem numeral_mul (hP : Peano M) (a b : ℕ) :
    M.mul (numeral M a) (numeral M b) = numeral M (a * b) := by
  have hadd := numeral_add M hP
  obtain ⟨-, -, -, -, h0, hs, -⟩ := hP
  induction b with
  | zero => exact h0 _
  | succ b ih => rw [numeral_succ, hs, ih, hadd, Nat.mul_succ]

theorem numeral_injective (hP : Peano M) : Function.Injective (numeral M) := by
  obtain ⟨hinj, hne, -, -, -, -, -⟩ := hP
  intro a
  induction a with
  | zero =>
    intro b h
    cases b with
    | zero => rfl
    | succ b => exact absurd h.symm (hne _)
  | succ a ih =>
    intro b h
    cases b with
    | zero => exact absurd h (hne _)
    | succ b => rw [ih (hinj h)]

theorem numeral_surjective (hP : Peano M) : Function.Surjective (numeral M) := by
  obtain ⟨-, -, -, -, -, -, hind⟩ := hP
  intro d
  exact hind (fun y => ∃ n, numeral M n = y) ⟨0, rfl⟩ (fun y ⟨n, hn⟩ => ⟨n + 1, by rw [numeral_succ, hn]⟩) d

theorem transfer (hP : Peano M) (p : Formula) :
    ∀ (x : ℕ → ℕ) (X : ℕ → D → Prop),
      holds standard p x (fun i n => X i (numeral M n)) ↔ holds M p (numeral M ∘ x) X := by
  have inj := numeral_injective M hP
  have surj := numeral_surjective M hP
  have hr : ∀ d, numeral M (Function.surjInv surj d) = d := Function.surjInv_eq surj
  have hl : ∀ n, Function.surjInv surj (numeral M n) = n :=
    Function.leftInverse_surjInv ⟨inj, surj⟩
  induction p with
  | falsum => intro x X; simp only [holds]
  | eq i j => intro x X; simp only [holds, Function.comp_apply]; exact inj.eq_iff.symm
  | zero i =>
    intro x X; simp only [holds, Function.comp_apply]
    exact (inj.eq_iff (b := 0)).symm
  | succ i j =>
    intro x X; simp only [holds, Function.comp_apply]
    rw [← numeral_succ]; exact inj.eq_iff.symm
  | add i j k =>
    intro x X; simp only [holds, Function.comp_apply]
    rw [numeral_add M hP]; exact inj.eq_iff.symm
  | mul i j k =>
    intro x X; simp only [holds, Function.comp_apply]
    rw [numeral_mul M hP]; exact inj.eq_iff.symm
  | mem i j => intro x X; simp only [holds, Function.comp_apply]
  | imp p q ihp ihq => intro x X; simp only [holds]; rw [ihp, ihq]
  | allNum i p ih =>
    intro x X; simp only [holds]
    constructor
    · intro h d
      have := (ih (Function.update x i (Function.surjInv surj d)) X).mp (h _)
      rwa [Function.comp_update, hr] at this
    · intro h a
      rw [ih, Function.comp_update]
      exact h _
  | allSet i p ih =>
    intro x X; simp only [holds]
    have key : ∀ Q : D → Prop, (fun j n => Function.update X i Q j (numeral M n)) =
        Function.update (fun j n => X j (numeral M n)) i (fun n => Q (numeral M n)) := by
      intro Q; funext j n
      by_cases h : j = i
      · subst h; simp
      · simp [Function.update_of_ne h]
    constructor
    · intro h Q
      rw [← ih, key]; exact h _
    · intro h P
      have := (ih x (Function.update X i (fun d => P (Function.surjInv surj d)))).mpr (h _)
      rw [key] at this
      have hP' : (fun n => P (Function.surjInv surj (numeral M n))) = P := by
        funext n; rw [hl]
      rwa [hP'] at this

theorem numeral_standard (n : ℕ) : numeral standard n = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [numeral_succ, ih]; rfl

theorem peano_standard : Peano standard := by
  refine ⟨Nat.succ_injective, fun x => Nat.succ_ne_zero x, fun x => Nat.add_zero x,
    fun x y => rfl, fun x => Nat.mul_zero x, fun x y => Nat.mul_succ x y, ?_⟩
  intro P h0 hs x
  induction x with
  | zero => exact h0
  | succ n ih => exact hs n ih

end OMA.Mo422515

open OMA.S_mo_422515 in
theorem OMA.solution : type_of% @OMA.S_mo_422515.main := by
  intro p n
  constructor
  · intro h
    have := h ℕ standard OMA.Mo422515.peano_standard
    simpa only [OMA.Mo422515.numeral_standard] using this
  · intro h D M hP
    exact (OMA.Mo422515.transfer M hP p (fun _ => n) (fun _ _ => False)).mp h
