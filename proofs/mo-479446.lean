import OMAStatements.S_mo_479446
-- Upstream: lefttosolve statements/mo-479446.lean (declaration OMA.S_mo_479446.main)
-- Credit: @TataSatyaPratheek
-- Idea: for each fixed relation the two criteria agree. Finitely many types: pigeonhole on the types of witnesses.
-- Infinitely many: split the Stone space repeatedly to get pairwise inconsistent consistent formulas, each realized in M.
namespace OMA.Mo479446

open FirstOrder FirstOrder.Language OMA.S_mo_479446 Set

theorem antichain {S : Type*} (P : Set S → Prop) (hU : P univ) (hS : (univ : Set S).Infinite)
    (step : ∀ U, P U → U.Infinite → ∃ U' O, P U' ∧ P O ∧ U'.Infinite ∧ O.Nonempty ∧ U' ⊆ U ∧
      O ⊆ U ∧ Disjoint U' O) :
    ∃ O : ℕ → Set S, (∀ i, P (O i)) ∧ (∀ i, (O i).Nonempty) ∧
      ∀ i j, i < j → Disjoint (O i) (O j) := by
  classical
  choose! f g hf using step
  let seq : ℕ → Set S := fun i => f^[i] univ
  have hsucc : ∀ i, seq (i + 1) = f (seq i) := fun i => Function.iterate_succ_apply' f i univ
  have hseq : ∀ i, P (seq i) ∧ (seq i).Infinite := by
    intro i
    induction i with
    | zero => exact ⟨hU, hS⟩
    | succ i ih => rw [hsucc]; exact ⟨(hf _ ih.1 ih.2).1, (hf _ ih.1 ih.2).2.2.1⟩
  have hanti : ∀ m k, seq (m + k) ⊆ seq m := by
    intro m k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [← Nat.add_assoc, hsucc]
      exact ((hf _ (hseq _).1 (hseq _).2).2.2.2.2.1).trans ih
  refine ⟨fun i => g (seq i), fun i => (hf _ (hseq i).1 (hseq i).2).2.1,
    fun i => (hf _ (hseq i).1 (hseq i).2).2.2.2.1, ?_⟩
  intro i j hij
  have h1 : g (seq j) ⊆ seq (i + 1) := by
    have := hanti (i + 1) (j - (i + 1))
    rw [Nat.add_sub_cancel' hij] at this
    exact (hf _ (hseq j).1 (hseq j).2).2.2.2.2.2.1.trans this
  rw [hsucc] at h1
  exact ((hf _ (hseq i).1 (hseq i).2).2.2.2.2.2.2.mono_left h1).symm

theorem step_types {L : Language} {T : L.Theory} {α : Type} (ψ : L[[α]].Sentence)
    (hinf : (T.typesWith ψ).Infinite) :
    ∃ U' O, (∃ φ, U' = T.typesWith φ) ∧ (∃ φ, O = T.typesWith φ) ∧ U'.Infinite ∧ O.Nonempty ∧
      U' ⊆ T.typesWith ψ ∧ O ⊆ T.typesWith ψ ∧ Disjoint U' O := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hinf.nontrivial
  have : ∃ θ, ¬ (θ ∈ p ↔ θ ∈ q) := by
    by_contra hc
    push_neg at hc
    exact hpq (SetLike.ext hc)
  obtain ⟨θ, hθ⟩ := this
  have e1 : T.typesWith (ψ ⊓ θ) = T.typesWith ψ ∩ T.typesWith θ :=
    Theory.CompleteType.typesWith_inf ψ θ
  have e2 : T.typesWith (ψ ⊓ ∼θ) = T.typesWith ψ ∩ (T.typesWith θ)ᶜ := by
    rw [Theory.CompleteType.typesWith_inf, Theory.CompleteType.typesWith_not]
  have hun : T.typesWith ψ = T.typesWith (ψ ⊓ θ) ∪ T.typesWith (ψ ⊓ ∼θ) := by
    rw [e1, e2, ← inter_union_distrib_left, union_compl_self, inter_univ]
  have hdis : Disjoint (T.typesWith (ψ ⊓ θ)) (T.typesWith (ψ ⊓ ∼θ)) := by
    rw [e1, e2]
    exact Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right
  have hne : (T.typesWith (ψ ⊓ θ)).Nonempty ∧ (T.typesWith (ψ ⊓ ∼θ)).Nonempty := by
    rw [e1, e2]
    by_cases ha : θ ∈ p
    · have hb : θ ∉ q := fun hb => hθ ⟨fun _ => hb, fun _ => ha⟩
      exact ⟨⟨p, hp, ha⟩, ⟨q, hq, hb⟩⟩
    · have hb : θ ∈ q := by
        by_contra hb; exact hθ ⟨fun h => absurd h ha, fun h => absurd h hb⟩
      exact ⟨⟨q, hq, hb⟩, ⟨p, hp, ha⟩⟩
  have hsub1 : T.typesWith (ψ ⊓ θ) ⊆ T.typesWith ψ := by rw [hun]; exact subset_union_left
  have hsub2 : T.typesWith (ψ ⊓ ∼θ) ⊆ T.typesWith ψ := by rw [hun]; exact subset_union_right
  have hi : (T.typesWith (ψ ⊓ θ) ∪ T.typesWith (ψ ⊓ ∼θ)).Infinite := by rw [← hun]; exact hinf
  rcases Set.infinite_union.mp hi with h1 | h2
  · exact ⟨_, _, ⟨_, rfl⟩, ⟨_, rfl⟩, h1, hne.2, hsub1, hsub2, hdis⟩
  · exact ⟨_, _, ⟨_, rfl⟩, ⟨_, rfl⟩, h2, hne.1, hsub2, hsub1, hdis.symm⟩

variable {L : Language} {M : Type} [L.Structure M] [Nonempty M]

theorem fin_to_rec (h : ∀ n : ℕ, Finite ((L.completeTheory M).CompleteType (Fin n))) :
    Recurrent L M := by
  intro n φ hφ
  choose v hv using hφ
  haveI := h n
  obtain ⟨p, hinf⟩ : ∃ p, ((fun i => (L.completeTheory M).typeOf (v i)) ⁻¹' {p}).Infinite := by
    by_contra hc
    push_neg at hc
    have hfin : (⋃ p, (fun i => (L.completeTheory M).typeOf (v i)) ⁻¹' {p}).Finite :=
      Set.finite_iUnion fun p => hc p
    rw [show (⋃ p, (fun i => (L.completeTheory M).typeOf (v i)) ⁻¹' {p}) = univ by
      ext i; simp] at hfin
    exact Set.infinite_univ hfin
  obtain ⟨i0, hi0⟩ := hinf.nonempty
  refine ⟨v i0, hinf.mono ?_⟩
  intro i hi
  simp only [mem_preimage, mem_singleton_iff] at hi hi0
  show (φ i).Realize (v i0)
  rw [← Theory.CompleteType.formula_mem_typeOf (T := L.completeTheory M), hi0, ← hi,
    Theory.CompleteType.formula_mem_typeOf]
  exact hv i

theorem realize_of_mem {n : ℕ} (p : (L.completeTheory M).CompleteType (Fin n))
    (φ : L[[Fin n]].Sentence) (hp : φ ∈ p) :
    ∃ w : Fin n → M, (Formula.equivSentence.symm φ).Realize w := by
  by_contra hno
  push_neg at hno
  obtain ⟨N, w, hw⟩ := Theory.exists_modelType_is_realized_in (L.completeTheory M) p
  let ψ : L.Formula (Fin n) := Formula.equivSentence.symm φ
  let σ : L.Sentence := ((ψ.relabel (Sum.inr : Fin n → Empty ⊕ Fin n)).not).iAlls (Fin n)
  have hM : M ⊨ σ := by
    simp only [σ, Sentence.Realize, Formula.realize_iAlls, Formula.realize_not,
      Formula.realize_relabel]
    intro i
    exact hno _
  have hσ : σ ∈ L.completeTheory M := mem_completeTheory.mpr hM
  have hN : N ⊨ σ := Theory.realize_sentence_of_mem (L.completeTheory M) hσ
  have hwψ : ψ.Realize w := by
    rw [← Theory.CompleteType.mem_typeOf (T := L.completeTheory M), hw]
    exact hp
  simp only [σ, Sentence.Realize, Formula.realize_iAlls, Formula.realize_not,
    Formula.realize_relabel] at hN
  exact hN w hwψ

theorem rec_to_fin (h : Recurrent L M) (n : ℕ) :
    Finite ((L.completeTheory M).CompleteType (Fin n)) := by
  by_contra hfin
  rw [not_finite_iff_infinite] at hfin
  obtain ⟨O, hP, hne, hdisj⟩ := antichain
    (fun U => ∃ φ, U = (L.completeTheory M).typesWith (α := Fin n) φ)
    ⟨⊤, Theory.CompleteType.typesWith_top.symm⟩ infinite_univ
    (fun U ⟨ψ, hψ⟩ hinf => by subst hψ; exact step_types ψ hinf)
  choose φ hφ using hP
  have hreal : ∀ i, ∃ w : Fin n → M, (Formula.equivSentence.symm (φ i)).Realize w := by
    intro i
    obtain ⟨p, hp⟩ := hne i
    rw [hφ i] at hp
    exact realize_of_mem p (φ i) hp
  obtain ⟨w, hw⟩ := h n (fun i => Formula.equivSentence.symm (φ i)) hreal
  obtain ⟨i, hi, j, hj, hij⟩ := hw.nontrivial
  have mem : ∀ k, (Formula.equivSentence.symm (φ k)).Realize w →
      (L.completeTheory M).typeOf w ∈ O k := by
    intro k hk
    rw [hφ k, Theory.CompleteType.mem_typesWith_iff, Theory.CompleteType.mem_typeOf]
    exact hk
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact Set.disjoint_left.mp (hdisj i j hlt) (mem i hi) (mem j hj)
  · exact Set.disjoint_left.mp (hdisj j i hlt) (mem j hj) (mem i hi)

end OMA.Mo479446

open OMA.S_mo_479446 in
theorem OMA.solution : type_of% @OMA.S_mo_479446.main := by
  intro L M _ _
  haveI : Nonempty M := inferInstance
  constructor
  · rintro ⟨a, b, R, h1, h2, h3⟩
    exact ⟨a, b, R, h1, h2, @OMA.Mo479446.fin_to_rec _ M (interpret R) _ h3⟩
  · rintro ⟨a, b, R, h1, h2, h3⟩
    exact ⟨a, b, R, h1, h2, @OMA.Mo479446.rec_to_fin _ M (interpret R) _ h3⟩
