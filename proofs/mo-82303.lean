import OMAStatements.S_mo_82303
-- Upstream: lefttosolve statements/mo-82303.lean (declaration OMA.S_mo_82303.main)
-- Credit: @TataSatyaPratheek
-- Idea: A = (T * diag c⁻¹) * diag(c v), so both systems are the same; for the last claim this is
-- van der Sluis's optimality of column equilibration for the 1-norm (A. van der Sluis, Numer. Math. 14 (1969)):
-- with M = max_j |w_j| c_j one has c_i <= M |w_i|⁻¹, so every column sum of diag(c) T⁻¹ is at most M times
-- the matching column sum of diag(w⁻¹) T⁻¹.

namespace OMA.P_mo_82303
open OMA.S_mo_82303 Matrix

lemma colSum_nonneg (T : Mat) (j : Fin 4) : 0 ≤ columnSum T j :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

lemma colSum_pos (T : Mat) (hT : T.det ≠ 0) (j : Fin 4) : 0 < columnSum T j := by
  rcases (colSum_nonneg T j).lt_or_eq with h | h
  · exact h
  · exfalso
    apply hT
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => norm_nonneg _)).1 h.symm i
      (Finset.mem_univ i)
    exact norm_eq_zero.1 h0

lemma colSum_mul_diag (T : Mat) (w : Vec) (j : Fin 4) :
    columnSum (T * diagonal w) j = columnSum T j * ‖w j‖ := by
  simp only [columnSum, Matrix.mul_diagonal, norm_mul]
  rw [Finset.sum_mul]

lemma colSum_diag_mul (x : Vec) (S : Mat) (j : Fin 4) :
    columnSum (diagonal x * S) j = ∑ i, ‖x i‖ * ‖S i j‖ := by
  simp only [columnSum, Matrix.diagonal_mul, norm_mul]

lemma inv_mul_diag (T : Mat) (hT : T.det ≠ 0) (w : Vec) (hw : ∀ j, w j ≠ 0) :
    (T * diagonal w)⁻¹ = diagonal (fun i => (w i)⁻¹) * T⁻¹ := by
  apply Matrix.inv_eq_left_inv
  have hS : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr hT)
  calc diagonal (fun i => (w i)⁻¹) * T⁻¹ * (T * diagonal w)
      = diagonal (fun i => (w i)⁻¹) * (T⁻¹ * T) * diagonal w := by
        simp only [Matrix.mul_assoc]
    _ = diagonal (fun i => (w i)⁻¹ * w i) := by
        rw [hS, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    _ = 1 := by
        rw [← Matrix.diagonal_one]
        congr 1
        funext i
        exact inv_mul_cancel₀ (hw i)

lemma det_mul_diag (T : Mat) (w : Vec) : (T * diagonal w).det = T.det * ∏ i, w i := by
  rw [Matrix.det_mul, Matrix.det_diagonal]

lemma normOne_le (T : Mat) (a : ℝ) (h : ∀ j, columnSum T j ≤ a) : normOne T ≤ a :=
  Finset.sup'_le _ _ (fun j _ => h j)

lemma le_normOne (T : Mat) (j : Fin 4) : columnSum T j ≤ normOne T :=
  Finset.le_sup' (columnSum T) (Finset.mem_univ j)

lemma balanced_colSum (T : Mat) (hT : T.det ≠ 0) (j : Fin 4) : columnSum (balanced T) j = 1 := by
  unfold balanced
  rw [colSum_mul_diag, norm_inv, Complex.norm_of_nonneg (colSum_nonneg T j)]
  exact mul_inv_cancel₀ (colSum_pos T hT j).ne'

lemma normOne_balanced (T : Mat) (hT : T.det ≠ 0) : normOne (balanced T) = 1 := by
  apply le_antisymm
  · exact normOne_le _ _ (fun j => (balanced_colSum T hT j).le)
  · calc (1 : ℝ) = columnSum (balanced T) 0 := (balanced_colSum T hT 0).symm
      _ ≤ _ := le_normOne _ 0

lemma cond_opt (T : Mat) (hT : T.det ≠ 0) (w : Vec) (hw : ∀ j, w j ≠ 0) :
    condition (balanced T) ≤ condition (T * diagonal w) := by
  have hc : ∀ j, (columnSum T j : ℂ) ≠ 0 := fun j => by
    exact_mod_cast (colSum_pos T hT j).ne'
  unfold condition
  rw [normOne_balanced T hT, one_mul]
  have hB : (balanced T)⁻¹ = diagonal (fun i => ((columnSum T i : ℂ)⁻¹)⁻¹) * T⁻¹ :=
    inv_mul_diag T hT (fun j => (columnSum T j : ℂ)⁻¹) (fun j => inv_ne_zero (hc j))
  rw [hB, inv_mul_diag T hT w hw]
  set M := normOne (T * diagonal w) with hMdef
  have hM : ∀ j, columnSum T j * ‖w j‖ ≤ M := fun j => by
    rw [← colSum_mul_diag]; exact le_normOne _ j
  have hM0 : 0 ≤ M := le_trans (mul_nonneg (colSum_nonneg T 0) (norm_nonneg _)) (hM 0)
  apply normOne_le
  intro j
  rw [colSum_diag_mul]
  calc ∑ i, ‖((columnSum T i : ℂ)⁻¹)⁻¹‖ * ‖T⁻¹ i j‖
      ≤ ∑ i, M * (‖(w i)⁻¹‖ * ‖T⁻¹ i j‖) := by
        apply Finset.sum_le_sum
        intro i _
        rw [inv_inv, Complex.norm_of_nonneg (colSum_nonneg T i), ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        rw [norm_inv]
        exact (le_mul_inv_iff₀ (norm_pos_iff.mpr (hw i))).2 (hM i)
    _ = M * columnSum (diagonal (fun i => (w i)⁻¹) * T⁻¹) j := by
        rw [colSum_diag_mul, Finset.mul_sum]
    _ ≤ M * normOne (diagonal (fun i => (w i)⁻¹) * T⁻¹) :=
        mul_le_mul_of_nonneg_left (le_normOne _ j) hM0

lemma key (T : Mat) (v : Vec) :
    ((T * diagonal v).det = 0 ↔ T.det = 0 ∨ ∃ j, v j = 0) ∧
    ((T * diagonal v).det = 0 → ∀ u : Vec, (T * diagonal v * diagonal u).det = 0) ∧
    ((T * diagonal v).det ≠ 0 →
      (∀ j, factors T v j ≠ 0) ∧ (∀ j, columnSum (balanced T) j = 1) ∧ (balanced T).det ≠ 0 ∧
      (∀ a b : Vec, (T * diagonal v) *ᵥ a = b ↔ balanced T *ᵥ (diagonal (factors T v) *ᵥ a) = b) ∧
      (∀ z b : Vec, balanced T *ᵥ z = b ↔
        (T * diagonal v) *ᵥ (diagonal (fun j => (factors T v j)⁻¹) *ᵥ z) = b) ∧
      ∀ u : Vec, (∀ j, u j ≠ 0) →
        condition (balanced T) ≤ condition (T * diagonal v * diagonal u)) := by
  have hdet : (T * diagonal v).det = 0 ↔ T.det = 0 ∨ ∃ j, v j = 0 := by
    rw [det_mul_diag, mul_eq_zero, Finset.prod_eq_zero_iff]
    simp
  refine ⟨hdet, ?_, ?_⟩
  · intro h u
    rw [Matrix.det_mul, h, zero_mul]
  · intro h
    have hT : T.det ≠ 0 := fun h' => h (hdet.2 (Or.inl h'))
    have hv : ∀ j, v j ≠ 0 := fun j h' => h (hdet.2 (Or.inr ⟨j, h'⟩))
    have hc : ∀ j, (columnSum T j : ℂ) ≠ 0 := fun j => by
      exact_mod_cast (colSum_pos T hT j).ne'
    have hd : ∀ j, factors T v j ≠ 0 := fun j => mul_ne_zero (hc j) (hv j)
    have hA : T * diagonal v = balanced T * diagonal (factors T v) := by
      unfold balanced factors
      rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      congr 1
      congr 1
      funext j
      rw [← mul_assoc, inv_mul_cancel₀ (hc j), one_mul]
    have hBd : balanced T = T * diagonal v * diagonal (fun j => (factors T v j)⁻¹) := by
      rw [hA, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      have : (fun i => factors T v i * (factors T v i)⁻¹) = fun _ => (1 : ℂ) := by
        funext i; exact mul_inv_cancel₀ (hd i)
      rw [this, Matrix.diagonal_one, Matrix.mul_one]
    refine ⟨hd, balanced_colSum T hT, ?_, ?_, ?_, ?_⟩
    · unfold balanced
      rw [det_mul_diag]
      exact mul_ne_zero hT (Finset.prod_ne_zero_iff.2 (fun j _ => inv_ne_zero (hc j)))
    · intro a b
      rw [hA, Matrix.mulVec_mulVec]
    · intro z b
      rw [Matrix.mulVec_mulVec, ← hBd]
    · intro u hu
      rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      exact cond_opt T hT _ (fun j => mul_ne_zero (hv j) (hu j))

end OMA.P_mo_82303

open OMA.S_mo_82303 in
theorem OMA.solution : type_of% @OMA.S_mo_82303.main := by
  intro T Jx Jy Hx Hy v A B d
  exact OMA.P_mo_82303.key T v
