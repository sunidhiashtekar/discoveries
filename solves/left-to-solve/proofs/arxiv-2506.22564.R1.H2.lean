import OMAReductions.R_arxiv_2506_22564_R1

/-!
# Nested-basis descent for tensor moment rank

To prove part (2) of Shi, Lindberg and Kileel's Conjecture 1, restrict the
larger evaluation matrix to a nonsingular minor on the smaller basis.
The smaller E1 and E2 rows make the degree-five functional obtained by
quadratic interpolation symmetric in its five linear factors. This functional
lifts to the larger basis, satisfies its E1 rows, and restricts to the
original functional on the smaller moment variables.
-/


namespace OMA.S_arxiv_2506_22564

open scoped BigOperators

theorem degree_add {n : ℕ} (α β : Exponents n) :
    degree (α + β) = degree α + degree β := by
  exact Finset.sum_add_distrib

@[simp] theorem degree_variableExponent {n : ℕ} (i : Fin n) :
    degree (variableExponent i) = 1 := by
  simp [degree, variableExponent]

theorem degree_le_two_of_mem_basis {n r : ℕ} {α : Exponents n}
    (hα : α ∈ monomialBasis n r) : degree α ≤ 2 := by
  unfold monomialBasis at hα
  have h := List.mem_of_mem_take hα
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at h
  rcases h with rfl | ⟨i, _, rfl⟩ | ⟨i, _, j, _, rfl⟩
  · simp [degree]
  · simp
  · simp [degree_add]

theorem degree_basis_get_le_two {n r : ℕ} (j : BasisIndex n r) :
    degree ((monomialBasis n r).get j) ≤ 2 :=
  degree_le_two_of_mem_basis (List.get_mem _ _)

/-- Clear the added column using the other columns, then take the determinant
of the resulting block triangular matrix. -/
theorem det_option_eq_of_column (ι R : Type*) [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix (Option ι) (Option ι) R) (cc : ι → R)
    (hcc : ∀ i : ι, A (some i) none = ∑ j : ι, A (some i) (some j) * cc j) :
    A.det = (A none none - ∑ j : ι, A none (some j) * cc j) *
      (A.submatrix some some).det := by
  let corner := A none none - ∑ j : ι, A none (some j) * cc j
  let B := A.updateCol none (fun i => i.elim corner (fun _ => 0))
  let c : Option ι → R := fun j => j.elim 1 cc
  have hA : B.updateCol none (fun i => ∑ j : Option ι, c j • B i j) = A := by
    ext i j
    cases j with
    | some j => simp [B]
    | none =>
      rw [Matrix.updateCol_self, Fintype.sum_option]
      simp only [B, c, Option.elim, smul_eq_mul, one_mul, Matrix.updateCol_self,
        Matrix.updateCol_ne (Option.some_ne_none _)]
      rw [show (∑ j : ι, cc j * A i (some j)) = ∑ j : ι, A i (some j) * cc j by
        simp only [mul_comm]]
      cases i with
      | none => exact sub_add_cancel _ _
      | some i => simpa using (hcc i).symm
  have hdet : A.det = B.det := by
    rw [← hA, Matrix.det_updateCol_sum]
    change (1 : R) • B.det = B.det
    simp
  let e : PUnit.{1} ⊕ ι ≃ Option ι :=
    (Equiv.sumComm PUnit ι).trans (Equiv.optionEquivSumPUnit ι).symm
  have hB : B.submatrix e e =
      Matrix.fromBlocks (Matrix.of fun _ _ : PUnit => corner)
        (Matrix.of fun _ j => A none (some j)) 0 (A.submatrix some some) := by
    ext i j
    rcases i with (_ | i) <;> rcases j with (_ | j) <;>
      simp [B, e]
  rw [hdet, ← Matrix.det_submatrix_equiv_self e B, hB,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique]
  rfl

/-- In the determinant subtraction, the degrees at most four cancel. The
remaining terms are the degree-five entry and its interpolation correction. -/
theorem linearPart_eq_det_mul_sub {n r : ℕ} (m y : Exponents n → ℂ)
    (η θ : Exponents n) (hη : degree η = 3) (hθ : degree θ = 2)
    (cc : BasisIndex n r → ℂ)
    (hcc : ∀ i : BasisIndex n r, m ((monomialBasis n r).get i + θ) =
      ∑ j : BasisIndex n r, basisMatrix (r := r) m i j * cc j) :
    linearPart r m y η θ = (basisMatrix (r := r) m).det *
      (y (η + θ) - ∑ j ∈ Finset.univ.filter
        (fun j : BasisIndex n r => degree ((monomialBasis n r).get j) = 2),
        y (η + (monomialBasis n r).get j) * cc j) := by
  classical
  let b := (monomialBasis n r).get
  let A (v : Exponents n → ℂ) : Matrix (Option (BasisIndex n r)) (Option (BasisIndex n r)) ℂ :=
    fun i j =>
      let α := i.elim η b + j.elim θ b
      if degree α ≤ 4 then m α else v α
  have hcorner (v : Exponents n → ℂ) : A v none none = v (η + θ) := by
    simp [A, degree_add, hη, hθ]
  have hbottom (v : Exponents n → ℂ) (i : BasisIndex n r) :
      A v (some i) none = m (b i + θ) := by
    have hi : degree (b i) ≤ 2 := degree_basis_get_le_two i
    have hle : degree (b i) + 2 ≤ 4 := by omega
    simp [A, degree_add, hθ, hle]
  have hblock (v : Exponents n → ℂ) :
      (A v).submatrix some some = basisMatrix (r := r) m := by
    ext i j
    have hi : degree (b i) ≤ 2 := degree_basis_get_le_two i
    have hj : degree (b j) ≤ 2 := degree_basis_get_le_two j
    have hle : degree (b i) + degree (b j) ≤ 4 := by omega
    change (if degree (b i + b j) ≤ 4 then m (b i + b j) else v (b i + b j)) =
      m (b i + b j)
    rw [degree_add, if_pos hle]
  have hdet (v : Exponents n → ℂ) :
      augmentedDet r m v η θ =
        (v (η + θ) - ∑ j : BasisIndex n r, A v none (some j) * cc j) *
          (basisMatrix (r := r) m).det := by
    have hvcc (i : BasisIndex n r) : A v (some i) none =
        ∑ j : BasisIndex n r, A v (some i) (some j) * cc j := by
      rw [hbottom]
      convert hcc i using 1
      exact congrArg (fun H : Matrix (BasisIndex n r) (BasisIndex n r) ℂ =>
        ∑ j : BasisIndex n r, H i j * cc j) (hblock v)
    change (A v).det = _
    rw [det_option_eq_of_column _ _ (A v) cc hvcc, hcorner, hblock]
  have hsum : (∑ j : BasisIndex n r, A y none (some j) * cc j) -
      (∑ j : BasisIndex n r, A 0 none (some j) * cc j) =
        ∑ j ∈ Finset.univ.filter (fun j : BasisIndex n r => degree (b j) = 2),
          y (η + b j) * cc j := by
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    have hj : degree (b j) ≤ 2 := degree_basis_get_le_two j
    by_cases h : degree (b j) = 2
    · simp [A, degree_add, hη, h]
    · have hle : 3 + degree (b j) ≤ 4 := by omega
      simp [A, degree_add, hη, h, hle]
  unfold linearPart
  rw [hdet y, hdet 0]
  change ((y (η + θ) - _) * _) - ((0 - _) * _) = _
  rw [← hsum]
  ring

end OMA.S_arxiv_2506_22564

namespace OMA.S_arxiv_2506_22564

open scoped BigOperators Matrix

variable {κ ρ K : Type*} [Fintype κ] [Fintype ρ] [DecidableEq κ] [DecidableEq ρ] [Field K]

omit [DecidableEq κ] in
/-- Any selection of columns from a matrix with independent columns admits
a nonsingular square minor with those columns. -/
theorem exists_rows_det_submatrix_ne_zero_of_linearIndependent_col {σ : Type*}
    (A : Matrix κ σ K) (hA : LinearIndependent K A.col) (col : ρ ↪ σ) :
    ∃ row : ρ ↪ κ, (A.submatrix row col).det ≠ 0 := by
  classical
  let C : Matrix κ ρ K := A.submatrix id col
  have hcols : LinearIndependent K C.col := hA.comp col col.injective
  obtain ⟨s, rows, hrows, hspan, hind⟩ := exists_linearIndependent' K C.row
  let _ : Fintype s := Fintype.ofInjective rows hrows
  have hcard : Fintype.card ρ = Fintype.card s := by
    rw [← finrank_span_eq_card hind, hspan, ← C.rank_eq_finrank_span_row,
      C.rank_eq_finrank_span_cols, finrank_span_eq_card hcols]
  let e := Fintype.equivOfCardEq hcard
  let row : ρ ↪ κ := ⟨rows ∘ e, hrows.comp e.injective⟩
  refine ⟨row, Matrix.nonsingular_iff_det_ne_zero.mp ?_⟩
  apply Matrix.Nonsingular.of_linearIndependent_row
  exact hind.comp e e.injective

/-- An arbitrary set of columns of a nonsingular matrix admits a nonsingular
square minor with those columns. -/
theorem exists_rows_det_submatrix_ne_zero (A : Matrix κ κ K) (hA : A.det ≠ 0)
    (col : ρ ↪ κ) : ∃ row : ρ ↪ κ, (A.submatrix row col).det ≠ 0 :=
  exists_rows_det_submatrix_ne_zero_of_linearIndependent_col A
    (Matrix.linearIndependent_cols_of_det_ne_zero hA) col

omit [DecidableEq κ] in
/-- A nonsingular weighted Gram matrix forces the evaluation columns to be
independent. -/
theorem linearIndependent_col_of_det_weighted_gram_ne_zero {σ : Type*}
    [Fintype σ] [DecidableEq σ] (A : Matrix κ σ K) (D : Matrix κ κ K)
    (h : (Aᵀ * D * A).det ≠ 0) : LinearIndependent K A.col := by
  apply Matrix.mulVec_injective_iff.mp
  intro u v huv
  apply Matrix.mulVec_injective_of_det_ne_zero h
  simp only [← Matrix.mulVec_mulVec, huv]

/-- Interpolation coefficients computed with the inverse reproduce the data. -/
theorem mulVec_inv_mulVec_of_det_ne_zero (A : Matrix κ κ K)
    (hA : A.det ≠ 0) (v : κ → K) : A *ᵥ (A⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA),
    Matrix.one_mulVec]

/-- Any coefficients that reproduce the data equal the inverse solution. -/
theorem inv_mulVec_eq_of_mulVec_eq (A : Matrix κ κ K) (hA : A.det ≠ 0)
    {v coeff : κ → K} (h : A *ᵥ coeff = v) : A⁻¹ *ᵥ v = coeff := by
  rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA),
    Matrix.one_mulVec]

omit [Fintype κ] [DecidableEq κ] in
/-- Restricting the evaluations of any interpolant and then solving the
smaller system gives the direct smaller interpolant. -/
theorem submatrix_inv_mulVec_comp_of_mulVec_eq {σ : Type*} [Fintype σ]
    (A : Matrix κ σ K) (row : ρ → κ) (col : ρ → σ) {v : κ → K} {cc : σ → K}
    (h : A *ᵥ cc = v) :
    (A.submatrix row col)⁻¹ *ᵥ (v ∘ row) =
      ∑ j : σ, cc j • ((A.submatrix row col)⁻¹ *ᵥ fun i => A (row i) j) := by
  let B := A.submatrix row col
  have heval : v ∘ row = ∑ j : σ, cc j • (fun i => A (row i) j) := by
    funext i
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using
      (congrFun h (row i)).symm
  change B⁻¹ *ᵥ (v ∘ row) = ∑ j : σ, cc j • (B⁻¹ *ᵥ fun i => A (row i) j)
  rw [heval]
  change B⁻¹.mulVecLin (∑ j : σ, cc j • (fun i => A (row i) j)) =
    ∑ j : σ, cc j • B⁻¹.mulVecLin (fun i => A (row i) j)
  simp only [map_sum, map_smul]

/-- Interpolating on all points and then on selected points gives the direct
interpolant on the selected points. -/
theorem submatrix_inv_mulVec_interpolation_comp (A : Matrix κ κ K) (hA : A.det ≠ 0)
    (row col : ρ → κ) (v : κ → K) :
    (A.submatrix row col)⁻¹ *ᵥ (v ∘ row) =
      ∑ j : κ, ((A⁻¹ *ᵥ v) j) • ((A.submatrix row col)⁻¹ *ᵥ fun i => A (row i) j) :=
  submatrix_inv_mulVec_comp_of_mulVec_eq A row col
    (mulVec_inv_mulVec_of_det_ne_zero A hA v)

omit [Fintype κ] [DecidableEq κ] in
/-- Interpolating a selected column gives its own unit coefficient vector. -/
theorem submatrix_inv_mulVec_selected_column {σ : Type*} (A : Matrix κ σ K)
    (row : ρ → κ) (col : ρ → σ) (hB : (A.submatrix row col).det ≠ 0) (j : ρ) :
    (A.submatrix row col)⁻¹ *ᵥ (fun i => A (row i) (col j)) = Pi.single j 1 := by
  apply inv_mulVec_eq_of_mulVec_eq _ hB
  rw [Matrix.mulVec_single_one]
  rfl

end OMA.S_arxiv_2506_22564

namespace OMA.S_arxiv_2506_22564

open scoped BigOperators Matrix

/-- The value of a monomial at an affine point. -/
noncomputable def monomialEvaluation {n : ℕ} (x : Fin n → ℂ) (α : Exponents n) : ℂ :=
  ∏ i, x i ^ α i

theorem monomialEvaluation_add {n : ℕ} (x : Fin n → ℂ) (α β : Exponents n) :
    monomialEvaluation x (α + β) = monomialEvaluation x α * monomialEvaluation x β := by
  simp [monomialEvaluation, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

noncomputable def pointEvaluations {n : ℕ} {ι : Type*}
    (z : ι → Fin n → ℂ) (α : Exponents n) : ι → ℂ :=
  fun k => monomialEvaluation (z k) α

/-- Rows are the witness points and columns are the chosen basis monomials. -/
noncomputable def evaluationMatrix {n r : ℕ} (z : Fin r → Fin n → ℂ) :
    Matrix (Fin r) (BasisIndex n r) ℂ :=
  Matrix.of fun k j => pointEvaluations z ((monomialBasis n r).get j) k

theorem basisMatrix_moment_eq_eval_gram {n r : ℕ}
    (z : Fin r → Fin n → ℂ) (w : Fin r → ℂ) :
    basisMatrix (r := r) (moment z w) =
      (evaluationMatrix z)ᵀ * Matrix.diagonal w * evaluationMatrix z := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k : Fin r, w k * monomialEvaluation (z k)
      ((monomialBasis n r).get i + (monomialBasis n r).get j)) = _
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, evaluationMatrix, Matrix.of_apply,
    pointEvaluations, monomialEvaluation_add]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem evaluationMatrix_linearIndependent_col {n r : ℕ} (z : Fin r → Fin n → ℂ)
    (w : Fin r → ℂ) (hH : (basisMatrix (r := r) (moment z w)).det ≠ 0) :
    LinearIndependent ℂ (evaluationMatrix z).col := by
  rw [basisMatrix_moment_eq_eval_gram] at hH
  exact linearIndependent_col_of_det_weighted_gram_ne_zero _ _ hH

/-- The moment column and the point evaluations define the same interpolation
equations after multiplication by the weighted transpose. -/
theorem moment_column_eq_eval {n r : ℕ} (z : Fin r → Fin n → ℂ) (w : Fin r → ℂ)
    (θ : Exponents n) :
    (fun i : BasisIndex n r => moment z w ((monomialBasis n r).get i + θ)) =
      ((evaluationMatrix z)ᵀ * Matrix.diagonal w) *ᵥ pointEvaluations z θ := by
  funext i
  change (∑ k : Fin r, w k * monomialEvaluation (z k)
      ((monomialBasis n r).get i + θ)) =
    ∑ k : Fin r, ((evaluationMatrix z)ᵀ * Matrix.diagonal w) i k *
      pointEvaluations z θ k
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, evaluationMatrix, Matrix.of_apply,
    pointEvaluations, monomialEvaluation_add]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem moment_interpolation_of_evaluation {n r : ℕ} (z : Fin r → Fin n → ℂ)
    (w : Fin r → ℂ) (θ : Exponents n) (cc : BasisIndex n r → ℂ)
    (h : evaluationMatrix z *ᵥ cc = pointEvaluations z θ) (i : BasisIndex n r) :
    moment z w ((monomialBasis n r).get i + θ) =
      ∑ j : BasisIndex n r, basisMatrix (r := r) (moment z w) i j * cc j := by
  change moment z w ((monomialBasis n r).get i + θ) =
    (basisMatrix (r := r) (moment z w) *ᵥ cc) i
  rw [basisMatrix_moment_eq_eval_gram, ← Matrix.mulVec_mulVec, h]
  exact congrFun (moment_column_eq_eval z w θ) i

/-- Restricting points and basis monomials restricts the corresponding rows
and columns of the evaluation matrix. -/
theorem evaluationMatrix_comp_rows {n r s : ℕ} (z : Fin r → Fin n → ℂ)
    (row : Fin s → Fin r) (col : BasisIndex n s → BasisIndex n r)
    (hcol : ∀ j, (monomialBasis n r).get (col j) = (monomialBasis n s).get j) :
    evaluationMatrix (z ∘ row) = (evaluationMatrix z).submatrix row col := by
  ext k j
  change monomialEvaluation (z (row k)) ((monomialBasis n s).get j) =
    monomialEvaluation (z (row k)) ((monomialBasis n r).get (col j))
  rw [hcol]

/-- The smaller Hankel matrix is the weighted Gram matrix of the selected
minor. The equivalence reindexes the selected points by smaller basis indices. -/
theorem basisMatrix_moment_restrict_eq_eval_gram {n r s : ℕ}
    (z : Fin r → Fin n → ℂ) (w : Fin r → ℂ)
    (e : Fin s ≃ BasisIndex n s) (row : BasisIndex n s → Fin r)
    (col : BasisIndex n s → BasisIndex n r)
    (hcol : ∀ j, (monomialBasis n r).get (col j) = (monomialBasis n s).get j) :
    basisMatrix (r := s) (moment (z ∘ row ∘ e) (w ∘ row ∘ e)) =
      ((evaluationMatrix z).submatrix row col)ᵀ *
        Matrix.diagonal (w ∘ row) * (evaluationMatrix z).submatrix row col := by
  let B := (evaluationMatrix z).submatrix row col
  have hEval : evaluationMatrix (z ∘ row ∘ e) = B.submatrix e id :=
    evaluationMatrix_comp_rows z (row ∘ e) col hcol
  have hDiag : Matrix.diagonal (w ∘ row ∘ e) =
      (Matrix.diagonal (w ∘ row)).submatrix e e :=
    (Matrix.submatrix_diagonal_equiv (w ∘ row) e).symm
  change _ = Bᵀ * Matrix.diagonal (w ∘ row) * B
  rw [basisMatrix_moment_eq_eval_gram, hEval, hDiag]
  simp only [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

theorem basisMatrix_moment_restrict_det_ne_zero {n r s : ℕ}
    (z : Fin r → Fin n → ℂ) (w : Fin r → ℂ) (hw : ∀ k, w k ≠ 0)
    (e : Fin s ≃ BasisIndex n s) (row : BasisIndex n s → Fin r)
    (col : BasisIndex n s → BasisIndex n r)
    (hcol : ∀ j, (monomialBasis n r).get (col j) = (monomialBasis n s).get j)
    (hMinor : ((evaluationMatrix z).submatrix row col).det ≠ 0) :
    (basisMatrix (r := s) (moment (z ∘ row ∘ e) (w ∘ row ∘ e))).det ≠ 0 := by
  rw [basisMatrix_moment_restrict_eq_eval_gram z w e row col hcol, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  exact mul_ne_zero (mul_ne_zero hMinor (Finset.prod_ne_zero_iff.mpr (fun i _ => hw (row i))))
    hMinor

/-- Select a nonsingular evaluation minor and use its points and weights for
a moment witness on the smaller basis. -/
theorem exists_restricted_moment_witness {n r s : ℕ}
    (z : Fin r → Fin n → ℂ) (w : Fin r → ℂ) (hw : ∀ k, w k ≠ 0)
    (hH : (basisMatrix (r := r) (moment z w)).det ≠ 0)
    (e : Fin s ≃ BasisIndex n s) (col : BasisIndex n s ↪ BasisIndex n r)
    (hcol : ∀ j, (monomialBasis n r).get (col j) = (monomialBasis n s).get j) :
    ∃ row : BasisIndex n s ↪ Fin r,
      ((evaluationMatrix z).submatrix row col).det ≠ 0 ∧
      (∀ k, (w ∘ row ∘ e) k ≠ 0) ∧
      (basisMatrix (r := s) (moment (z ∘ row ∘ e) (w ∘ row ∘ e))).det ≠ 0 := by
  obtain ⟨row, hMinor⟩ := exists_rows_det_submatrix_ne_zero_of_linearIndependent_col
    (evaluationMatrix z) (evaluationMatrix_linearIndependent_col z w hH) col
  exact ⟨row, hMinor, fun k => hw (row (e k)),
    basisMatrix_moment_restrict_det_ne_zero z w hw e row col hcol hMinor⟩

theorem det_evaluationMatrix_reindex_ne_zero {n r : ℕ}
    (z : Fin r → Fin n → ℂ) (w : Fin r → ℂ) (e : Fin r ≃ BasisIndex n r)
    (hH : (basisMatrix (r := r) (moment z w)).det ≠ 0) :
    ((evaluationMatrix z).submatrix e.symm id).det ≠ 0 := by
  have hz : z ∘ e.symm ∘ e = z := by
    funext i
    simp
  have hw : w ∘ e.symm ∘ e = w := by
    funext i
    simp
  have hGram := basisMatrix_moment_restrict_eq_eval_gram z w e e.symm id (fun _ => rfl)
  rw [hz, hw] at hGram
  rw [hGram, Matrix.det_mul] at hH
  exact right_ne_zero_of_mul hH

/-- Solve the point interpolation system after matching point indices to
basis indices. -/
noncomputable def evaluationCoefficients {n r : ℕ}
    (z : Fin r → Fin n → ℂ) (e : Fin r ≃ BasisIndex n r) (θ : Exponents n) :
    BasisIndex n r → ℂ :=
  ((evaluationMatrix z).submatrix e.symm id)⁻¹ *ᵥ (pointEvaluations z θ ∘ e.symm)

theorem evaluationCoefficients_spec {n r : ℕ}
    (z : Fin r → Fin n → ℂ) (e : Fin r ≃ BasisIndex n r)
    (h : ((evaluationMatrix z).submatrix e.symm id).det ≠ 0) (θ : Exponents n) :
    evaluationMatrix z *ᵥ evaluationCoefficients z e θ = pointEvaluations z θ := by
  funext i
  have heval := congrFun
    (mulVec_inv_mulVec_of_det_ne_zero _ h (pointEvaluations z θ ∘ e.symm)) (e i)
  change (evaluationMatrix z *ᵥ evaluationCoefficients z e θ) (e.symm (e i)) =
    pointEvaluations z θ (e.symm (e i)) at heval
  rwa [Equiv.symm_apply_apply] at heval

theorem evaluationCoefficients_basis_get {n r : ℕ}
    (z : Fin r → Fin n → ℂ) (e : Fin r ≃ BasisIndex n r)
    (h : ((evaluationMatrix z).submatrix e.symm id).det ≠ 0) (j : BasisIndex n r) :
    evaluationCoefficients z e ((monomialBasis n r).get j) = Pi.single j 1 :=
  submatrix_inv_mulVec_selected_column (evaluationMatrix z) e.symm id h j

theorem evaluationCoefficients_restrict_eq {n r s : ℕ}
    (z : Fin r → Fin n → ℂ) (e : Fin s ≃ BasisIndex n s)
    (row : BasisIndex n s → Fin r) (col : BasisIndex n s → BasisIndex n r)
    (hcol : ∀ j, (monomialBasis n r).get (col j) = (monomialBasis n s).get j)
    (θ : Exponents n) :
    evaluationCoefficients (z ∘ row ∘ e) e θ =
      ((evaluationMatrix z).submatrix row col)⁻¹ *ᵥ (pointEvaluations z θ ∘ row) := by
  have hEval : (evaluationMatrix (z ∘ row ∘ e)).submatrix e.symm id =
      (evaluationMatrix z).submatrix row col := by
    rw [evaluationMatrix_comp_rows z (row ∘ e) col hcol]
    ext i j
    simp [Function.comp_apply]
  have hValues : pointEvaluations (z ∘ row ∘ e) θ ∘ e.symm =
      pointEvaluations z θ ∘ row := by
    funext i
    simp [pointEvaluations]
  rw [evaluationCoefficients, hEval, hValues]

/-- The smaller coefficient vector is the linear combination of the smaller
interpolants of the large basis monomials, with the large interpolation
coefficients. -/
theorem evaluationCoefficients_restrict_comp {n r s : ℕ}
    (z : Fin r → Fin n → ℂ) (e : Fin s ≃ BasisIndex n s)
    (row : BasisIndex n s → Fin r) (col : BasisIndex n s → BasisIndex n r)
    (hcol : ∀ j, (monomialBasis n r).get (col j) = (monomialBasis n s).get j)
    (θ : Exponents n) (cc : BasisIndex n r → ℂ)
    (h : evaluationMatrix z *ᵥ cc = pointEvaluations z θ) :
    evaluationCoefficients (z ∘ row ∘ e) e θ =
      ∑ j : BasisIndex n r, cc j •
        evaluationCoefficients (z ∘ row ∘ e) e ((monomialBasis n r).get j) := by
  simp only [evaluationCoefficients_restrict_eq z e row col hcol]
  exact submatrix_inv_mulVec_comp_of_mulVec_eq (evaluationMatrix z) row col h

end OMA.S_arxiv_2506_22564

namespace MomentRankHeredity

open OMA.S_arxiv_2506_22564 Finset
open scoped BigOperators

private def affines (n : ℕ) : List (Exponents n) :=
  0 :: (List.finRange n).map variableExponent

private def quadratics (n : ℕ) : List (Exponents n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => i ≤ j).map fun j => variableExponent i + variableExponent j

private theorem monomialBasis_eq_take (n r : ℕ) :
    monomialBasis n r = ((affines n) ++ quadratics n).take r := rfl

@[simp] private theorem affines_length (n : ℕ) : (affines n).length = n + 1 := by simp [affines]

private theorem length_filter_from {n : ℕ} (i : Fin n) :
    ((List.finRange n).filter fun j => i ≤ j).length = n - i.val := by
  classical
  have agree : ((List.finRange n).filter fun j => i ≤ j).toFinset = Ici i := by
    ext j
    simp
  rw [← Fin.card_Ici i, ← agree, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]

private theorem quadratics_length (n : ℕ) :
    (quadratics n).length = ∑ i : Fin n, (n - i.val) := by
  unfold quadratics
  rw [List.length_flatMap]
  simp only [List.length_map]
  have eq : (fun i : Fin n => ((List.finRange n).filter fun j => i ≤ j).length) =
      fun i => n - i.val := funext length_filter_from
  rw [eq]
  simp [List.finRange, List.map_ofFn, List.sum_ofFn, Function.comp_def]

private theorem fullBasis_length (n : ℕ) :
    ((affines n) ++ quadratics n).length = blockRank n n := by
  rw [List.length_append, affines_length, quadratics_length, Fin.sum_univ_eq_sum_range]
  unfold blockRank
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero]
  have eq : ∑ x ∈ range n, (n + 1 - (x + 1)) = ∑ x ∈ range n, (n - x) := by
    apply Finset.sum_congr rfl
    intro x hx
    omega
  rw [eq]
  omega

theorem blockRank_mono_right (n : ℕ) {c d : ℕ} (le : c ≤ d) :
    blockRank n c ≤ blockRank n d := by
  unfold blockRank
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))

theorem basis_length_at_most_block {n c r : ℕ} (hc : c ≤ n) (hr : r ≤ blockRank n c) :
    (monomialBasis n r).length = r := by
  rw [monomialBasis_eq_take, List.length_take, fullBasis_length, Nat.min_eq_left]
  exact hr.trans (blockRank_mono_right _ hc)

/-- Smaller bases are initial sublists of the larger one. -/
theorem basis_prefix {n r R : ℕ} (hr : r ≤ R) :
    (monomialBasis n R).take r = monomialBasis n r := by
  rw [monomialBasis_eq_take, monomialBasis_eq_take, List.take_take, Nat.min_eq_left hr]

theorem basis_size_mono {n r R : ℕ} (hr : r ≤ R) :
    (monomialBasis n r).length ≤ (monomialBasis n R).length := by
  rw [← basis_prefix (n := n) hr]
  exact List.length_take_le' _ _

def basisIndexEmbedding {n r R : ℕ} (hr : r ≤ R) : BasisIndex n r ↪ BasisIndex n R :=
  Fin.castLEEmb (basis_size_mono (n := n) hr)

theorem get_basisIndexEmbedding {n r R : ℕ} (hr : r ≤ R) (i : BasisIndex n r) :
    (monomialBasis n R).get (basisIndexEmbedding hr i) = (monomialBasis n r).get i := by
  have hi : i.val < ((monomialBasis n R).take r).length := by
    rw [basis_prefix hr]
    exact i.isLt
  have eq := List.getElem_take (h := hi)
  simpa [basis_prefix hr, basisIndexEmbedding, List.get_eq_getElem] using eq.symm

theorem quadratic_mem_mono {n r R : ℕ} (hr : r ≤ R) {α : Exponents n}
    (mem : InQuadraticBasis (r := r) α) : InQuadraticBasis (r := R) α := by
  refine ⟨List.mem_of_mem_take (i := r) ?_, mem.2⟩
  rw [basis_prefix (n := n) hr]
  exact mem.1

theorem affine_mem_basis {n r : ℕ} (hr : n + 1 ≤ r) {α : Exponents n} (ha : α ∈ affines n) :
    α ∈ monomialBasis n r := by
  have inc : (monomialBasis n r).take (n + 1) = affines n := by
    rw [basis_prefix (n := n) hr, monomialBasis_eq_take,
      List.take_append_of_le_length (by simp), ← affines_length n, List.take_length]
  exact List.mem_of_mem_take (inc.symm ▸ ha)

theorem zero_mem_basis {n r : ℕ} (hr : n + 1 ≤ r) : 0 ∈ monomialBasis n r :=
  affine_mem_basis hr (by simp [affines])

theorem var_mem_basis {n r : ℕ} (hr : n + 1 ≤ r) (i : Fin n) :
    variableExponent i ∈ monomialBasis n r :=
  affine_mem_basis hr (by simp [affines])

theorem degree_le_one_mem_basis {n r : ℕ} (hr : n + 1 ≤ r) {α : Exponents n}
    (inFull : α ∈ (affines n) ++ quadratics n) (deg : degree α ≤ 1) :
    α ∈ monomialBasis n r := by
  rcases List.mem_append.mp inFull with ha | hq
  · exact affine_mem_basis hr ha
  · simp only [quadratics, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨i, _, j, _, rfl⟩ := hq
    simp [degree_add] at deg

theorem no_quadratics_below_affines {n r : ℕ} (small : r ≤ n + 1)
    {α : Exponents n} : ¬ InQuadraticBasis (r := r) α := by
  rintro ⟨mem, degreeTwo⟩
  rw [monomialBasis_eq_take, List.take_append_of_le_length (by simpa using small)] at mem
  have ha := List.mem_of_mem_take mem
  simp only [affines, List.mem_cons, List.mem_map] at ha
  rcases ha with rfl | ⟨i, _, rfl⟩
  · simp [degree] at degreeTwo
  · simp at degreeTwo

theorem low_degree_basis_mem_small {n r R : ℕ} (hr : n + 1 ≤ r)
    (j : BasisIndex n R) (deg : degree ((monomialBasis n R).get j) ≤ 1) :
    (monomialBasis n R).get j ∈ monomialBasis n r := by
  refine degree_le_one_mem_basis hr ?_ deg
  have hj := List.get_mem (monomialBasis n R) j
  exact List.mem_of_mem_take
    (show (monomialBasis n R).get j ∈ ((affines n) ++ quadratics n).take R from hj)


end MomentRankHeredity

namespace MomentRankHeredity

variable {ι β : Type*}

/-- Evaluate a five-variable functional on a list of exactly five arguments. -/
def onFive [Zero β] (f : ι → ι → ι → ι → ι → β) : List ι → β
  | [a, b, c, d, e] => f a b c d e
  | _ => 0

private theorem onFive_swap_context [Zero β] {f : ι → ι → ι → ι → ι → β}
    (first : ∀ a b c d e, f a b c d e = f b a c d e)
    (left : ∀ a b c d e, f a b c d e = f a c b d e)
    (right : ∀ a b c d e, f a b c d e = f a b c e d)
    (pairs : ∀ a b c d e, f a b c d e = f a d e b c)
    (pre post : List ι) (a b : ι) (length : pre.length + post.length = 3) :
    onFive f (pre ++ a :: b :: post) = onFive f (pre ++ b :: a :: post) := by
  have ex₂ (i j k l m : ι) : f i j k l m = f k j i l m :=
    (left i j k l m).trans ((first i k j l m).trans (left k i j l m))
  have ex₃ (i j k l m : ι) : f i j k l m = f l j k i m :=
    (pairs i j k l m).trans ((first i l m j k).trans (pairs l i m j k))
  have middle (i j k l m : ι) : f i j k l m = f i j l k m :=
    (ex₂ i j k l m).trans ((ex₃ k j i l m).trans (ex₂ l j i k m))
  have bound : pre.length ≤ 3 := by omega
  interval_cases h : pre.length
  · have eq : pre = [] := List.length_eq_zero_iff.mp h
    obtain ⟨c, d, e, eq'⟩ := List.length_eq_three.mp (show post.length = 3 by omega)
    simp only [eq, eq', List.nil_append, onFive]
    exact first a b c d e
  · obtain ⟨i, eq⟩ := List.length_eq_one_iff.mp h
    obtain ⟨d, e, eq'⟩ := List.length_eq_two.mp (show post.length = 2 by omega)
    simpa only [eq, eq', List.cons_append, List.nil_append, onFive] using left i a b d e
  · obtain ⟨i, j, eq⟩ := List.length_eq_two.mp h
    obtain ⟨e, eq'⟩ := List.length_eq_one_iff.mp (show post.length = 1 by omega)
    simpa only [eq, eq', List.cons_append, List.nil_append, onFive] using middle i j a b e
  · obtain ⟨i, j, k, eq⟩ := List.length_eq_three.mp h
    have eq' : post = [] := List.length_eq_zero_iff.mp (by omega)
    simpa only [eq, eq', List.cons_append, List.nil_append, onFive] using right i j k a b

/-- Pair symmetry, pair exchange and interchange of the singleton with a pair endpoint
imply full symmetry of the resulting quintic functional. -/
theorem onFive_perm [Zero β] {f : ι → ι → ι → ι → ι → β}
    (first : ∀ a b c d e, f a b c d e = f b a c d e)
    (left : ∀ a b c d e, f a b c d e = f a c b d e)
    (right : ∀ a b c d e, f a b c d e = f a b c e d)
    (pairs : ∀ a b c d e, f a b c d e = f a d e b c)
    {u v : List ι} (same : u.Perm v) (length : u.length = 5) :
    onFive f u = onFive f v := by
  suffices ∀ pre : List ι, pre.length + u.length = 5 →
      onFive f (pre ++ u) = onFive f (pre ++ v) by
    simpa using this [] (by simpa using length)
  clear length
  induction same with
  | nil => intro pre _; rfl
  | @cons a u v same ih =>
    intro pre h
    have concat : (pre ++ [a]).length + u.length = 5 := by
      simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
      omega
    simpa only [List.append_assoc, List.singleton_append] using ih (pre ++ [a]) concat
  | swap a b tail =>
    intro pre h
    exact onFive_swap_context first left right pairs pre tail b a (by
      simp only [List.length_cons] at h
      omega)
  | trans hu hv ihu ihv =>
    intro pre h
    exact (ihu pre h).trans (ihv pre (by simpa only [← hu.length_eq] using h))

/-- Exponents of the monomial formed by the listed variable indices. -/
def exponentOf [DecidableEq ι] (indices : List ι) : ι → ℕ :=
  fun i => indices.count i

theorem onFive_same_exponents [DecidableEq ι] [Zero β]
    {f : ι → ι → ι → ι → ι → β}
    (first : ∀ a b c d e, f a b c d e = f b a c d e)
    (left : ∀ a b c d e, f a b c d e = f a c b d e)
    (right : ∀ a b c d e, f a b c d e = f a b c e d)
    (pairs : ∀ a b c d e, f a b c d e = f a d e b c)
    {u v : List ι} (same : exponentOf u = exponentOf v) (length : u.length = 5) :
    onFive f u = onFive f v :=
  onFive_perm first left right pairs (List.perm_iff_count.mpr fun i => congrFun same i) length


end MomentRankHeredity

namespace MomentRankHeredity

open OMA.S_arxiv_2506_22564
open scoped BigOperators

abbrev QuadIndex (n r : ℕ) :=
  {q : BasisIndex n r // degree ((monomialBasis n r).get q) = 2}

def quad {n r : ℕ} (q : QuadIndex n r) : Exponents n :=
  (monomialBasis n r).get q.val

abbrev Projection (n r : ℕ) := Exponents n → QuadIndex n r → ℂ

def pair {n : ℕ} (i j : Fin n) : Exponents n :=
  variableExponent i + variableExponent j

theorem pair_comm {n : ℕ} (i j : Fin n) : pair i j = pair j i := by
  exact add_comm _ _

theorem quad_mem {n r : ℕ} (q : QuadIndex n r) : InQuadraticBasis (r := r) (quad q) :=
  ⟨List.get_mem _ _, q.property⟩

theorem quad_of_mem {n r : ℕ} {α : Exponents n} (h : InQuadraticBasis (r := r) α) :
    ∃ q : QuadIndex n r, quad q = α := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp h.1
  exact ⟨⟨i, hi.symm ▸ h.2⟩, hi⟩

theorem inQuadraticBasis_pair {n r : ℕ} {α : Exponents n}
    (h : InQuadraticBasis (r := r) α) : ∃ i j : Fin n, α = pair i j := by
  have membership := List.mem_of_mem_take h.1
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at membership
  rcases membership with eq | ⟨i, _, eq⟩ | ⟨i, _, j, _, eq⟩
  · subst α
    have deg := h.2
    simp [degree] at deg
  · subst α
    have deg := h.2
    simp at deg
  · exact ⟨i, j, eq.symm⟩

/-- Linear evaluation on a product of one fixed quadratic, one linear monomial, and
one projected quadratic. -/
noncomputable def rowEval {n r : ℕ} (y : Exponents n → ℂ) (p : Projection n r)
    (α : Exponents n) (i : Fin n) (θ : Exponents n) : ℂ :=
  ∑ q : QuadIndex n r, y (α + variableExponent i + quad q) * p θ q

/-- The E1 and E2 identities taken together, including cases when both quadratics
are already in the basis. -/
def HasExchanges {n r : ℕ} (y : Exponents n → ℂ) (p : Projection n r) : Prop :=
  ∀ a : QuadIndex n r, ∀ i j k : Fin n,
    rowEval y p (quad a) i (pair k j) = rowEval y p (quad a) j (pair k i)

/-- Projection fixes each quadratic basis element, expressed in its own coordinates. -/
def FixesBasis {n r : ℕ} (p : Projection n r) : Prop :=
  ∀ a b : QuadIndex n r, p (quad a) b = if b = a then 1 else 0

theorem rowEval_fixed {n r : ℕ} {p : Projection n r} {y : Exponents n → ℂ}
    (fix : FixesBasis p) (α : Exponents n) (i : Fin n) (q : QuadIndex n r) :
    rowEval y p α i (quad q) = y (α + variableExponent i + quad q) := by
  classical
  simp only [rowEval, fix q, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Quintic functional obtained by projecting each quadratic factor to the smaller basis. -/
noncomputable def quintic {n r : ℕ} (y : Exponents n → ℂ) (p : Projection n r)
    (i j k l m : Fin n) : ℂ :=
  ∑ a : QuadIndex n r, ∑ b : QuadIndex n r,
    p (pair j k) a * p (pair l m) b * y (variableExponent i + quad a + quad b)

private theorem quintic_row {n r : ℕ} (y : Exponents n → ℂ) (p : Projection n r)
    (i j k l m : Fin n) :
    quintic y p i j k l m = ∑ b : QuadIndex n r, p (pair l m) b *
      rowEval y p (quad b) i (pair k j) := by
  classical
  rw [quintic, Finset.sum_comm]
  simp only [rowEval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [show variableExponent i + quad a + quad b = quad b + variableExponent i + quad a by ac_rfl,
    pair_comm j k]
  ring

private theorem quintic_swap_01 {n r : ℕ} {y : Exponents n → ℂ} {p : Projection n r}
    (ex : HasExchanges y p) (i j k l m : Fin n) :
    quintic y p i j k l m = quintic y p j i k l m := by
  rw [quintic_row, quintic_row]
  exact Finset.sum_congr rfl fun b _ => by rw [ex b i j k]

private theorem quintic_swap_12 {n r : ℕ} (y : Exponents n → ℂ) (p : Projection n r)
    (i j k l m : Fin n) : quintic y p i j k l m = quintic y p i k j l m := by
  simp only [quintic, pair_comm j k]

private theorem quintic_swap_34 {n r : ℕ} (y : Exponents n → ℂ) (p : Projection n r)
    (i j k l m : Fin n) : quintic y p i j k l m = quintic y p i j k m l := by
  simp only [quintic, pair_comm l m]

private theorem quintic_swap_pairs {n r : ℕ} (y : Exponents n → ℂ) (p : Projection n r)
    (i j k l m : Fin n) : quintic y p i j k l m = quintic y p i l m j k := by
  classical
  rw [quintic, quintic, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [show variableExponent i + quad b + quad a = variableExponent i + quad a + quad b by ac_rfl,
    mul_comm (p (pair j k) b) (p (pair l m) a)]

theorem quintic_same_exponents {n r : ℕ} {y : Exponents n → ℂ} {p : Projection n r}
    (ex : HasExchanges y p) {u v : List (Fin n)}
    (same : exponentOf u = exponentOf v) (length : u.length = 5) :
    onFive (quintic y p) u = onFive (quintic y p) v :=
  onFive_same_exponents (quintic_swap_01 ex) (quintic_swap_12 y p)
    (quintic_swap_34 y p) (quintic_swap_pairs y p) same length

private theorem exponentOf_eq_sum {n : ℕ} (l : List (Fin n)) :
    exponentOf l = (l.map variableExponent).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext i
    have eq := congrFun ih i
    change l.count i = _ at eq
    simp only [exponentOf, List.count_cons, List.map_cons, List.sum_cons, Pi.add_apply, variableExponent]
    rw [eq]
    by_cases h : i = a <;> simp [h, Ne.symm, add_comm]

theorem exponentOf_five {n : ℕ} (i j k l m : Fin n) :
    exponentOf [i, j, k, l, m] = variableExponent i + pair j k + pair l m := by
  rw [exponentOf_eq_sum]
  simp [pair, add_assoc]

/-- The lifted functional is defined only on quintics in the larger support. -/
noncomputable def lifted {n r R : ℕ} (y : Exponents n → ℂ) (p : Projection n r) :
    Exponents n → ℂ := by
  classical
  exact fun γ =>
    if IsMomentVariable R γ then
      if h : ∃ l : List (Fin n), l.length = 5 ∧ exponentOf l = γ then
        onFive (quintic y p) h.choose
      else 0
    else 0

theorem lifted_outside {n r R : ℕ} (y : Exponents n → ℂ) (p : Projection n r)
    {γ : Exponents n} (notMem : ¬ IsMomentVariable R γ) : lifted (R := R) y p γ = 0 := by
  classical
  simp [lifted, notMem]

theorem lifted_on_pairs {n r R : ℕ} {y : Exponents n → ℂ} {p : Projection n r}
    (ex : HasExchanges y p) (i j k l m : Fin n)
    (mem : IsMomentVariable R (variableExponent i + pair j k + pair l m)) :
    lifted (R := R) y p (variableExponent i + pair j k + pair l m) = quintic y p i j k l m := by
  classical
  let γ := variableExponent i + pair j k + pair l m
  have h : ∃ l : List (Fin n), l.length = 5 ∧ exponentOf l = γ :=
    ⟨[i, j, k, l, m], rfl, exponentOf_five i j k l m⟩
  change IsMomentVariable R γ at mem
  change lifted (R := R) y p γ = _
  simp only [lifted, if_pos mem, dif_pos h]
  have same := h.choose_spec.2.trans (exponentOf_five i j k l m).symm
  exact quintic_same_exponents ex same h.choose_spec.1

/-- Evaluating the lift on a monomial from the larger basis agrees with projecting both
of its quadratic factors down to the smaller basis. -/
theorem lifted_on_basis {n r R : ℕ} {y : Exponents n → ℂ} {p : Projection n r}
    (ex : HasExchanges y p) (i : Fin n) (a b : QuadIndex n R) :
    lifted (R := R) y p (variableExponent i + quad a + quad b) =
      ∑ a' : QuadIndex n r, ∑ b' : QuadIndex n r,
        p (quad a) a' * p (quad b) b' * y (variableExponent i + quad a' + quad b') := by
  obtain ⟨j, k, h⟩ := inQuadraticBasis_pair (quad_mem a)
  obtain ⟨l, m, g⟩ := inQuadraticBasis_pair (quad_mem b)
  have inside : IsMomentVariable R (variableExponent i + quad a + quad b) :=
    ⟨quad a, quad b, i, quad_mem a, quad_mem b, by ac_rfl⟩
  rw [h, g] at inside ⊢
  exact lifted_on_pairs ex i j k l m inside


end MomentRankHeredity

namespace MomentRankHeredity

open OMA.S_arxiv_2506_22564
open scoped BigOperators

/-- All bordered columns obey the chosen coefficient equations. -/
def FitsMoments {n r : ℕ} (m : Exponents n → ℂ)
    (coeff : Exponents n → BasisIndex n r → ℂ) : Prop :=
  ∀ θ i, m ((monomialBasis n r).get i + θ) =
    ∑ j, (basisMatrix (r := r) m) i j * coeff θ j

def quadraticProjection {n r : ℕ} (coeff : Exponents n → BasisIndex n r → ℂ) :
    Projection n r := fun θ q => coeff θ q.val

theorem linearPart_rowEval {n r : ℕ} {m : Exponents n → ℂ}
    {coeff : Exponents n → BasisIndex n r → ℂ}
    (fits : FitsMoments m coeff) (y : Exponents n → ℂ) {α : Exponents n}
    (ha : degree α = 2) (i j k : Fin n) :
    linearPart r m y (α + variableExponent i) (pair k j) =
      (basisMatrix (r := r) m).det *
        (y (α + variableExponent i + pair k j) -
          rowEval y (quadraticProjection coeff) α i (pair k j)) := by
  classical
  rw [linearPart_eq_det_mul_sub m y _ _ (by simp [degree_add, ha])
    (by simp [pair, degree_add]) _ (fits (pair k j))]
  unfold rowEval
  rw [← Finset.sum_subtype_eq_sum_filter]
  simp only [Finset.subtype_univ, quad, quadraticProjection]

theorem exchanges_of_rows {n r : ℕ} {m y : Exponents n → ℂ}
    {coeff : Exponents n → BasisIndex n r → ℂ}
    (det : (basisMatrix (r := r) m).det ≠ 0) (fits : FitsMoments m coeff)
    (varInBasis : ∀ k : Fin n, variableExponent k ∈ monomialBasis n r)
    (fix : FixesBasis (quadraticProjection coeff))
    (e1 : SatisfiesE1 r m y) (e2 : SatisfiesE2 r m y) :
    HasExchanges y (quadraticProjection coeff) := by
  intro a i j k
  let p := quadraticProjection coeff
  let α := quad a
  have ha : degree α = 2 := a.property
  have sameMonomial :
      α + variableExponent i + pair k j = α + variableExponent j + pair k i := by
    unfold pair
    ac_rfl
  have fixed (l : Fin n) {θ : Exponents n} (inBasis : InQuadraticBasis (r := r) θ) :
      rowEval y p α l θ = y (α + variableExponent l + θ) := by
    obtain ⟨b, rfl⟩ := quad_of_mem inBasis
    exact rowEval_fixed fix α l b
  have mixed (u v : Fin n)
      (hu : InQuadraticBasis (r := r) (pair k u)) (hv : ¬ InQuadraticBasis (r := r) (pair k v)) :
      rowEval y p α u (pair k v) = y (α + variableExponent u + pair k v) := by
    have ne : u ≠ v := fun eq => hv (eq ▸ hu)
    have row := e1 α (quad_mem a) k (varInBasis k) u v ne hu hv
    change linearPart r m y (α + variableExponent u) (pair k v) = 0 at row
    rw [linearPart_rowEval fits y ha u v k] at row
    exact (sub_eq_zero.mp ((mul_eq_zero.mp row).resolve_left det)).symm
  have missing (u v : Fin n) (uv : u < v) (hu : ¬ InQuadraticBasis (r := r) (pair k u))
      (hv : ¬ InQuadraticBasis (r := r) (pair k v)) :
      rowEval y p α u (pair k v) = rowEval y p α v (pair k u) := by
    have row := e2 α (quad_mem a) k (varInBasis k) u v uv hu hv
    change linearPart r m y (α + variableExponent u) (pair k v) =
      linearPart r m y (α + variableExponent v) (pair k u) at row
    rw [linearPart_rowEval fits y ha u v k, linearPart_rowEval fits y ha v u k,
      show α + variableExponent u + pair k v = α + variableExponent v + pair k u by
        unfold pair; ac_rfl] at row
    exact sub_right_inj.mp (mul_left_cancel₀ det row)
  by_cases hi : InQuadraticBasis (r := r) (pair k i)
  · by_cases hj : InQuadraticBasis (r := r) (pair k j)
    · exact (fixed i hj).trans ((congrArg y sameMonomial).trans (fixed j hi).symm)
    · exact (mixed i j hi hj).trans ((congrArg y sameMonomial).trans (fixed j hi).symm)
  · by_cases hj : InQuadraticBasis (r := r) (pair k j)
    · exact (fixed i hj).trans ((congrArg y sameMonomial).trans (mixed j i hj hi).symm)
    · rcases lt_trichotomy i j with lt | rfl | gt
      · exact missing i j lt hi hj
      · rfl
      · exact (missing j i gt hj hi).symm

/-- Composing with the smaller interpolant is unchanged after applying the larger one. -/
def Compatible {n r R : ℕ} (big : Projection n R) (small : Projection n r) : Prop :=
  ∀ θ b, small θ b = ∑ c : QuadIndex n R, big θ c * small (quad c) b

theorem rowEval_lifted {n r R : ℕ} {y : Exponents n → ℂ} {big : Projection n R}
    {small : Projection n r} (ex : HasExchanges y small) (compat : Compatible big small)
    (a : QuadIndex n R) (i : Fin n) (θ : Exponents n) :
    rowEval (lifted (R := R) y small) big (quad a) i θ =
      ∑ b : QuadIndex n r, small (quad a) b * rowEval y small (quad b) i θ := by
  classical
  unfold rowEval
  have lhs : ∀ c : QuadIndex n R,
      lifted (R := R) y small (quad a + variableExponent i + quad c) =
        ∑ b : QuadIndex n r, ∑ d : QuadIndex n r,
          small (quad a) b * small (quad c) d * y (quad b + variableExponent i + quad d) := by
    intro c
    rw [add_comm (quad a) (variableExponent i), lifted_on_basis ex i a c]
    simp_rw [add_comm (variableExponent i) (quad _)]
  simp_rw [lhs, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [compat θ d, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- The lifted functional satisfies every larger E1 row. -/
theorem lifted_rows_E1 {n r R : ℕ} {y : Exponents n → ℂ} {m : Exponents n → ℂ}
    {coeff : Exponents n → BasisIndex n R → ℂ} {small : Projection n r}
    (ex : HasExchanges y small) (fits : FitsMoments m coeff)
    (compat : Compatible (quadraticProjection coeff) small) :
    SatisfiesE1 R m (lifted (R := R) y small) := by
  intro α ha k hk i j hij hi hj
  obtain ⟨a, rfl⟩ := quad_of_mem ha
  obtain ⟨b, hb⟩ := quad_of_mem hi
  change quad b = pair k i at hb
  change linearPart R m (lifted (R := R) y small) (quad a + variableExponent i) (pair k j) = 0
  have ha2 : degree (quad a) = 2 := a.property
  rw [linearPart_rowEval fits _ ha2 i j k, rowEval_lifted ex compat]
  have mon : quad a + variableExponent i + pair k j =
      variableExponent j + quad a + quad b := by
    rw [hb]
    unfold pair
    ac_rfl
  rw [mon, lifted_on_basis ex j a b]
  have eq :
      (∑ a' : QuadIndex n r, ∑ b' : QuadIndex n r,
        small (quad a) a' * small (quad b) b' * y (variableExponent j + quad a' + quad b')) =
      ∑ a' : QuadIndex n r, small (quad a) a' * rowEval y small (quad a') i (pair k j) := by
    apply Finset.sum_congr rfl
    intro a' _
    rw [ex a' i j k]
    simp only [rowEval, Finset.mul_sum, hb]
    apply Finset.sum_congr rfl
    intro b' _
    rw [add_comm (variableExponent j) (quad a')]
    ring
  rw [eq, sub_self, mul_zero]


end MomentRankHeredity

namespace MomentRankHeredity

open OMA.S_arxiv_2506_22564
open scoped BigOperators Matrix

private theorem coeff_fixes_quadratics {n r : ℕ}
    (z : Fin r → Fin n → ℂ) (e : Fin r ≃ BasisIndex n r)
    (h : ((evaluationMatrix z).submatrix e.symm id).det ≠ 0) :
    FixesBasis (quadraticProjection (evaluationCoefficients z e)) := by
  classical
  intro a b
  change evaluationCoefficients z e ((monomialBasis n r).get a.val) b.val = _
  rw [evaluationCoefficients_basis_get z e h]
  simp [Pi.single_apply, Subtype.ext_iff]

private theorem coeff_compatibility {n r R : ℕ} (hr : n + 1 ≤ r)
    (z : Fin R → Fin n → ℂ) (eR : Fin R ≃ BasisIndex n R)
    (er : Fin r ≃ BasisIndex n r) (row : BasisIndex n r → Fin R)
    (col : BasisIndex n r → BasisIndex n R)
    (hcol : ∀ j, (monomialBasis n R).get (col j) = (monomialBasis n r).get j)
    (hR : ((evaluationMatrix z).submatrix eR.symm id).det ≠ 0)
    (h : ((evaluationMatrix (z ∘ row ∘ er)).submatrix er.symm id).det ≠ 0) :
    Compatible (quadraticProjection (evaluationCoefficients z eR))
      (quadraticProjection (evaluationCoefficients (z ∘ row ∘ er) er)) := by
  classical
  intro θ b
  let cz := evaluationCoefficients z eR
  let cs := evaluationCoefficients (z ∘ row ∘ er) er
  have comp := congrFun (evaluationCoefficients_restrict_comp z er row col hcol θ
    (cz θ) (evaluationCoefficients_spec z eR hR θ)) b.val
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at comp
  change cs θ b.val = ∑ j : BasisIndex n R, cz θ j * cs ((monomialBasis n R).get j) b.val at comp
  change cs θ b.val =
    ∑ c : QuadIndex n R, cz θ c.val * cs ((monomialBasis n R).get c.val) b.val
  rw [comp]
  trans ∑ j ∈ Finset.univ.filter (fun j : BasisIndex n R =>
      degree ((monomialBasis n R).get j) = 2), cz θ j * cs ((monomialBasis n R).get j) b.val
  swap
  · rw [← Finset.sum_subtype_eq_sum_filter]
    simp only [Finset.subtype_univ]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : degree ((monomialBasis n R).get j) = 2
  · rw [if_pos hj]
  · rw [if_neg hj]
    have deg := degree_basis_get_le_two j
    obtain ⟨a, ha⟩ := List.mem_iff_get.mp
      (low_degree_basis_mem_small hr j (by omega))
    have ne : b.val ≠ a := by
      intro e
      have db := b.property
      rw [e, ha] at db
      exact hj db
    change cz θ j * cs ((monomialBasis n R).get j) b.val = 0
    rw [← ha]
    have fixed : cs ((monomialBasis n r).get a) = Pi.single a 1 :=
      evaluationCoefficients_basis_get _ er h a
    rw [fixed, Pi.single_eq_of_ne ne, mul_zero]

private def quadIndexEmbedding {n r R : ℕ} (le : r ≤ R) (q : QuadIndex n r) :
    QuadIndex n R :=
  ⟨basisIndexEmbedding le q.val, (get_basisIndexEmbedding le q.val).symm ▸ q.property⟩

private theorem quad_quadIndexEmbedding {n r R : ℕ} (le : r ≤ R) (q : QuadIndex n r) :
    quad (quadIndexEmbedding le q) = quad q :=
  get_basisIndexEmbedding le q.val

private theorem lifted_agrees {n r R : ℕ} (le : r ≤ R)
    {y : Exponents n → ℂ} {p : Projection n r} (ex : HasExchanges y p) (fix : FixesBasis p)
    {γ : Exponents n} (hγ : IsMomentVariable r γ) : lifted (R := R) y p γ = y γ := by
  classical
  obtain ⟨α, β, i, hα, hβ, rfl⟩ := hγ
  obtain ⟨a, rfl⟩ := quad_of_mem hα
  obtain ⟨b, rfl⟩ := quad_of_mem hβ
  have point := lifted_on_basis ex i (quadIndexEmbedding le a) (quadIndexEmbedding le b)
  simp only [quad_quadIndexEmbedding] at point
  rw [show quad a + quad b + variableExponent i = variableExponent i + quad a + quad b by ac_rfl,
    point]
  simp only [fix a, fix b, ite_mul, mul_ite, one_mul, zero_mul, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- An E1-efficient basis gives E1/E2 efficiency at every smaller rank. -/
theorem efficient_of_larger {n r R : ℕ}
    (lr : (monomialBasis n r).length = r) (lR : (monomialBasis n R).length = R)
    (le : r ≤ R) (hR : Efficient n R false) : Efficient n r true := by
  classical
  obtain ⟨z, w, hw, detR, injectR⟩ := hR
  let er : Fin r ≃ BasisIndex n r := finCongr lr.symm
  let eR : Fin R ≃ BasisIndex n R := finCongr lR.symm
  let col := basisIndexEmbedding (n := n) le
  have hcol : ∀ j, (monomialBasis n R).get (col j) = (monomialBasis n r).get j :=
    get_basisIndexEmbedding le
  obtain ⟨row, _, hws, detr⟩ := exists_restricted_moment_witness z w hw detR er col hcol
  let zs := z ∘ row ∘ er
  let ws := w ∘ row ∘ er
  refine ⟨zs, ws, hws, detr, ?_⟩
  intro y outside e1 e2
  by_cases hr : r ≤ n + 1
  · funext γ
    apply outside γ
    rintro ⟨α, _, _, hα, _, _⟩
    exact no_quadratics_below_affines hr hα
  have ha : n + 1 ≤ r := by omega
  have detEvalR := det_evaluationMatrix_reindex_ne_zero z w eR detR
  have detEvalr := det_evaluationMatrix_reindex_ne_zero zs ws er detr
  let big := evaluationCoefficients z eR
  let small := evaluationCoefficients zs er
  have fitsBig : FitsMoments (moment z w) big := fun θ i =>
    moment_interpolation_of_evaluation z w θ _ (evaluationCoefficients_spec z eR detEvalR θ) i
  have fitsSmall : FitsMoments (moment zs ws) small := fun θ i =>
    moment_interpolation_of_evaluation zs ws θ _ (evaluationCoefficients_spec zs er detEvalr θ) i
  have fix : FixesBasis (quadraticProjection small) := coeff_fixes_quadratics zs er detEvalr
  have compat : Compatible (quadraticProjection big) (quadraticProjection small) :=
    coeff_compatibility ha z eR er row col hcol detEvalR detEvalr
  have ex := exchanges_of_rows detr fitsSmall (var_mem_basis ha) fix e1 (e2 rfl)
  have vanishes := injectR (lifted (R := R) y (quadraticProjection small))
    (fun γ hγ => lifted_outside y (quadraticProjection small) hγ)
    (lifted_rows_E1 ex fitsBig compat) (by simp)
  funext γ
  by_cases hγ : IsMomentVariable r γ
  · exact (lifted_agrees le ex fix hγ).symm.trans (congrFun vanishes γ)
  · exact outside γ hγ

theorem conjecture_part_two :
    ∀ n r : ℕ,
      (∃ c : ℕ, 1 ≤ c ∧ c ≤ n ∧ r ≤ blockRank n c ∧
        Efficient n (blockRank n c) false) →
      Efficient n r true := by
  rintro n r ⟨c, _, hc, hr, hR⟩
  exact efficient_of_larger (basis_length_at_most_block hc hr)
    (basis_length_at_most_block hc le_rfl) hr hR


end MomentRankHeredity

theorem OMA.solution : OMA.R_arxiv_2506_22564_R1.H2 :=
  MomentRankHeredity.conjecture_part_two
