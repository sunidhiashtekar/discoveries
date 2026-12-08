import OMAStatements.S_mo_480034

/-!
# Spectral limits for random two-regular graphs

Credit: @sunidhiashtekar.

The proof compares the cutoff projection on each cycle with the sinc kernel.
Closed-walk sums are truncated uniformly before passing to the local limit.
A compactness argument then gives the common probability measures.
-/


section
-- Component from FiniteSpectrum.lean


namespace TwoRegularSpectralLimit

open Matrix

/-- The positive trace moments of the row and column Gram matrices agree. -/
private theorem trace_rectangular_powers {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (B : Matrix n m ℝ) (j : ℕ) :
    trace ((A * B) ^ (j + 1)) = trace ((B * A) ^ (j + 1)) := by
  have move (k : ℕ) : (A * B) ^ k * A = A * (B * A) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' (A * B), pow_succ' (B * A), Matrix.mul_assoc, ih]
      simp only [Matrix.mul_assoc]
  calc
    trace ((A * B) ^ (j + 1)) = trace (((A * B) ^ j * A) * B) := by
      rw [pow_succ, Matrix.mul_assoc]
    _ = trace (A * ((B * A) ^ j * B)) := by rw [move, Matrix.mul_assoc]
    _ = trace ((B * A) ^ (j + 1)) := by
      rw [trace_mul_comm, Matrix.mul_assoc, ← pow_succ]

end TwoRegularSpectralLimit

namespace TwoRegularSpectralLimit

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

private theorem opNorm_one_bound {n : Type*} [Fintype n] [DecidableEq n] :
    ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun _ => by simp)

private theorem opNorm_embedding {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (e : m → n) (he : Function.Injective e) :
    ‖(1 : Matrix n n ℝ).submatrix id e‖ ≤ 1 := by
  let E := (1 : Matrix n n ℝ).submatrix id e
  have hE : Eᴴ * E = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [E, Matrix.transpose_submatrix, Matrix.transpose_one]
    have hmul := Matrix.one_submatrix_mul e (.refl n) E
    simpa [E, Matrix.submatrix_submatrix, Matrix.submatrix_one (α := ℝ) e he] using hmul
  have hs := E.l2_opNorm_conjTranspose_mul_self
  rw [hE] at hs
  change ‖E‖ ≤ 1
  nlinarith [opNorm_one_bound (n := m), norm_nonneg E]

/-- Taking a rectangular block cannot increase the operator norm. -/
private theorem opNorm_submatrix_le {m n r s : Type*} [Fintype m] [Fintype n] [Fintype r]
    [Fintype s] [DecidableEq m] [DecidableEq n] [DecidableEq r] [DecidableEq s]
    (A : Matrix r s ℝ) (f : m → r) (g : n → s) (hf : Function.Injective f)
    (hg : Function.Injective g) : ‖A.submatrix f g‖ ≤ ‖A‖ := by
  let E := (1 : Matrix r r ℝ).submatrix id f
  let F := (1 : Matrix s s ℝ).submatrix id g
  have hEt : ‖Eᵀ‖ ≤ 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    exact opNorm_embedding f hf
  have hF : ‖F‖ ≤ 1 := opNorm_embedding g hg
  have heq : A.submatrix f g = Eᵀ * A * F := by
    have hleft : Eᵀ * A = A.submatrix f id := by
      simpa [E, transpose_submatrix] using one_submatrix_mul f (.refl r) A
    rw [hleft]
    simpa [F, Matrix.submatrix_submatrix] using
      (mul_submatrix_one (.refl s) g (A.submatrix f id)).symm
  rw [heq]
  calc
    _ ≤ ‖Eᵀ * A‖ * ‖F‖ := l2_opNorm_mul _ _
    _ ≤ ‖Eᵀ * A‖ := mul_le_of_le_one_right (norm_nonneg _) hF
    _ ≤ ‖Eᵀ‖ * ‖A‖ := l2_opNorm_mul _ _
    _ ≤ ‖A‖ := mul_le_of_le_one_left (norm_nonneg _) hEt

/-- A square matrix with orthonormal columns is an operator contraction. -/
private theorem opNorm_of_orthonormal {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : Aᵀ * A = 1) : ‖A‖ ≤ 1 := by
  have hs := A.l2_opNorm_conjTranspose_mul_self
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hA] at hs
  nlinarith [opNorm_one_bound (n := n), norm_nonneg A]

/-- Every eigenvalue of a positive semidefinite contraction lies in the unit interval. -/
private theorem eigenvalue_mem_unitInterval {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.PosSemidef) (h : ‖A‖ ≤ 1) (i : n) :
    hA.isHermitian.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨hA.eigenvalues_nonneg i, ?_⟩
  calc
    _ ≤ ‖hA.isHermitian.eigenvalues i‖ := le_abs_self _
    _ ≤ ‖A‖ * ‖(1 : Matrix n n ℝ)‖ :=
      spectrum.norm_le_norm_mul_of_mem (hA.isHermitian.eigenvalues_mem_spectrum_real i)
    _ ≤ 1 := mul_le_one₀ h (norm_nonneg _) opNorm_one_bound

/-- A power trace is the sum of the same powers of the eigenvalues. -/
private theorem trace_pow_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.IsHermitian) (j : ℕ) :
    (A ^ j).trace = ∑ i, hA.eigenvalues i ^ j := by
  conv_lhs => rw [hA.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
    trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, diagonal_pow, trace_diagonal]
  simp

/-- The uniform law on the eigenvalues of a finite family of positive contractions. -/
private theorem exists_finite_spectral_law {g n : Type*} [Fintype g] [Fintype n]
    [Nonempty g] [Nonempty n] [DecidableEq n]
    (A : g → Matrix n n ℝ) (hA : ∀ G, (A G).PosSemidef) (h : ∀ G, ‖A G‖ ≤ 1) :
    ∃ μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1), ∀ j : ℕ,
      (∫ x : Set.Icc (0 : ℝ) 1, x.val ^ j ∂(μ : Measure (Set.Icc (0 : ℝ) 1))) =
      (∑ G, ((A G) ^ j).trace) / (Fintype.card g * Fintype.card n : ℕ) := by
  classical
  let : MeasurableSpace (g × n) := ⊤
  let : MeasurableSingletonClass (g × n) := ⟨fun _ => trivial⟩
  let eigen : g × n → Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨(hA i.1).isHermitian.eigenvalues i.2, eigenvalue_mem_unitInterval _ (hA i.1) (h i.1) _⟩
  let p := PMF.uniformOfFintype (g × n)
  have he : Measurable eigen := fun _ _ => trivial
  let μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) :=
    ProbabilityMeasure.map (⟨p.toMeasure, inferInstance⟩ : ProbabilityMeasure (g × n))
      he.aemeasurable
  refine ⟨μ, fun j => ?_⟩
  change (∫ x : Set.Icc (0 : ℝ) 1, x.val ^ j ∂(p.toMeasure.map eigen)) = _
  have hc : Continuous (fun x : Set.Icc (0 : ℝ) 1 => x.val ^ j) := by fun_prop
  rw [integral_map he.aemeasurable hc.aestronglyMeasurable,
    PMF.integral_eq_sum, Fintype.sum_prod_type]
  simp only [p, PMF.uniformOfFintype_apply, Fintype.card_prod, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, eigen, ← Finset.mul_sum]
  rw [div_eq_mul_inv, mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun G _ => (trace_pow_eq_sum _ (hA G).isHermitian j).symm

open OMA.S_mo_480034

private theorem exists_twoRegular (n : ℕ) (hn : 3 ≤ n) :
    ∃ G : SimpleGraph (Fin n), TwoRegular G := by
  refine ⟨SimpleGraph.cycleGraph n, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm]
  intro v
  rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset, ← SimpleGraph.degree,
    SimpleGraph.cycleGraph_degree_three_le]

/-- The row and column finite graph statistics are moments of probability measures on `[0,1]`. -/
private theorem meanTrace_finite_laws {n k m : ℕ} (hn : 3 ≤ n) (hk : k ≤ n) (hm : m ≤ n)
    (hk0 : 0 < k) (hm0 : 0 < m) (X : SimpleGraph (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hX : ∀ G, TwoRegular G → IsOrderedEigenbasis G (X G)) :
    ∃ μcol μrow : ProbabilityMeasure (Set.Icc (0 : ℝ) 1), ∀ j : ℕ, 0 < j →
      (∫ x : Set.Icc (0 : ℝ) 1, x.val ^ j ∂(μcol : Measure (Set.Icc (0 : ℝ) 1))) =
          meanTrace hk hm X j / (m : ℝ) ∧
      (∫ x : Set.Icc (0 : ℝ) 1, x.val ^ j ∂(μrow : Measure (Set.Icc (0 : ℝ) 1))) =
          meanTrace hk hm X j / (k : ℝ) := by
  classical
  let : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  let graphs := Finset.univ.filter (fun G : SimpleGraph (Fin n) => TwoRegular G)
  have : Nonempty graphs := by
    obtain ⟨G, hG⟩ := exists_twoRegular n hn
    exact ⟨⟨G, by simp [graphs, hG]⟩⟩
  have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  let W : graphs → Matrix (Fin k) (Fin m) ℝ := fun G => block hk hm (X G.val)
  have hW (G : graphs) : ‖W G‖ ≤ 1 := by
    obtain ⟨_, horth, _, _⟩ := hX G.val ((Finset.mem_filter.mp G.property).2)
    exact (opNorm_submatrix_le _ _ _ (Fin.castLE_injective hk) (Fin.castLE_injective hm)).trans
      (opNorm_of_orthonormal _ horth)
  have hWt (G : graphs) : ‖(W G)ᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact hW G
  obtain ⟨μcol, hcol⟩ := exists_finite_spectral_law (fun G => (W G)ᴴ * W G)
    (fun G => posSemidef_conjTranspose_mul_self _) fun G =>
      (l2_opNorm_mul _ _).trans (mul_le_one₀ (hWt G) (norm_nonneg _) (hW G))
  obtain ⟨μrow, hrow⟩ := exists_finite_spectral_law (fun G => W G * (W G)ᴴ)
    (fun G => posSemidef_self_mul_conjTranspose _) fun G =>
      (l2_opNorm_mul _ _).trans (mul_le_one₀ (hW G) (norm_nonneg _) (hWt G))
  have hmean (j : ℕ) : meanTrace hk hm X j =
      (∑ G : graphs, (((W G)ᵀ * W G) ^ j).trace) / (graphs.card : ℝ) := by
    change (∑ G ∈ graphs, (((block hk hm (X G))ᵀ * block hk hm (X G)) ^ j).trace) /
      (graphs.card : ℝ) = _
    congr 1
    change _ = ∑ G : graphs,
      (((block hk hm (X G.val))ᵀ * block hk hm (X G.val)) ^ j).trace
    rw [Finset.univ_eq_attach]
    exact (Finset.sum_attach graphs
      (fun G => (((block hk hm (X G))ᵀ * block hk hm (X G)) ^ j).trace)).symm
  refine ⟨μcol, μrow, fun j hj => ⟨?_, ?_⟩⟩
  · rw [hcol j, hmean j]
    simp only [Fintype.card_coe, Fintype.card_fin, Nat.cast_mul, ← div_div,
      conjTranspose_eq_transpose_of_trivial]
  · rw [hrow j, hmean j]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have ht : (∑ G : graphs, ((W G * (W G)ᴴ) ^ (i+1)).trace) =
        ∑ G : graphs, ((((W G)ᴴ * W G)) ^ (i+1)).trace := by
      exact Finset.sum_congr rfl fun G _ => (trace_rectangular_powers (W G) (W G)ᴴ i)
    rw [ht]
    simp only [Fintype.card_coe, Fintype.card_fin, Nat.cast_mul, ← div_div,
      conjTranspose_eq_transpose_of_trivial]

end TwoRegularSpectralLimit

end


section
-- Component from OrderedBasis.lean

namespace TwoRegularSpectralLimit

open Matrix OMA.S_mo_480034

/-- Every real symmetric adjacency matrix admits a decreasing ordered orthonormal eigenbasis. -/
private theorem exists_ordered_basis {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ X, IsOrderedEigenbasis G X := by
  classical
  let A := adj G
  have hA : A.IsHermitian := by
    ext i j
    change star (if G.Adj j i then (1 : ℝ) else 0) = if G.Adj i j then 1 else 0
    rw [G.adj_comm]
    simp
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  let e : Fin n ≃ Fin n :=
    (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv.trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
  let X : Matrix (Fin n) (Fin n) ℝ := U.submatrix id e
  let d : Fin n → ℝ := fun i => hA.eigenvalues (e i)
  have hU : Uᵀ * U = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  refine ⟨X, d, ?_, ?_, ?_⟩
  · simp only [X, Matrix.transpose_submatrix]
    rw [show Uᵀ.submatrix e id * U.submatrix id e = (Uᵀ * U).submatrix e e from
      (Matrix.submatrix_mul Uᵀ U e id e Function.bijective_id)]
    rw [hU, Matrix.submatrix_one _ e.injective]
  · ext i j
    rw [Matrix.mul_diagonal]
    have h := congrFun (hA.mulVec_eigenvectorBasis (e j)) i
    simpa [X, U, d, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using h
  · intro i j hij
    have hd (x : Fin n) : d x = hA.eigenvalues₀ ((Fin.castOrderIso (Fintype.card_fin n).symm) x) := by
      simp [d, e, Matrix.IsHermitian.eigenvalues]
    rw [hd, hd]
    exact hA.eigenvalues₀_antitone ((Fin.castOrderIso (Fintype.card_fin n).symm).monotone hij)

end TwoRegularSpectralLimit

end


section
-- Component from MomentMeasure.lean

namespace TwoRegularSpectralLimit

open Filter MeasureTheory OMA.S_mo_480034
open scoped Topology

/-- Converging power moments of probability measures on the unit interval are represented
by another probability measure on that interval. -/
private theorem exists_moment_measure (measures : ℕ → ProbabilityMeasure (Set.Icc (0 : ℝ) 1))
    (moment : ℕ → ℝ)
    (h : ∀ j : ℕ, 0 < j → Tendsto
      (fun n => ∫ x : Set.Icc (0 : ℝ) 1, (x.val : ℝ) ^ j
        ∂(measures n : Measure (Set.Icc (0 : ℝ) 1))) atTop (𝓝 (moment j))) :
    ∃ μ : Measure ℝ, SupportedProbability μ ∧
      ∀ j : ℕ, 0 < j → (∫ x, x ^ j ∂μ) = moment j := by
  let I := Set.Icc (0 : ℝ) 1
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨u, -, hu⟩ := isCompact_univ.exists_mapClusterPt_of_frequently
    (show ∃ᶠ n in atTop, measures n ∈ Set.univ from .of_forall fun _ => Set.mem_univ _)
  let val : I → ℝ := Subtype.val
  have hval : Measurable val := continuous_subtype_val.measurable
  let μ := u.map (f := val) hval.aemeasurable
  refine ⟨μ, ⟨inferInstance, ?_⟩, ?_⟩
  · rw [u.map_apply' hval.aemeasurable isClosed_Icc.isOpen_compl.measurableSet]
    have : val ⁻¹' Iᶜ = ∅ := by ext x; simp [val, I]
    rw [this, measure_empty]
  · intro j hj
    let f : C(I, ℝ) := ⟨fun x => val x ^ j, continuous_subtype_val.pow j⟩
    have hf := ProbabilityMeasure.continuous_integral_continuousMap f
    have hc := hu.continuousAt_comp hf.continuousAt
    have hp : Continuous (fun x : ℝ => x ^ j) := by fun_prop
    rw [show (μ : Measure ℝ) = (u : Measure I).map val by rfl,
      integral_map hval.aemeasurable hp.aestronglyMeasurable]
    exact eq_of_nhds_neBot (hc.clusterPt.mono (h j hj))

end TwoRegularSpectralLimit

end


section
-- Component from Toeplitz.lean

namespace TwoRegularSpectralLimit

open Matrix OMA.S_mo_480034
open Finset

/-- The mask law gives inclusion probability `κ ^ t.card` for a fixed set `t`. -/
private theorem bernoulli_contains {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ℝ)
    (t : Finset ι) :
    ∑ s ∈ (univ : Finset (Finset ι)).filter (t ⊆ ·),
      κ ^ s.card * (1 - κ) ^ (Fintype.card ι - s.card) = κ ^ t.card := by
  let u : Finset ι := univ \ t
  have hcard : u.card + t.card = Fintype.card ι := by
    simpa [u] using card_sdiff_add_card_eq_card (subset_univ t)
  have hsets : (univ : Finset (Finset ι)).filter (t ⊆ ·) = u.powerset.image (t ∪ ·) := by
    rw [← Icc_eq_image_powerset (subset_univ t)]
    ext s
    simp [Finset.mem_Icc]
  rw [hsets, sum_image]
  · calc
      _ = ∑ s ∈ u.powerset,
          κ ^ t.card * (κ ^ s.card * (1 - κ) ^ (u.card - s.card)) := by
        apply sum_congr rfl
        intro s hs
        have hsu := mem_powerset.mp hs
        have hdisj : Disjoint t s := by
          exact disjoint_of_subset_right hsu disjoint_sdiff_self_right
        rw [card_union_of_disjoint hdisj, pow_add]
        rw [show Fintype.card ι - (t.card + s.card) = u.card - s.card by omega]
        ring
      _ = _ := by
        rw [← mul_sum, sum_pow_mul_eq_add_pow]
        simp
  · intro a ha b hb heq
    have left : (t ∪ a) \ t = a := by
      ext x
      have hxt (hxa : x ∈ a) : x ∉ t :=
        (Finset.mem_sdiff.mp ((mem_powerset.mp ha) hxa)).2
      simp only [Finset.mem_sdiff, mem_union]
      exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, hxt h⟩⟩
    have right : (t ∪ b) \ t = b := by
      ext x
      have hxt (hxb : x ∈ b) : x ∉ t :=
        (Finset.mem_sdiff.mp ((mem_powerset.mp hb) hxb)).2
      simp only [Finset.mem_sdiff, mem_union]
      exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, hxt h⟩⟩
    change t ∪ a = t ∪ b at heq
    rw [← left, ← right, heq]

/-- Exact first moment for a finite Bernoulli mask, before column or row normalization. -/
private theorem bernoulliTrace_one (κ lam : ℝ) (L : ℕ) (hL : 0 < L) :
    bernoulliTrace κ lam L 1 = κ * lam := by
  classical
  unfold bernoulliTrace
  simp only [pow_one, trace, Matrix.diag, maskedKernel]
  rw [show (∑ S : Finset (Fin L), κ ^ S.card * (1 - κ) ^ (L - S.card) *
    ∑ i : Fin L, if i ∈ S ∧ i ∈ S then arcKernel lam ((i.val : ℤ) - i.val) else 0) =
    ∑ i : Fin L, (∑ S ∈ (univ : Finset (Finset (Fin L))).filter ({i} ⊆ ·),
      κ ^ S.card * (1 - κ) ^ (L - S.card)) * lam by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_mul, sum_filter]
      apply sum_congr rfl
      intro S _
      by_cases hi : i ∈ S <;> simp [hi, arcKernel]]
  have singleton (i : Fin L) :
      (∑ S ∈ (univ : Finset (Finset (Fin L))).filter ({i} ⊆ ·),
        κ ^ S.card * (1 - κ) ^ (L - S.card)) = κ := by
    simpa using bernoulli_contains κ ({i} : Finset (Fin L))
  simp only [singleton, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [show (L : ℝ) ≠ 0 by positivity]

/-- An absolute pointwise majorant for the integer-line kernel. -/
private theorem abs_arcKernel_le (lam : ℝ) (hl : 0 ≤ lam) (hu : lam ≤ 1) (z : ℤ) :
    |arcKernel lam z| ≤ 1 / (1 + |(z : ℝ)|) := by
  by_cases hz : z = 0
  · subst z
    simpa [arcKernel, abs_of_nonneg hl] using hu
  have hzpos : 0 < |(z : ℝ)| := abs_pos.mpr (by exact_mod_cast hz)
  have hzlarge : 1 ≤ |(z : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (show (1 : ℤ) ≤ |z| by have := abs_pos.mpr hz; omega)
  rw [arcKernel, if_neg hz, abs_div, abs_mul, abs_of_pos Real.pi_pos]
  calc
    _ ≤ 1 / (Real.pi * |(z : ℝ)|) := by
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    _ ≤ _ := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [Real.pi_gt_three, hzlarge, mul_nonneg hzpos.le (sub_nonneg.mpr Real.pi_gt_three.le)]

end TwoRegularSpectralLimit

end


section
-- Component from TailBound.lean

namespace TwoRegularSpectralLimit

open Finset

/-- The product in a closed-walk weight admits a majorant in which each term
omits one coordinate. The omitted increment can then be solved from closure. -/
private theorem prod_le_sum_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 2 ≤ Fintype.card ι) (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    ∏ i, a i ≤ ∑ k : ι, ∏ i ∈ univ.erase k,
      a i ^ ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) := by
  let N := Fintype.card ι
  let p := (N : ℝ) / ((N : ℝ) - 1)
  let f : ι → ℝ := fun i => a i ^ p
  let P : ℝ := ∏ i : ι, a i
  let Q : ℝ := ∏ i : ι, f i
  let z : ι → ℝ := fun k => ∏ i ∈ univ.erase k, f i
  have ha0 (i : ι) : 0 ≤ a i := (ha i).le
  have hP : 0 < P := prod_pos fun i _ => ha i
  have hf (i : ι) : 0 < f i := Real.rpow_pos_of_pos (ha i) _
  have hQ : 0 < Q := prod_pos fun i _ => hf i
  have hz (k : ι) : 0 ≤ z k := prod_nonneg fun i _ => (hf i).le
  have hN : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hQeq : Q = P ^ p := Real.finsetProd_rpow _ _ (fun i _ => ha0 i) _
  have hprod : ∏ k : ι, z k = Q ^ (N - 1) := by
    apply mul_right_cancel₀ hQ.ne'
    calc
      (∏ k : ι, z k) * Q = ∏ k : ι, z k * f k := by rw [prod_mul_distrib]
      _ = ∏ k : ι, Q := by
        apply Finset.prod_congr rfl
        intro k hk
        exact prod_erase_mul _ _ hk
      _ = Q ^ N := by simp [N]
      _ = Q ^ (N - 1) * Q := by rw [← pow_succ, show N - 1 + 1 = N by omega]
  have hroot : (∏ k : ι, z k) ^ ((N : ℝ)⁻¹) = P := by
    rw [hprod, hQeq, ← Real.rpow_natCast, ← Real.rpow_mul hP.le,
      ← Real.rpow_mul hP.le, Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
    have hn0 : (N : ℝ) ≠ 0 := by positivity
    have hn1 : (N : ℝ) - 1 ≠ 0 := by linarith
    rw [show p * ((N : ℝ) - 1) * (N : ℝ)⁻¹ = 1 by dsimp [p]; field_simp, Real.rpow_one]
  have hgm := Real.geom_mean_le_arith_mean (univ : Finset ι) (fun _ => 1) z
    (fun _ _ => zero_le_one) (by simpa [N] using hN.trans' zero_lt_one)
    (fun k _ => hz k)
  change P ≤ ∑ k : ι, z k
  have hgm' : P ≤ (∑ k : ι, z k) / (N : ℝ) := by
    simpa [N, hroot] using hgm
  exact hgm'.trans (div_le_self (sum_nonneg fun i _ => hz i) hN.le)

/-- A summable majorant for each surviving coordinate. -/
private theorem summable_coordinate_majorant {p : ℝ} (hp : 1 < p) :
    Summable (fun t : ℤ => (1 / (1 + |(t : ℝ)|)) ^ p) := by
  have H : Summable (fun t : ℕ => 1 / (1 + (t : ℝ)) ^ p) := by
    refine ((Real.summable_one_div_nat_add_rpow 1 p).mpr hp).congr (fun t => ?_)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1), add_comm]
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> refine H.congr fun t => ?_ <;>
    simp only [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg t : (0 : ℝ) ≤ (t : ℝ)),
      Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ 1 + (t : ℝ)),
      Real.one_rpow]

/-- Products of one-dimensional summable factors give a summable array on any finite power. -/
private theorem summable_tuple_product {ι α : Type*} [Fintype ι] (f : α → ℝ)
    (hn : ∀ a, 0 ≤ f a) (hf : Summable f) :
    Summable (fun w : ι → α => ∏ i : ι, f (w i)) := by
  classical
  have hp : Summable (fun x : ι × α => f x.2) :=
    (summable_prod_of_nonneg (fun x : ι × α => hn x.2)).2
      ⟨fun _ => hf, Summable.of_finite⟩
  let encode (w : ι → α) : Finset (ι × α) := univ.image (fun i => (i, w i))
  have henc : Function.Injective encode := by
    intro a b h
    funext i
    have hmem : (i, a i) ∈ encode a := mem_image.mpr ⟨i, mem_univ _, rfl⟩
    rw [h] at hmem
    obtain ⟨l, _, hl⟩ := mem_image.mp hmem
    have hli : l = i := congrArg Prod.fst hl
    subst l
    exact (congrArg Prod.snd hl).symm
  have hs := (summable_finsetProd_of_summable_nonneg (fun x : ι × α => hn x.2) hp).comp_injective henc
  refine hs.congr fun w => ?_
  change ∏ x ∈ encode w, f x.2 = ∏ i : ι, f (w i)
  rw [show encode w = univ.image (fun i => (i, w i)) by rfl, prod_image]
  exact fun _ _ _ _ h => congrArg Prod.fst h

/-- The absolute increments of a tuple after one specified coordinate has been removed. -/
private def dropCoordinate {ι : Type*} (k : ι) (w : ι → ℤ) : {i : ι // i ≠ k} → ℤ :=
  fun i => w i.val

private theorem omit_injective_closed {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι) :
    Function.Injective (fun w : {w : ι → ℤ // ∑ i, w i = 0} => dropCoordinate k w.val) := by
  intro a b h
  apply Subtype.ext
  have hen (i : ι) (hi : i ≠ k) : a.val i = b.val i := congrFun h ⟨i, hi⟩
  have hsum : ∑ i ∈ univ.erase k, a.val i = ∑ i ∈ univ.erase k, b.val i := by
    apply sum_congr rfl
    intro i hi
    exact hen i (mem_erase.mp hi).1
  have ha : (∑ i ∈ univ.erase k, a.val i) + a.val k = 0 := by
    rw [sum_erase_add _ _ (mem_univ k)]
    exact a.property
  have hb : (∑ i ∈ univ.erase k, b.val i) + b.val k = 0 := by
    rw [sum_erase_add _ _ (mem_univ k)]
    exact b.property
  funext i
  by_cases hi : i = k
  · subst i
    omega
  · exact hen i hi

/-- Closed integer-step tuples have a summable absolute majorant in every order at least two. -/
private theorem summable_closed_majorant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 2 ≤ Fintype.card ι) : Summable
      (fun w : {w : ι → ℤ // ∑ i, w i = 0} => ∏ i, 1 / (1 + |(w.val i : ℝ)|)) := by
  let p : ℝ := (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)
  have hn : 1 < (Fintype.card ι : ℝ) := by exact_mod_cast (show 1 < Fintype.card ι by omega)
  have hp : 1 < p := (lt_div_iff₀ (by linarith)).2 (by linarith)
  let a (x : ℤ) : ℝ := 1 / (1 + |(x : ℝ)|)
  have hterms (k : ι) : Summable (fun w : {w : ι → ℤ // ∑ i, w i = 0} =>
      ∏ i ∈ univ.erase k, a (w.val i) ^ p) := by
    have hs := summable_tuple_product (ι := {i : ι // i ≠ k}) (fun x => a x ^ p)
      (fun x => Real.rpow_nonneg (by dsimp [a]; positivity) _) (summable_coordinate_majorant hp)
    refine (hs.comp_injective (omit_injective_closed k)).congr fun w => ?_
    exact (Finset.prod_subtype (univ.erase k) (fun _ => by simp) (fun i => a (w.val i) ^ p)).symm
  refine Summable.of_nonneg_of_le
    (f := fun w : {w : ι → ℤ // ∑ i, w i = 0} => ∑ k : ι, ∏ i ∈ univ.erase k, a (w.val i) ^ p)
    (fun _ => prod_nonneg fun _ _ => by positivity) ?_ ?_
  · exact fun w => prod_le_sum_erase hι (fun i => a (w.val i)) (fun _ => by dsimp [a]; positivity)
  · exact summable_sum fun k _ => hterms k

/-- One radius controls the tails of all finite closed-walk families in a fixed order, as soon as
omitting a coordinate is injective and every remaining tuple still has a large step. -/
private theorem uniform_omit_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 2 ≤ Fintype.card ι) (ε : ℝ) (hε : 0 < ε) : ∃ B : ℕ,
    ∀ C : Finset (ι → ℤ), (∀ k : ι, Set.InjOn (dropCoordinate k) (↑C : Set (ι → ℤ))) →
      (∀ w ∈ C, ∀ k : ι, ∃ i : ι, i ≠ k ∧ B < (w i).natAbs) →
      (∑ w ∈ C, ∏ i, 1 / (1 + |(w i : ℝ)|)) ≤ ε := by
  classical
  let N := Fintype.card ι
  let p := (N : ℝ) / ((N : ℝ) - 1)
  let a (x : ℤ) : ℝ := 1 / (1 + |(x : ℝ)|)
  have hN : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hp : 1 < p := (lt_div_iff₀ (by linarith)).2 (by linarith)
  let δ := ε / (N : ℝ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let weight (k : ι) (w : {i : ι // i ≠ k} → ℤ) : ℝ := ∏ i, a (w i) ^ p
  have hs (k : ι) : Summable (weight k) := summable_tuple_product (fun x => a x ^ p)
    (fun x => Real.rpow_nonneg (by dsimp [a]; positivity) _) (summable_coordinate_majorant hp)
  have hsmall (k : ι) : ∃ E : Finset ({i : ι // i ≠ k} → ℤ),
      ∀ T, Disjoint T E → (∑ w ∈ T, weight k w) < δ := (hs k).vanishing (Iio_mem_nhds hδ)
  choose E hE using hsmall
  let B : ℕ := ∑ k : ι, ∑ w ∈ E k, ∑ i, (w i).natAbs
  have hB (k : ι) (w : {i : ι // i ≠ k} → ℤ) (hw : w ∈ E k) (i : {i : ι // i ≠ k}) :
      (w i).natAbs ≤ B := by
    have h₁ : (w i).natAbs ≤ ∑ l, (w l).natAbs :=
      single_le_sum (f := fun l => (w l).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have h₂ : (∑ l, (w l).natAbs) ≤ ∑ u ∈ E k, ∑ l, (u l).natAbs :=
      single_le_sum (f := fun u => ∑ l, (u l).natAbs) (fun _ _ => Nat.zero_le _) hw
    have h₃ : (∑ u ∈ E k, ∑ l, (u l).natAbs) ≤ B :=
      single_le_sum (f := fun k => ∑ u ∈ E k, ∑ l, (u l).natAbs)
        (fun _ _ => Nat.zero_le _) (mem_univ k)
    exact h₁.trans (h₂.trans h₃)
  refine ⟨B, fun C hI hlarge => ?_⟩
  have hdisj (k : ι) : Disjoint (C.image (dropCoordinate k)) (E k) := by
    rw [Finset.disjoint_left]
    intro w hmem hEw
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hmem
    obtain ⟨i, hi, hbig⟩ := hlarge v hv k
    exact (not_lt_of_ge (hB k _ hEw ⟨i, hi⟩)) hbig
  calc
    (∑ w ∈ C, ∏ i, 1 / (1 + |(w i : ℝ)|)) ≤ ∑ w ∈ C, ∑ k : ι, ∏ i ∈ univ.erase k, a (w i) ^ p :=
      sum_le_sum fun w _ => prod_le_sum_erase hι (fun i => a (w i)) (fun _ => by dsimp [a]; positivity)
    _ = ∑ k : ι, ∑ w ∈ C.image (dropCoordinate k), weight k w := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [sum_image (hI k)]
      apply sum_congr rfl
      intro w _
      exact prod_subtype (univ.erase k) (fun i => by simp) (fun i => a (w i) ^ p)
    _ ≤ ∑ k : ι, δ := sum_le_sum fun k _ => (hE k _ (hdisj k)).le
    _ = ε := by
      have hN0 : (N : ℝ) ≠ 0 := by linarith
      simp only [sum_const, card_univ, nsmul_eq_mul, δ]
      change (N : ℝ) * (ε / (N : ℝ)) = ε
      field_simp

end TwoRegularSpectralLimit

end


section
-- Component from WalkExpansion.lean
open Matrix Finset OMA.S_mo_480034

namespace TwoRegularSpectralLimit

/-- Product of entries along a walk, with `j` intermediate vertices. -/
private noncomputable def walkWeight {ι : Type*} (A : Matrix ι ι ℝ) :
    (j : ℕ) → ι → (Fin j → ι) → ι → ℝ
  | 0, x, _, y => A x y
  | j + 1, x, w, y => A x (w 0) * walkWeight A j (w 0) (Fin.tail w) y

/-- Matrix powers enumerate weighted walks of the specified length. -/
private theorem pow_entry_eq_walkWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (j : ℕ) (x y : ι) :
    (A ^ (j + 1)) x y = ∑ w : Fin j → ι, walkWeight A j x w y := by
  induction j generalizing x with
  | zero => simp [walkWeight]
  | succ j ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    calc
      _ = ∑ p : ι × (Fin j → ι), A x p.1 * walkWeight A j p.1 p.2 y :=
        (Fintype.sum_prod_type (fun p : ι × (Fin j → ι) => A x p.1 * walkWeight A j p.1 p.2 y)).symm
      _ = _ := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (j + 1) => ι)) _ _
        (fun p => by simp [walkWeight, Fin.consEquiv])

/-- The visited vertices whose marks must all survive compression. -/
private def visited {ι : Type*} [DecidableEq ι] {j : ℕ} (x : ι) (w : Fin j → ι) (y : ι) : Finset ι :=
  insert x (insert y (univ.image w))

private theorem visited_subset {ι : Type*} [DecidableEq ι] {j : ℕ}
    (x y : ι) (w : Fin j → ι) (S : Finset ι) :
    visited x w y ⊆ S ↔ x ∈ S ∧ y ∈ S ∧ ∀ i, w i ∈ S := by
  simp [visited, Finset.insert_subset_iff, Finset.image_subset_iff]

private theorem visited_succ_subset {ι : Type*} [DecidableEq ι] {j : ℕ}
    (x y : ι) (w : Fin (j+1) → ι) (S : Finset ι) :
    visited x w y ⊆ S ↔ (x ∈ S ∧ w 0 ∈ S) ∧ visited (w 0) (Fin.tail w) y ⊆ S := by
  simp only [visited_subset, Fin.forall_fin_succ, Fin.tail_def]
  tauto

/-- A masked walk keeps its original weight exactly when every vertex survives. -/
private theorem walkWeight_masked {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (S : Finset ι)
    (j : ℕ) (x y : ι) (w : Fin j → ι) :
    walkWeight (fun a b => if a ∈ S ∧ b ∈ S then A a b else 0) j x w y =
      if visited x w y ⊆ S then walkWeight A j x w y else 0 := by
  classical
  induction j generalizing x with
  | zero => simp [walkWeight, visited_subset]
  | succ j ih =>
    change (if x ∈ S ∧ w 0 ∈ S then A x (w 0) else 0) *
      walkWeight (fun a b => if a ∈ S ∧ b ∈ S then A a b else 0) j (w 0) (Fin.tail w) y =
      if visited x w y ⊆ S then A x (w 0) * walkWeight A j (w 0) (Fin.tail w) y else 0
    rw [ih]
    simp only [visited_succ_subset]
    split_ifs <;> simp_all

/-- An exact finite expansion into walk weights multiplied by their inclusion probabilities. -/
private theorem bernoulliTrace_walks (κ lam : ℝ) (L j : ℕ) :
    bernoulliTrace κ lam L (j + 1) =
      (∑ x : Fin L, ∑ w : Fin j → Fin L,
        κ ^ (visited x w x).card *
          walkWeight (fun a b : Fin L => arcKernel lam ((a.val : ℤ) - b.val)) j x w x) / L := by
  classical
  unfold bernoulliTrace
  congr 1
  have hmask (S : Finset (Fin L)) (x : Fin L) (w : Fin j → Fin L) :
      walkWeight (maskedKernel lam S) j x w x =
        if visited x w x ⊆ S then
          walkWeight (fun a b : Fin L => arcKernel lam ((a.val : ℤ) - b.val)) j x w x else 0 :=
    walkWeight_masked _ _ _ _ _ _
  simp only [Matrix.trace, Matrix.diag, pow_entry_eq_walkWeight, hmask, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [← show (∑ S ∈ univ.filter (visited x w x ⊆ ·),
      κ ^ S.card * (1 - κ) ^ (L - S.card)) = κ ^ (visited x w x).card by
    simpa using bernoulli_contains κ (visited x w x)]
  rw [Finset.sum_mul, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  by_cases b : visited x w x ⊆ S <;> simp [b]

end TwoRegularSpectralLimit

end


section
-- Component from ToeplitzLimits.lean
open Filter Matrix OMA.S_mo_480034
open scoped Topology

namespace TwoRegularSpectralLimit

private theorem walkWeight_comap {X Y : Type*} (f : X → Y) (A : Matrix Y Y ℝ)
    (j : ℕ) (x y : X) (w : Fin j → X) :
    walkWeight (fun a b => A (f a) (f b)) j x w y =
      walkWeight A j (f x) (f ∘ w) (f y) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
      simp only [walkWeight, Function.comp_apply, ih]
      congr 1

/-- As a function of the root, the relative integer walk only needs to fit in the interval. -/
private def fits {L j : ℕ} (x : Fin L) (w : Fin j → ℤ) : Prop :=
  ∀ i, 0 ≤ (x.val : ℤ) + w i ∧ (x.val : ℤ) + w i < L

private instance {L j : ℕ} (x : Fin L) (w : Fin j → ℤ) : Decidable (fits x w) := by
  unfold fits
  infer_instance

private noncomputable def relativeBox (L j : ℕ) : Finset (Fin j → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(L : ℤ)) (L : ℤ))

private def relativePositions {L j : ℕ} (x : Fin L) (w : Fin j → Fin L) : Fin j → ℤ :=
  fun i => ((w i).val : ℤ) - (x.val : ℤ)

private theorem injective_relativePositions {L j : ℕ} (x : Fin L) :
    Function.Injective (relativePositions (j := j) x) := by
  intro a b h
  funext i
  apply Fin.ext
  have h' := congrFun h i
  simp only [relativePositions] at h'
  omega

private theorem relativePositions_image {L j : ℕ} (x : Fin L) :
    (Finset.univ : Finset (Fin j → Fin L)).image (relativePositions x) =
      (relativeBox L j).filter (fits x) := by
  classical
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, relativeBox,
    Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨v,rfl⟩
    constructor <;> intro i <;> have hv := (v i).isLt <;> have hx := x.isLt <;>
      simp only [relativePositions] <;> omega
  · intro h
    let v (i : Fin j) : Fin L := ⟨((x.val : ℤ) + w i).toNat, by
      have bounds := h.2 i
      omega⟩
    refine ⟨v, funext fun i => ?_⟩
    have h₀ := (h.2 i).1
    simp only [relativePositions, v]
    omega

private noncomputable def lineKernel (lam : ℝ) : Matrix ℤ ℤ ℝ :=
  fun a b => arcKernel lam (a-b)

private noncomputable def momentTerm (κ lam : ℝ) {j : ℕ} (w : Fin j → ℤ) : ℝ :=
  κ ^ (visited 0 w 0).card * walkWeight (lineKernel lam) j 0 w 0

private theorem shift_walk_to_zero (κ lam : ℝ) {L j : ℕ}
    (x : Fin L) (w : Fin j → Fin L) :
    κ ^ (visited x w x).card *
      walkWeight (fun a b : Fin L => arcKernel lam ((a.val : ℤ) - b.val)) j x w x =
      momentTerm κ lam (relativePositions x w) := by
  let f : Fin L → ℤ := fun a => (a.val : ℤ) - x.val
  have hf : Function.Injective f := by
    intro a b h
    apply Fin.ext
    dsimp [f] at h
    omega
  have hfw : f ∘ w = relativePositions x w := rfl
  have hfx : f x = 0 := by simp [f]
  have hvisit : (visited x w x).image f = visited 0 (relativePositions x w) 0 := by
    simp only [visited, Finset.image_insert, Finset.image_image, hfw, hfx]
  have hk : (fun a b : Fin L => arcKernel lam ((a.val : ℤ) - b.val)) =
      (fun a b => lineKernel lam (f a) (f b)) := by
    funext a b
    simp only [lineKernel]
    congr 1
    dsimp [f]
    omega
  rw [hk, walkWeight_comap, momentTerm, ← hvisit, Finset.card_image_of_injective _ hf]
  rw [hfw, hfx]

/-- The finite Toeplitz trace is an average over translated copies of integer walks. -/
private theorem bernoulliTrace_relative (κ lam : ℝ) (L j : ℕ) :
    bernoulliTrace κ lam L (j+1) =
      (∑ w ∈ relativeBox L j,
        (((Finset.univ : Finset (Fin L)).filter fun x => fits x w).card : ℝ) *
          momentTerm κ lam w) / L := by
  classical
  rw [bernoulliTrace_walks]
  congr 1
  calc
    _ = ∑ x : Fin L, ∑ w ∈ (relativeBox L j).filter (fits x), momentTerm κ lam w := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← relativePositions_image x, Finset.sum_image]
      · exact Finset.sum_congr rfl fun w _ => shift_walk_to_zero κ lam x w
      · exact (injective_relativePositions x).injOn
    _ = _ := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      rw [← Finset.sum_filter, ← nsmul_eq_mul, ← Finset.sum_const]

private def increments : (j : ℕ) → ℤ → (Fin j → ℤ) → ℤ → Fin (j + 1) → ℤ
  | 0, x, _, y => fun _ => x - y
  | j+1, x, w, y => Fin.cons (x - w 0) (increments j (w 0) (Fin.tail w) y)

private theorem increments_sum (j : ℕ) (x y : ℤ) (w : Fin j → ℤ) :
    (∑ i, increments j x w y i) = x - y := by
  induction j generalizing x with
  | zero => simp [increments]
  | succ j ih =>
    simp only [increments, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ih]
    omega

private theorem increments_injective (j : ℕ) (x y : ℤ) :
    Function.Injective (fun w => increments j x w y) := by
  induction j generalizing x with
  | zero => intro _ _ _; exact Subsingleton.elim _ _
  | succ j ih =>
    intro a b h
    have h0 : a 0 = b 0 := by
      have ht := congrFun h 0
      simp only [increments, Fin.cons_zero] at ht
      omega
    have ht : Fin.tail a = Fin.tail b := by
      apply ih (a 0)
      funext i
      have hh := congrFun h i.succ
      simpa [increments, h0] using hh
    funext i
    refine Fin.cases h0 (fun i => congrFun ht i) i

private theorem walkWeight_eq_prod (lam : ℝ) (j : ℕ) (x y : ℤ) (w : Fin j → ℤ) :
    walkWeight (lineKernel lam) j x w y = ∏ i, arcKernel lam (increments j x w y i) := by
  induction j generalizing x with
  | zero => simp [walkWeight, lineKernel, increments]
  | succ j ih =>
    rw [walkWeight, Fin.prod_univ_succ]
    simp only [lineKernel, increments, Fin.cons_zero, Fin.cons_succ]
    congr 1
    exact ih _ _

private theorem summable_momentTerm (κ lam : ℝ) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1)
    (hl : 0 ≤ lam) (hl' : lam ≤ 1) (j : ℕ) (hj : 0 < j) :
    Summable (fun w : Fin j → ℤ => |momentTerm κ lam w|) := by
  let C := {f : Fin (j+1) → ℤ // ∑ i, f i = 0}
  let inc (w : Fin j → ℤ) : C := ⟨increments j 0 w 0, by simp [increments_sum]⟩
  have hi : Function.Injective inc :=
    fun _ _ h => increments_injective j 0 0 (congrArg Subtype.val h)
  have hc : 2 ≤ Fintype.card (Fin (j + 1)) := by simpa using Nat.succ_le_succ hj
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun w => ?_)
    ((summable_closed_majorant hc).comp_injective hi)
  simp only [momentTerm, abs_mul, abs_of_nonneg (pow_nonneg hκ _), walkWeight_eq_prod, Finset.abs_prod]
  exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _) (pow_le_one₀ hκ hκ')).trans
    (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun _ _ => abs_arcKernel_le lam hl hl' _)

private noncomputable def fitFraction (L : ℕ) {j : ℕ} (w : Fin j → ℤ) : ℝ :=
  (((Finset.univ : Finset (Fin L)).filter fun x => fits x w).card : ℝ) / L

private theorem fitFraction_nonneg (L : ℕ) {j : ℕ} (w : Fin j → ℤ) :
    0 ≤ fitFraction L w := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem fitFraction_le_one (L : ℕ) {j : ℕ} (w : Fin j → ℤ) : fitFraction L w ≤ 1 := by
  cases L with
  | zero => simp [fitFraction]
  | succ L =>
    unfold fitFraction
    apply (div_le_iff₀ (by positivity)).2
    have h := Finset.card_filter_le (Finset.univ : Finset (Fin (L + 1))) fun x => fits x w
    simpa using (Nat.cast_le.mpr h : (_ : ℝ) ≤ _)

private theorem fitFraction_tendsto {j : ℕ} (w : Fin j → ℤ) :
    Tendsto (fun L => fitFraction L w) atTop (𝓝 1) := by
  classical
  let B : ℕ := ∑ i, (w i).natAbs
  have hw (i : Fin j) : (w i).natAbs ≤ B :=
    Finset.single_le_sum (fun k _ => Nat.zero_le (w k).natAbs) (Finset.mem_univ i)
  have hlow : Tendsto (fun L : ℕ => 1 - (2 * (B : ℝ)) / L) atTop (𝓝 1) := by
    simpa [Pi.sub_def] using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (2 * (B : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun L => fitFraction_le_one L w)
  filter_upwards [eventually_gt_atTop (2 * B)] with L hL
  let inject (x : Fin (L - 2 * B)) : Fin L := ⟨x.val + B, by have := x.isLt; omega⟩
  have hfit (x : Fin (L - 2 * B)) : fits (inject x) w := by
    intro i
    have hlo : -(B : ℤ) ≤ w i := by have := hw i; omega
    have hhi : w i ≤ (B : ℤ) := by have := hw i; omega
    dsimp [inject]
    have hx := x.isLt
    omega
  have hinj : Function.Injective inject := by
    intro a b h
    apply Fin.ext
    have hh := congrArg Fin.val h
    dsimp [inject] at hh
    omega
  have hcount : L - 2 * B ≤ ((Finset.univ : Finset (Fin L)).filter fun x => fits x w).card := by
    have H : (Finset.univ : Finset (Fin (L - 2 * B))).image inject ⊆
        (Finset.univ : Finset (Fin L)).filter (fun x => fits x w) := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfit y⟩
    simpa [Finset.card_image_of_injective _ hinj] using Finset.card_le_card H
  have hcast : ((L - 2 * B : ℕ) : ℝ) = (L : ℝ) - 2 * (B : ℝ) := by
    push_cast [Nat.cast_sub hL.le]
    ring
  have hL' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  rw [fitFraction, show 1 - 2 * (B : ℝ) / L = ((L - 2 * B : ℕ) : ℝ) / L by
    rw [hcast, sub_div, div_self hL'.ne']]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount) hL'.le

/-- For orders at least two, the Bernoulli trace limit is the explicit sum of rooted walks. -/
private theorem bernoulliTrace_tendsto_momentTerm (κ lam : ℝ) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1)
    (hl : 0 ≤ lam) (hl' : lam ≤ 1) (r : ℕ) (hr : 0 < r) :
    Tendsto (fun L => bernoulliTrace κ lam L (r+1)) atTop
      (𝓝 (∑' w : Fin r → ℤ, momentTerm κ lam w)) := by
  classical
  let f (L : ℕ) (w : Fin r → ℤ) : ℝ :=
    if w ∈ relativeBox L r then fitFraction L w * momentTerm κ lam w else 0
  have hsum := summable_momentTerm κ lam hκ hκ' hl hl' r hr
  have hdom (L : ℕ) (w : Fin r → ℤ) : ‖f L w‖ ≤ |momentTerm κ lam w| := by
    by_cases h : w ∈ relativeBox L r
    · simp only [f, if_pos h, Real.norm_eq_abs, abs_mul, abs_of_nonneg (fitFraction_nonneg L w)]
      exact mul_le_of_le_one_left (abs_nonneg _) (fitFraction_le_one L w)
    · simp [f, h]
  have hpoint (w : Fin r → ℤ) : Tendsto (fun L => f L w) atTop (𝓝 (momentTerm κ lam w)) := by
    have H := (fitFraction_tendsto w).mul (tendsto_const_nhds (x := momentTerm κ lam w))
    rw [one_mul] at H
    apply H.congr'
    let B := ∑ i, (w i).natAbs
    filter_upwards [eventually_ge_atTop B] with L hL
    have hm : w ∈ relativeBox L r := by
      apply Fintype.mem_piFinset.mpr
      intro i
      have hi : (w i).natAbs ≤ B := Finset.single_le_sum (fun a _ => Nat.zero_le (w a).natAbs)
        (Finset.mem_univ i)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simp [f, hm]
  refine (tendsto_tsum_of_dominated_convergence hsum hpoint
    (Filter.Eventually.of_forall hdom)).congr' ?_
  filter_upwards [] with L
  rw [bernoulliTrace_relative]
  have ht : (∑' w, f L w) = ∑ w ∈ relativeBox L r, f L w :=
    tsum_eq_sum fun w h => if_neg h
  rw [ht]
  simp only [f, fitFraction, div_mul_eq_mul_div]
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun w hw => if_pos hw

/-- The Bernoulli kernel traces have limits in every positive order. -/
private theorem bernoulliTrace_exists_limit (κ lam : ℝ) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1)
    (hl : 0 ≤ lam) (hl' : lam ≤ 1) (j : ℕ) (hj : 0 < j) :
    ∃ a : ℝ, Tendsto (fun L => bernoulliTrace κ lam L j) atTop (𝓝 a) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  by_cases hr : r = 0
  · subst r
    refine ⟨κ * lam, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (bernoulliTrace_one κ lam n hn).symm
  · exact ⟨_, bernoulliTrace_tendsto_momentTerm κ lam hκ hκ' hl hl' r (Nat.pos_of_ne_zero hr)⟩

end TwoRegularSpectralLimit


end


section
-- Component from UniformSums.lean

namespace TwoRegularSpectralLimit

open Filter Finset
open scoped Topology

/-- Pointwise convergence on finite boxes and uniform absolute tail estimates justify passage
to the infinite sum, even when the support outside each box changes with the parameter. -/
private theorem tendsto_sum_of_uniform_tails {X β : Type*} [DecidableEq β] {F : Filter X}
    (s : X → Finset β) (f : X → β → ℝ) (g : β → ℝ)
    (hg : Summable fun b => |g b|)
    (hpoint : ∀ b : β, Tendsto (fun x => if b ∈ s x then f x b else 0) F (𝓝 (g b)))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ B : Finset β,
      ∀ᶠ x in F, (∑ b ∈ s x \ B, |f x b|) ≤ ε) :
    Tendsto (fun x => ∑ b ∈ s x, f x b) F (𝓝 (∑' b, g b)) := by
  have hgs : Summable g := (show Summable (fun b => ‖g b‖) from hg).of_norm
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨B, hB⟩ := htail (ε / 3) hthird
  obtain ⟨E, hE⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp hgs.hasSum) _ hthird)
  let C := E ∪ B
  have hC0 : dist (∑ b ∈ C, g b) (∑' b, g b) < ε / 3 :=
    hE C subset_union_left
  have hC1 : Tendsto (fun x => ∑ b ∈ C, if b ∈ s x then f x b else 0) F (𝓝 (∑ b ∈ C, g b)) :=
    tendsto_finsetSum _ fun b _ => hpoint b
  filter_upwards [hB, (Metric.tendsto_nhds.mp hC1) _ hthird] with x hx hclose
  have ht : (∑ b ∈ s x \ C, |f x b|) ≤ ε / 3 := by
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)).trans hx
    intro y hy
    have hh := Finset.mem_sdiff.mp hy
    exact Finset.mem_sdiff.mpr ⟨hh.1, fun hy' => hh.2 (mem_union_right E hy')⟩
  have heq : (∑ b ∈ s x, f x b) - (∑ b ∈ C, if b ∈ s x then f x b else 0) =
      ∑ b ∈ s x \ C, f x b := by
    rw [← sum_filter, show C.filter (· ∈ s x) = s x ∩ C by ext b; simp [and_comm], sub_eq_iff_eq_add]
    exact (sum_sdiff (inter_subset_left : s x ∩ C ⊆ s x)).symm.trans <| by
      rw [Finset.sdiff_inter_self_left]

  have hsum : dist (∑ b ∈ s x, f x b) (∑ b ∈ C, if b ∈ s x then f x b else 0) ≤ ε / 3 := by
    rw [Real.dist_eq, heq]
    exact (abs_sum_le_sum_abs _ _).trans ht
  calc
    dist (∑ b ∈ s x, f x b) (∑' b, g b) ≤
        dist (∑ b ∈ s x, f x b) (∑ b ∈ C, if b ∈ s x then f x b else 0) +
        dist (∑ b ∈ C, if b ∈ s x then f x b else 0) (∑' b, g b) := dist_triangle _ _ _
    _ ≤ _ + (dist (∑ b ∈ C, if b ∈ s x then f x b else 0) (∑ b ∈ C, g b) +
        dist (∑ b ∈ C, g b) (∑' b, g b)) := add_le_add_right (dist_triangle _ _ _) _
    _ < ε := by linarith

end TwoRegularSpectralLimit

end


section
-- Component from SincLimit.lean

namespace TwoRegularSpectralLimit

open Filter OMA.S_mo_480034
open scoped Topology

/-- The fraction of frequencies in the symmetric discrete arc. -/
private noncomputable def modeFraction (lam : ℝ) (n : ℕ) : ℝ :=
  (2 * (⌊(lam / 2) * n⌋₊ : ℕ) + 1 : ℝ) / n

/-- The finite-cycle arc fraction converges to the specified continuum fraction. -/
private theorem tendsto_modeFraction (lam : ℝ) (hlam : 0 ≤ lam) :
    Tendsto (modeFraction lam) atTop (𝓝 lam) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hf := (tendsto_nat_floor_mul_div_atTop (a := lam / 2) (by positivity)).comp hn
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hn
  have h := ((tendsto_const_nhds (x := (2 : ℝ))).mul hf).add hinv
  convert h using 1
  · funext n
    simp only [modeFraction, Function.comp_apply, inv_eq_one_div]
    ring
  · ring

/-- The quotient of sinc functions avoids a removable singularity at displacement zero. -/
private noncomputable def discreteArcKernel (lam : ℝ) (n : ℕ) (z : ℤ) : ℝ :=
  modeFraction lam n * Real.sinc (Real.pi * modeFraction lam n * z) /
    Real.sinc (Real.pi * z / n)

private theorem arcKernel_eq_sinc (lam : ℝ) (z : ℤ) :
    arcKernel lam z = lam * Real.sinc (Real.pi * lam * z) := by
  by_cases hz : z = 0
  · simp [arcKernel, hz]
  · by_cases hlam : lam = 0
    · simp [arcKernel, hz, hlam]
    · have hz' : (z : ℝ) ≠ 0 := by exact_mod_cast hz
      have hp : Real.pi ≠ 0 := Real.pi_ne_zero
      rw [arcKernel, if_neg hz, Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero hp hlam) hz')]
      field_simp

/-- Every fixed displacement of the finite-cycle arc projector tends to the sinc kernel. -/
private theorem tendsto_discreteArcKernel (lam : ℝ) (hlam : 0 ≤ lam) (z : ℤ) :
    Tendsto (fun n => discreteArcKernel lam n z) atTop (𝓝 (arcKernel lam z)) := by
  have hu := tendsto_modeFraction lam hlam
  have hf : Tendsto (fun n => Real.pi * modeFraction lam n * (z : ℝ)) atTop
      (𝓝 (Real.pi * lam * (z : ℝ))) := (tendsto_const_nhds.mul hu).mul tendsto_const_nhds
  have hn : Tendsto (fun n : ℕ => Real.pi * (z : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hden : Tendsto (fun n : ℕ => Real.sinc (Real.pi * (z : ℝ) / n)) atTop (𝓝 1) := by
    simpa only [Real.sinc_zero, Function.comp_def] using Real.continuous_sinc.continuousAt.tendsto.comp hn
  have hnum := hu.mul (Real.continuous_sinc.continuousAt.tendsto.comp hf)
  simpa only [discreteArcKernel, arcKernel_eq_sinc, Pi.div_def, Function.comp_def, div_one] using hnum.div hden one_ne_zero

/-- The normalized symmetric cosine sum is the finite-cycle sinc quotient. -/
private theorem discreteArcKernel_cosSum (lam : ℝ) (n : ℕ) (hn : 0 < n) (z : ℤ)
    (hz : |(z : ℝ)| ≤ n / 2) :
    discreteArcKernel lam n z =
      (∑ i ∈ Finset.range (2 * ⌊(lam / 2) * (n : ℝ)⌋₊ + 1),
        Real.cos (2 * Real.pi * z / n * ((i : ℝ) - ⌊(lam / 2) * (n : ℝ)⌋₊))) / n := by
  let q : ℕ := ⌊(lam / 2) * (n : ℝ)⌋₊
  let u : ℝ := Real.pi * z / n
  let s : ℝ := modeFraction lam n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hne : (n : ℝ) ≠ 0 := hn'.ne'
  have hs : s = (2 * (q : ℝ) + 1) / n := by simp [s, modeFraction, q]
  have hspos : 0 < s := by rw [hs]; positivity
  have hlen : ((2 * q + 1 : ℕ) : ℝ) = 2 * (q : ℝ) + 1 := by push_cast; ring
  by_cases hz0 : z = 0
  · subst z
    simp [discreteArcKernel, modeFraction]
  have hz' : (z : ℝ) ≠ 0 := by exact_mod_cast hz0
  have hu : u ≠ 0 := div_ne_zero (mul_ne_zero Real.pi_ne_zero hz') hne
  have hub : |u| ≤ Real.pi / 2 := by
    rw [show u = Real.pi * (z : ℝ) / n by rfl, abs_div, abs_mul,
      abs_of_pos Real.pi_pos, abs_of_pos hn']
    apply (div_le_iff₀ hn').2
    nlinarith [mul_le_mul_of_nonneg_left hz Real.pi_pos.le]
  have hsin : Real.sin u ≠ 0 := by
    have h := Real.mul_abs_le_abs_sin hub
    have hpos : 0 < 2 / Real.pi * |u| := by positivity
    exact abs_pos.mp (hpos.trans_le h)
  have hh := Real.sin_mul_sum_cos (2*q+1) (2*u) (-(2*u*(q : ℝ)))
  have heval : (∑ i ∈ Finset.range (2*q+1),
      Real.cos (2 * Real.pi * (z : ℝ) / n * ((i : ℝ) - q))) =
      Real.sin (Real.pi * s * z) / Real.sin u := by
    apply (eq_div_iff hsin).2
    rw [mul_comm]
    convert hh using 1
    · congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro i _
        congr 1
        dsimp [u]
        ring
    · rw [hlen, show ((2*(q : ℝ)+1) - 1) * (2*u) / 2 + -(2*u*q) = 0 by ring,
        Real.cos_zero, mul_one, hs]
      congr 1
      dsimp [u]
      ring
  change s * Real.sinc (Real.pi * s * (z : ℝ)) / Real.sinc u = _
  rw [heval, Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hspos.ne') hz'),
    Real.sinc_of_ne_zero hu]
  dsimp [u]
  field_simp

end TwoRegularSpectralLimit

end


section
-- Component from CycleFourier.lean

namespace TwoRegularSpectralLimit

open AddChar Matrix
open scoped ComplexConjugate

variable {n : ℕ} [NeZero n]

/-- Columns are the additive characters of the cyclic vertex order. -/
private noncomputable def characters (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℂ :=
  fun v k => ZMod.stdAddChar (k * v)

/-- The two oriented cyclic shifts that comprise the adjacency matrix when `n ≥ 3`. -/
private noncomputable def cycleAdjacency (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℂ :=
  fun v w => (if w = v + 1 then 1 else 0) + (if w = v - 1 then 1 else 0)

private noncomputable def cycleEigenvalue (k : ZMod n) : ℂ :=
  ZMod.stdAddChar k + ZMod.stdAddChar (-k)

private theorem character_conj (k : ZMod n) : conj (ZMod.stdAddChar k) = ZMod.stdAddChar (-k) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]

/-- The cyclic character columns diagonalize the adjacency operator. -/
private theorem cycleAdjacency_characters :
    cycleAdjacency n * characters n = characters n * diagonal cycleEigenvalue := by
  classical
  ext v k
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  simp only [cycleAdjacency, characters, cycleEigenvalue, add_mul, Finset.sum_add_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [show k * (v + 1) = k * v + k by ring,
    show k * (v - 1) = k * v + -k by ring,
    AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  ring

/-- Orthogonality of the character columns, with normalization `n`. -/
private theorem characters_orthogonal :
    (characters n)ᴴ * characters n = (n : ℂ) • (1 : Matrix (ZMod n) (ZMod n) ℂ) := by
  classical
  ext p q
  rw [Matrix.mul_apply]
  calc
    _ = ∑ x : ZMod n, ZMod.stdAddChar ((-p + q) * x) := by
      apply Finset.sum_congr rfl
      intro x _
      change conj (ZMod.stdAddChar (p * x)) * ZMod.stdAddChar (q * x) = _
      rw [character_conj, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    _ = _ := by
      by_cases h : p = q
      · subst q
        simp [ZMod.card]
      · have hpq : -p + q ≠ 0 := by
          rw [add_comm, ← sub_eq_add_neg, sub_ne_zero]
          exact Ne.symm h
        simpa [h] using
          (AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n hpq))

/-- The matrix entries of the projector onto any subset of cyclic characters. -/
private theorem character_projector_apply (S : Finset (ZMod n)) (v w : ZMod n) :
    (((n : ℂ)⁻¹ • ((characters n * diagonal (fun k => if k ∈ S then 1 else 0)) *
      (characters n)ᴴ) : Matrix (ZMod n) (ZMod n) ℂ) v w) = (n : ℂ)⁻¹ * ∑ k ∈ S, ZMod.stdAddChar (k * (v - w)) := by
  classical
  have hS : (Finset.univ.filter fun k => k ∈ S) = S := by ext k; simp
  conv_rhs => rw [← hS, Finset.sum_filter]
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_diagonal]
  change ZMod.stdAddChar (k * v) * (if k ∈ S then 1 else 0) *
    conj (ZMod.stdAddChar (k * w)) = _
  rw [character_conj]
  by_cases hk : k ∈ S
  · simp only [hk, if_true, mul_one, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  · simp [hk]

end TwoRegularSpectralLimit

end


section
-- Component from CycleArcRank.lean

namespace TwoRegularCycleArcRank

/-- The real eigenvalue at a cyclic Fourier mode, expressed using the signed representative. -/
private noncomputable def modeValue {n : ℕ} (k : ZMod n) : ℝ :=
  2 * Real.cos (2 * Real.pi * (k.valMinAbs : ℝ) / n)

private noncomputable def cutoffModes (n : ℕ) [NeZero n] (lam : ℝ) : Finset (ZMod n) := by
  classical
  exact Finset.univ.filter fun k => 2 * Real.cos (Real.pi * lam) ≤ modeValue k

private theorem modeValue_eq_val {n : ℕ} [NeZero n] (k : ZMod n) :
    modeValue k = 2 * Real.cos (2 * Real.pi * (k.val : ℝ) / n) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have hv : (k.val : ℝ) = (k.valMinAbs : ℝ) + if k.val ≤ n/2 then 0 else (n : ℝ) := by
    split_ifs with h
    · have hInt := k.val_eq_ite_valMinAbs
      rw [if_pos h] at hInt
      exact_mod_cast hInt
    · have hInt := k.val_eq_ite_valMinAbs
      rw [if_neg h] at hInt
      exact_mod_cast hInt
  unfold modeValue
  rw [hv]
  split_ifs with h
  · rw [add_zero]
  · rw [show 2 * Real.pi * ((k.valMinAbs : ℝ) + (n : ℝ)) / n =
        2 * Real.pi * (k.valMinAbs : ℝ) / n + 2 * Real.pi by field_simp,
      Real.cos_add_two_pi]

private theorem cutoff_iff_natAbs {n : ℕ} [NeZero n] {lam : ℝ} (h₀ : 0 ≤ lam) (h₁ : lam ≤ 1)
    (k : ZMod n) :
    2 * Real.cos (Real.pi * lam) ≤ modeValue k ↔ k.valMinAbs.natAbs ≤ ⌊lam*(n:ℝ)/2⌋₊ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne n))
  have hInt : |k.valMinAbs| * 2 ≤ (n : ℤ) := by
    rw [← abs_of_pos (show (0 : ℤ) < 2 by decide), ← abs_mul]
    exact abs_le.mpr ⟨k.valMinAbs_mem_Ioc.1.le, k.valMinAbs_mem_Ioc.2⟩
  have hAbs : |(k.valMinAbs : ℝ)| * 2 ≤ (n : ℝ) := by exact_mod_cast hInt
  have hθ : Real.pi * (2 * |(k.valMinAbs : ℝ)| / n) ∈ Set.Icc 0 Real.pi := by
    constructor
    · positivity
    · have hrat : 2 * |(k.valMinAbs : ℝ)| / n ≤ 1 := by
        apply (div_le_iff₀ hn).2
        linarith
      simpa using mul_le_mul_of_nonneg_left hrat Real.pi_nonneg
  have hLam : Real.pi * lam ∈ Set.Icc 0 Real.pi := by
    exact ⟨by positivity, by simpa using mul_le_mul_of_nonneg_left h₁ Real.pi_nonneg⟩
  unfold modeValue
  rw [← Real.cos_abs (2 * Real.pi * (k.valMinAbs : ℝ) / n), abs_div, abs_mul,
    abs_of_nonneg (show 0 ≤ 2 * Real.pi by positivity), abs_of_pos hn,
    show 2 * Real.pi * |(k.valMinAbs : ℝ)| / n = Real.pi * (2 * |(k.valMinAbs : ℝ)| / n) by ring,
    mul_le_mul_iff_of_pos_left (by norm_num : (0 : ℝ) < 2),
    Real.strictAntiOn_cos.le_iff_ge hLam hθ, mul_le_mul_iff_of_pos_left Real.pi_pos,
    div_le_iff₀ hn, Nat.le_floor_iff (by positivity : 0 ≤ lam*(n:ℝ)/2),
    ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
    le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm (2 : ℝ)]

private theorem mem_cutoffModes {n : ℕ} [NeZero n] {lam : ℝ} (h₀ : 0 ≤ lam) (h₁ : lam ≤ 1)
    (k : ZMod n) :
    k ∈ cutoffModes n lam ↔ k.valMinAbs.natAbs ≤ ⌊lam*(n:ℝ)/2⌋₊ := by
  classical
  unfold cutoffModes
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using cutoff_iff_natAbs h₀ h₁ k

private theorem abs_le_iff_mem_Icc (a : ℤ) (m : ℕ) :
    a.natAbs ≤ m ↔ a ∈ Finset.Icc (-(m:ℤ)) (m:ℤ) := by
  rw [Finset.mem_Icc, ← abs_le, Int.abs_eq_natAbs]
  exact Int.ofNat_le.symm

private theorem cutoffModes_map_valMinAbs {n : ℕ} [NeZero n] {lam : ℝ} (h₀ : 0 ≤ lam) (h₁ : lam < 1) :
    (cutoffModes n lam).map ⟨ZMod.valMinAbs, ZMod.injective_valMinAbs⟩ =
      Finset.Icc (-((⌊lam*(n:ℝ)/2⌋₊ : ℕ) : ℤ)) ((⌊lam*(n:ℝ)/2⌋₊ : ℕ) : ℤ) := by
  classical
  let m := ⌊lam*(n:ℝ)/2⌋₊
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne n))
  have hmr : ((m : ℕ) : ℝ) ≤ lam*(n:ℝ)/2 := Nat.floor_le (by positivity)
  have hmul : lam * (n : ℝ) < n := by simpa using mul_lt_mul_of_pos_right h₁ hn
  have hmlt : 2 * (m : ℤ) < n := by
    have hr : (2 : ℝ) * (m : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast hr
  change (cutoffModes n lam).map ⟨ZMod.valMinAbs, ZMod.injective_valMinAbs⟩ =
    Finset.Icc (-(m:ℤ)) (m:ℤ)
  ext a
  constructor
  · intro ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp ha
    exact (abs_le_iff_mem_Icc _ _).1 ((mem_cutoffModes h₀ h₁.le k).1 hk)
  · intro ha
    have hbounds := Finset.mem_Icc.mp ha
    have hs : a * 2 ∈ Set.Ioc (-(n:ℤ)) (n:ℤ) := ⟨by omega, by omega⟩
    have hz : (a : ZMod n).valMinAbs = a := (ZMod.valMinAbs_spec _ _).2 ⟨rfl, hs⟩
    refine Finset.mem_map.mpr ⟨(a : ZMod n), ?_, hz⟩
    apply (mem_cutoffModes h₀ h₁.le _).2
    rw [hz]
    exact (abs_le_iff_mem_Icc _ _).2 ha

private theorem cutoffModes_card {n : ℕ} [NeZero n] {lam : ℝ} (h₀ : 0 ≤ lam) (h₁ : lam < 1) :
    (cutoffModes n lam).card = 2 * ⌊lam*(n:ℝ)/2⌋₊ + 1 := by
  let f : ZMod n ↪ ℤ := ⟨ZMod.valMinAbs, ZMod.injective_valMinAbs⟩
  rw [← Finset.card_map f, show (cutoffModes n lam).map f = _ from cutoffModes_map_valMinAbs h₀ h₁,
    Int.card_Icc]
  omega

private theorem cutoffModes_card_deviation {n : ℕ} [NeZero n] {lam : ℝ} (h₀ : 0 ≤ lam) (h₁ : lam < 1) :
    |((cutoffModes n lam).card : ℝ) - lam*(n:ℝ)| ≤ 1 := by
  rw [cutoffModes_card h₀ h₁, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, abs_le]
  have hlo : ((⌊lam*(n:ℝ)/2⌋₊ : ℕ) : ℝ) ≤ lam*(n:ℝ)/2 := Nat.floor_le (by positivity)
  have hhi := Nat.lt_floor_add_one (lam*(n:ℝ)/2)
  constructor <;> linarith

private theorem stdAddChar_pair_eq_modeValue {n : ℕ} [NeZero n] (k : ZMod n) :
    ZMod.stdAddChar k + ZMod.stdAddChar (-k) = (modeValue k : ℂ) := by
  let t : ℝ := 2 * Real.pi * (k.valMinAbs : ℝ) / n
  have hpos : ZMod.stdAddChar k = Complex.exp ((t : ℂ) * Complex.I) := by
    rw [← ZMod.coe_valMinAbs k, ZMod.stdAddChar_coe]
    congr 1
    dsimp [t]
    push_cast
    ring
  have hneg : ZMod.stdAddChar (-k) = Complex.exp (-(t : ℂ) * Complex.I) := by
    rw [← ZMod.coe_valMinAbs k, ← Int.cast_neg, ZMod.stdAddChar_coe]
    congr 1
    dsimp [t]
    push_cast
    ring
  rw [hpos, hneg, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  change _ = ((2 * Real.cos t : ℝ) : ℂ)
  push_cast
  ring

private theorem mem_cutoffModes_iff_char_re {n : ℕ} [NeZero n] (lam : ℝ) (k : ZMod n) :
    k ∈ cutoffModes n lam ↔
      2 * Real.cos (Real.pi * lam) ≤ (ZMod.stdAddChar k + ZMod.stdAddChar (-k)).re := by
  classical
  rw [stdAddChar_pair_eq_modeValue, Complex.ofReal_re]
  simp [cutoffModes]

private theorem cycleGraph_adj_iff_zmod_shift {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u v : Fin n) :
    (SimpleGraph.cycleGraph n).Adj u v ↔
      ZMod.finEquiv n v = ZMod.finEquiv n u + 1 ∨
      ZMod.finEquiv n v = ZMod.finEquiv n u - 1 := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ m =>
      rw [SimpleGraph.cycleGraph_adj]
      have hs (a b : Fin (m+2)) : a - b = 1 ↔
          ZMod.finEquiv (m+2) a - ZMod.finEquiv (m+2) b = 1 := by
        rw [← map_sub, ← map_one (ZMod.finEquiv (m+2)), (ZMod.finEquiv (m+2)).injective.eq_iff]
      rw [hs u v, hs v u]
      constructor
      · rintro (h | h)
        · exact Or.inr (by linear_combination -h)
        · exact Or.inl (by linear_combination h)
      · rintro (h | h)
        · exact Or.inr (by linear_combination h)
        · exact Or.inl (by linear_combination -h)

private theorem cycleGraph_adjMatrix_eq_two_shifts {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v w : ZMod n) :
    (SimpleGraph.cycleGraph n).adjMatrix ℂ ((ZMod.finEquiv n).symm v)
        ((ZMod.finEquiv n).symm w) =
      (if w = v + 1 then 1 else 0) + (if w = v - 1 then 1 else 0) := by
  have hneq : v + 1 ≠ v - 1 := by
    intro h
    have h₂ : (2 : ZMod n) = 0 := by linear_combination h
    have hd : (n : ℤ) ∣ (2 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 n).1 (by simpa using h₂)
    have hl : (n : ℤ) ≤ 2 := Int.le_of_dvd (by decide) hd
    omega
  have hadj : (SimpleGraph.cycleGraph n).Adj ((ZMod.finEquiv n).symm v)
      ((ZMod.finEquiv n).symm w) ↔ (w = v + 1 ∨ w = v - 1) := by
    simpa using cycleGraph_adj_iff_zmod_shift hn ((ZMod.finEquiv n).symm v) ((ZMod.finEquiv n).symm w)
  rw [SimpleGraph.adjMatrix_apply]
  by_cases hp : w = v + 1
  · have hm : w ≠ v - 1 := fun he ↦ hneq (hp.symm.trans he)
    rw [if_pos (hadj.mpr (Or.inl hp)), if_pos hp, if_neg hm, add_zero]
  · by_cases hm : w = v - 1
    · rw [if_pos (hadj.mpr (Or.inr hm)), if_neg hp, if_pos hm, zero_add]
    · have hnot := fun h ↦ (hadj.mp h).elim hp hm
      rw [if_neg hnot, if_neg hp, if_neg hm, add_zero]

end TwoRegularCycleArcRank

end


section
-- Component from CycleArcEntry.lean
namespace TwoRegularSpectralLimit

open scoped BigOperators
open TwoRegularCycleArcRank

private theorem sum_int_Icc_symmetric (q : ℕ) (f : ℤ → ℝ) :
    (∑ a ∈ Finset.Icc (-(q : ℤ)) (q : ℤ), f a) =
      ∑ i ∈ Finset.range (2*q+1), f ((i : ℤ) - q) := by
  symm
  refine Finset.sum_nbij' (fun i : ℕ ↦ (i : ℤ) - q) (fun a : ℤ ↦ (a + (q : ℤ)).toNat)
    ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi
    rw [Finset.mem_range] at hi
    apply Finset.mem_Icc.mpr
    constructor <;> omega
  · intro a ha
    rw [Finset.mem_Icc] at ha
    apply Finset.mem_range.mpr
    omega
  · intro i _
    omega
  · intro a ha
    rw [Finset.mem_Icc] at ha
    omega

private theorem stdAddChar_intPair_re {n : ℕ} [NeZero n] (a z : ℤ) :
    (ZMod.stdAddChar ((a : ZMod n) * (z : ZMod n))).re =
      Real.cos (2 * Real.pi * (z : ℝ) / n * (a : ℝ)) := by
  rw [← Int.cast_mul, ZMod.stdAddChar_coe]
  have hArg : 2 * (Real.pi : ℂ) * Complex.I * ((a*z : ℤ) : ℂ) / n =
      ((2 * Real.pi * (z : ℝ) / n * (a : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hArg, Complex.exp_ofReal_mul_I_re]

/-- The real entry of the normalized Fourier projector is the discrete arc kernel. -/
private theorem normalized_cutoff_charSum_re_eq_discreteArcKernel {n : ℕ} [NeZero n] {lam : ℝ}
    (h₀ : 0 ≤ lam) (h₁ : lam < 1) (z : ℤ) (hz : |(z : ℝ)| ≤ (n : ℝ)/2) :
    (((n : ℂ)⁻¹ * ∑ k ∈ cutoffModes n lam,
        ZMod.stdAddChar (k * (z : ZMod n))) : ℂ).re = discreteArcKernel lam n z := by
  classical
  let q := ⌊(lam/2) * (n:ℝ)⌋₊
  have hq : ⌊lam*(n:ℝ)/2⌋₊ = q := by
    change ⌊lam*(n:ℝ)/2⌋₊ = ⌊(lam/2)*(n:ℝ)⌋₊
    rw [show lam*(n:ℝ)/2 = (lam/2)*(n:ℝ) by ring]
  let f : ZMod n ↪ ℤ := ⟨ZMod.valMinAbs, ZMod.injective_valMinAbs⟩
  have hInt : (cutoffModes n lam).map f = Finset.Icc (-(q:ℤ)) (q:ℤ) := by
    simpa only [f, hq] using cutoffModes_map_valMinAbs (n := n) h₀ h₁
  have hsum : (∑ k ∈ cutoffModes n lam, (ZMod.stdAddChar (k * (z : ZMod n))).re) =
      ∑ i ∈ Finset.range (2*q+1), Real.cos (2 * Real.pi * (z : ℝ) / n * ((i : ℝ) - q)) := by
    calc
      _ = ∑ a ∈ (cutoffModes n lam).map f,
          (ZMod.stdAddChar ((a : ZMod n) * (z : ZMod n))).re := by
        rw [Finset.sum_map]
        simp only [f, Function.Embedding.coeFn_mk, ZMod.coe_valMinAbs]
      _ = ∑ a ∈ Finset.Icc (-(q:ℤ)) (q:ℤ), Real.cos (2 * Real.pi * (z : ℝ) / n * (a : ℝ)) := by
        rw [hInt]
        exact Finset.sum_congr rfl (fun a _ ↦ stdAddChar_intPair_re a z)
      _ = _ := by rw [sum_int_Icc_symmetric]; simp only [Int.cast_sub, Int.cast_natCast]
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum, hsum, discreteArcKernel_cosSum lam n hn z hz]
  exact (div_eq_inv_mul _ _).symm

private theorem modeFraction_eq_cutoffModes_card_div {n : ℕ} [NeZero n] {lam : ℝ}
    (h₀ : 0 ≤ lam) (h₁ : lam < 1) :
    modeFraction lam n = ((cutoffModes n lam).card : ℝ) / n := by
  rw [modeFraction, cutoffModes_card h₀ h₁, show lam*(n:ℝ)/2 = (lam/2)*(n:ℝ) by ring]
  push_cast
  rfl

/-- On the canonical range the finite arc kernel has a uniform inverse-distance majorant. -/
private theorem abs_discreteArcKernel_le_inv_one_add_abs {n : ℕ} [NeZero n] {lam : ℝ}
    (h₀ : 0 ≤ lam) (h₁ : lam < 1) (z : ℤ) (hz : |(z : ℝ)| ≤ (n : ℝ)/2) :
    |discreteArcKernel lam n z| ≤ 1 / (1 + |(z : ℝ)|) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne n))
  by_cases hz₀ : z = 0
  · subst z
    have hc : (cutoffModes n lam).card ≤ n := by
      simpa only [ZMod.card] using Finset.card_le_univ (cutoffModes n lam)
    simp only [discreteArcKernel, Int.cast_zero, mul_zero, zero_div, Real.sinc_zero, mul_one,
      div_one, abs_zero, add_zero]
    rw [modeFraction_eq_cutoffModes_card_div h₀ h₁, abs_of_nonneg (by positivity),
      div_le_iff₀ hn, one_mul]
    exact_mod_cast hc
  let u : ℝ := Real.pi * (z : ℝ) / n
  let s := modeFraction lam n
  have hz' : (z : ℝ) ≠ 0 := by exact_mod_cast hz₀
  have hu : u ≠ 0 := div_ne_zero (mul_ne_zero Real.pi_ne_zero hz') hn.ne'
  have hupos : 0 < |u| := abs_pos.mpr hu
  have hub : |u| ≤ Real.pi / 2 := by
    dsimp [u]
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hn, div_le_iff₀ hn]
    nlinarith [mul_le_mul_of_nonneg_left hz Real.pi_pos.le]
  have hspos : 0 < s := by dsimp [s, modeFraction]; positivity
  have hsin := Real.mul_abs_le_abs_sin hub
  have hsin₀ : Real.sin u ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hsin)
  have hformula : discreteArcKernel lam n z =
      Real.sin (Real.pi * s * (z : ℝ)) / ((n : ℝ) * Real.sin u) := by
    change s * Real.sinc (Real.pi * s * (z : ℝ)) / Real.sinc u = _
    rw [Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hspos.ne') hz'),
      Real.sinc_of_ne_zero hu]
    dsimp [u]
    field_simp
  have hden : (2 : ℝ) * |(z : ℝ)| ≤ (n : ℝ) * |Real.sin u| := by
    have hh := mul_le_mul_of_nonneg_left hsin hn.le
    have hh' : (n : ℝ) * (2 / Real.pi * |u|) = 2 * |(z : ℝ)| := by
      dsimp [u]
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hn]
      field_simp
    rwa [hh'] at hh
  have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast Nat.succ_le_of_lt (Int.natAbs_pos.mpr hz₀)
  rw [hformula, abs_div, abs_mul, abs_of_pos hn]
  calc
    _ ≤ 1 / ((n : ℝ) * |Real.sin u|) :=
      div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    _ ≤ 1 / (1 + |(z : ℝ)|) := one_div_le_one_div_of_le (by positivity) (le_trans (by linarith) hden)

end TwoRegularSpectralLimit

end


section
-- Component from CycleOffsets.lean

open scoped BigOperators

namespace TwoRegularCycleOffsets

/-- The half-open interval of signed representatives, including the positive antipode. -/
private def Canonical (n : ℕ) (z : ℤ) : Prop := z * 2 ∈ Set.Ioc (-(n : ℤ)) (n : ℤ)

/-- Canonical cyclic steps whose sum returns to the initial residue. -/
private def CanonicalClosed {ι : Type*} [Fintype ι] (n : ℕ) (w : ι → ℤ) : Prop :=
  (∀ i, Canonical n (w i)) ∧ (n : ℤ) ∣ ∑ i, w i

private theorem canonical_valMinAbs {n : ℕ} [NeZero n] (x : ZMod n) : Canonical n x.valMinAbs :=
  x.valMinAbs_mem_Ioc

private theorem canonical_iff_valMinAbs {n : ℕ} [NeZero n] (z : ℤ) :
    Canonical n z ↔ (z : ZMod n).valMinAbs = z := by
  constructor
  · intro h
    exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, h⟩
  · intro h
    rw [← h]
    exact canonical_valMinAbs _

private theorem canonical_abs_double_le {n : ℕ} {z : ℤ} (hz : Canonical n z) : |z| * 2 ≤ (n : ℤ) := by
  rw [← abs_of_pos (show (0 : ℤ) < 2 by decide), ← abs_mul]
  exact abs_le.mpr ⟨hz.1.le, hz.2⟩

private theorem canonical_of_small {n B : ℕ} {z : ℤ} (hB : z.natAbs ≤ B) (hn : 2 * B < n) :
    Canonical n z := by
  have hAbs : |z| ≤ (B : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hB
  have hb := abs_le.mp hAbs
  exact ⟨by omega, by omega⟩

private theorem valMinAbs_canonicalClosed_iff {ι : Type*} [Fintype ι] {n : ℕ} [NeZero n]
    (w : ι → ZMod n) : CanonicalClosed n (fun i ↦ (w i).valMinAbs) ↔ ∑ i, w i = 0 := by
  unfold CanonicalClosed
  rw [and_iff_right (fun i ↦ canonical_valMinAbs (w i)), ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.cast_sum]
  simp [ZMod.coe_valMinAbs]

private theorem eq_zero_of_dvd_of_abs_lt {n : ℕ} {z : ℤ} (hd : (n : ℤ) ∣ z)
    (hsmall : |z| < (n : ℤ)) : z = 0 := by
  by_contra hne
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp hd)
  rw [Int.abs_eq_natAbs] at hsmall
  have hlt : z.natAbs < n := by exact_mod_cast hsmall
  exact (not_le_of_gt hlt) hle

private theorem canonical_eq_of_dvd_sub {n : ℕ} {x y : ℤ} (hx : Canonical n x) (hy : Canonical n y)
    (hd : (n : ℤ) ∣ x - y) : x = y := by
  have hsmall : |x - y| < (n : ℤ) := by
    apply abs_lt.mpr
    have hxl := hx.1
    have hxu := hx.2
    have hyl := hy.1
    have hyu := hy.2
    constructor <;> omega
  exact sub_eq_zero.mp (eq_zero_of_dvd_of_abs_lt hd hsmall)

private theorem dropCoordinate_injOn {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (k : ι) :
    Set.InjOn (fun (w : ι → ℤ) (i : {i : ι // i ≠ k}) ↦ w i.1)
      {w | CanonicalClosed n w} := by
  intro w hw u hu h
  have hother (i : ι) (hi : i ≠ k) : w i = u i := congrFun h ⟨i, hi⟩
  have hs : (∑ i ∈ Finset.univ.erase k, w i) = ∑ i ∈ Finset.univ.erase k, u i := by
    exact Finset.sum_congr rfl (fun i hi ↦ hother i (Finset.mem_erase.mp hi).1)
  have hd : (n : ℤ) ∣ w k - u k := by
    have hsub := Int.dvd_sub hw.2 hu.2
    rw [← Finset.sum_erase_add _ w (Finset.mem_univ k),
      ← Finset.sum_erase_add _ u (Finset.mem_univ k), hs, add_sub_add_left_eq_sub] at hsub
    exact hsub
  funext i
  by_cases hi : i = k
  · subst i
    exact canonical_eq_of_dvd_sub (hw.1 k) (hu.1 k) hd
  · exact hother i hi

private theorem sum_abs_le_card_mul {ι : Type*} (s : Finset ι) (w : ι → ℤ) (B : ℕ)
    (hB : ∀ i ∈ s, (w i).natAbs ≤ B) :
    (∑ i ∈ s, |w i|) ≤ (s.card : ℤ) * (B : ℤ) := by
  calc
    (∑ i ∈ s, |w i|) ≤ ∑ _i ∈ s, (B : ℤ) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hB i hi
    _ = _ := by simp

/-- A step outside the enlarged window forces a large step after deleting any coordinate. -/
private theorem exists_large_after_drop {ι : Type*} [Fintype ι] [DecidableEq ι] {n B : ℕ}
    {w : ι → ℤ} (hw : CanonicalClosed n w)
    (hlarge : ∃ i, (Fintype.card ι - 1) * B < (w i).natAbs) (k : ι) :
    ∃ i, i ≠ k ∧ B < (w i).natAbs := by
  classical
  by_contra! hno
  let s := Finset.univ.erase k
  have hS : (∑ i ∈ s, |w i|) ≤ (((Fintype.card ι - 1) * B : ℕ) : ℤ) := by
    have hcard : s.card = Fintype.card ι - 1 := by simp [s, Finset.card_erase_of_mem]
    rw [Nat.cast_mul, ← hcard]
    exact sum_abs_le_card_mul s w B (fun i hi ↦ hno i (Finset.mem_erase.mp hi).1)
  obtain ⟨a, ha⟩ := hlarge
  have hA : (((Fintype.card ι - 1) * B : ℕ) : ℤ) < |w a| := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast ha
  have hak : a = k := by
    by_contra hne
    have hmem : a ∈ s := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    have hle : |w a| ≤ ∑ i ∈ s, |w i| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (w i)) hmem
    exact (not_le_of_gt hA) (hle.trans hS)
  subst a
  have hsmall : |∑ i ∈ s, w i| < |w k| :=
    (Finset.abs_sum_le_sum_abs _ _).trans_lt (hS.trans_lt hA)
  have htot : (∑ i, w i) = (∑ i ∈ s, w i) + w k :=
    (Finset.sum_erase_add _ w (Finset.mem_univ k)).symm
  have htotalSmall : |∑ i, w i| < (n : ℤ) := by
    rw [htot]
    calc
      |(∑ i ∈ s, w i) + w k| ≤ |∑ i ∈ s, w i| + |w k| := abs_add_le _ _
      _ < |w k| * 2 := by omega
      _ ≤ (n : ℤ) := canonical_abs_double_le (hw.1 k)
  have hzero := eq_zero_of_dvd_of_abs_lt hw.2 htotalSmall
  rw [htot] at hzero
  have hneg : (∑ i ∈ s, w i) = -(w k) := by omega
  rw [hneg, abs_neg] at hsmall
  exact (lt_irrefl _ hsmall)

private theorem abs_subsum_le {ι : Type*} [Fintype ι] (w : ι → ℤ) (B : ℕ)
    (hB : ∀ i, (w i).natAbs ≤ B) (s : Finset ι) :
    |∑ i ∈ s, w i| ≤ ((Fintype.card ι * B : ℕ) : ℤ) := by
  calc
    |∑ i ∈ s, w i| ≤ ∑ i ∈ s, |w i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ (s.card : ℤ) * (B : ℤ) := sum_abs_le_card_mul s w B (fun i _ ↦ hB i)
    _ ≤ _ := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s)
        (Int.natCast_nonneg B)

private theorem small_closed_iff_sum_eq_zero {ι : Type*} [Fintype ι] {n B : ℕ} {w : ι → ℤ}
    (hB : ∀ i, (w i).natAbs ≤ B) (hn : Fintype.card ι * B < n) :
    (n : ℤ) ∣ (∑ i, w i) ↔ ∑ i, w i = 0 := by
  constructor
  · intro hd
    apply eq_zero_of_dvd_of_abs_lt hd
    exact (abs_subsum_le w B hB Finset.univ).trans_lt (by exact_mod_cast hn)
  · rintro h
    rw [h]
    exact dvd_zero _

private theorem small_canonicalClosed_iff {ι : Type*} [Fintype ι] {n B : ℕ} {w : ι → ℤ}
    (hB : ∀ i, (w i).natAbs ≤ B) (hn : 2 * (Fintype.card ι * B) < n) :
    CanonicalClosed n w ↔ ∑ i, w i = 0 := by
  have hCanon : ∀ i, Canonical n (w i) := by
    intro i
    have hcard := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨i⟩)
    have hle : B ≤ Fintype.card ι * B := by
      simpa using Nat.mul_le_mul_right B (Nat.succ_le_of_lt hcard)
    exact canonical_of_small (hB i) (by omega)
  unfold CanonicalClosed
  rw [and_iff_right hCanon, small_closed_iff_sum_eq_zero hB (by omega)]

private theorem small_subsum_cast_eq_iff {ι : Type*} [Fintype ι] {n B : ℕ} {w : ι → ℤ}
    (hB : ∀ i, (w i).natAbs ≤ B) (hn : 2 * (Fintype.card ι * B) < n) (s t : Finset ι) :
    (((∑ i ∈ s, w i) : ℤ) : ZMod n) = (((∑ i ∈ t, w i) : ℤ) : ZMod n) ↔
      (∑ i ∈ s, w i) = ∑ i ∈ t, w i := by
  let x := ∑ i ∈ s, w i
  let y := ∑ i ∈ t, w i
  change (x : ZMod n) = (y : ZMod n) ↔ x = y
  constructor
  · intro h
    have hd : (n : ℤ) ∣ x-y := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
      rw [Int.cast_sub, h, sub_self])
    have hAbs : |x-y| ≤ |x| + |y| := by simpa [sub_eq_add_neg] using abs_add_le x (-y)
    have hx := abs_subsum_le w B hB s
    have hy := abs_subsum_le w B hB t
    have hn' : 2 * ((Fintype.card ι * B : ℕ) : ℤ) < (n : ℤ) := by exact_mod_cast hn
    have hd' : |x-y| < (n : ℤ) := hAbs.trans_lt (by change |x| ≤ _ at hx; change |y| ≤ _ at hy; omega)
    exact sub_eq_zero.mp (eq_zero_of_dvd_of_abs_lt hd hd')
  · intro h
    rw [h]

/-- No extra identification of visits occurs in a sufficiently large finite cycle. -/
private theorem card_small_subsum_visits {ι ρ : Type*} [Fintype ι] [Fintype ρ] {n B : ℕ} {w : ι → ℤ}
    (hB : ∀ i, (w i).natAbs ≤ B) (hn : 2 * (Fintype.card ι * B) < n) (S : ρ → Finset ι) :
    (Finset.univ.image (fun j ↦ (((∑ i ∈ S j, w i) : ℤ) : ZMod n))).card =
      (Finset.univ.image (fun j ↦ ∑ i ∈ S j, w i)).card := by
  classical
  let f (j : ρ) : ℤ := ∑ i ∈ S j, w i
  let c (z : ℤ) : ZMod n := z
  change (Finset.univ.image (c ∘ f)).card = (Finset.univ.image f).card
  rw [← Finset.image_image]
  apply Finset.card_image_of_injOn
  intro x hx y hy heq
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
  exact (small_subsum_cast_eq_iff hB hn (S a) (S b)).mp heq

end TwoRegularCycleOffsets

end


section
-- Component from CycleMoments.lean
open Filter Finset OMA.S_mo_480034 TwoRegularCycleOffsets
open scoped Topology

namespace TwoRegularSpectralLimit

/-- The empty prefix is the root. The other prefixes enumerate the intermediate vertices. -/
private def stepPrefixes (j : ℕ) (i : Option (Fin j)) : Finset (Fin (j+1)) :=
  match i with
  | none => ∅
  | some i => univ.filter fun k => k.val ≤ i.val

/-- Number of distinct visits of an integer walk. -/
private def lineVisitCount {j : ℕ} (w : Fin (j+1) → ℤ) : ℕ :=
  (univ.image (fun i : Option (Fin j) => ∑ k ∈ stepPrefixes j i, w k)).card

/-- Number of distinct visits after reducing the same steps modulo the cycle length. -/
private def cyclicVisitCount (L : ℕ) {j : ℕ} (w : Fin (j+1) → ℤ) : ℕ :=
  (univ.image (fun i : Option (Fin j) => (((∑ k ∈ stepPrefixes j i, w k) : ℤ) : ZMod L))).card

private noncomputable def stepWindow (R j : ℕ) : Finset (Fin (j+1) → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(R : ℤ)) R

private theorem mem_stepWindow {R j : ℕ} {w : Fin (j+1) → ℤ} :
    w ∈ stepWindow R j ↔ ∀ i, (w i).natAbs ≤ R := by
  rw [stepWindow, Fintype.mem_piFinset]
  simp only [Finset.mem_Icc]
  exact forall_congr' fun i => by omega

private noncomputable def cyclicTuples (L j : ℕ) : Finset (Fin (j+1) → ℤ) := by
  classical
  exact (stepWindow L j).filter (CanonicalClosed L)

private theorem mem_cyclicTuples {L j : ℕ} {w : Fin (j+1) → ℤ} :
    w ∈ cyclicTuples L j ↔ CanonicalClosed L w := by
  classical
  rw [cyclicTuples, mem_filter, mem_stepWindow]
  refine and_iff_right_of_imp fun h i => ?_
  have H := canonical_abs_double_le (h.1 i)
  rw [← Int.natCast_natAbs] at H
  omega

private noncomputable def cycleMoment (L j : ℕ) (lam : ℝ) (maskProb : ℕ → ℝ) : ℝ :=
  ∑ w ∈ cyclicTuples L j,
    maskProb (cyclicVisitCount L w) * ∏ i, discreteArcKernel lam L (w i)

private noncomputable def lineStepsTerm (κ lam : ℝ) {j : ℕ} (w : Fin (j+1) → ℤ) : ℝ := by
  classical
  exact if ∑ i, w i = 0 then κ ^ lineVisitCount w * ∏ i, arcKernel lam (w i) else 0

set_option maxHeartbeats 700000 in
/-- The explicit limiting cyclic walk sum is absolutely summable on the integer lattice. -/
private theorem summable_lineStepsTerm (κ lam : ℝ) (hk : 0 ≤ κ) (hk' : κ ≤ 1)
    (hl : 0 ≤ lam) (hl' : lam ≤ 1) (j : ℕ) (hj : 0 < j) :
    Summable (fun w : Fin (j+1) → ℤ => |lineStepsTerm κ lam w|) := by
  classical
  have hc : 2 ≤ Fintype.card (Fin (j+1)) := by simpa using Nat.succ_le_succ hj
  let g (w : Fin (j+1) → ℤ) : ℝ := |κ ^ lineVisitCount w * ∏ i, arcKernel lam (w i)|
  have hs : Summable (fun w : {w : Fin (j+1) → ℤ // ∑ i, w i = 0} => g w.val) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun w => ?_) (summable_closed_majorant hc)
    simp only [g, abs_mul, abs_of_nonneg (pow_nonneg hk _), abs_prod]
    exact (mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _) (pow_le_one₀ hk hk')).trans
      (prod_le_prod (fun _ _ => abs_nonneg _) fun _ _ => abs_arcKernel_le lam hl hl' _)
  have hs' : Summable (({w : Fin (j+1) → ℤ | ∑ i, w i = 0} : Set _).indicator g) :=
    summable_subtype_iff_indicator.mp hs
  refine hs'.congr fun w => ?_
  by_cases h : ∑ i, w i = 0
  · have hm : w ∈ ({w : Fin (j+1) → ℤ | ∑ i, w i = 0} : Set _) := h
    rw [Set.indicator_of_mem hm, lineStepsTerm, if_pos h]
  · have hm : w ∉ ({w : Fin (j+1) → ℤ | ∑ i, w i = 0} : Set _) := h
    rw [Set.indicator_of_notMem hm, lineStepsTerm, if_neg h, abs_zero]

/-- A growing cyclic component has the same limiting moments as the integer line. The marking
function can depend on a second parameter, such as the size of the whole random graph. -/
private theorem tendsto_cycleMoment {X : Type*} {F : Filter X}
    (L : X → ℕ) (hL : Tendsto L F atTop) (maskProb : X → ℕ → ℝ)
    (κ lam : ℝ) (hk : 0 ≤ κ) (hk' : κ ≤ 1) (hl : 0 ≤ lam) (hl' : lam < 1)
    (hm : ∀ v : ℕ, Tendsto (fun x => maskProb x v) F (𝓝 (κ^v)))
    (hm1 : ∀ᶠ x in F, ∀ v, |maskProb x v| ≤ 1) (j : ℕ) (hj : 0 < j) :
    Tendsto (fun x => cycleMoment (L x) j lam (maskProb x)) F
      (𝓝 (∑' w : Fin (j+1) → ℤ, lineStepsTerm κ lam w)) := by
  classical
  apply tendsto_sum_of_uniform_tails (fun x => cyclicTuples (L x) j)
    (fun x w => maskProb x (cyclicVisitCount (L x) w) * ∏ i, discreteArcKernel lam (L x) (w i))
  · exact summable_lineStepsTerm κ lam hk hk' hl hl'.le j hj
  · intro w
    let B : ℕ := ∑ i, (w i).natAbs
    have hB (i) : (w i).natAbs ≤ B :=
      single_le_sum (f := fun k => (w k).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have hlarge : ∀ᶠ x in F, 2 * (Fintype.card (Fin (j+1)) * B) < L x :=
      hL.eventually (eventually_gt_atTop _)
    by_cases hclosed : ∑ i, w i = 0
    · rw [lineStepsTerm, if_pos hclosed]
      have hprod : Tendsto (fun x => ∏ i, discreteArcKernel lam (L x) (w i)) F
          (𝓝 (∏ i, arcKernel lam (w i))) :=
        tendsto_finsetProd _ fun i _ => (tendsto_discreteArcKernel lam hl (w i)).comp hL
      apply ((hm (lineVisitCount w)).mul hprod).congr'
      filter_upwards [hlarge] with x hx
      have hb : w ∈ cyclicTuples (L x) j := mem_cyclicTuples.mpr ((small_canonicalClosed_iff hB hx).2 hclosed)
      have hv := card_small_subsum_visits hB hx (stepPrefixes j)
      simp only [if_pos hb]
      rw [show cyclicVisitCount (L x) w = lineVisitCount w from hv]
    · rw [lineStepsTerm, if_neg hclosed]
      apply tendsto_const_nhds.congr'
      filter_upwards [hlarge] with x hx
      have hb : w ∉ cyclicTuples (L x) j := fun h => hclosed ((small_canonicalClosed_iff hB hx).1 (mem_cyclicTuples.mp h))
      rw [if_neg hb]
  · intro ε hε
    have hc : 2 ≤ Fintype.card (Fin (j+1)) := by simpa using Nat.succ_le_succ hj
    obtain ⟨B, hB⟩ := uniform_omit_tail hc ε hε
    let R := (Fintype.card (Fin (j+1)) - 1) * B
    refine ⟨stepWindow R j, ?_⟩
    filter_upwards [hm1, hL.eventually (eventually_gt_atTop 0)] with x hxmask hxL
    let C := cyclicTuples (L x) j \ stepWindow R j
    have hc' (w : Fin (j+1) → ℤ) (hw : w ∈ C) : CanonicalClosed (L x) w :=
      mem_cyclicTuples.mp (Finset.mem_sdiff.mp hw).1
    have : NeZero (L x) := ⟨hxL.ne'⟩
    refine (sum_le_sum (fun w hw => ?_)).trans (hB C ?_ ?_)
    · rw [abs_mul, abs_prod]
      refine (mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _) (hxmask _)).trans ?_
      apply prod_le_prod (fun _ _ => abs_nonneg _)
      intro i _
      have hz := canonical_abs_double_le ((hc' w hw).1 i)
      have hz' : |(w i : ℝ)| * 2 ≤ (L x : ℝ) := by exact_mod_cast hz
      exact abs_discreteArcKernel_le_inv_one_add_abs hl hl' _ (by linarith)
    · intro k w hw r hr heq
      exact dropCoordinate_injOn (L x) k (hc' w hw) (hc' r hr) heq
    · intro w hw k
      have hbig := (Finset.mem_sdiff.mp hw).2
      rw [mem_stepWindow] at hbig
      push Not at hbig
      exact exists_large_after_drop (hc' w hw) hbig k

/-- The sole one-step closed tuple is the zero step. -/
private theorem cycleMoment_zero (L : ℕ) (hL : 0 < L) (lam : ℝ) (P : ℕ → ℝ) :
    cycleMoment L 0 lam P = P 1 * modeFraction lam L := by
  classical
  have hS : cyclicTuples L 0 = {0} := by
    ext w
    rw [mem_cyclicTuples, mem_singleton]
    constructor
    · intro hw
      have hD := hw.2
      rw [Fin.sum_univ_one] at hD
      have hab := canonical_abs_double_le (hw.1 0)
      have h := eq_zero_of_dvd_of_abs_lt hD (by exact_mod_cast (show |w 0| < (L : ℤ) by omega))
      funext i
      have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst i
      exact h
    · rintro rfl
      refine ⟨fun i => ?_, by simp⟩
      change (-(L : ℤ) < (0 : ℤ) * 2 ∧ (0 : ℤ) * 2 ≤ (L : ℤ))
      omega
  rw [cycleMoment, hS, sum_singleton]
  have hcard : cyclicVisitCount L (j := 0) 0 = 1 := by
    unfold cyclicVisitCount
    simp [stepPrefixes]
  simp [hcard, discreteArcKernel]

/-- A single constant bounds all rooted cyclic moments of a given order, for any marking law
bounded by one. -/
private theorem exists_cycleMoment_bound (lam : ℝ) (hl : 0 ≤ lam) (hl' : lam < 1) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, 0 < L → ∀ P : ℕ → ℝ, (∀ v, |P v| ≤ 1) →
      |cycleMoment L j lam P| ≤ C := by
  classical
  by_cases hj : j = 0
  · subst j
    refine ⟨1, zero_le_one, fun L hL P hP => ?_⟩
    have : NeZero L := ⟨hL.ne'⟩
    rw [cycleMoment_zero L hL, abs_mul]
    have H := abs_discreteArcKernel_le_inv_one_add_abs (n := L) hl hl' 0 (by norm_num only [Int.cast_zero, abs_zero]; positivity)
    have hf : |modeFraction lam L| ≤ 1 := by simpa [discreteArcKernel] using H
    exact mul_le_one₀ (hP _) (abs_nonneg _) hf
  have hc : 2 ≤ Fintype.card (Fin (j+1)) := by simpa using Nat.succ_le_succ (Nat.pos_of_ne_zero hj)
  obtain ⟨B, hB⟩ := uniform_omit_tail hc 1 one_pos
  let R := (Fintype.card (Fin (j+1)) - 1) * B
  let E := stepWindow R j
  refine ⟨(E.card : ℝ) + 1, by positivity, fun L hL P hP => ?_⟩
  have : NeZero L := ⟨hL.ne'⟩
  let S := cyclicTuples L j
  let g (w : Fin (j+1) → ℤ) : ℝ := P (cyclicVisitCount L w) * ∏ i, discreteArcKernel lam L (w i)
  let f (w : Fin (j+1) → ℤ) : ℝ := ∏ i, 1 / (1 + |(w i : ℝ)|)
  have hbound (w) (hw : w ∈ S) : |g w| ≤ f w := by
    change |P (cyclicVisitCount L w) * ∏ i, discreteArcKernel lam L (w i)| ≤ _
    rw [abs_mul, abs_prod]
    refine (mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _) (hP _)).trans ?_
    apply prod_le_prod (fun _ _ => abs_nonneg _)
    intro i _
    have hz := canonical_abs_double_le ((mem_cyclicTuples.mp hw).1 i)
    have hz' : |(w i : ℝ)| * 2 ≤ (L : ℝ) := by exact_mod_cast hz
    exact abs_discreteArcKernel_le_inv_one_add_abs hl hl' _ (by linarith)
  have hsmall (w) : f w ≤ 1 :=
    Finset.prod_le_one (fun _ _ => by positivity) (fun i _ => div_le_one_of_le₀ (le_add_of_nonneg_right (abs_nonneg (w i : ℝ))) (by positivity))
  have htail : ∑ w ∈ S \ E, f w ≤ 1 := by
    refine hB (S \ E) (fun k w hw r hr eq => ?_) (fun w hw k => ?_)
    · exact dropCoordinate_injOn L k (mem_cyclicTuples.mp (Finset.mem_sdiff.mp hw).1)
        (mem_cyclicTuples.mp (Finset.mem_sdiff.mp hr).1) eq
    · have hout := (Finset.mem_sdiff.mp hw).2
      change w ∉ stepWindow R j at hout
      rw [mem_stepWindow] at hout
      push Not at hout
      exact exists_large_after_drop (mem_cyclicTuples.mp (Finset.mem_sdiff.mp hw).1) hout k
  have hhead : ∑ w ∈ S ∩ E, f w ≤ (E.card : ℝ) := by
    refine (sum_le_sum fun w _ => hsmall w).trans ?_
    simpa using (Nat.cast_le.mpr (card_le_card (inter_subset_right : S ∩ E ⊆ E)) : (_ : ℝ) ≤ _)
  have hsplit := sum_sdiff (f := f) (inter_subset_left : S ∩ E ⊆ S)
  rw [Finset.sdiff_inter_self_left] at hsplit
  change |∑ w ∈ S, g w| ≤ _
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun w hw => hbound w hw).trans ?_)
  rw [← hsplit]
  linarith

end TwoRegularSpectralLimit


end


section
-- Component from ClosedSteps.lean

namespace TwoRegularSpectralLimit

open Finset

variable {A : Type*} [AddCommGroup A]

/-- Differences between consecutive vertices, including the final return. -/
private def stepDifferences : (j : ℕ) → A → (Fin j → A) → A → Fin (j + 1) → A
  | 0, a, _, b => fun _ => a - b
  | j+1, a, w, b => Fin.cons (a - w 0) (stepDifferences j (w 0) (Fin.tail w) b)

/-- Reconstruct the intermediate vertices from the starting vertex and signed steps. -/
private def intermediateVertices : (j : ℕ) → A → (Fin (j+1) → A) → Fin j → A
  | 0, _, _ => Fin.elim0
  | j+1, a, r =>
      Fin.cons (a - r 0) (intermediateVertices j (a - r 0) (Fin.tail r))

@[simp] theorem stepDifferences_sum (j : ℕ) (a b : A) (w : Fin j → A) :
    ∑ i, stepDifferences j a w b i = a - b := by
  induction j generalizing a with
  | zero => rw [Fin.sum_univ_one]; rfl
  | succ j ih =>
    simp only [stepDifferences, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ih]
    abel

@[simp] theorem intermediateVertices_stepDifferences (j : ℕ) (a b : A) (w : Fin j → A) :
    intermediateVertices j a (stepDifferences j a w b) = w := by
  induction j generalizing a with
  | zero => exact Subsingleton.elim _ _
  | succ j ih =>
    simp only [stepDifferences, intermediateVertices, Fin.cons_zero, Fin.tail_cons, sub_sub_cancel,
      ih, Fin.cons_self_tail]

@[simp] theorem stepDifferences_intermediateVertices (j : ℕ) (a : A) (r : Fin (j+1) → A) :
    stepDifferences j a (intermediateVertices j a r) (a - ∑ i, r i) = r := by
  induction j generalizing a with
  | zero =>
    funext i
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst i
    simp [stepDifferences]
  | succ j ih =>
    have h : a - ∑ i, r i = (a - r 0) - ∑ i, Fin.tail r i := by
      rw [Fin.sum_univ_succ]
      simp [Fin.tail_def, sub_add_eq_sub_sub]
    rw [h]
    simp only [stepDifferences, intermediateVertices, Fin.cons_zero, Fin.tail_cons, sub_sub_cancel,
      ih, Fin.cons_self_tail]

/-- At a fixed root, closed walks and zero-sum step tuples are equivalent. -/
private def closedStepEquiv (j : ℕ) (a : A) : (Fin j → A) ≃ {r : Fin (j + 1) → A // ∑ i, r i = 0} where
  toFun w := ⟨stepDifferences j a w a, by simp⟩
  invFun r := intermediateVertices j a r.val
  left_inv w := intermediateVertices_stepDifferences j a a w
  right_inv r := by
    apply Subtype.ext
    change stepDifferences j a (intermediateVertices j a r.val) a = r.val
    simpa [r.property] using stepDifferences_intermediateVertices j a r.val

/-- Reconstructing vertices commutes with additive homomorphisms. -/
private theorem map_intermediateVertices {B : Type*} [AddCommGroup B] (f : A →+ B)
    (j : ℕ) (a : A) (r : Fin (j+1) → A) :
    f ∘ intermediateVertices j a r = intermediateVertices j (f a) (f ∘ r) := by
  induction j generalizing a with
  | zero => exact Subsingleton.elim _ _
  | succ j ih =>
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [intermediateVertices, Function.comp_def]
    · simpa [intermediateVertices, Function.comp_def, Fin.tail_def] using
        congrFun (ih (a - r 0) (Fin.tail r)) k

/-- Intermediate vertices are the root minus the consecutive prefix sums. -/
private theorem intermediateVertices_prefix (j : ℕ) (a : A) (r : Fin (j+1) → A) (i : Fin j) :
    intermediateVertices j a r i = a - ∑ k ∈ univ.filter (fun k : Fin (j+1) => k.val ≤ i.val), r k := by
  induction j generalizing a with
  | zero => exact Fin.elim0 i
  | succ j ih =>
    refine Fin.cases ?_ (fun l => ?_) i
    · rw [intermediateVertices, Fin.cons_zero, sum_filter, Fin.sum_univ_succ]
      simp [Fin.val_succ]
    · have hs : (∑ k : Fin (j+1+1), if k.val ≤ l.succ.val then r k else 0) =
          r 0 + ∑ k : Fin (j+1), if k.val ≤ l.val then r k.succ else 0 := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.zero_le, if_true, Fin.val_succ, Nat.add_le_add_iff_right]
      rw [intermediateVertices, Fin.cons_succ, ih (a - r 0) (Fin.tail r) l, sum_filter, sum_filter, hs]
      simp only [Fin.tail_def]
      abel

/-- The cycle-shifted and integer walk weights can be compared at the same rooted step tuple. -/
private theorem intermediateVertices_sub_root (j : ℕ) (a : A) (r : Fin (j+1) → A) (i : Fin j) :
    intermediateVertices j a r i = a + intermediateVertices j 0 r i := by
  rw [intermediateVertices_prefix, intermediateVertices_prefix]
  abel

end TwoRegularSpectralLimit


end


section
-- Component from WalkMoments.lean
open Filter Matrix Finset OMA.S_mo_480034 TwoRegularCycleOffsets
open scoped Topology

namespace TwoRegularSpectralLimit

private theorem option_image {A B : Type*} [Fintype A] [DecidableEq B] (f : Option A → B) :
    univ.image f = insert (f none) (univ.image fun a => f (some a)) := by
  ext x
  simp only [mem_image, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨i, rfl⟩
    cases i with
    | none => exact Or.inl rfl
    | some a => exact Or.inr ⟨a, rfl⟩
  · rintro (h | ⟨a, h⟩)
    · exact ⟨none, h.symm⟩
    · exact ⟨some a, h⟩

private theorem visited_prefix_eq_image {A : Type*} [AddCommGroup A] [DecidableEq A]
    {j : ℕ} (a : A) (w : Fin (j+1) → A) :
    visited a (intermediateVertices j a w) a =
      (univ.image (fun i : Option (Fin j) => ∑ k ∈ stepPrefixes j i, w k)).image (fun x => a - x) := by
  rw [image_image, option_image]
  simp only [visited, insert_idem, Function.comp_apply, stepPrefixes, sum_empty, sub_zero]
  congr 1
  exact image_congr fun i _ => (intermediateVertices_prefix j a w i)

/-- Visit counts along an integer walk are determined by its signed increments. -/
private theorem visited_integer_card {j : ℕ} (a : ℤ) (w : Fin (j+1) → ℤ) :
    (visited a (intermediateVertices j a w) a).card = lineVisitCount w := by
  rw [visited_prefix_eq_image, card_image_of_injective _ (show Function.Injective (fun x : ℤ => a-x) from sub_right_injective), lineVisitCount]

/-- Visit counts on a cyclic walk are computed by the same prefixes reduced modulo its length. -/
private theorem visited_cyclic_card {j L : ℕ} (a : ZMod L) (w : Fin (j+1) → ℤ) :
    (visited a (intermediateVertices j a (fun i => (w i : ZMod L))) a).card = cyclicVisitCount L w := by
  rw [visited_prefix_eq_image, card_image_of_injective _ (show Function.Injective (fun x : ZMod L => a-x) from sub_right_injective), cyclicVisitCount]
  congr 2
  funext t
  rw [Int.cast_sum]

/-- The product of weights on consecutive differences is the general closed-walk matrix weight. -/
private theorem weight_eq_prod_stepDifferences {A : Type*} [AddCommGroup A] (K : A → ℝ) (j : ℕ)
    (a b : A) (w : Fin j → A) :
    walkWeight (fun x y => K (x-y)) j a w b = ∏ i, K (stepDifferences j a w b i) := by
  induction j generalizing a with
  | zero => simp [walkWeight, stepDifferences]
  | succ j ih =>
    change K (a-w 0) * walkWeight (fun x y => K (x-y)) j (w 0) (Fin.tail w) b = _
    rw [Fin.prod_univ_succ]
    simp only [stepDifferences, Fin.cons_zero, Fin.cons_succ]
    congr 1
    exact ih _ _

/-- The original Bernoulli trace and the cycle comparison use the same limiting walk sum. -/
private theorem bernoulliTrace_tendsto_lineSteps (κ lam : ℝ) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1)
    (hl : 0 ≤ lam) (hl' : lam ≤ 1) (j : ℕ) (hj : 0 < j) :
    Tendsto (fun L => bernoulliTrace κ lam L (j+1)) atTop
      (𝓝 (∑' w : Fin (j+1) → ℤ, lineStepsTerm κ lam w)) := by
  classical
  have h := bernoulliTrace_tendsto_momentTerm κ lam hκ hκ' hl hl' j hj
  have he : (∑' w : Fin j → ℤ, momentTerm κ lam w) =
      ∑' w : Fin (j+1) → ℤ, lineStepsTerm κ lam w := by
    let T := {w : Fin (j+1) → ℤ | ∑ i, w i = 0}
    let e : (Fin j → ℤ) ≃ T := closedStepEquiv j 0
    calc
      _ = ∑' w : T, momentTerm κ lam (e.symm w) := (e.symm.tsum_eq _).symm
      _ = ∑' w : T, κ ^ lineVisitCount w.val * ∏ i, arcKernel lam (w.val i) := by
        apply tsum_congr
        intro w
        change κ ^ (visited 0 (intermediateVertices j 0 w.val) 0).card *
          walkWeight (lineKernel lam) j 0 (intermediateVertices j 0 w.val) 0 = _
        rw [visited_integer_card, show lineKernel lam = (fun x y => arcKernel lam (x-y)) by rfl,
          weight_eq_prod_stepDifferences]
        have H := stepDifferences_intermediateVertices j (0 : ℤ) w.val
        have hz : ∑ i, w.val i = 0 := w.property
        rw [hz, sub_zero] at H
        rw [H]
      _ = _ := by
        rw [_root_.tsum_subtype T (fun w => κ ^ lineVisitCount w * ∏ i, arcKernel lam (w i))]
        apply tsum_congr
        intro w
        by_cases h : ∑ i, w i = 0 <;> simp [T, lineStepsTerm, Set.indicator, h]
  rwa [he] at h

/-- Exact rooted walk formula for a finite circulant cutoff kernel. -/
private theorem cyclic_rooted_walks {L : ℕ} [NeZero L] (lam : ℝ) (P : ℕ → ℝ) (j : ℕ) (a : ZMod L) :
    (∑ w : Fin j → ZMod L, P (visited a w a).card *
      walkWeight (fun x y : ZMod L => discreteArcKernel lam L (x-y).valMinAbs) j a w a) =
      cycleMoment L j lam P := by
  classical
  let C := {w : Fin (j+1) → ZMod L // ∑ i, w i = 0}
  let e : (Fin j → ZMod L) ≃ C := closedStepEquiv j a
  let R (r : C) : Fin (j+1) → ℤ := fun i => (r.val i).valMinAbs
  have hR : Function.Injective R := by
    intro w v h
    apply Subtype.ext
    funext i
    have hi := congrArg (fun z : ℤ => (z : ZMod L)) (congrFun h i)
    simpa [R] using hi
  have hmem (r : C) : R r ∈ cyclicTuples L j :=
    mem_cyclicTuples.mpr ((valMinAbs_canonicalClosed_iff r.val).2 r.property)
  have hsur (w : Fin (j+1) → ℤ) (hw : w ∈ cyclicTuples L j) : ∃ r : C, R r = w := by
    have hz := mem_cyclicTuples.mp hw
    let u (i) : ZMod L := w i
    have hu (i) : (u i).valMinAbs = w i := (canonical_iff_valMinAbs (w i)).mp (hz.1 i)
    have hs : ∑ i, u i = 0 := by
      change (∑ i, (w i : ZMod L)) = 0
      rw [← Int.cast_sum, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hz.2
    exact ⟨⟨u, hs⟩, funext hu⟩
  have hSet : cyclicTuples L j = (univ : Finset C).image R := by
    ext w
    constructor
    · intro hw
      obtain ⟨r, rfl⟩ := hsur w hw
      exact mem_image.mpr ⟨r, mem_univ _, rfl⟩
    · intro hw
      obtain ⟨r, _, rfl⟩ := mem_image.mp hw
      exact hmem r
  rw [cycleMoment, hSet, sum_image hR.injOn]
  refine Fintype.sum_equiv e _ _ fun w => ?_
  let r : C := e w
  have hv : visited a w a = visited a (intermediateVertices j a (fun i => (R r i : ZMod L))) a := by
    have hh : (fun i => (R r i : ZMod L)) = r.val := by funext i; simp [R]
    rw [hh]
    exact congrArg (fun v => visited a v a) (e.left_inv w).symm
  rw [hv, visited_cyclic_card]
  have H := weight_eq_prod_stepDifferences (fun z : ZMod L => discreteArcKernel lam L z.valMinAbs) j a a w
  exact congrArg (fun t : ℝ => P (cyclicVisitCount L (R r)) * t) H

end TwoRegularSpectralLimit

end


section
-- Component from CycleCount.lean

namespace TwoRegularCycleCount

variable {V : Type*}

private def TwoRegular (G : SimpleGraph V) : Prop :=
  ∀ v, (G.neighborSet v).ncard = 2

private theorem twoRegular_iff {G : SimpleGraph V} : TwoRegular G ↔
    ∀ x, ∃ a b, a ≠ b ∧ ∀ y, G.Adj x y ↔ y = a ∨ y = b := by
  unfold TwoRegular
  simp only [Set.ncard_eq_two, Set.ext_iff, SimpleGraph.mem_neighborSet,
    Set.mem_insert_iff, Set.mem_singleton_iff]

private theorem other_neighbor {G : SimpleGraph V} (h : TwoRegular G) {x y : V}
    (hxy : G.Adj x y) : ∃ z, y ≠ z ∧ ∀ w, G.Adj x w ↔ w = y ∨ w = z := by
  obtain ⟨a, b, hab, hn⟩ := twoRegular_iff.mp h x
  rcases (hn y).mp hxy with rfl | rfl
  · exact ⟨b, hab, hn⟩
  · exact ⟨a, hab.symm, fun w ↦ (hn w).trans or_comm⟩

/-- Replace the marked edge by its two subdivisions at the new vertex `none`. -/
private def subdivide (G : SimpleGraph V) (e : Sym2 V) : SimpleGraph (Option V) where
  Adj
    | some u, some v => G.Adj u v ∧ s(u, v) ≠ e
    | some u, none => u ∈ e
    | none, some v => v ∈ e
    | none, none => False
  symm := by
    constructor
    intro u v h
    cases u <;> cases v
    · exact h
    · exact h
    · exact h
    · exact ⟨G.adj_symm h.1, fun he ↦ h.2 (Sym2.eq_swap.trans he)⟩
  loopless := by
    constructor
    rintro (_ | v) h
    · exact h
    · exact G.loopless.irrefl v h.1

private theorem subdivide_twoRegular {G : SimpleGraph V} (hG : TwoRegular G)
    {e : Sym2 V} (he : e ∈ G.edgeSet) : TwoRegular (subdivide G e) := by
  apply twoRegular_iff.mpr
  intro u
  cases u with
  | none =>
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : G.Adj x y := he
      refine ⟨some x, some y, by simpa using hxy.ne, ?_⟩
      rintro (_ | z) <;> simp [subdivide, Sym2.mem_iff]
  | some x =>
    by_cases hx : x ∈ e
    · obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx
      obtain ⟨z, hyz, hz⟩ := other_neighbor hG (show G.Adj x y from he)
      refine ⟨none, some z, by simp, ?_⟩
      rintro (_ | w)
      · simp [subdivide, Sym2.mem_iff]
      · change (G.Adj x w ∧ s(x, w) ≠ s(x, y)) ↔ some w = none ∨ some w = some z
        have hSym : s(x, w) ≠ s(x, y) ↔ w ≠ y := not_congr Sym2.congr_right
        simp only [hSym, hz, Option.some_ne_none, Option.some.injEq, false_or]
        exact ⟨fun h ↦ h.1.resolve_left h.2, fun h ↦ ⟨Or.inr h, h ▸ hyz.symm⟩⟩
    · obtain ⟨y, z, hyz, hN⟩ := twoRegular_iff.mp hG x
      refine ⟨some y, some z, by simpa using hyz, ?_⟩
      rintro (_ | w)
      · simp [subdivide, hx]
      · have hw : s(x, w) ≠ e := fun heq ↦ hx (heq ▸ Sym2.mem_iff.mpr (Or.inl rfl))
        simp [subdivide, hw, hN]

private theorem subdivide_injective {G H : SimpleGraph V} {e f : Sym2 V}
    (he : e ∈ G.edgeSet) (hf : f ∈ H.edgeSet)
    (hs : subdivide G e = subdivide H f) : G = H ∧ e = f := by
  have hmem (x : V) : x ∈ e ↔ x ∈ f := by
    change (subdivide G e).Adj (some x) none ↔ (subdivide H f).Adj (some x) none
    rw [hs]
  have hef : e = f := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : G.Adj x y := he
      symm
      exact (Sym2.mem_and_mem_iff hxy.ne).mp
        ⟨(hmem x).mp (Sym2.mem_iff.mpr (Or.inl rfl)),
          (hmem y).mp (Sym2.mem_iff.mpr (Or.inr rfl))⟩
  subst f
  refine ⟨?_, rfl⟩
  ext x y
  by_cases hxy : s(x, y) = e
  · subst e
    exact iff_of_true he hf
  · have hadj : (subdivide G e).Adj (some x) (some y) ↔
        (subdivide H e).Adj (some x) (some y) := by rw [hs]
    simpa [subdivide, hxy] using hadj

private def RegularGraphs (V : Type*) := {G : SimpleGraph V // TwoRegular G}

private theorem card_edgeSet_eq [Fintype V] {G : SimpleGraph V} (hG : TwoRegular G) :
    Nat.card G.edgeSet = Fintype.card V := by
  classical
  let : DecidableRel G.Adj := Classical.decRel _
  have hdeg (v : V) : G.degree v = 2 := by
    rw [SimpleGraph.degree, ← Set.ncard_coe_finset, G.coe_neighborFinset]
    exact hG v
  have h := G.sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  change Fintype.card V * 2 = 2 * G.edgeFinset.card at h
  have hc : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_coe_set_eq, ← G.coe_edgeFinset, Set.ncard_coe_finset]
  omega

private theorem option_regular_card [Fintype V] :
    Fintype.card V * Nat.card (RegularGraphs V) ≤ Nat.card (RegularGraphs (Option V)) := by
  classical
  let : Finite (RegularGraphs V) := Finite.of_injective Subtype.val Subtype.val_injective
  let : Finite (RegularGraphs (Option V)) := Finite.of_injective Subtype.val Subtype.val_injective
  let : Fintype (RegularGraphs V) := Fintype.ofFinite _
  let : Fintype (RegularGraphs (Option V)) := Fintype.ofFinite _
  let (G : RegularGraphs V) : Fintype G.1.edgeSet := Fintype.ofFinite _
  let f (p : Σ G : RegularGraphs V, G.1.edgeSet) : RegularGraphs (Option V) :=
    ⟨subdivide p.1.1 p.2.1, subdivide_twoRegular p.1.2 p.2.2⟩
  have hf : Function.Injective f := by
    rintro ⟨G, e⟩ ⟨H, g⟩ h
    obtain ⟨hGH, heg⟩ := subdivide_injective e.2 g.2 (congrArg Subtype.val h)
    have hReg : G = H := Subtype.ext hGH
    subst H
    have hm : e = g := Subtype.ext heg
    subst g
    rfl
  have hcard (G : RegularGraphs V) : Fintype.card G.1.edgeSet = Fintype.card V := by
    rw [← Nat.card_eq_fintype_card, card_edgeSet_eq G.2]
  simpa [Fintype.card_sigma, hcard, Nat.card_eq_fintype_card, Nat.mul_comm] using
    Fintype.card_le_of_injective f hf

private theorem twoRegular_comap_equiv {W : Type*} (e : V ≃ W) (G : SimpleGraph W) :
    TwoRegular (G.comap e) ↔ TwoRegular G := by
  rw [twoRegular_iff, twoRegular_iff]
  constructor
  · intro h x
    obtain ⟨a, b, hab, hx⟩ := h (e.symm x)
    refine ⟨e a, e b, e.injective.ne hab, fun y ↦ ?_⟩
    simpa [SimpleGraph.comap_adj, Equiv.symm_apply_eq] using hx (e.symm y)
  · intro h x
    obtain ⟨a, b, hab, hx⟩ := h (e x)
    refine ⟨e.symm a, e.symm b, e.symm.injective.ne hab, fun y ↦ ?_⟩
    simpa [SimpleGraph.comap_adj, ← Equiv.eq_symm_apply] using hx (e y)

private def regularEquiv {W : Type*} (e : V ≃ W) : RegularGraphs V ≃ RegularGraphs W where
  toFun G := ⟨G.1.comap e.symm, (twoRegular_comap_equiv e.symm G.1).mpr G.2⟩
  invFun H := ⟨H.1.comap e, (twoRegular_comap_equiv e H.1).mpr H.2⟩
  left_inv G := Subtype.ext <| by ext x y; simp
  right_inv H := Subtype.ext <| by ext x y; simp

private noncomputable def count (n : ℕ) : ℕ := Nat.card (RegularGraphs (Fin n))

private theorem count_succ (n : ℕ) : n * count n ≤ count (n + 1) := by
  simpa [count, Fintype.card_fin,
    Nat.card_congr (regularEquiv (finSuccEquiv' (Fin.last n))).symm] using
      (option_regular_card (V := Fin n))

private theorem count_ascFactorial (m k : ℕ) : m.ascFactorial k * count m ≤ count (m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.ascFactorial_succ, Nat.mul_assoc, Nat.add_succ]
    exact (Nat.mul_le_mul_left (m + k) ih).trans (count_succ (m + k))

private theorem count_pos {n : ℕ} (hn : 3 ≤ n) : 0 < count n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hc : TwoRegular (SimpleGraph.cycleGraph (k + 3)) := by
    intro v
    rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset, ← SimpleGraph.degree]
    exact SimpleGraph.cycleGraph_degree_three_le
  let : Nonempty (RegularGraphs (Fin (k + 3))) := ⟨⟨SimpleGraph.cycleGraph _, hc⟩⟩
  let : Finite (RegularGraphs (Fin (k + 3))) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  simpa only [count, Nat.add_comm] using (Nat.card_pos (α := RegularGraphs (Fin (k + 3))))

private theorem exists_component_cycle [Finite V] {G : SimpleGraph V} (hG : TwoRegular G) (v : V) :
    ∃ p : G.Walk v v, p.IsCycle ∧ p.toSubgraph.verts = (G.connectedComponentMk v).supp ∧
      p.length = (G.connectedComponentMk v).supp.ncard := by
  classical
  have hne : (G.neighborSet v).Nonempty := Set.nonempty_of_ncard_ne_zero (by simp [hG v])
  have hcyc : G.IsCycles := fun {v} _ ↦ hG v
  obtain ⟨p, hp, hpc⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (SimpleGraph.ConnectedComponent.mem_supp_iff _ _ |>.mpr rfl) hne
  refine ⟨p, hp, hpc, ?_⟩
  have hsupport : p.toSubgraph.verts = (p.support.tail.toFinset : Set V) := by
    ext x
    rw [SimpleGraph.Walk.mem_verts_toSubgraph, Finset.mem_coe, List.mem_toFinset,
      SimpleGraph.Walk.mem_support_iff]
    exact or_iff_right_of_imp (fun h ↦ h ▸ p.end_mem_tail_support hp.not_nil)
  rw [← hpc, hsupport, Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.support_nodup]
  simp [p.length_support]

private def cycleInterior {G : SimpleGraph V} {v : V} (p : G.Walk v v) : List V :=
  p.support.tail.dropLast

private theorem cycleInterior_length {G : SimpleGraph V} {v : V} (p : G.Walk v v) :
    (cycleInterior p).length = p.length - 1 := by
  simp [cycleInterior, p.length_support]

private theorem cycleInterior_tail {G : SimpleGraph V} {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    cycleInterior p ++ [v] = p.support.tail := by
  have hnonempty : p.support.tail ≠ [] := List.ne_nil_of_mem (p.end_mem_tail_support hp.not_nil)
  simpa [cycleInterior] using (List.dropLast_concat_getLast hnonempty)

private theorem cycleInterior_support {G : SimpleGraph V} {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    v :: (cycleInterior p ++ [v]) = p.support := by
  rw [cycleInterior_tail hp, p.cons_tail_support]

private theorem cycleInterior_nodup {G : SimpleGraph V} {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    (cycleInterior p).Nodup := by
  have h := hp.support_nodup
  rw [← cycleInterior_tail hp, List.nodup_append'] at h
  exact h.1

private theorem cycleInterior_notMem {G : SimpleGraph V} {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    v ∉ cycleInterior p := by
  have h := hp.support_nodup
  rw [← cycleInterior_tail hp, List.nodup_append'] at h
  exact fun hmem ↦ h.2.2 hmem (by simp)

private def Punctured (v : V) := {w : V // w ≠ v}

private def cycleOrder {G : SimpleGraph V} {v : V} {p : G.Walk v v} (hp : p.IsCycle)
    {l : ℕ} (hl : p.length = l + 1) : Fin l ↪ Punctured v where
  toFun i := by
    have hi : i.val < (cycleInterior p).length := by simp [cycleInterior_length, hl]
    refine ⟨(cycleInterior p)[i.val]'hi, ?_⟩
    intro he
    exact cycleInterior_notMem hp ((congrArg (· ∈ cycleInterior p) he).mp (List.getElem_mem hi))
  inj' i j hij := by
    have h := List.nodup_iff_injective_getElem.mp (cycleInterior_nodup hp)
    have hij' := congrArg Subtype.val hij
    let ii : Fin (cycleInterior p).length := ⟨i.val, by simp [cycleInterior_length, hl]⟩
    let jj : Fin (cycleInterior p).length := ⟨j.val, by simp [cycleInterior_length, hl]⟩
    have hh : ii = jj := h (show (cycleInterior p)[ii.val] = (cycleInterior p)[jj.val] from hij')
    have hv := congrArg (fun a : Fin (cycleInterior p).length ↦ a.val) hh
    exact Fin.ext hv

private theorem cycleOrder_toList {G : SimpleGraph V} {v : V} {p : G.Walk v v} (hp : p.IsCycle)
    {l : ℕ} (hl : p.length = l + 1) :
    List.ofFn (fun i : Fin l ↦ (cycleOrder hp hl i).1) = cycleInterior p := by
  apply List.ext_getElem (by simp [cycleInterior_length, hl])
  intro i hi hi'
  rw [List.getElem_ofFn]
  rfl

private def codeSupport (v : V) {l : ℕ} (b : Fin l ↪ Punctured v) : Set V :=
  insert v (Set.range fun i ↦ (b i).1)

private theorem codeSupport_card [Finite V] {v : V} {l : ℕ} (b : Fin l ↪ Punctured v) :
    (codeSupport v b).ncard = l + 1 := by
  have h : v ∉ Set.range (fun i ↦ (b i).1) := fun ⟨i, hi⟩ ↦ (b i).2 hi
  rw [codeSupport, Set.ncard_insert_of_notMem h, Set.ncard_range_of_injective]
  · simp
  · exact Subtype.val_injective.comp b.injective

private theorem codeSupport_cycleOrder {G : SimpleGraph V} {v : V} {p : G.Walk v v} (hp : p.IsCycle)
    {l : ℕ} (hl : p.length = l + 1) : codeSupport v (cycleOrder hp hl) = p.toSubgraph.verts := by
  ext x
  rw [SimpleGraph.Walk.mem_verts_toSubgraph, ← cycleInterior_support hp, ← cycleOrder_toList hp hl]
  simp [codeSupport, or_comm]

private theorem cycle_edges_of_cycleOrder_eq {G H : SimpleGraph V} {v : V} {p : G.Walk v v}
    {q : H.Walk v v} {l : ℕ} (hp : p.IsCycle) (hq : q.IsCycle)
    (hpl : p.length = l + 1) (hql : q.length = l + 1)
    (heq : cycleOrder hp hpl = cycleOrder hq hql) : p.edges = q.edges := by
  have hint : cycleInterior p = cycleInterior q := by
    rw [← cycleOrder_toList hp hpl, ← cycleOrder_toList hq hql, heq]
  have hsup : p.support = q.support := by
    rw [← cycleInterior_support hp, ← cycleInterior_support hq, hint]
  rw [SimpleGraph.Walk.edges_eq_zipWith_support, SimpleGraph.Walk.edges_eq_zipWith_support, hsup]

private def RootedGraphs (V : Type*) (v : V) (s : ℕ) :=
  {G : RegularGraphs V // (G.1.connectedComponentMk v).supp.ncard = s}

private theorem rootedGraph_cycle [Finite V] {v : V} {s : ℕ} (G : RootedGraphs V v s) :
    ∃ p : G.1.1.Walk v v, p.IsCycle ∧ p.length = s ∧
      p.toSubgraph.verts = (G.1.1.connectedComponentMk v).supp := by
  obtain ⟨p, hp, hs, hl⟩ := exists_component_cycle G.1.2 v
  exact ⟨p, hp, hl.trans G.2, hs⟩

private noncomputable def chosenOrder [Finite V] {v : V} {l : ℕ} (G : RootedGraphs V v (l+1)) :
    Fin l ↪ Punctured v :=
  cycleOrder (rootedGraph_cycle G).choose_spec.1 (rootedGraph_cycle G).choose_spec.2.1

private theorem chosenOrder_supp [Finite V] {v : V} {l : ℕ} (G : RootedGraphs V v (l+1)) :
    codeSupport v (chosenOrder G) = (G.1.1.connectedComponentMk v).supp := by
  rw [chosenOrder, codeSupport_cycleOrder, (rootedGraph_cycle G).choose_spec.2.2]

private noncomputable def outsideFin {m l : ℕ} {v : Fin (m+l+1)} (b : Fin l ↪ Punctured v) :
    Fin m ≃ ↥(codeSupport v b)ᶜ := by
  classical
  let : Fintype (↥(codeSupport v b)ᶜ) := Fintype.ofFinite _
  refine (Fintype.equivFinOfCardEq ?_).symm
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_compl, codeSupport_card,
    Nat.card_fin]
  omega

private noncomputable def outsideGraph {m l : ℕ} {v : Fin (m+l+1)} (b : Fin l ↪ Punctured v)
    (G : SimpleGraph (Fin (m+l+1))) : SimpleGraph (Fin m) :=
  G.comap (fun i ↦ (outsideFin b i).1)

private theorem outsideGraph_twoRegular {m l : ℕ} {v : Fin (m+l+1)}
    (G : RootedGraphs (Fin (m+l+1)) v (l+1)) :
    TwoRegular (outsideGraph (chosenOrder G) G.1.1) := by
  let D := G.1.1
  let C := D.connectedComponentMk v
  let e := outsideFin (chosenOrder G)
  apply twoRegular_iff.mpr
  intro i
  have hi : (e i).1 ∉ C.supp :=
    fun hm ↦ (e i).2 ((Set.ext_iff.mp (chosenOrder_supp G) (e i).1).mpr hm)
  obtain ⟨a,b,hab,hN⟩ := twoRegular_iff.mp G.1.2 (e i).1
  have hout {x} (hx : D.Adj (e i).1 x) : x ∉ codeSupport v (chosenOrder G) := by
    rw [chosenOrder_supp]
    exact fun h ↦ hi (C.mem_supp_of_adj_mem_supp h hx.symm)
  let aa : ↥(codeSupport v (chosenOrder G))ᶜ := ⟨a, hout ((hN a).mpr (Or.inl rfl))⟩
  let bb : ↥(codeSupport v (chosenOrder G))ᶜ := ⟨b, hout ((hN b).mpr (Or.inr rfl))⟩
  refine ⟨e.symm aa, e.symm bb, e.symm.injective.ne (fun h ↦ hab (congrArg Subtype.val h)), ?_⟩
  intro j
  change D.Adj (e i).1 (e j).1 ↔ j = e.symm aa ∨ j = e.symm bb
  rw [hN]
  simp [Equiv.eq_symm_apply, Subtype.ext_iff, aa, bb]

private noncomputable def rootedGraphCode {m l : ℕ} {v : Fin (m+l+1)}
    (G : RootedGraphs (Fin (m+l+1)) v (l+1)) :
    (Fin l ↪ Punctured v) × RegularGraphs (Fin m) :=
  ⟨chosenOrder G, ⟨outsideGraph (chosenOrder G) G.1.1, outsideGraph_twoRegular G⟩⟩

private theorem rootedGraphCode_injective {m l : ℕ} {v : Fin (m+l+1)} :
    Function.Injective (rootedGraphCode (m := m) (v := v)) := by
  classical
  intro G H hh
  have ho : chosenOrder G = chosenOrder H := congrArg Prod.fst hh
  have he : (rootedGraph_cycle G).choose.edges = (rootedGraph_cycle H).choose.edges :=
    cycle_edges_of_cycleOrder_eq _ _ _ _ ho
  have hv : (G.1.1.connectedComponentMk v).supp = (H.1.1.connectedComponentMk v).supp := by
    rw [← chosenOrder_supp G, ← chosenOrder_supp H, ho]
  have hOut : outsideGraph (chosenOrder G) G.1.1 = outsideGraph (chosenOrder G) H.1.1 := by
    simpa only [rootedGraphCode, ho] using congrArg (fun p ↦ p.2.1) hh
  refine Subtype.ext (Subtype.ext ?_)
  change G.1.1 = H.1.1
  ext x y
  have hInside {a b : Fin (m+l+1)} (ha : a ∈ (G.1.1.connectedComponentMk v).supp) :
      G.1.1.Adj a b ↔ H.1.1.Adj a b := by
    let g := (rootedGraph_cycle G).choose
    let h := (rootedGraph_cycle H).choose
    have hag : a ∈ g.toSubgraph.verts := (rootedGraph_cycle G).choose_spec.2.2 ▸ ha
    have hah : a ∈ h.toSubgraph.verts := (rootedGraph_cycle H).choose_spec.2.2 ▸ (hv ▸ ha)
    have hg : G.1.1.IsCycles := fun {z} _ ↦ G.1.2 z
    have hh' : H.1.1.IsCycles := fun {z} _ ↦ H.1.2 z
    rw [← (rootedGraph_cycle G).choose_spec.1.adj_toSubgraph_iff_of_isCycles hg hag b,
      ← (rootedGraph_cycle H).choose_spec.1.adj_toSubgraph_iff_of_isCycles hh' hah b,
      SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges,
      SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges, he]
  by_cases hx : x ∈ (G.1.1.connectedComponentMk v).supp
  · exact hInside hx
  by_cases hy : y ∈ (G.1.1.connectedComponentMk v).supp
  · exact (G.1.1.adj_comm x y).trans ((hInside hy).trans (H.1.1.adj_comm y x))
  have hx' : x ∈ (codeSupport v (chosenOrder G))ᶜ := by simpa [chosenOrder_supp] using hx
  have hy' : y ∈ (codeSupport v (chosenOrder G))ᶜ := by simpa [chosenOrder_supp] using hy
  obtain ⟨i, hi⟩ := (outsideFin (chosenOrder G)).surjective ⟨x, hx'⟩
  obtain ⟨j, hj⟩ := (outsideFin (chosenOrder G)).surjective ⟨y, hy'⟩
  have hAdj : (outsideGraph (chosenOrder G) G.1.1).Adj i j ↔
      (outsideGraph (chosenOrder G) H.1.1).Adj i j := by rw [hOut]
  simpa [outsideGraph, SimpleGraph.comap_adj, hi, hj] using hAdj

private noncomputable def rootedCount {n : ℕ} (v : Fin n) (s : ℕ) : ℕ :=
  Nat.card (RootedGraphs (Fin n) v s)

private theorem rootedCount_bound {m l : ℕ} (v : Fin (m+l+1)) :
    rootedCount v (l+1) ≤ (m+l).descFactorial l * count m := by
  classical
  let : Finite (RegularGraphs (Fin m)) := Finite.of_injective Subtype.val Subtype.val_injective
  let : Finite (RegularGraphs (Fin (m+l+1))) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  let : Finite (RootedGraphs (Fin (m+l+1)) v (l+1)) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  let : Fintype (RootedGraphs (Fin (m+l+1)) v (l+1)) := Fintype.ofFinite _
  let : Fintype (Punctured v) := by unfold Punctured; infer_instance
  let : Fintype (RegularGraphs (Fin m)) := Fintype.ofFinite _
  let : Fintype (Fin l ↪ Punctured v) := Fintype.ofFinite _
  have hp : Fintype.card (Punctured v) = m+l := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (↥({v} : Set (Fin (m+l+1)))ᶜ) = m+l
    rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]
    omega
  simpa only [rootedCount, count, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_embedding_eq, hp, Fintype.card_fin] using
    Fintype.card_le_of_injective (rootedGraphCode (m := m) (v := v))
      rootedGraphCode_injective

private theorem mul_rootedCount_le {m l : ℕ} (v : Fin (m+l+1)) :
    m * rootedCount v (l+1) ≤ count (m+l+1) := by
  calc
    m * rootedCount v (l+1) ≤ m * ((m+l).descFactorial l * count m) :=
      Nat.mul_le_mul_left _ (rootedCount_bound v)
    _ = m.ascFactorial (l+1) * count m := by
      rw [Nat.add_descFactorial_eq_ascFactorial, ← Nat.mul_assoc, Nat.succ_ascFactorial,
        Nat.ascFactorial_succ]
    _ ≤ count (m+l+1) := by simpa [Nat.add_assoc] using count_ascFactorial m (l+1)

private theorem mul_rootedCount_le_sub {n s : ℕ} (v : Fin n) (hs : 0 < s) (hn : s ≤ n) :
    (n-s) * rootedCount v s ≤ count n := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  let m := n - (l+1)
  have hm : n = m+l+1 := by dsimp [m]; omega
  have haux (x : ℕ) (hx : x = m+l+1) (w : Fin x) :
      m * rootedCount w (l+1) ≤ count x := by
    subst x
    exact mul_rootedCount_le w
  exact haux n hm v

private def SmallRootedGraphs (V : Type*) (v : V) (B : ℕ) :=
  {G : RegularGraphs V // (G.1.connectedComponentMk v).supp.ncard ≤ B}

private theorem component_ncard_pos [Finite V] (G : SimpleGraph V) (v : V) :
    0 < (G.connectedComponentMk v).supp.ncard := by
  apply (Set.ncard_pos (s := (G.connectedComponentMk v).supp)).mpr
  exact ⟨v, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩

private noncomputable def smallRootedGraphEquiv [Finite V] (v : V) (B : ℕ) :
    SmallRootedGraphs V v B ≃ (Σ i : Fin B, RootedGraphs V v (i.val + 1)) := by
  let f (G : SmallRootedGraphs V v B) : Fin B :=
    ⟨(G.1.1.connectedComponentMk v).supp.ncard - 1,
      by have := component_ncard_pos G.1.1 v; have := G.2; omega⟩
  let q : SmallRootedGraphs V v B → Fin B := f
  refine (Equiv.sigmaFiberEquiv q).symm.trans (Equiv.sigmaCongrRight fun i ↦ ?_)
  refine ⟨fun G ↦ ⟨G.1.1, ?_⟩, fun H ↦ ⟨⟨H.1, ?_⟩, ?_⟩, ?_, ?_⟩
  · have h := congrArg Fin.val G.2
    change (G.1.1.1.connectedComponentMk v).supp.ncard - 1 = i.val at h
    have := component_ncard_pos G.1.1.1 v
    omega
  · have h := H.2
    have hi := i.isLt
    omega
  · apply Fin.ext
    change (H.1.1.connectedComponentMk v).supp.ncard - 1 = i.val
    have h := H.2
    omega
  · intro G
    exact Subtype.ext (Subtype.ext rfl)
  · intro H
    rfl

private noncomputable def smallRootedCount {n : ℕ} (v : Fin n) (B : ℕ) : ℕ :=
    Nat.card (SmallRootedGraphs (Fin n) v B)

private theorem smallRootedCount_eq_sum {n : ℕ} (v : Fin n) (B : ℕ) :
    smallRootedCount v B = ∑ i : Fin B, rootedCount v (i.val+1) := by
  classical
  let : Finite (RegularGraphs (Fin n)) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  let (i : Fin B) : Finite (RootedGraphs (Fin n) v (i.val+1)) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  let (i : Fin B) : Fintype (RootedGraphs (Fin n) v (i.val+1)) := Fintype.ofFinite _
  rw [smallRootedCount, Nat.card_congr (smallRootedGraphEquiv v B), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  simp [rootedCount, Nat.card_eq_fintype_card]

private theorem mul_smallRootedCount_le {n : ℕ} (v : Fin n) (B : ℕ) (hB : B < n) :
    (n-B) * smallRootedCount v B ≤ B * count n := by
  classical
  rw [smallRootedCount_eq_sum, Finset.mul_sum]
  calc
    (∑ i : Fin B, (n-B) * rootedCount v (i.val+1)) ≤ ∑ _ : Fin B, count n := by
      apply Finset.sum_le_sum
      intro i _
      have hi : i.val + 1 ≤ B := i.isLt
      exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hi n)).trans
        (mul_rootedCount_le_sub v (by omega) (hi.trans hB.le))
    _ = B * count n := by simp

private noncomputable def shortVertexCount {n : ℕ} (G : RegularGraphs (Fin n)) (B : ℕ) : ℕ :=
    Nat.card {v : Fin n // (G.1.connectedComponentMk v).supp.ncard ≤ B}

private theorem card_subtype_eq_sum_ite {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p] :
    Nat.card (Subtype p) = ∑ x : A, if p x then 1 else 0 := by
  let : Fintype (Subtype p) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
  rfl

private theorem mul_sum_shortVertexCount_le {n : ℕ} [Fintype (RegularGraphs (Fin n))]
    (B : ℕ) (hB : B < n) :
    (n-B) * (∑ G : RegularGraphs (Fin n), shortVertexCount G B) ≤ n * B * count n := by
  classical
  have hs : (∑ G : RegularGraphs (Fin n), shortVertexCount G B) =
      ∑ v : Fin n, smallRootedCount v B := by
    simp only [shortVertexCount, smallRootedCount, SmallRootedGraphs, card_subtype_eq_sum_ite]
    rw [Finset.sum_comm]
  rw [hs, Finset.mul_sum]
  calc
    (∑ v : Fin n, (n-B) * smallRootedCount v B) ≤ ∑ _ : Fin n, B * count n := by
      exact Finset.sum_le_sum (fun v _ ↦ mul_smallRootedCount_le v B hB)
    _ = n * B * count n := by simp [Nat.mul_assoc]

private theorem cycleGraph_twoRegular {n : ℕ} (hn : 3 ≤ n) : TwoRegular (SimpleGraph.cycleGraph n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm]
  intro v
  rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset, ← SimpleGraph.degree,
    SimpleGraph.cycleGraph_degree_three_le]

private theorem copy_adj_iff {W : Type*} [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G.Copy H) (hG : TwoRegular G) (hH : TwoRegular H) (x y : V) :
    H.Adj (f x) (f y) ↔ G.Adj x y := by
  have hs : f '' G.neighborSet x ⊆ H.neighborSet (f x) := by
    rintro _ ⟨u, hu, rfl⟩
    exact f.toHom.map_adj hu
  have hc : (H.neighborSet (f x)).ncard ≤ (f '' G.neighborSet x).ncard := by
    have hf : Function.Injective (f : V → W) := f.injective
    rw [Set.ncard_image_of_injective _ hf, hG x, hH (f x)]
  have heq := Set.eq_of_subset_of_ncard_le hs hc
  constructor
  · intro h
    have hy : f y ∈ H.neighborSet (f x) := h
    rw [← heq] at hy
    obtain ⟨z, hz, hzy⟩ := hy
    exact (f.injective hzy) ▸ hz
  · exact f.toHom.map_adj

private theorem connected_twoRegular_cycleIso [Finite V] {G : SimpleGraph V}
    (hG : TwoRegular G) (hconn : G.Connected) :
    Nonempty (SimpleGraph.cycleGraph (Nat.card V) ≃g G) := by
  classical
  let : Fintype V := Fintype.ofFinite _
  let v := Classical.choice hconn.nonempty
  obtain ⟨p, hp, _, hl⟩ := exists_component_cycle hG v
  have hC : (G.connectedComponentMk v).supp = Set.univ := by
    ext u
    simp only [Set.mem_univ, iff_true, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq]
    exact hconn u v
  rw [hC, Set.ncard_univ] at hl
  have hn : 3 ≤ Nat.card V := hl ▸ hp.three_le_length
  obtain ⟨f⟩ := (SimpleGraph.cycleGraph_isContained_iff hn).mpr ⟨v,p,hp,hl⟩
  have hbij : Function.Bijective (f : Fin (Nat.card V) → V) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨f.injective, by
      simp [Nat.card_eq_fintype_card]⟩
  exact ⟨{ toEquiv := Equiv.ofBijective f hbij
           map_rel_iff' := fun {x y} ↦ copy_adj_iff f (cycleGraph_twoRegular hn) hG x y }⟩

private theorem component_twoRegular {G : SimpleGraph V} (hG : TwoRegular G)
    (C : G.ConnectedComponent) : TwoRegular C.toSimpleGraph := by
  apply twoRegular_iff.mpr
  intro x
  obtain ⟨a,b,hab,hN⟩ := twoRegular_iff.mp hG x.val
  let aa : C := ⟨a, C.mem_supp_of_adj_mem_supp x.2 ((hN a).mpr (Or.inl rfl))⟩
  let bb : C := ⟨b, C.mem_supp_of_adj_mem_supp x.2 ((hN b).mpr (Or.inr rfl))⟩
  refine ⟨aa, bb, fun he ↦ hab (congrArg Subtype.val he), fun y ↦ ?_⟩
  change G.Adj x.val y.val ↔ y = aa ∨ y = bb
  rw [hN]
  simp [Subtype.ext_iff, aa, bb]

private theorem component_cycleIso [Finite V] {G : SimpleGraph V} (hG : TwoRegular G)
    (C : G.ConnectedComponent) :
    Nonempty (SimpleGraph.cycleGraph C.supp.ncard ≃g C.toSimpleGraph) :=
  connected_twoRegular_cycleIso (component_twoRegular hG C) C.connected_toSimpleGraph

end TwoRegularCycleCount

end


section
-- Component from GraphBlocks.lean
namespace TwoRegularGraphBlocks

open Matrix
open OMA.S_mo_480034
open TwoRegularSpectralLimit

variable {n : ℕ}

private theorem component_size_positive {G : SimpleGraph (Fin n)} (c : G.ConnectedComponent) :
    0 < c.supp.ncard := (Set.ncard_pos (s := c.supp)).2 c.nonempty_supp

private instance componentSizeNeZero {G : SimpleGraph (Fin n)} (c : G.ConnectedComponent) :
    NeZero c.supp.ncard := ⟨(component_size_positive c).ne'⟩

private theorem component_size_three_le {G : SimpleGraph (Fin n)} (hG : TwoRegular G)
    (c : G.ConnectedComponent) : 3 ≤ c.supp.ncard := by
  obtain ⟨v, hv⟩ := c.exists_rep
  have hv' : G.connectedComponentMk v = c := (SimpleGraph.ConnectedComponent.mem_supp_iff c v).1 hv
  obtain ⟨p, hp, _, hlen⟩ := TwoRegularCycleCount.exists_component_cycle hG v
  rw [hv'] at hlen
  exact hlen ▸ hp.three_le_length

private noncomputable def componentIso {G : SimpleGraph (Fin n)} (hG : TwoRegular G)
    (c : G.ConnectedComponent) : SimpleGraph.cycleGraph c.supp.ncard ≃g c.toSimpleGraph :=
  Classical.choice (TwoRegularCycleCount.component_cycleIso hG c)

private abbrev BlockIndex (G : SimpleGraph (Fin n)) := Σ c : G.ConnectedComponent, ZMod c.supp.ncard

private noncomputable def componentVertexEquiv {G : SimpleGraph (Fin n)} (hG : TwoRegular G)
    (c : G.ConnectedComponent) : ZMod c.supp.ncard ≃ c.supp :=
  (ZMod.finEquiv c.supp.ncard).symm.toEquiv.trans (componentIso hG c).toEquiv

/-- Label each vertex by a connected component and a position in its cycle. -/
private noncomputable def blockVertexEquiv {G : SimpleGraph (Fin n)} (hG : TwoRegular G) :
    BlockIndex G ≃ Fin n :=
  (Equiv.sigmaCongrRight (componentVertexEquiv hG)).trans
    (Equiv.sigmaFiberEquiv G.connectedComponentMk)

private theorem blockVertexEquiv_apply {G : SimpleGraph (Fin n)} (hG : TwoRegular G)
    (c : G.ConnectedComponent) (k : ZMod c.supp.ncard) :
    blockVertexEquiv hG ⟨c,k⟩ = (componentVertexEquiv hG c k).1 := rfl

@[simp]
private theorem connectedComponentMk_blockVertexEquiv {G : SimpleGraph (Fin n)} (hG : TwoRegular G)
    (c : G.ConnectedComponent) (k : ZMod c.supp.ncard) :
    G.connectedComponentMk (blockVertexEquiv hG ⟨c,k⟩) = c :=
  (componentVertexEquiv hG c k).2

private theorem blockVertexEquiv_adj_same {G : SimpleGraph (Fin n)} (hG : TwoRegular G)
    (c : G.ConnectedComponent) (k l : ZMod c.supp.ncard) :
    G.Adj (blockVertexEquiv hG ⟨c,k⟩) (blockVertexEquiv hG ⟨c,l⟩) ↔
      (SimpleGraph.cycleGraph c.supp.ncard).Adj ((ZMod.finEquiv c.supp.ncard).symm k)
        ((ZMod.finEquiv c.supp.ncard).symm l) := by
  change c.toSimpleGraph.Adj
      ((componentIso hG c) ((ZMod.finEquiv c.supp.ncard).symm k))
      ((componentIso hG c) ((ZMod.finEquiv c.supp.ncard).symm l)) ↔ _
  exact (componentIso hG c).map_adj_iff

private theorem blockVertexEquiv_not_adj_ne {G : SimpleGraph (Fin n)} (hG : TwoRegular G)
    {c d : G.ConnectedComponent} (hcd : c ≠ d) (k : ZMod c.supp.ncard) (l : ZMod d.supp.ncard) :
    ¬G.Adj (blockVertexEquiv hG ⟨c,k⟩) (blockVertexEquiv hG ⟨d,l⟩) := by
  intro h
  have hEq := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h
  exact hcd (by simpa only [connectedComponentMk_blockVertexEquiv] using hEq)

/-- The registered adjacency matrix becomes a direct sum of cyclic two-shift matrices. -/
private theorem adj_ofReal_submatrix_eq_blockDiagonal {G : SimpleGraph (Fin n)}
    [DecidableEq G.ConnectedComponent] (hG : TwoRegular G) :
    ((adj G).map Complex.ofReal).submatrix (blockVertexEquiv hG) (blockVertexEquiv hG) =
      Matrix.blockDiagonal' (fun c : G.ConnectedComponent ↦ cycleAdjacency c.supp.ncard) := by
  classical
  ext ⟨c,k⟩ ⟨d,l⟩
  simp only [Matrix.submatrix_apply, Matrix.map_apply, adj]
  by_cases hcd : c = d
  · subst d
    rw [Matrix.blockDiagonal'_apply_eq, cycleAdjacency]
    rw [← TwoRegularCycleArcRank.cycleGraph_adjMatrix_eq_two_shifts (component_size_three_le hG c) k l]
    rw [blockVertexEquiv_adj_same hG c k l, SimpleGraph.adjMatrix_apply]
    split <;> simp
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hcd]
    rw [if_neg (blockVertexEquiv_not_adj_ne hG hcd k l), Complex.ofReal_zero]

private noncomputable def normalizedCharacters (m : ℕ) [NeZero m] : Matrix (ZMod m) (ZMod m) ℂ :=
  (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) • characters m

private theorem normalizedCharacters_conjTranspose_mul (m : ℕ) [NeZero m] :
    (normalizedCharacters m)ᴴ * normalizedCharacters m = 1 := by
  let r : ℝ := (Real.sqrt (m : ℝ))⁻¹
  change ((r : ℂ) • characters m)ᴴ * ((r : ℂ) • characters m) = 1
  have hm : (0 : ℝ) < m := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne m))
  have hstar : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  have hR : r * r * (m : ℝ) = 1 := by
    dsimp [r]
    rw [← mul_inv, Real.mul_self_sqrt hm.le, inv_mul_cancel₀ hm.ne']
  have hC : (r : ℂ) * (r : ℂ) * (m : ℂ) = 1 := by exact_mod_cast hR
  rw [Matrix.conjTranspose_smul, hstar, Matrix.smul_mul, Matrix.mul_smul, characters_orthogonal,
    smul_smul, smul_smul, hC, one_smul]

private theorem cycleAdjacency_normalizedCharacters (m : ℕ) [NeZero m] :
    cycleAdjacency m * normalizedCharacters m = normalizedCharacters m *
      diagonal (fun k : ZMod m ↦ (TwoRegularCycleArcRank.modeValue k : ℂ)) := by
  have hEig : (fun k : ZMod m ↦ (TwoRegularCycleArcRank.modeValue k : ℂ)) = cycleEigenvalue := by
    funext k
    exact (TwoRegularCycleArcRank.stdAddChar_pair_eq_modeValue k).symm
  rw [hEig, normalizedCharacters, Matrix.mul_smul, Matrix.smul_mul, cycleAdjacency_characters]

private noncomputable def blockCharacters (G : SimpleGraph (Fin n)) [DecidableEq G.ConnectedComponent] :
    Matrix (BlockIndex G) (BlockIndex G) ℂ :=
  Matrix.blockDiagonal' (fun c : G.ConnectedComponent ↦ normalizedCharacters c.supp.ncard)

private noncomputable def blockRealEigenvalues (G : SimpleGraph (Fin n)) : BlockIndex G → ℝ :=
  fun k ↦ TwoRegularCycleArcRank.modeValue k.2

private theorem blockCharacters_conjTranspose_mul (G : SimpleGraph (Fin n))
    [DecidableEq G.ConnectedComponent] [Fintype G.ConnectedComponent] :
    (blockCharacters G)ᴴ * blockCharacters G = 1 := by
  rw [blockCharacters, Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
  simp only [normalizedCharacters_conjTranspose_mul]
  exact Matrix.blockDiagonal'_one

private theorem blockCharacters_mul_conjTranspose (G : SimpleGraph (Fin n))
    [DecidableEq G.ConnectedComponent] [Fintype G.ConnectedComponent] :
    blockCharacters G * (blockCharacters G)ᴴ = 1 :=
  mul_eq_one_comm.mp (blockCharacters_conjTranspose_mul G)

private theorem adj_ofReal_submatrix_mul_blockCharacters {G : SimpleGraph (Fin n)}
    [DecidableEq G.ConnectedComponent] [Fintype G.ConnectedComponent] (hG : TwoRegular G) :
    (((adj G).map Complex.ofReal).submatrix (blockVertexEquiv hG) (blockVertexEquiv hG)) *
      blockCharacters G = blockCharacters G * diagonal (fun k ↦ (blockRealEigenvalues G k : ℂ)) := by
  rw [adj_ofReal_submatrix_eq_blockDiagonal hG, blockCharacters, ← Matrix.blockDiagonal'_mul]
  simp only [cycleAdjacency_normalizedCharacters, Matrix.blockDiagonal'_mul,
    Matrix.blockDiagonal'_diagonal, blockRealEigenvalues]

private noncomputable def graphCharacters {G : SimpleGraph (Fin n)} [DecidableEq G.ConnectedComponent]
    (hG : TwoRegular G) : Matrix (Fin n) (Fin n) ℂ :=
  (blockCharacters G).submatrix (blockVertexEquiv hG).symm (blockVertexEquiv hG).symm

private noncomputable def graphRealEigenvalues {G : SimpleGraph (Fin n)} (hG : TwoRegular G) : Fin n → ℝ :=
  blockRealEigenvalues G ∘ (blockVertexEquiv hG).symm

private theorem graphCharacters_conjTranspose_mul {G : SimpleGraph (Fin n)}
    [DecidableEq G.ConnectedComponent] [Fintype G.ConnectedComponent] (hG : TwoRegular G) :
    (graphCharacters hG)ᴴ * graphCharacters hG = 1 := by
  rw [graphCharacters, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    blockCharacters_conjTranspose_mul, Matrix.submatrix_one_equiv]

private theorem graphCharacters_mul_conjTranspose {G : SimpleGraph (Fin n)}
    [DecidableEq G.ConnectedComponent] [Fintype G.ConnectedComponent] (hG : TwoRegular G) :
    graphCharacters hG * (graphCharacters hG)ᴴ = 1 :=
  mul_eq_one_comm.mp (graphCharacters_conjTranspose_mul hG)

/-- Unitary diagonalization on the original vertex-label type. -/
private theorem adj_ofReal_mul_graphCharacters {G : SimpleGraph (Fin n)}
    [DecidableEq G.ConnectedComponent] [Fintype G.ConnectedComponent] (hG : TwoRegular G) :
    (adj G).map Complex.ofReal * graphCharacters hG =
      graphCharacters hG * diagonal (fun i ↦ (graphRealEigenvalues hG i : ℂ)) := by
  let e := blockVertexEquiv hG
  let φ := Matrix.reindexRingEquiv (R := ℂ) e
  have hA : φ (((adj G).map Complex.ofReal).submatrix e e) = (adj G).map Complex.ofReal := by
    ext i j
    change (adj G).map Complex.ofReal (e (e.symm i)) (e (e.symm j)) = _
    simp
  have hD : φ (diagonal (fun k ↦ (blockRealEigenvalues G k : ℂ))) =
      diagonal (fun i ↦ (graphRealEigenvalues hG i : ℂ)) := by
    simpa only [φ, Matrix.coe_reindexRingEquiv, Matrix.reindex_apply,
      graphRealEigenvalues, Function.comp_def, e] using
      Matrix.submatrix_diagonal_equiv (fun k : BlockIndex G ↦ (blockRealEigenvalues G k : ℂ)) e.symm
  have h := congrArg φ (adj_ofReal_submatrix_mul_blockCharacters hG)
  rw [map_mul, map_mul, hA, hD] at h
  exact h

end TwoRegularGraphBlocks

end


section
-- Component from Hypergeom.lean

open Filter
open scoped Topology

namespace TwoRegularHypergeom

private theorem choose_ratio_eq_descFactorial_ratio {n k v : ℕ} (hv : v ≤ k) (hk : k ≤ n) :
    ((n-v).choose (k-v) : ℝ) / (n.choose k : ℝ) =
      (k.descFactorial v : ℝ) / (n.descFactorial v : ℝ) := by
  have hc₁ : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have hc₂ : (n.choose v : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (hv.trans hk)).ne'
  have hf : (v.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos v).ne'
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hf, div_eq_div_iff hc₁ hc₂]
  have he : (n-v).choose (k-v) * n.choose v = k.choose v * n.choose k := by
    simpa only [Nat.mul_comm] using (Nat.choose_mul (n := n) (k := k) hv).symm
  exact_mod_cast he

private theorem descFactorial_ratio_eq_prod (n k v : ℕ) :
    (k.descFactorial v : ℝ) / (n.descFactorial v : ℝ) =
      ∏ i ∈ Finset.range v, ((k-i : ℕ) : ℝ) / ((n-i : ℕ) : ℝ) := by
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, Nat.cast_prod,
    Nat.cast_prod, Finset.prod_div_distrib]

private theorem eventually_le_size {k : ℕ → ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hlim : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 κ)) (v : ℕ) :
    ∀ᶠ n in atTop, v ≤ k n := by
  have hκ' : 0 < κ/2 := by positivity
  have hr := hlim.eventually (lt_mem_nhds (show κ/2 < κ by linarith))
  have hN := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((v : ℝ)/(κ/2))
  filter_upwards [hr, hN, (eventually_ge_atTop (1 : ℕ))] with n hn hn' hn''
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h₁ := (lt_div_iff₀ hn0).mp hn
  have h₂ := (div_le_iff₀ hκ').mp hn'
  have hreal : (v : ℝ) ≤ (k n : ℝ) := h₂.trans (by simpa only [mul_comm] using h₁.le)
  exact_mod_cast hreal

private theorem shifted_ratio_tendsto {k : ℕ → ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hlim : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 κ)) (i : ℕ) :
    Tendsto (fun n : ℕ ↦ ((k n-i : ℕ) : ℝ) / ((n-i : ℕ) : ℝ)) atTop (𝓝 κ) := by
  have hi := tendsto_const_div_atTop_nhds_zero_nat (i : ℝ)
  have htop : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n - (i : ℝ) / n) atTop (𝓝 κ) := by
    simpa using hlim.sub hi
  have hbottom : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (i : ℝ) / n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hi
  have hdiv : Tendsto (fun n : ℕ ↦ ((k n : ℝ) / n - (i : ℝ) / n) /
      (1 - (i : ℝ) / n)) atTop (𝓝 κ) := by
    change Tendsto ((fun n : ℕ ↦ (k n : ℝ) / n - (i : ℝ) / n) /
      (fun n : ℕ ↦ 1 - (i : ℝ) / n)) atTop (𝓝 κ)
    simpa only [div_one] using htop.div hbottom one_ne_zero
  apply hdiv.congr'
  filter_upwards [eventually_le_size hκ hlim i, eventually_ge_atTop (i+1)] with n hki hni
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hni' : (i : ℝ) < n := by exact_mod_cast (show i < n by omega)
  rw [Nat.cast_sub hki, Nat.cast_sub (show i ≤ n by omega)]
  field_simp [hn0]

private theorem choose_ratio_tendsto {k : ℕ → ℕ} {κ : ℝ} (hk : ∀ n, k n ≤ n) (hκ : 0 < κ)
    (hlim : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 κ)) (v : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n-v).choose (k n-v) : ℝ) / (n.choose (k n) : ℝ))
      atTop (𝓝 (κ^v)) := by
  have hp : Tendsto (fun n : ℕ ↦ ∏ i ∈ Finset.range v,
      ((k n-i : ℕ) : ℝ) / ((n-i : ℕ) : ℝ)) atTop (𝓝 (κ^v)) := by
    simpa using tendsto_finsetProd (f := fun i n ↦ ((k n-i : ℕ) : ℝ) / ((n-i : ℕ) : ℝ))
      (a := fun _ ↦ κ) (Finset.range v) (fun i _ ↦ shifted_ratio_tendsto hκ hlim i)
  apply hp.congr'
  filter_upwards [eventually_le_size hκ hlim v] with n hn
  rw [choose_ratio_eq_descFactorial_ratio hn (hk n), descFactorial_ratio_eq_prod]

private theorem card_rowMasks_containing {n k : ℕ} (S : Finset (Fin n)) (hS : S.card ≤ k) :
    ((Finset.univ.powersetCard k).filter (S ⊆ ·)).card = (n-S.card).choose (k-S.card) := by
  simpa using Finset.card_filter_powersetCard_subset S Finset.univ k (Finset.subset_univ _) hS

private theorem uniformRowMask_tendsto {k : ℕ → ℕ} {κ : ℝ} (hk : ∀ n, k n ≤ n) (hκ : 0 < κ)
    (hlim : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 κ)) {v : ℕ}
    (S : (n : ℕ) → Finset (Fin n)) (hS : ∀ᶠ n in atTop, (S n).card = v) :
    Tendsto (fun n : ℕ ↦
      (((Finset.univ.powersetCard (k n)).filter (S n ⊆ ·)).card : ℝ) /
        (((Finset.univ : Finset (Fin n)).powersetCard (k n)).card : ℝ))
      atTop (𝓝 (κ^v)) := by
  apply (choose_ratio_tendsto hk hκ hlim v).congr'
  filter_upwards [hS, eventually_le_size hκ hlim v] with n hn hn'
  rw [card_rowMasks_containing (S n) (hn ▸ hn'), Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, hn]

/-- A finite uniform average is insensitive to fixing or sampling the mask under simultaneous relabeling. -/
private theorem sum_fixedMask_eq_average {A V : Type*} [Fintype A] [Fintype V]
    (F : A → Finset V → ℝ) (S₀ : Finset V) (k : ℕ) (hS₀ : S₀.card = k)
    (hrel : ∀ e : Equiv.Perm V, ∃ p : Equiv.Perm A,
      ∀ a S, F (p a) (S.map e.toEmbedding) = F a S) :
    (∑ a, F a S₀) = (∑ a, ∑ S ∈ (Finset.univ : Finset V).powersetCard k, F a S) /
      (((Finset.univ : Finset V).powersetCard k).card : ℝ) := by
  classical
  let masks := (Finset.univ : Finset V).powersetCard k
  change (∑ a, F a S₀) = (∑ a, ∑ S ∈ masks, F a S) / (masks.card : ℝ)
  have hmask (S : Finset V) (hS : S ∈ masks) : (∑ a, F a S₀) = ∑ a, F a S := by
    have hcard : S₀.card = S.card := hS₀.trans (Finset.mem_powersetCard.mp hS).2.symm
    obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq S₀ S hcard
    obtain ⟨p, hp⟩ := hrel e
    calc
      (∑ a, F a S₀) = ∑ a, F (p a) S := by
        simp_rw [← he, hp]
      _ = ∑ a, F a S := Equiv.sum_comp p (fun a ↦ F a S)
  have hm : (masks.card : ℝ) ≠ 0 := by
    have hm' : 0 < masks.card := Finset.card_pos.mpr
      ⟨S₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS₀⟩⟩
    exact_mod_cast hm'.ne'
  apply (eq_div_iff hm).mpr
  calc
    (∑ a, F a S₀) * (masks.card : ℝ) = ∑ _S ∈ masks, ∑ a, F a S₀ := by simp [mul_comm]
    _ = ∑ S ∈ masks, ∑ a, F a S := Finset.sum_congr rfl hmask
    _ = ∑ a, ∑ S ∈ masks, F a S := Finset.sum_comm

private theorem bernoulliMask_containment {V : Type*} [Fintype V] [DecidableEq V]
    (κ : ℝ) (S : Finset V) :
    (∑ M : Finset V, if S ⊆ M then κ^M.card * (1-κ)^(Fintype.card V-M.card) else 0) =
      κ^S.card := by
  classical
  have hfilter : Finset.univ.filter (· ∈ S) = S := by ext; simp
  calc
    (∑ M : Finset V, if S ⊆ M then κ^M.card * (1-κ)^(Fintype.card V-M.card) else 0) =
        ∑ M : Finset V, (∏ _ ∈ M, κ) * ∏ i ∈ Mᶜ, if i ∈ S then 0 else 1-κ := by
      apply Finset.sum_congr rfl
      intro M _
      by_cases hM : S ⊆ M
      · rw [if_pos hM]
        have hc : (∏ i ∈ Mᶜ, if i ∈ S then (0 : ℝ) else 1-κ) = ∏ _ ∈ Mᶜ, (1-κ) := by
          apply Finset.prod_congr rfl
          intro i hi
          simp [show i ∉ S from fun h ↦ (Finset.mem_compl.mp hi) (hM h)]
        rw [hc]
        simp [Finset.card_compl]
      · rw [if_neg hM]
        obtain ⟨i, hi, him⟩ := Finset.not_subset.mp hM
        rw [Finset.prod_eq_zero (Finset.mem_compl.mpr him) (by simp [hi]), mul_zero]
    _ = ∏ i : V, (κ + (if i ∈ S then 0 else 1-κ)) :=
      (Fintype.prod_add (fun _ ↦ κ) (fun i ↦ if i ∈ S then 0 else 1-κ)).symm
    _ = ∏ i : V, if i ∈ S then κ else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp [hi]
    _ = κ^S.card := by rw [← Finset.prod_filter, hfilter, Finset.prod_const]

end TwoRegularHypergeom

end


section
-- Component from MaskAverages.lean
open Filter Matrix Finset TwoRegularHypergeom
open scoped Topology

namespace TwoRegularSpectralLimit

/-- Probability that a uniform `k`-subset contains `v` specified distinct vertices. -/
private noncomputable def uniformMaskProb (n k v : ℕ) : ℝ :=
  if v ≤ k then ((n-v).choose (k-v) : ℝ) / (n.choose k : ℝ) else 0

private theorem initialMask_card {n v : ℕ} (hv : v ≤ n) :
    ((univ : Finset (Fin n)).filter fun i => i.val < v).card = v := by
  have H : (univ : Finset (Fin n)).filter (fun i => i.val < v) =
      (univ : Finset (Fin v)).map (Fin.castLEEmb hv) := by
    ext i
    constructor
    · intro hi
      exact mem_map.mpr ⟨⟨i.val, (mem_filter.mp hi).2⟩, mem_univ _, Fin.ext rfl⟩
    · intro hi
      obtain ⟨i, _, rfl⟩ := mem_map.mp hi
      exact mem_filter.mpr ⟨mem_univ _, i.isLt⟩
  rw [H, card_map, card_univ, Fintype.card_fin]

/-- Finite uniform mask probabilities are determined by the number of specified vertices. -/
private theorem uniformMaskProb_eq {n k : ℕ} (T : Finset (Fin n)) :
    uniformMaskProb n k T.card =
      (((univ.powersetCard k).filter (T ⊆ ·)).card : ℝ) / ((n.choose k : ℕ) : ℝ) := by
  classical
  by_cases h : T.card ≤ k
  · rw [uniformMaskProb, if_pos h, card_rowMasks_containing T h]
  · have hzero : (univ.powersetCard k).filter (T ⊆ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S hs
      exact h ((card_le_card (mem_filter.mp hs).2).trans_eq (mem_powersetCard.mp (mem_filter.mp hs).1).2)
    simp [uniformMaskProb, h, hzero]

/-- All finite mask probabilities lie in `[0,1]`. -/
private theorem abs_uniformMaskProb_le_one {n k : ℕ} (hk : k ≤ n) (v : ℕ) :
    |uniformMaskProb n k v| ≤ 1 := by
  classical
  by_cases h : v ≤ k
  · let T := (univ : Finset (Fin n)).filter fun i => i.val < v
    have hT : T.card = v := initialMask_card (h.trans hk)
    rw [← hT, uniformMaskProb_eq T, abs_of_nonneg (by positivity)]
    have hc := card_filter_le ((univ : Finset (Fin n)).powersetCard k) (T ⊆ ·)
    apply (div_le_one (by exact_mod_cast Nat.choose_pos hk)).mpr
    simpa using (Nat.cast_le.mpr hc : (_ : ℝ) ≤ _)
  · simp [uniformMaskProb, h]

/-- The uniform mask law approaches Bernoulli containment probabilities. -/
private theorem tendsto_uniformMaskProb {k : ℕ → ℕ} {κ : ℝ} (hk : ∀ n, k n ≤ n) (hκ : 0 < κ)
    (hlim : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 κ)) (v : ℕ) :
    Tendsto (fun n => uniformMaskProb n (k n) v) atTop (𝓝 (κ^v)) := by
  apply (choose_ratio_tendsto hk hκ hlim v).congr'
  filter_upwards [eventually_le_size hκ hlim v] with n hn
  rw [uniformMaskProb, if_pos hn]

/-- Zeroing rows and columns outside the specified vertex set. -/
private noncomputable def masked {V : Type*} [DecidableEq V] (A : Matrix V V ℝ) (S : Finset V) : Matrix V V ℝ :=
  fun a b => if a ∈ S ∧ b ∈ S then A a b else 0

/-- A uniform fixed-size mask has an exact closed-walk trace expansion. -/
private theorem uniformMaskedTrace_walks {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard k, ((masked A S) ^ (j+1)).trace) /
      (n.choose k : ℝ) =
    ∑ x : Fin n, ∑ w : Fin j → Fin n,
      uniformMaskProb n k (visited x w x).card * walkWeight A j x w x := by
  classical
  simp only [Matrix.trace, Matrix.diag, pow_entry_eq_walkWeight]
  have hw (S : Finset (Fin n)) (x : Fin n) (w : Fin j → Fin n) :
      walkWeight (masked A S) j x w x =
        if visited x w x ⊆ S then walkWeight A j x w x else 0 :=
    walkWeight_masked A S j x x w
  simp only [hw]
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro x _
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro w _
  rw [← sum_filter, uniformMaskProb_eq]
  simp only [sum_const, nsmul_eq_mul]
  ring

end TwoRegularSpectralLimit

end


section
namespace TwoRegularSpectralLimit
open Matrix
open scoped Matrix.Norms.L2Operator

private theorem abs_entry_le_opNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (T : Matrix m n ℝ) (i : m) (j : n) : |T i j| ≤ ‖T‖ := by
  classical
  let e : EuclideanSpace ℝ n := WithLp.toLp 2 (Pi.single j 1)
  have hmul := T.l2_opNorm_mulVec e
  have hcoord := PiLp.norm_apply_le ((EuclideanSpace.equiv m ℝ).symm (T *ᵥ e)) i
  have he : ‖e‖ = 1 := by change ‖PiLp.single (β := fun _ : n => ℝ) 2 j 1‖ = 1; simp
  change |(T *ᵥ (Pi.single j 1)) i| ≤ _ at hcoord
  rw [he, mul_one] at hmul
  have hh := hcoord.trans hmul
  simpa [Matrix.mulVec_single] using hh

private theorem trace_mul_diagonal_bound {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (X : Matrix m n ℝ) (d : n → ℝ)
    (T : Matrix m m ℝ) (hX : ‖X‖ ≤ 1) (hT : ‖T‖ ≤ 1) :
    |trace (X * diagonal d * Xᵀ * T)| ≤ ∑ i, |d i| := by
  have hXt : ‖Xᵀ‖ ≤ 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
    exact hX
  have hnorm : ‖Xᵀ * T * X‖ ≤ 1 := by
    calc
      _ ≤ ‖Xᵀ * T‖ * ‖X‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Xᵀ‖ * ‖T‖) * ‖X‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ 1 := mul_le_one₀ (mul_le_one₀ hXt (norm_nonneg _) hT) (norm_nonneg _) hX
  rw [Matrix.mul_assoc (X * diagonal d), Matrix.trace_mul_cycle,
    Matrix.trace_mul_comm ((Xᵀ * T) * X)]
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) ((abs_entry_le_opNorm _ _ _).trans hnorm)

/-- A diagonal perturbation in a common compressed orthonormal frame changes any
positive trace moment by at most the sum of the absolute perturbations times its order. -/
private theorem trace_pow_sub_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (X : Matrix m n ℝ) (d : n → ℝ)
    (A B : Matrix m m ℝ) (hX : ‖X‖ ≤ 1) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (hAB : A - B = X * diagonal d * Xᵀ) (j : ℕ) :
    |trace (A ^ j) - trace (B ^ j)| ≤ (j : ℝ) * ∑ i, |d i| := by
  have hone : ‖(1 : Matrix m m ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun _ => by simp)
  have hpow (k : ℕ) : ‖A ^ k‖ ≤ 1 := by
    induction k with
    | zero => simpa using hone
    | succ k ih =>
      rw [pow_succ]
      exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_one₀ ih (norm_nonneg _) hA)
  have aux (k : ℕ) (T : Matrix m m ℝ) (hT : ‖T‖ ≤ 1) :
      |trace ((A ^ k - B ^ k) * T)| ≤ (k : ℝ) * ∑ i, |d i| := by
    induction k generalizing T with
    | zero => simp
    | succ k ih =>
      rw [show (A ^ (k + 1) - B ^ (k + 1)) * T =
        A ^ k * ((A - B) * T) + (A ^ k - B ^ k) * (B * T) by
        rw [pow_succ A, pow_succ B]; noncomm_ring, trace_add, trace_mul_comm (A ^ k),
        Matrix.mul_assoc (A - B), hAB]
      have ha : ‖T * A ^ k‖ ≤ 1 := by
        refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_one₀ hT (norm_nonneg _) ?_)
        exact hpow k
      have hb : ‖B * T‖ ≤ 1 :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_one₀ hB (norm_nonneg _) hT)
      calc
        _ ≤ |trace (X * diagonal d * Xᵀ * (T * A ^ k))| +
            |trace ((A ^ k - B ^ k) * (B * T))| := abs_add_le _ _
        _ ≤ (∑ i, |d i|) + (k : ℝ) * ∑ i, |d i| :=
            add_le_add (trace_mul_diagonal_bound X d _ hX ha) (ih _ hb)
        _ = _ := by push_cast; ring
  simpa [trace_sub] using aux j 1 hone

end TwoRegularSpectralLimit

end


section
-- Component from MaskCompression.lean
open Matrix Finset

namespace TwoRegularSpectralLimit

/-- The full zeroed matrix and the selected square submatrix have the same positive trace powers. -/
private theorem masked_trace_eq_compressed {W V : Type*} [Fintype W] [Fintype V] [DecidableEq W]
    [DecidableEq V] (A : Matrix V V ℝ) (e : W ↪ V) (j : ℕ) :
    ((masked A (univ.map e)) ^ (j+1)).trace = ((A.submatrix e e) ^ (j+1)).trace := by
  classical
  let E : Matrix V W ℝ := (1 : Matrix V V ℝ).submatrix id e
  let D : Matrix V V ℝ := diagonal fun v => if v ∈ univ.map e then 1 else 0
  have ht : Eᵀ = (1 : Matrix V V ℝ).submatrix e id := by simp [E, transpose_submatrix]
  have hprod : Eᵀ * E = 1 := by
    rw [ht]
    simpa [E, Matrix.submatrix_submatrix, Matrix.submatrix_one (α := ℝ) e e.injective] using
      Matrix.one_submatrix_mul e (Equiv.refl V) E
  have hcomp : Eᵀ * A * E = A.submatrix e e := by
    have hleft : Eᵀ * A = A.submatrix e id := by
      rw [ht]
      simpa using Matrix.one_submatrix_mul e (Equiv.refl V) A
    rw [hleft]
    simpa [E, Matrix.submatrix_submatrix] using Matrix.mul_submatrix_one (Equiv.refl V) e (A.submatrix e id)
  have hd : E * Eᵀ = D := by
    rw [ht]
    ext a b
    rw [Matrix.mul_apply]
    simp only [E, D, Matrix.diagonal_apply, Matrix.submatrix_apply, id, Matrix.one_apply]
    by_cases hab : a = b
    · subst b
      simp only [if_true]
      by_cases h : a ∈ univ.map e
      · obtain ⟨w, -, rfl⟩ := mem_map.mp h
        simp_rw [e.injective.eq_iff]
        simp
      · have ho (w : W) : a ≠ e w := fun h' => h (mem_map.mpr ⟨w, mem_univ _, h'.symm⟩)
        simp [h, ho]
    · rw [if_neg hab]
      apply sum_eq_zero
      intro w _
      by_cases h : a = e w
      · have h' : e w ≠ b := by exact h ▸ hab
        simp [h, h']
      · simp [h]
  have hmask : masked A (univ.map e) = D * A * D := by
    ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases ha : a ∈ univ.map e <;> by_cases hb : b ∈ univ.map e <;> simp [masked, ha, hb]
  have heq : masked A (univ.map e) = E * ((A.submatrix e e) * Eᵀ) := by
    rw [hmask, ← hd, ← hcomp]
    simp only [Matrix.mul_assoc]
  rw [heq, trace_rectangular_powers, Matrix.mul_assoc, hprod, Matrix.mul_one]

/-- Reindexing preserves the trace of every matrix power. -/
private theorem trace_pow_submatrix_equiv {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (A : Matrix V V ℝ) (e : W ≃ V) (j : ℕ) :
    ((A.submatrix e e) ^ j).trace = (A ^ j).trace := by
  change ((Matrix.reindexRingEquiv ℝ e.symm A) ^ j).trace = _
  rw [← map_pow]
  exact e.sum_comp (fun i => (A ^ j) i i)

/-- Relabeling the matrix and the mask together preserves the moment. -/
private theorem masked_trace_relabel {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (S : Finset V) (e : Equiv.Perm V) (j : ℕ) :
    ((masked (A.submatrix e.symm e.symm) (S.map e.toEmbedding)) ^ j).trace = ((masked A S) ^ j).trace := by
  rw [← trace_pow_submatrix_equiv _ e]
  congr 2
  ext a b
  simp [masked]

end TwoRegularSpectralLimit

end


section
-- Component from GraphAverages.lean
open Filter Finset TwoRegularCycleCount
open scoped Topology

namespace TwoRegularSpectralLimit

noncomputable section

local instance (n : ℕ) : Fintype (RegularGraphs (Fin n)) := by
  unfold RegularGraphs
  exact Fintype.ofFinite _

/-- Uniform mean over a graph and a rooted vertex. -/
private noncomputable def graphVertexMean (n : ℕ) (f : RegularGraphs (Fin n) → Fin n → ℝ) : ℝ :=
  (∑ G : RegularGraphs (Fin n), ∑ v : Fin n, f G v) / ((count n : ℝ) * n)

private noncomputable def shortMass (B n : ℕ) : ℝ :=
  (∑ G : RegularGraphs (Fin n), (shortVertexCount G B : ℝ)) / ((count n : ℝ) * n)

private theorem shortMass_nonneg (B n : ℕ) : 0 ≤ shortMass B n := by
  unfold shortMass
  positivity

/-- The expected fraction of vertices in bounded-size cycles tends to zero. -/
private theorem shortMass_tendsto (B : ℕ) : Tendsto (shortMass B) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (2 * (B : ℝ)))
    (Filter.Eventually.of_forall (shortMass_nonneg B)) ?_
  filter_upwards [eventually_ge_atTop (max 3 (2 * B + 1))] with n hn
  have h₃ : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hBn : 2 * B + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hB : B < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcount : (0 : ℝ) < count n := by exact_mod_cast count_pos h₃
  have hsub : (0 : ℝ) < (n : ℝ) - B := by exact sub_pos.mpr (Nat.cast_lt.mpr hB)
  have h := mul_sum_shortVertexCount_le B hB
  have hcast : ((n : ℝ) - B) * (∑ G : RegularGraphs (Fin n), (shortVertexCount G B : ℝ)) ≤
      (n : ℝ) * B * count n := by
    rw [← Nat.cast_sub hB.le, ← Nat.cast_sum, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul]
    exact_mod_cast h
  calc
    shortMass B n ≤ (B : ℝ) / ((n : ℝ) - B) := by
      unfold shortMass
      apply (div_le_div_iff₀ (mul_pos hcount hn') hsub).2
      nlinarith [hcast]
    _ ≤ (2 * (B : ℝ)) / n := by
      have H : (2 * (B : ℝ)) ≤ n := by exact_mod_cast (show 2*B ≤ n by omega)
      apply (div_le_div_iff₀ hsub hn').2
      nlinarith [mul_nonneg (Nat.cast_nonneg B : (0 : ℝ) ≤ B) (sub_nonneg.mpr H)]

/-- Uniform convergence on vertices in large cycles implies convergence of the mean, using the
short-cycle estimate for the exceptional vertices. -/
private theorem graphVertexMean_tendsto {M C : ℝ} (hC : 0 ≤ C)
    (f : (n : ℕ) → RegularGraphs (Fin n) → Fin n → ℝ)
    (hbound : ∀ n G v, |f n G v - M| ≤ C)
    (hlarge : ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ᶠ n in atTop,
      ∀ G v, B < (G.val.connectedComponentMk v).supp.ncard → |f n G v - M| ≤ ε) :
    Tendsto (fun n => graphVertexMean n (f n)) atTop (𝓝 M) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨B, hB⟩ := hlarge (ε/2) (by positivity)
  have hh : Tendsto (fun n => C * shortMass B n) atTop (𝓝 0) := by
    simpa using (shortMass_tendsto B).const_mul C
  filter_upwards [hB, (Metric.tendsto_nhds.mp hh) (ε/2) (by positivity), eventually_ge_atTop 3]
    with n hn hsmall h₃
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcount : (0 : ℝ) < count n := by exact_mod_cast count_pos h₃
  have hd : (0 : ℝ) < (count n : ℝ) * n := mul_pos hcount hn'
  have hconst : (∑ _ : RegularGraphs (Fin n), ∑ _ : Fin n, M) = (count n : ℝ) * n * M := by
    simp [count, Nat.card_eq_fintype_card, nsmul_eq_mul, mul_assoc]
  have hdiff : graphVertexMean n (f n) - M =
      (∑ G : RegularGraphs (Fin n), ∑ v : Fin n, (f n G v - M)) / ((count n : ℝ) * n) := by
    rw [graphVertexMean, show (∑ G : RegularGraphs (Fin n), ∑ v : Fin n, (f n G v - M)) =
      (∑ G : RegularGraphs (Fin n), ∑ v : Fin n, f n G v) - (count n : ℝ) * n * M by
      simp_rw [Finset.sum_sub_distrib]; rw [hconst], sub_div]
    field_simp
  have hshort (G : RegularGraphs (Fin n)) :
      ∑ v : Fin n, (if (G.val.connectedComponentMk v).supp.ncard ≤ B then C else 0) =
      C * (shortVertexCount G B : ℝ) := by
    unfold shortVertexCount
    rw [card_subtype_eq_sum_ite, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by split <;> simp
  have hsum (G : RegularGraphs (Fin n)) :
      ∑ v : Fin n, |f n G v - M| ≤ (n : ℝ) * (ε/2) + C * (shortVertexCount G B : ℝ) := by
    calc
      _ ≤ ∑ v : Fin n, (ε/2 + if (G.val.connectedComponentMk v).supp.ncard ≤ B then C else 0) := by
        apply Finset.sum_le_sum
        intro v _
        split
        · linarith [hbound n G v]
        · simp only [add_zero]
          exact hn G v (by omega)
      _ = _ := by simp [Finset.sum_add_distrib, hshort G, nsmul_eq_mul]
  rw [Real.dist_eq, hdiff, abs_div, abs_of_pos hd]
  calc
    _ ≤ (∑ G : RegularGraphs (Fin n), ∑ v : Fin n, |f n G v - M|) / ((count n : ℝ) * n) := by
      apply div_le_div_of_nonneg_right _ hd.le
      exact (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun G _ => abs_sum_le_sum_abs _ _)
    _ ≤ (∑ G : RegularGraphs (Fin n), ((n : ℝ) * (ε/2) + C * (shortVertexCount G B : ℝ))) /
        ((count n : ℝ) * n) := div_le_div_of_nonneg_right (Finset.sum_le_sum fun G _ => hsum G) hd.le
    _ = ε/2 + C * shortMass B n := by
      simp only [shortMass, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, ← Nat.card_eq_fintype_card, count, add_div]
      have hcn : (Nat.card (RegularGraphs (Fin n)) : ℝ) ≠ 0 := hcount.ne'
      field_simp [hcn]
    _ < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC (shortMass_nonneg B n))] at hsmall
      linarith

end

end TwoRegularSpectralLimit

end


section
-- Component from ComponentWalks.lean
open Matrix Finset

namespace TwoRegularSpectralLimit

private theorem weight_comap {X Y : Type*} (f : X → Y) (A : Matrix Y Y ℝ)
    (j : ℕ) (x y : X) (w : Fin j → X) :
    walkWeight (fun a b => A (f a) (f b)) j x w y =
      walkWeight A j (f x) (f ∘ w) (f y) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    simp only [walkWeight, Function.comp_apply, ih]
    congr 1

private theorem weight_zero_of_exit {V : Type*} (A : Matrix V V ℝ) (s : Set V)
    (hA : ∀ a ∈ s, ∀ b ∉ s, A a b = 0) (j : ℕ) (x y : V) (hx : x ∈ s)
    (w : Fin j → V) (hw : ∃ i, w i ∉ s) : walkWeight A j x w y = 0 := by
  induction j generalizing x with
  | zero => obtain ⟨i, _⟩ := hw; exact Fin.elim0 i
  | succ j ih =>
    rw [walkWeight]
    by_cases h0 : w 0 ∈ s
    · have ht : ∃ i, Fin.tail w i ∉ s := by
        obtain ⟨i, hi⟩ := hw
        revert hi
        refine Fin.cases (fun hn => (hn h0).elim) (fun i hi => ⟨i, hi⟩) i
      rw [ih (w 0) h0 (Fin.tail w) ht, mul_zero]
    · rw [hA x hx (w 0) h0, zero_mul]

private theorem visited_image {X Y : Type*} [DecidableEq X] [DecidableEq Y] (f : X → Y)
    {j : ℕ} (x y : X) (w : Fin j → X) :
    (visited x w y).image f = visited (f x) (f ∘ w) (f y) := by
  simp only [visited, image_insert, image_image]

/-- A rooted closed walk can be summed entirely in its component. -/
private theorem sum_component_walks {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : W ↪ V) (A : Matrix V V ℝ) (P : ℕ → ℝ)
    (hA : ∀ a : W, ∀ b : V, b ∉ Set.range e → A (e a) b = 0)
    (j : ℕ) (x : W) :
    (∑ w : Fin j → V, P (visited (e x) w (e x)).card * walkWeight A j (e x) w (e x)) =
      ∑ w : Fin j → W, P (visited x w x).card *
        walkWeight (A.submatrix e e) j x w x := by
  classical
  let E (w : Fin j → W) : Fin j → V := e ∘ w
  have hE : Function.Injective E := by
    intro a b h
    funext i
    exact e.injective (congrFun h i)
  let S : Finset (Fin j → V) := univ.image E
  have hS (w : Fin j → V) : w ∈ S ↔ ∀ i, w i ∈ Set.range e := by
    constructor
    · intro hw
      obtain ⟨u, _, rfl⟩ := mem_image.mp hw
      exact fun i => ⟨u i, rfl⟩
    · intro hw
      choose u hu using hw
      exact mem_image.mpr ⟨u, mem_univ _, funext hu⟩
  let F (w : Fin j → V) : ℝ := P (visited (e x) w (e x)).card * walkWeight A j (e x) w (e x)
  change (∑ w : Fin j → V, F w) = _
  rw [← sum_subset (subset_univ S) (f := F) (fun w _ hw => ?_)]
  · rw [show S = univ.image E by rfl, sum_image hE.injOn]
    apply sum_congr rfl
    intro w _
    have hcard : (visited (e x) (E w) (e x)).card = (visited x w x).card := by
      rw [show E w = e ∘ w by rfl, ← visited_image e, card_image_of_injective _ e.injective]
    change P (visited (e x) (E w) (e x)).card * walkWeight A j (e x) (E w) (e x) = _
    rw [hcard]
    have hw := weight_comap e A j x x w
    exact congrArg (fun (a : ℝ) => P (visited x w x).card * a) hw.symm
  · unfold F
    have hw' : ∃ i, w i ∉ Set.range e := by simpa [hS] using hw
    rw [weight_zero_of_exit A (Set.range e)
      (fun a ha b hb => by obtain ⟨c, rfl⟩ := ha; exact hA c b hb) j _ _ ⟨x, rfl⟩ w hw', mul_zero]

end TwoRegularSpectralLimit

end


section
-- Component from ComponentLimits.lean
open Filter Finset OMA.S_mo_480034 TwoRegularCycleCount
open scoped Topology

namespace TwoRegularSpectralLimit

private noncomputable def commonMoment (κ lam : ℝ) : ℕ → ℝ
  | 0 => κ * lam
  | j+1 => ∑' w : Fin (j+1+1) → ℤ, lineStepsTerm κ lam w

private theorem cycleMoment_tendsto_common {X : Type*} {F : Filter X}
    (L : X → ℕ) (hL : Tendsto L F atTop) (maskProb : X → ℕ → ℝ)
    (κ lam : ℝ) (hk : 0 ≤ κ) (hk' : κ ≤ 1) (hl : 0 ≤ lam) (hl' : lam < 1)
    (hm : ∀ v : ℕ, Tendsto (fun x => maskProb x v) F (𝓝 (κ^v)))
    (hm1 : ∀ᶠ x in F, ∀ v, |maskProb x v| ≤ 1) (j : ℕ) :
    Tendsto (fun x => cycleMoment (L x) j lam (maskProb x)) F (𝓝 (commonMoment κ lam j)) := by
  cases j with
  | zero =>
    have hc := (hm 1).mul ((tendsto_modeFraction lam hl).comp hL)
    rw [pow_one] at hc
    apply hc.congr'
    filter_upwards [hL.eventually (eventually_gt_atTop 0)] with x hx
    rw [cycleMoment_zero _ hx]
    rfl
  | succ j =>
    exact tendsto_cycleMoment L hL maskProb κ lam hk hk' hl hl' hm hm1 j.succ j.succ_pos

/-- Averaging the rooted cycle moments over size-biased components yields the common moment. -/
private theorem mean_cycleMoment_tendsto (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n) (κ lam : ℝ)
    (hκ : 0 < κ) (hκ' : κ < 1) (hl : 0 < lam) (hl' : lam < 1)
    (hlim : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 κ)) (j : ℕ) :
    Tendsto (fun n => graphVertexMean n (fun G v =>
      cycleMoment (G.val.connectedComponentMk v).supp.ncard j lam (uniformMaskProb n (k n))))
      atTop (𝓝 (commonMoment κ lam j)) := by
  classical
  let M := commonMoment κ lam j
  obtain ⟨C, hC, hcb⟩ := exists_cycleMoment_bound lam hl.le hl' j
  have hfirst : Tendsto (fun u : ℕ × ℕ => u.1) atTop atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [eventually_ge_atTop (a, 0)] with u hu
    exact hu.1
  have hsecond : Tendsto (fun u : ℕ × ℕ => u.2) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (0, b)] with u hu
    exact hu.2
  have hcyc := cycleMoment_tendsto_common (fun x : ℕ × ℕ => x.2) hsecond
    (fun x => uniformMaskProb x.1 (k x.1)) κ lam hκ.le hκ'.le hl.le hl'
    (fun v => (tendsto_uniformMaskProb hk hκ hlim v).comp hfirst)
    (Filter.Eventually.of_forall fun u v => abs_uniformMaskProb_le_one (hk u.1) v) j
  have hsize (n : ℕ) (G : RegularGraphs (Fin n)) (v : Fin n) :
      0 < (G.val.connectedComponentMk v).supp.ncard := component_ncard_pos G.val v
  refine graphVertexMean_tendsto (C := C+|M|) (by positivity) _ (fun n G v => ?_) ?_
  · have H := hcb _ (hsize n G v) _ (abs_uniformMaskProb_le_one (hk n))
    calc
      _ ≤ |cycleMoment (G.val.connectedComponentMk v).supp.ncard j lam (uniformMaskProb n (k n))| + |M| :=
        by simpa [sub_eq_add_neg] using abs_add_le _ (-M)
      _ ≤ _ := add_le_add_left H _
  · intro ε hε
    obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hcyc ε hε)
    refine ⟨b.2, ?_⟩
    filter_upwards [eventually_ge_atTop b.1] with n hn G v hv
    have H := hb (n,(G.val.connectedComponentMk v).supp.ncard) ⟨hn,hv.le⟩
    exact (by simpa only [Real.dist_eq] using H : _ < ε).le

/-- The Toeplitz and cycle moments use the same explicit common limit in every positive order. -/
private theorem bernoulliTrace_tendsto_common (κ lam : ℝ) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1)
    (hl : 0 ≤ lam) (hl' : lam ≤ 1) (j : ℕ) :
    Tendsto (fun L => bernoulliTrace κ lam L (j+1)) atTop (𝓝 (commonMoment κ lam j)) := by
  cases j with
  | zero =>
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (bernoulliTrace_one κ lam n hn).symm
  | succ j => exact bernoulliTrace_tendsto_lineSteps κ lam hκ hκ' hl hl' j.succ j.succ_pos

end TwoRegularSpectralLimit

end


section
-- Component from Cutoff.lean

namespace TwoRegularSpectralLimit

open Matrix

/-- The result of applying any scalar function to a diagonalized matrix is independent of the
chosen diagonalizing frame. This applies to the discontinuous spectral cutoff as well. -/
private theorem diagonal_function_unique {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (A U Ui V Vi : Matrix ι ι K) (d e : ι → K) (f : K → K)
    (hU : U * Ui = 1) (hUi : Ui * U = 1) (hV : V * Vi = 1) (_hVi : Vi * V = 1)
    (hAU : A * U = U * diagonal d) (hAV : A * V = V * diagonal e) :
    U * diagonal (f ∘ d) * Ui = V * diagonal (f ∘ e) * Vi := by
  have left : Ui * A = diagonal d * Ui := by
    calc
      Ui * A = (Ui * (A * U)) * Ui := by simp only [Matrix.mul_assoc, hU, Matrix.mul_one]
      _ = diagonal d * Ui := by rw [hAU, ← Matrix.mul_assoc Ui, hUi, Matrix.one_mul]
  have hd : diagonal d * (Ui * V) = (Ui * V) * diagonal e := by
    rw [← Matrix.mul_assoc, ← left, Matrix.mul_assoc, hAV, ← Matrix.mul_assoc]
  have hf : diagonal (f ∘ d) * (Ui * V) = (Ui * V) * diagonal (f ∘ e) := by
    ext i j
    have h := congrArg (fun M : Matrix ι ι K => M i j) hd
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply] at h ⊢
    by_cases hzero : (Ui * V) i j = 0
    · simp [hzero]
    · have heq : d i = e j := mul_right_cancel₀ hzero (h.trans (mul_comm _ _))
      rw [heq, mul_comm]
  calc
    U * diagonal (f ∘ d) * Ui = U * (diagonal (f ∘ d) * (Ui * V)) * Vi := by
      simp only [Matrix.mul_assoc, hV, Matrix.mul_one]
    _ = V * diagonal (f ∘ e) * Vi := by
      rw [hf, ← Matrix.mul_assoc U, ← Matrix.mul_assoc U Ui, hU, Matrix.one_mul]

end TwoRegularSpectralLimit

end


section
-- Component from GraphCutoffKernel.lean
namespace TwoRegularGraphCutoff

open Matrix OMA.S_mo_480034
open TwoRegularSpectralLimit TwoRegularGraphBlocks TwoRegularCycleArcRank

variable {n : ℕ}

private noncomputable def thresholdMask {ι : Type*} (θ : ℝ) (d : ι → ℝ) (i : ι) : ℝ :=
  if θ ≤ d i then 1 else 0

private noncomputable def complexThreshold (θ : ℝ) (z : ℂ) : ℂ := if θ ≤ z.re then 1 else 0

private theorem ofReal_thresholdMask {ι : Type*} (θ : ℝ) (d : ι → ℝ) (i : ι) :
    (thresholdMask θ d i : ℂ) = complexThreshold θ (d i) := by
  by_cases h : θ ≤ d i <;> simp [thresholdMask, complexThreshold, h]

private noncomputable def complexCutoff {G : SimpleGraph (Fin n)} [DecidableEq G.ConnectedComponent]
    [Fintype G.ConnectedComponent] (hG : TwoRegular G) (θ : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  graphCharacters hG * diagonal (complexThreshold θ ∘ fun i ↦ (graphRealEigenvalues hG i : ℂ)) *
    (graphCharacters hG)ᴴ

/-- The real cutoff kernel of a two-regular graph on its original labels. -/
private noncomputable def cutoffKernel {G : SimpleGraph (Fin n)} [DecidableEq G.ConnectedComponent]
    [Fintype G.ConnectedComponent] (hG : TwoRegular G) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (complexCutoff hG θ).map Complex.re

/-- Any real orthonormal eigenbasis gives the canonical cutoff, including eigenvalues equal to `θ`. -/
private theorem cutoffKernel_eq_realBasis {G : SimpleGraph (Fin n)} [DecidableEq G.ConnectedComponent]
    [Fintype G.ConnectedComponent] (hG : TwoRegular G) (θ : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (hX : Xᵀ * X = 1) (hAX : adj G * X = X * diagonal d) :
    cutoffKernel hG θ = X * diagonal (thresholdMask θ d) * Xᵀ := by
  let φ : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ := Complex.ofRealHom.mapMatrix
  have hdiag (f : Fin n → ℝ) : φ (diagonal f) = diagonal (fun i ↦ (f i : ℂ)) :=
    Matrix.diagonal_map Complex.ofReal_zero
  have hXX : φ X * φ Xᵀ = 1 := by rw [← map_mul, mul_eq_one_comm.mp hX, map_one]
  have hXt : φ Xᵀ * φ X = 1 := by rw [← map_mul, hX, map_one]
  have hAXc : (adj G).map Complex.ofReal * φ X = φ X * diagonal (fun i ↦ (d i : ℂ)) := by
    change φ (adj G) * φ X = _
    simpa only [map_mul, hdiag] using congrArg φ hAX
  have hf : (complexThreshold θ ∘ fun i ↦ (d i : ℂ)) =
      fun i ↦ (thresholdMask θ d i : ℂ) := by
    funext i
    exact (ofReal_thresholdMask θ d i).symm
  have he := diagonal_function_unique ((adj G).map Complex.ofReal)
    (graphCharacters hG) (graphCharacters hG)ᴴ (φ X) (φ Xᵀ)
    (fun i ↦ (graphRealEigenvalues hG i : ℂ)) (fun i ↦ (d i : ℂ)) (complexThreshold θ)
    (graphCharacters_mul_conjTranspose hG) (graphCharacters_conjTranspose_mul hG)
    hXX hXt (adj_ofReal_mul_graphCharacters hG) hAXc
  have he' : complexCutoff hG θ = φ (X * diagonal (thresholdMask θ d) * Xᵀ) := by
    rw [hf, ← hdiag, ← map_mul, ← map_mul] at he
    exact he
  rw [cutoffKernel, he']
  ext i j
  rfl

private noncomputable def cycleComplexCutoff (m : ℕ) [NeZero m] (θ : ℝ) :
    Matrix (ZMod m) (ZMod m) ℂ :=
  normalizedCharacters m * diagonal (fun k ↦ complexThreshold θ (modeValue k)) *
    (normalizedCharacters m)ᴴ

private theorem complexCutoff_submatrix_blockDiagonal {G : SimpleGraph (Fin n)}
    [DecidableEq G.ConnectedComponent] [Fintype G.ConnectedComponent] (hG : TwoRegular G) (θ : ℝ) :
    (complexCutoff hG θ).submatrix (blockVertexEquiv hG) (blockVertexEquiv hG) =
      Matrix.blockDiagonal' (fun c : G.ConnectedComponent ↦ cycleComplexCutoff c.supp.ncard θ) := by
  let e := blockVertexEquiv hG
  have hF : (graphCharacters hG).submatrix e e = blockCharacters G := by
    ext i j
    change blockCharacters G (e.symm (e i)) (e.symm (e j)) = _
    simp
  have hD : (complexThreshold θ ∘ (fun i ↦ (graphRealEigenvalues hG i : ℂ))) ∘ e =
      fun k : BlockIndex G ↦ complexThreshold θ (modeValue k.2) := by
    funext k
    change complexThreshold θ (blockRealEigenvalues G (e.symm (e k))) = _
    rw [e.symm_apply_apply]
    rfl
  change (complexCutoff hG θ).submatrix e e = _
  rw [complexCutoff, ← Matrix.submatrix_mul_equiv _ _ e e e, ← Matrix.submatrix_mul_equiv _ _ e e e,
    Matrix.submatrix_diagonal_equiv, ← Matrix.conjTranspose_submatrix, hF, hD]
  rw [blockCharacters, ← Matrix.blockDiagonal'_diagonal (fun _ k ↦ complexThreshold θ (modeValue k)),
    Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  rfl

private theorem cutoffKernel_offBlock {G : SimpleGraph (Fin n)}
    [DecidableEq G.ConnectedComponent] [Fintype G.ConnectedComponent] (hG : TwoRegular G) (θ : ℝ)
    {c d : G.ConnectedComponent} (hcd : c ≠ d) (u : ZMod c.supp.ncard) (v : ZMod d.supp.ncard) :
    cutoffKernel hG θ (blockVertexEquiv hG ⟨c,u⟩) (blockVertexEquiv hG ⟨d,v⟩) = 0 := by
  change ((complexCutoff hG θ).submatrix (blockVertexEquiv hG) (blockVertexEquiv hG) ⟨c,u⟩ ⟨d,v⟩).re = 0
  rw [complexCutoff_submatrix_blockDiagonal, Matrix.blockDiagonal'_apply_ne _ _ _ hcd, Complex.zero_re]

private theorem cycleComplexCutoff_spectralArc {m : ℕ} [NeZero m] (lam : ℝ) :
    cycleComplexCutoff m (2 * Real.cos (Real.pi * lam)) =
      (m : ℂ)⁻¹ • ((characters m * diagonal (fun k ↦ if k ∈ cutoffModes m lam then 1 else 0)) *
        (characters m)ᴴ) := by
  classical
  let r : ℝ := (Real.sqrt (m : ℝ))⁻¹
  have hm : (0 : ℝ) ≤ m := by positivity
  have hstar : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  have hR : r * r = (m : ℝ)⁻¹ := by
    dsimp [r]
    rw [← mul_inv, Real.mul_self_sqrt hm]
  have hC : (r : ℂ) * (r : ℂ) = (m : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, hR, Complex.ofReal_inv, Complex.ofReal_natCast]
  have hd (k : ZMod m) : complexThreshold (2 * Real.cos (Real.pi * lam)) (modeValue k) =
      if k ∈ cutoffModes m lam then (1 : ℂ) else 0 := by
    simp [complexThreshold, cutoffModes]
  unfold cycleComplexCutoff
  change ((r : ℂ) • characters m) * _ * ((r : ℂ) • characters m)ᴴ = _
  simp only [hd, Matrix.conjTranspose_smul, hstar, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hC]

private theorem cycleComplexCutoff_re_apply {m : ℕ} [NeZero m] {lam : ℝ} (h₀ : 0 ≤ lam) (h₁ : lam < 1)
    (u v : ZMod m) : (cycleComplexCutoff m (2 * Real.cos (Real.pi * lam)) u v).re =
      discreteArcKernel lam m (u-v).valMinAbs := by
  rw [cycleComplexCutoff_spectralArc, character_projector_apply]
  let z := (u-v).valMinAbs
  have hInt : |z| * 2 ≤ (m : ℤ) := by
    rw [← abs_of_pos (show (0 : ℤ) < 2 by decide), ← abs_mul]
    exact abs_le.mpr ⟨(u-v).valMinAbs_mem_Ioc.1.le, (u-v).valMinAbs_mem_Ioc.2⟩
  have hRe : |(z : ℝ)| * 2 ≤ (m : ℝ) := by exact_mod_cast hInt
  have hz : |(z : ℝ)| ≤ (m : ℝ)/2 := (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2 hRe
  simpa only [z, ZMod.coe_valMinAbs] using normalized_cutoff_charSum_re_eq_discreteArcKernel h₀ h₁ z hz

private theorem cutoffKernel_apply_sameBlock {G : SimpleGraph (Fin n)}
    [DecidableEq G.ConnectedComponent] [Fintype G.ConnectedComponent] (hG : TwoRegular G)
    {lam : ℝ} (h₀ : 0 ≤ lam) (h₁ : lam < 1) (c : G.ConnectedComponent) (u v : ZMod c.supp.ncard) :
    cutoffKernel hG (2 * Real.cos (Real.pi * lam)) (blockVertexEquiv hG ⟨c,u⟩)
      (blockVertexEquiv hG ⟨c,v⟩) = discreteArcKernel lam c.supp.ncard (u-v).valMinAbs := by
  change ((complexCutoff hG _).submatrix (blockVertexEquiv hG) (blockVertexEquiv hG) ⟨c,u⟩ ⟨c,v⟩).re = _
  rw [complexCutoff_submatrix_blockDiagonal, Matrix.blockDiagonal'_apply_eq]
  exact cycleComplexCutoff_re_apply h₀ h₁ u v

private theorem trace_cutoffKernel {G : SimpleGraph (Fin n)}
    [DecidableEq G.ConnectedComponent] [Fintype G.ConnectedComponent] (hG : TwoRegular G) (θ : ℝ) :
    (cutoffKernel hG θ).trace = ∑ i, thresholdMask θ (graphRealEigenvalues hG) i := by
  have hc : (complexCutoff hG θ).trace =
      (diagonal (complexThreshold θ ∘ fun i ↦ (graphRealEigenvalues hG i : ℂ))).trace := by
    rw [complexCutoff, Matrix.trace_mul_comm, ← Matrix.mul_assoc, graphCharacters_conjTranspose_mul,
      Matrix.one_mul]
  calc
    _ = ((complexCutoff hG θ).trace).re := by simp [cutoffKernel, Matrix.trace, Complex.re_sum]
    _ = _ := by
      rw [hc, Matrix.trace_diagonal, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Function.comp_apply, ← ofReal_thresholdMask θ (graphRealEigenvalues hG) i, Complex.ofReal_re]

private theorem thresholdMask_sum_eq_graph {G : SimpleGraph (Fin n)}
    [DecidableEq G.ConnectedComponent] [Fintype G.ConnectedComponent] (hG : TwoRegular G) (θ : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (hX : Xᵀ * X = 1) (hAX : adj G * X = X * diagonal d) :
    (∑ i, thresholdMask θ d i) = ∑ i, thresholdMask θ (graphRealEigenvalues hG) i := by
  have ht := congrArg Matrix.trace (cutoffKernel_eq_realBasis hG θ X d hX hAX)
  rw [trace_cutoffKernel, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hX, Matrix.one_mul,
    Matrix.trace_diagonal] at ht
  exact ht.symm

private theorem graphThresholdMask_sum_eq_component {G : SimpleGraph (Fin n)}
    [DecidableEq G.ConnectedComponent] [Fintype G.ConnectedComponent] (hG : TwoRegular G) (lam : ℝ) :
    (∑ i, thresholdMask (2 * Real.cos (Real.pi * lam)) (graphRealEigenvalues hG) i) =
      ∑ c : G.ConnectedComponent, ((cutoffModes c.supp.ncard lam).card : ℝ) := by
  classical
  let e := blockVertexEquiv hG
  let θ := 2 * Real.cos (Real.pi * lam)
  calc
    _ = ∑ k : BlockIndex G, thresholdMask θ (graphRealEigenvalues hG) (e k) :=
      (Equiv.sum_comp e _).symm
    _ = ∑ k : BlockIndex G, thresholdMask θ (blockRealEigenvalues G) k := by
      apply Finset.sum_congr rfl
      intro k _
      simp [thresholdMask, graphRealEigenvalues, e]
    _ = ∑ c : G.ConnectedComponent, ∑ k : ZMod c.supp.ncard,
        thresholdMask θ (blockRealEigenvalues G) ⟨c,k⟩ := Fintype.sum_sigma _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      let S := cutoffModes c.supp.ncard lam
      have hcut (k : ZMod c.supp.ncard) : θ ≤ modeValue k ↔ k ∈ S := by
        simp [θ, S, cutoffModes]
      have heq (k : ZMod c.supp.ncard) : thresholdMask θ (blockRealEigenvalues G) ⟨c,k⟩ =
          if k ∈ S then (1 : ℝ) else 0 := by
        by_cases hk : k ∈ S
        · simp [thresholdMask, blockRealEigenvalues, hk, (hcut k).2 hk]
        · have hk' : ¬ θ ≤ modeValue k := fun h ↦ hk ((hcut k).1 h)
          simp [thresholdMask, blockRealEigenvalues, hk, hk']
      have hFilter : Finset.univ.filter (· ∈ S) = S := by ext; simp
      rw [show (∑ k : ZMod c.supp.ncard, thresholdMask θ (blockRealEigenvalues G) ⟨c,k⟩) =
        ∑ k : ZMod c.supp.ncard, if k ∈ S then 1 else 0 from Finset.sum_congr rfl (fun k _ ↦ heq k)]
      simpa only [hFilter] using
        (Finset.sum_boole (R := ℝ) (fun k : ZMod c.supp.ncard ↦ k ∈ S) Finset.univ)

private theorem sum_component_size_eq {G : SimpleGraph (Fin n)} [Fintype G.ConnectedComponent]
    (hG : TwoRegular G) : (∑ c : G.ConnectedComponent, c.supp.ncard) = n := by
  calc
    _ = Fintype.card (BlockIndex G) := by rw [Fintype.card_sigma]; simp only [ZMod.card]
    _ = n := by simpa only [Fintype.card_fin] using Fintype.card_congr (blockVertexEquiv hG)

private theorem thresholdMask_rank_deviation {G : SimpleGraph (Fin n)}
    [DecidableEq G.ConnectedComponent] [Fintype G.ConnectedComponent] (hG : TwoRegular G)
    {lam : ℝ} (h₀ : 0 ≤ lam) (h₁ : lam < 1) (X : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (hX : Xᵀ * X = 1) (hAX : adj G * X = X * diagonal d) :
    |(∑ i, thresholdMask (2 * Real.cos (Real.pi * lam)) d i) - lam*(n:ℝ)| ≤
      (Fintype.card G.ConnectedComponent : ℝ) := by
  rw [thresholdMask_sum_eq_graph hG _ X d hX hAX, graphThresholdMask_sum_eq_component]
  have hsize : (∑ c : G.ConnectedComponent, (c.supp.ncard : ℝ)) = (n : ℝ) := by
    exact_mod_cast sum_component_size_eq hG
  rw [← hsize, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ c : G.ConnectedComponent, |((cutoffModes c.supp.ncard lam).card : ℝ) - lam*c.supp.ncard| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : G.ConnectedComponent, (1 : ℝ) :=
      Finset.sum_le_sum (fun c _ ↦ cutoffModes_card_deviation (n := c.supp.ncard) h₀ h₁)
    _ = _ := by simp

/-- Relabeling the graph transports the kernel by the same vertex permutation. -/
private theorem cutoffKernel_regularEquiv (e : Equiv.Perm (Fin n))
    (G : TwoRegularCycleCount.RegularGraphs (Fin n))
    [DecidableEq G.1.ConnectedComponent] [Fintype G.1.ConnectedComponent]
    [DecidableEq (TwoRegularCycleCount.regularEquiv e G).1.ConnectedComponent]
    [Fintype (TwoRegularCycleCount.regularEquiv e G).1.ConnectedComponent] (θ : ℝ) :
    cutoffKernel (TwoRegularCycleCount.regularEquiv e G).2 θ =
      (cutoffKernel G.2 θ).submatrix e.symm e.symm := by
  let H := TwoRegularCycleCount.regularEquiv e G
  obtain ⟨X, d, hX, hAX, _⟩ := exists_ordered_basis G.1
  let Y := X.submatrix e.symm id
  have hY : Yᵀ * Y = 1 := by
    dsimp only [Y]
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv _ _ id e.symm id, hX,
      Matrix.submatrix_id_id]
  have hAdj : adj H.1 = (adj G.1).submatrix e.symm e.symm := by
    change adj (G.1.comap e.symm) = _
    ext i j
    rfl
  have hAY : adj H.1 * Y = Y * diagonal d := by
    rw [hAdj]
    dsimp only [Y]
    rw [Matrix.submatrix_mul_equiv _ _ _ e.symm _, hAX,
      Matrix.submatrix_mul X (diagonal d) e.symm id id Function.bijective_id, Matrix.submatrix_id_id]
  change cutoffKernel H.2 θ = _
  rw [cutoffKernel_eq_realBasis H.2 θ Y d hY hAY, cutoffKernel_eq_realBasis G.2 θ X d hX hAX]
  dsimp only [Y]
  rw [Matrix.transpose_submatrix,
    Matrix.submatrix_mul (X * diagonal (thresholdMask θ d)) Xᵀ e.symm id e.symm Function.bijective_id,
    Matrix.submatrix_mul X (diagonal (thresholdMask θ d)) e.symm id id Function.bijective_id,
    Matrix.submatrix_id_id]

end TwoRegularGraphCutoff

end


section
-- Component from CutoffBlock.lean
open Matrix OMA.S_mo_480034
open scoped Matrix.Norms.L2Operator

namespace TwoRegularSpectralLimit

private noncomputable def firstModes {n : ℕ} (m : ℕ) (i : Fin n) : ℝ :=
  if i.val < m then 1 else 0

private noncomputable def thresholdModes {n : ℕ} (θ : ℝ) (d : Fin n → ℝ) (i : Fin n) : ℝ :=
  if θ ≤ d i then 1 else 0

private theorem firstModes_filter {m n : ℕ} (hm : m ≤ n) :
    (Finset.univ : Finset (Fin n)).filter (fun i => i.val < m) =
    (Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hm) := by
  ext i
  constructor
  · intro hi
    have h := (Finset.mem_filter.mp hi).2
    exact Finset.mem_map.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩

private theorem firstModes_sum {m n : ℕ} (hm : m ≤ n) :
    (∑ i : Fin n, firstModes m i) = m := by
  classical
  simp only [firstModes, ← Finset.sum_filter, firstModes_filter hm, Finset.card_map,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private theorem block_rowGram_eq {k m n : ℕ} (hk : k ≤ n) (hm : m ≤ n)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    let R : Matrix (Fin k) (Fin n) ℝ := X.submatrix (Fin.castLE hk) id
    block hk hm X * (block hk hm X)ᵀ = R * (Matrix.diagonal (firstModes m) : Matrix (Fin n) (Fin n) ℝ) * Rᵀ := by
  classical
  intro R
  ext a b
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  change (∑ i : Fin m, X (Fin.castLE hk a) (Fin.castLE hm i) * X (Fin.castLE hk b) (Fin.castLE hm i)) =
    ∑ i : Fin n, (X (Fin.castLE hk a) i * (if i.val < m then (1 : ℝ) else 0)) * X (Fin.castLE hk b) i
  simp_rw [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [← Finset.sum_filter, firstModes_filter hm, Finset.sum_map]
  rfl

private theorem sum_abs_sub_initial {n : ℕ} (m : ℕ) (θ : ℝ) (d : Fin n → ℝ)
    (hd : Antitone d) :
    ∑ i : Fin n, |firstModes m i - thresholdModes θ d i| =
      |(∑ i : Fin n, firstModes m i) - ∑ i : Fin n, thresholdModes θ d i| := by
  classical
  have nest : (∀ i : Fin n, firstModes m i ≤ thresholdModes θ d i) ∨
      (∀ i : Fin n, thresholdModes θ d i ≤ firstModes m i) := by
    by_contra! h
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
    have hi' : i.val < m ∧ d i < θ := by
      by_cases a : i.val < m <;> by_cases b : θ ≤ d i <;>
        norm_num [firstModes, thresholdModes, a, b] at hi
      exact ⟨a, lt_of_not_ge b⟩
    have hj' : m ≤ j.val ∧ θ ≤ d j := by
      by_cases a : j.val < m <;> by_cases b : θ ≤ d j <;>
        norm_num [firstModes, thresholdModes, a, b] at hj
      exact ⟨Nat.le_of_not_gt a, b⟩
    have hij : i ≤ j := by exact Nat.le_of_lt (hi'.1.trans_le hj'.1)
    exact (not_le_of_gt hi'.2) (hj'.2.trans (hd hij))
  rcases nest with h | h
  · simp_rw [abs_of_nonpos (sub_nonpos.mpr (h _)), neg_sub]
    rw [Finset.sum_sub_distrib, abs_of_nonpos (sub_nonpos.mpr (Finset.sum_le_sum fun i _ => h i)), neg_sub]
  · simp_rw [abs_of_nonneg (sub_nonneg.mpr (h _))]
    rw [Finset.sum_sub_distrib, abs_of_nonneg (sub_nonneg.mpr (Finset.sum_le_sum fun i _ => h i))]

private theorem norm_maskGram_le {r n : Type*} [Fintype r] [Fintype n]
    [DecidableEq r] [DecidableEq n] (R : Matrix r n ℝ) (e : n → ℝ)
    (hR : ‖R‖ ≤ 1) (he : ∀ i, |e i| ≤ 1) : ‖R * diagonal e * Rᵀ‖ ≤ 1 := by
  have hRt : ‖Rᵀ‖ ≤ 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    exact hR
  have hD : ‖diagonal e‖ ≤ 1 := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr he
  exact (l2_opNorm_mul _ _).trans
    (mul_le_one₀ ((l2_opNorm_mul _ _).trans (mul_le_one₀ hR (norm_nonneg _) hD)) (norm_nonneg _) hRt)

/-- Selecting a fixed number of modes or selecting by a spectral cutoff changes the compressed
trace moment by at most the order times the discrepancy of the two mode counts. -/
private theorem rowGram_cutoff_bound {k m n : ℕ} (hk : k ≤ n) (hm : m ≤ n)
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : Xᵀ * X = 1)
    (d : Fin n → ℝ) (hd : Antitone d) (θ : ℝ) (j : ℕ) :
    let R : Matrix (Fin k) (Fin n) ℝ := X.submatrix (Fin.castLE hk) id
    |((block hk hm X * (block hk hm X)ᵀ) ^ j).trace -
      ((R * (Matrix.diagonal (thresholdModes θ d) : Matrix (Fin n) (Fin n) ℝ) * Rᵀ) ^ j).trace| ≤
      (j : ℝ) * |(m : ℝ) - ∑ i : Fin n, thresholdModes θ d i| := by
  classical
  intro R
  have hR : ‖R‖ ≤ 1 :=
    (opNorm_submatrix_le X _ _ (Fin.castLE_injective hk) Function.injective_id).trans
      (opNorm_of_orthonormal _ hX)
  rw [block_rowGram_eq hk hm]
  have hA := norm_maskGram_le R (firstModes m) hR (fun i => by unfold firstModes; split <;> norm_num)
  have hB := norm_maskGram_le R (thresholdModes θ d) hR
    (fun i => by unfold thresholdModes; split <;> norm_num)
  have hAB : R * (Matrix.diagonal (firstModes m) : Matrix (Fin n) (Fin n) ℝ) * Rᵀ - R * (Matrix.diagonal (thresholdModes θ d) : Matrix (Fin n) (Fin n) ℝ) * Rᵀ =
      R * (Matrix.diagonal (fun i => firstModes m i - thresholdModes θ d i) : Matrix (Fin n) (Fin n) ℝ) * Rᵀ := by
    change _ = R * Matrix.diagonal (firstModes m - thresholdModes θ d) * Rᵀ
    rw [show (Matrix.diagonal (firstModes m - thresholdModes θ d) : Matrix (Fin n) (Fin n) ℝ) =
        Matrix.diagonal (firstModes m) - Matrix.diagonal (thresholdModes θ d) from
      (Matrix.diagonal_sub (firstModes m) (thresholdModes θ d)).symm,
      Matrix.mul_sub, Matrix.sub_mul]
  have h := trace_pow_sub_le R _ _ _ hR hA hB hAB j
  rw [sum_abs_sub_initial m θ d hd, firstModes_sum hm] at h
  exact h

end TwoRegularSpectralLimit

end


section
-- Component from RankedComparison.lean
open Filter Matrix Finset OMA.S_mo_480034 TwoRegularGraphBlocks
open scoped Topology

namespace TwoRegularSpectralLimit

noncomputable section

private abbrev Graphs (n : ℕ) := TwoRegularCycleCount.RegularGraphs (Fin n)
local instance (n : ℕ) : Fintype (Graphs n) := by
  unfold Graphs TwoRegularCycleCount.RegularGraphs
  exact Fintype.ofFinite _
local instance {n : ℕ} (G : Graphs n) : Fintype G.val.ConnectedComponent := Fintype.ofFinite _

private theorem component_count_eq_recip_sum {n : ℕ} (G : Graphs n) :
    (Fintype.card G.val.ConnectedComponent : ℝ) =
      ∑ v : Fin n, 1 / ((G.val.connectedComponentMk v).supp.ncard : ℝ) := by
  classical
  let e := blockVertexEquiv G.property
  rw [← e.sum_comp (fun v => 1 / ((G.val.connectedComponentMk v).supp.ncard : ℝ)), Fintype.sum_sigma]
  have H (c : G.val.ConnectedComponent) :
      (∑ k : ZMod c.supp.ncard, 1 / ((G.val.connectedComponentMk (e ⟨c,k⟩)).supp.ncard : ℝ)) = 1 := by
    have he (k : ZMod c.supp.ncard) : G.val.connectedComponentMk (e ⟨c,k⟩) = c :=
      connectedComponentMk_blockVertexEquiv G.property c k
    simp only [he, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    have hpos : (0 : ℝ) < c.supp.ncard := by exact_mod_cast component_size_positive c
    field_simp
  simp only [H, sum_const, card_univ, nsmul_eq_mul, mul_one]

private def meanComponentCount (n : ℕ) : ℝ :=
  (∑ G : Graphs n, (Fintype.card G.val.ConnectedComponent : ℝ)) /
    ((TwoRegularCycleCount.count n : ℝ) * n)

/-- There are sublinearly many connected components in the uniform two-regular model, in mean. -/
private theorem meanComponentCount_tendsto : Tendsto meanComponentCount atTop (𝓝 0) := by
  have h := graphVertexMean_tendsto (M := 0) (C := 1) zero_le_one
    (fun n G v => 1 / ((G.val.connectedComponentMk v).supp.ncard : ℝ)) ?_ ?_
  · convert h using 1
    funext n
    unfold meanComponentCount graphVertexMean
    simp only [component_count_eq_recip_sum]
  · intro n G v
    simp only [sub_zero, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((G.val.connectedComponentMk v).supp.ncard : ℝ))]
    exact (div_le_one (by exact_mod_cast component_size_positive (G.val.connectedComponentMk v))).2
      (Nat.one_le_cast.mpr (component_size_positive (G.val.connectedComponentMk v)))
  · intro ε hε
    obtain ⟨B, hB⟩ := exists_nat_gt (1/ε)
    refine ⟨B, Filter.Eventually.of_forall fun n G v hv => ?_⟩
    let s := (G.val.connectedComponentMk v).supp.ncard
    have hs : (0 : ℝ) < s := by exact_mod_cast component_size_positive (G.val.connectedComponentMk v)
    have hs' : 1 / ε < (s : ℝ) := hB.trans (Nat.cast_lt.mpr hv)
    rw [sub_zero, abs_of_nonneg (by positivity)]
    exact ((div_lt_iff₀ hs).2 (by linarith [(div_lt_iff₀ hε).1 hs'])).le

/-- The per-vertex trace mean for a real graph kernel after compressing to the first `k` rows. -/
private noncomputable def cutoffTraceMean (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n)
    (Q : (n : ℕ) → Graphs n → Matrix (Fin n) (Fin n) ℝ) (j n : ℕ) : ℝ :=
  (∑ G : Graphs n, (((Q n G).submatrix (Fin.castLE (hk n)) (Fin.castLE (hk n))) ^ j).trace) /
    ((TwoRegularCycleCount.count n : ℝ) * n)

private theorem cutoff_compression_eq {k n : ℕ} (hk : k ≤ n) (X : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) :
    (X * diagonal d * Xᵀ).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      X.submatrix (Fin.castLE hk) id * diagonal d * (X.submatrix (Fin.castLE hk) id)ᵀ := by
  rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.transpose_submatrix]
  simp

/-- Sorting may change the selected frame only inside the discrepancy from the cutoff, and
that discrepancy has vanishing per-vertex expectation. -/
private theorem ranked_cutoff_diff_tendsto (k m : ℕ → ℕ) (hk : ∀ n, k n ≤ n) (hm : ∀ n, m n ≤ n)
    (lam θ : ℝ) (hlim : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 lam))
    (X : (n : ℕ) → SimpleGraph (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (Q : (n : ℕ) → Graphs n → Matrix (Fin n) (Fin n) ℝ)
    (hframe : ∀ n (G : Graphs n), ∃ d : Fin n → ℝ,
      (X n G.val)ᵀ * X n G.val = 1 ∧ Antitone d ∧
      Q n G = X n G.val * diagonal (thresholdModes θ d) * (X n G.val)ᵀ ∧
      |(∑ i, thresholdModes θ d i) - lam * (n : ℝ)| ≤ (Fintype.card G.val.ConnectedComponent : ℝ))
    (j : ℕ) (hj : 0 < j) :
    Tendsto (fun n => meanTrace (hk n) (hm n) (X n) j / (n : ℝ) - cutoffTraceMean k hk Q j n)
      atTop (𝓝 0) := by
  classical
  have hzero : Tendsto (fun n => |(m n : ℝ) / (n : ℝ) - lam|) atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs] using (hlim.sub (tendsto_const_nhds (x := lam))).norm
  have hbound := (hzero.add meanComponentCount_tendsto).const_mul (j : ℝ)
  simp only [add_zero, mul_zero] at hbound
  apply squeeze_zero_norm' ?_ hbound
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnum : (0 : ℝ) < TwoRegularCycleCount.count n := by exact_mod_cast TwoRegularCycleCount.count_pos hn
  have hd : (0 : ℝ) < (TwoRegularCycleCount.count n : ℝ) * n := mul_pos hnum hn'
  let R (G : Graphs n) : ℝ := ((((block (hk n) (hm n) (X n G.val))ᵀ *
    (block (hk n) (hm n) (X n G.val))) ^ j)).trace
  let C (G : Graphs n) : ℝ := (((Q n G).submatrix (Fin.castLE (hk n)) (Fin.castLE (hk n))) ^ j).trace
  have hmean : meanTrace (hk n) (hm n) (X n) j =
      (∑ G : Graphs n, R G) / (TwoRegularCycleCount.count n : ℝ) := by
    let : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
    let graphs := (univ : Finset (SimpleGraph (Fin n))).filter OMA.S_mo_480034.TwoRegular
    let e : (Graphs n) ≃ graphs := .subtypeEquivRight (fun G => by simp [graphs, TwoRegularCycleCount.TwoRegular]; rfl)
    have hc : graphs.card = TwoRegularCycleCount.count n := by
      rw [TwoRegularCycleCount.count, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
    change (∑ G ∈ graphs, _) / (graphs.card : ℝ) = _
    rw [hc]
    congr 1
    have H := Finset.sum_attach graphs (fun G =>
      ((((block (hk n) (hm n) (X n G))ᵀ * block (hk n) (hm n) (X n G)) ^ j)).trace)
    rw [← Finset.univ_eq_attach] at H
    rw [← H]
    exact (Fintype.sum_equiv e _ _ fun G => rfl).symm
  have hG (G : Graphs n) : |R G - C G| ≤ (j : ℝ) * (|(m n : ℝ) - lam * n| + (Fintype.card G.val.ConnectedComponent : ℝ)) := by
    obtain ⟨d, hX, hs, hQ, hdist⟩ := hframe n G
    have htrace : R G = ((block (hk n) (hm n) (X n G.val) * (block (hk n) (hm n) (X n G.val))ᵀ) ^ j).trace := by
      obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      exact trace_rectangular_powers _ _ p
    rw [htrace]
    have hc' : C G = (((X n G.val).submatrix (Fin.castLE (hk n)) id * diagonal (thresholdModes θ d) *
        ((X n G.val).submatrix (Fin.castLE (hk n)) id)ᵀ) ^ j).trace := by
      dsimp [C]
      rw [hQ, cutoff_compression_eq]
    rw [hc']
    refine (rowGram_cutoff_bound (hk n) (hm n) (X n G.val) hX d hs θ j).trans ?_
    gcongr
    have Hd : |lam * (n : ℝ) - ∑ i, thresholdModes θ d i| ≤ (Fintype.card G.val.ConnectedComponent : ℝ) :=
      by simpa [abs_sub_comm] using hdist
    linarith [abs_sub_le (m n : ℝ) (lam * n) (∑ i, thresholdModes θ d i)]
  rw [Real.norm_eq_abs, hmean, div_div, cutoffTraceMean]
  change |((∑ G, R G) / ((TwoRegularCycleCount.count n : ℝ) * n)) -
    ((∑ G, C G) / ((TwoRegularCycleCount.count n : ℝ) * n))| ≤ _
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hd]
  calc
    _ ≤ (∑ G : Graphs n, |R G - C G|) / ((TwoRegularCycleCount.count n : ℝ) * n) :=
      div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hd.le
    _ ≤ (∑ G : Graphs n, (j : ℝ) * (|(m n : ℝ) - lam * n| + (Fintype.card G.val.ConnectedComponent : ℝ))) /
        ((TwoRegularCycleCount.count n : ℝ) * n) :=
      div_le_div_of_nonneg_right (sum_le_sum fun G _ => hG G) hd.le
    _ = _ := by
      have ha : |(m n : ℝ) - lam * n| / (n : ℝ) = |(m n : ℝ) / (n : ℝ) - lam| := by
        calc
          _ = |((m n : ℝ) - lam * n) / (n : ℝ)| := by rw [abs_div, abs_of_pos hn']
          _ = _ := by rw [sub_div, mul_div_cancel_right₀ _ hn'.ne']
      simp only [meanComponentCount, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        TwoRegularCycleCount.count]
      rw [← ha]
      have hcard : (Nat.card (Graphs n) : ℝ) ≠ 0 := hnum.ne'
      field_simp [hcard]

end

end TwoRegularSpectralLimit

end


section
-- Component from ExpectedCutoff.lean
open Filter Matrix Finset OMA.S_mo_480034 TwoRegularGraphBlocks TwoRegularCycleCount TwoRegularHypergeom
open scoped Topology

namespace TwoRegularSpectralLimit

noncomputable section

local instance (n : ℕ) : Fintype (RegularGraphs (Fin n)) := by
  unfold RegularGraphs
  exact Fintype.ofFinite _

/-- Exchangeability turns a fixed row mask into a uniform mask. After summing out that mask,
each rooted walk contributes only inside its own cycle. -/
private theorem cutoffTraceMean_eq_cycleMean (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n)
    (Q : (n : ℕ) → RegularGraphs (Fin n) → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (hrelabel : ∀ n (e : Equiv.Perm (Fin n)) (G : RegularGraphs (Fin n)),
      Q n (regularEquiv e G) = (Q n G).submatrix e.symm e.symm)
    (hoff : ∀ n (G : RegularGraphs (Fin n)) (c d : G.val.ConnectedComponent), c ≠ d →
      ∀ (u : ZMod c.supp.ncard) (v : ZMod d.supp.ncard),
      Q n G (blockVertexEquiv G.property ⟨c,u⟩) (blockVertexEquiv G.property ⟨d,v⟩) = 0)
    (hon : ∀ n (G : RegularGraphs (Fin n)) (c : G.val.ConnectedComponent)
      (u v : ZMod c.supp.ncard),
      Q n G (blockVertexEquiv G.property ⟨c,u⟩) (blockVertexEquiv G.property ⟨c,v⟩) =
        discreteArcKernel lam c.supp.ncard (u-v).valMinAbs)
    (j n : ℕ) : cutoffTraceMean k hk Q (j+1) n =
      graphVertexMean n (fun G v => cycleMoment (G.val.connectedComponentMk v).supp.ncard j lam
        (uniformMaskProb n (k n))) := by
  classical
  let S := (univ : Finset (Fin (k n))).map (Fin.castLEEmb (hk n))
  have hS : S.card = k n := by simp [S]
  let T (G : RegularGraphs (Fin n)) (S : Finset (Fin n)) : ℝ := ((masked (Q n G) S) ^ (j+1)).trace
  have htr (G : RegularGraphs (Fin n)) : (((Q n G).submatrix (Fin.castLE (hk n)) (Fin.castLE (hk n))) ^ (j+1)).trace = T G S :=
    (masked_trace_eq_compressed (Q n G) (Fin.castLEEmb (hk n)) j).symm
  have hAvg := sum_fixedMask_eq_average T S (k n) hS (fun e => by
    refine ⟨regularEquiv e, fun G A => ?_⟩
    dsimp [T]
    rw [hrelabel]
    exact masked_trace_relabel _ _ _ _)
  have hWalk (G : RegularGraphs (Fin n)) :
      (∑ A ∈ (univ : Finset (Fin n)).powersetCard (k n), T G A) /
        (((univ : Finset (Fin n)).powersetCard (k n)).card : ℝ) =
      ∑ x : Fin n, ∑ w : Fin j → Fin n,
        uniformMaskProb n (k n) (visited x w x).card * walkWeight (Q n G) j x w x := by
    simp only [card_powersetCard, card_univ, Fintype.card_fin, T]
    exact uniformMaskedTrace_walks (Q n G) j
  have hRoot (G : RegularGraphs (Fin n)) (x : Fin n) :
      (∑ w : Fin j → Fin n,
        uniformMaskProb n (k n) (visited x w x).card * walkWeight (Q n G) j x w x) =
      cycleMoment (G.val.connectedComponentMk x).supp.ncard j lam (uniformMaskProb n (k n)) := by
    let E := blockVertexEquiv G.property
    obtain ⟨⟨c,u⟩, rfl⟩ := E.surjective x
    let e : ZMod c.supp.ncard ↪ Fin n := ⟨fun v => E ⟨c,v⟩, fun i l h => by
      have H := E.injective h
      cases H
      rfl⟩
    change (∑ w : Fin j → Fin n,
      uniformMaskProb n (k n) (visited (e u) w (e u)).card * walkWeight (Q n G) j (e u) w (e u)) = _
    rw [sum_component_walks e (Q n G) (uniformMaskProb n (k n)) (fun a b hb => ?_) j u]
    · have hA : (Q n G).submatrix e e = fun a b => discreteArcKernel lam c.supp.ncard (a-b).valMinAbs :=
        Matrix.ext fun a b => hon n G c a b
      rw [hA]
      have hc : G.val.connectedComponentMk (E ⟨c,u⟩) = c := connectedComponentMk_blockVertexEquiv G.property c u
      rw [hc]
      exact cyclic_rooted_walks lam _ _ _
    · obtain ⟨⟨d,v⟩, rfl⟩ := E.surjective b
      have hcd : c ≠ d := by
        rintro rfl
        exact hb ⟨v, rfl⟩
      exact hoff n G c d hcd a v
  unfold cutoffTraceMean graphVertexMean
  congr 1
  calc
    _ = ∑ G : RegularGraphs (Fin n), T G S := sum_congr rfl fun G _ => htr G
    _ = _ := hAvg
    _ = _ := by
      rw [sum_div]
      apply sum_congr rfl
      intro G _
      rw [hWalk G]
      exact sum_congr rfl fun x _ => hRoot G x

end

end TwoRegularSpectralLimit

end


section
-- Component from ReductionBody.lean
open Filter Matrix MeasureTheory OMA.S_mo_480034 TwoRegularSpectralLimit
open scoped Topology

namespace OMA.R_mo_480034_R1

private theorem floor_fraction_le (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (n : ℕ) :
    ⌊a * (n : ℝ)⌋₊ ≤ n := by
  have h := Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg n))
  exact_mod_cast h.trans (mul_le_of_le_one_left (Nat.cast_nonneg n) ha')

private theorem normalize (F : ℕ → ℝ) (d : ℕ → ℕ) (value frac : ℝ)
    (h : Tendsto (fun n : ℕ => F n / n) atTop (𝓝 value))
    (hd : Tendsto (fun n : ℕ => (d n : ℝ) / n) atTop (𝓝 frac)) (hf : frac ≠ 0) :
    Tendsto (fun n => F n / (d n : ℝ)) atTop (𝓝 (value / frac)) := by
  refine (h.div hd hf).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact div_div_div_cancel_right₀ hn' (F n) (d n : ℝ)

private theorem graph_limits (κ lam : ℝ)
    (hκ : 0 < κ) (hl : 0 < lam)
    (M : ℕ → ℝ)
    (hM : ∀ j : ℕ, 0 < j → Tendsto (fun L => bernoulliTrace κ lam L j) atTop (𝓝 (M j)))
    (k m : ℕ → ℕ) (hk : ∀ n, k n ≤ n) (hm : ∀ n, m n ≤ n)
    (hk' : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 κ))
    (hm' : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 lam))
    (X : (n : ℕ) → SimpleGraph (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hcompare : ∀ j : ℕ, 0 < j → Tendsto
      (fun n => meanTrace (hk n) (hm n) (X n) j / n - bernoulliTrace κ lam n j) atTop (𝓝 0))
    (j : ℕ) (hj : 0 < j) :
    Tendsto (fun n => meanTrace (hk n) (hm n) (X n) j / (m n : ℝ)) atTop (𝓝 (M j / lam)) ∧
    Tendsto (fun n => meanTrace (hk n) (hm n) (X n) j / (k n : ℝ)) atTop (𝓝 (M j / κ)) := by
  have hg := (hcompare j hj).add (hM j hj)
  simp only [sub_add_cancel, zero_add] at hg
  exact ⟨normalize _ _ _ _ hg hm' hl.ne', normalize _ _ _ _ hg hk' hκ.ne'⟩

/-- Existence of the unscaled moments for the Bernoulli-masked sinc kernel. -/
private def H1 : Prop := ∀ κ lam : ℝ, 0 < κ → κ < 1 → 0 < lam → lam < 1 →
  ∀ j : ℕ, 0 < j → ∃ a : ℝ, Tendsto (fun L => bernoulliTrace κ lam L j) atTop (𝓝 a)

/-- The graph and Toeplitz moments agree asymptotically under a common per-vertex scaling. -/
private def H2 : Prop := ∀ κ lam : ℝ, 0 < κ → κ < 1 → 0 < lam → lam < 1 →
  ∀ (k m : ℕ → ℕ) (hk : ∀ n, k n ≤ n) (hm : ∀ n, m n ≤ n),
  Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 κ) →
  Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 lam) →
  ∀ X : (n : ℕ) → SimpleGraph (Fin n) → Matrix (Fin n) (Fin n) ℝ,
  (∀ n G, TwoRegular G → IsOrderedEigenbasis G (X n G)) →
  ∀ j : ℕ, 0 < j → Tendsto
    (fun n => meanTrace (hk n) (hm n) (X n) j / n - bernoulliTrace κ lam n j) atTop (𝓝 0)

/-- The two moment limits suffice to recover the common probability measures and both normalizations. -/
private theorem main : H1 → H2 → type_of% @OMA.S_mo_480034.main := by
  classical
  intro h1 h2 κ lam hκ hκ' hl hl'
  have hex (j : ℕ) : ∃ a : ℝ, 0 < j →
      Tendsto (fun L => bernoulliTrace κ lam L j) atTop (𝓝 a) := by
    by_cases hj : 0 < j
    · obtain ⟨a, ha⟩ := h1 κ lam hκ hκ' hl hl' j hj
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose M hM using hex
  let k : ℕ → ℕ := fun n => ⌊κ * (n : ℝ)⌋₊
  let m : ℕ → ℕ := fun n => ⌊lam * (n : ℝ)⌋₊
  have hk : ∀ n, k n ≤ n := floor_fraction_le κ hκ.le hκ'.le
  have hm : ∀ n, m n ≤ n := floor_fraction_le lam hl.le hl'.le
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hk' : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 κ) :=
    (tendsto_nat_floor_mul_div_atTop hκ.le).comp hcast
  have hm' : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 lam) :=
    (tendsto_nat_floor_mul_div_atTop hl.le).comp hcast
  let X (n : ℕ) (G : SimpleGraph (Fin n)) := Classical.choose (exists_ordered_basis G)
  have hX : ∀ n G, TwoRegular G → IsOrderedEigenbasis G (X n G) :=
    fun _ G _ => Classical.choose_spec (exists_ordered_basis G)
  let I := Set.Icc (0 : ℝ) 1
  let : Inhabited I := ⟨⟨0, by simp [I]⟩⟩
  have hf (n : ℕ) : ∃ νcol νrow : ProbabilityMeasure I,
      3 ≤ n → 0 < k n → 0 < m n → ∀ j : ℕ, 0 < j →
      (∫ x : I, x.val ^ j ∂(νcol : Measure I)) = meanTrace (hk n) (hm n) (X n) j / (m n : ℝ) ∧
      (∫ x : I, x.val ^ j ∂(νrow : Measure I)) = meanTrace (hk n) (hm n) (X n) j / (k n : ℝ) := by
    by_cases h : 3 ≤ n ∧ 0 < k n ∧ 0 < m n
    · obtain ⟨c, r, hr⟩ := meanTrace_finite_laws h.1 (hk n) (hm n) h.2.1 h.2.2 (X n) (hX n)
      exact ⟨c, r, fun _ _ _ => hr⟩
    · exact ⟨default, default, fun h₁ h₂ h₃ => (h ⟨h₁, h₂, h₃⟩).elim⟩
  choose νcol νrow hν using hf
  have evk : ∀ᶠ n in atTop, 0 < k n := (tendsto_nat_floor_mul_atTop κ hκ).eventually (eventually_gt_atTop 0)
  have evm : ∀ᶠ n in atTop, 0 < m n := (tendsto_nat_floor_mul_atTop lam hl).eventually (eventually_gt_atTop 0)
  have hg := graph_limits κ lam hκ hl M hM k m hk hm hk' hm' X
    (h2 κ lam hκ hκ' hl hl' k m hk hm hk' hm' X hX)
  have hcol (j : ℕ) (hj : 0 < j) : Tendsto
      (fun n => ∫ x : I, x.val ^ j ∂(νcol n : Measure I)) atTop (𝓝 (M j / lam)) := by
    apply (hg j hj).1.congr'
    filter_upwards [eventually_ge_atTop 3, evk, evm] with n h₁ h₂ h₃
    exact ((hν n h₁ h₂ h₃ j hj).1).symm
  have hrow (j : ℕ) (hj : 0 < j) : Tendsto
      (fun n => ∫ x : I, x.val ^ j ∂(νrow n : Measure I)) atTop (𝓝 (M j / κ)) := by
    apply (hg j hj).2.congr'
    filter_upwards [eventually_ge_atTop 3, evk, evm] with n h₁ h₂ h₃
    exact ((hν n h₁ h₂ h₃ j hj).2).symm
  obtain ⟨c, hc, hcm⟩ := exists_moment_measure νcol _ hcol
  obtain ⟨r, hr, hrm⟩ := exists_moment_measure νrow _ hrow
  refine ⟨c, r, hc, hr, ?_, ?_⟩
  · intro j hj
    rw [hcm j hj, hrm j hj]
    exact ⟨(hM j hj).div_const _, (hM j hj).div_const _⟩
  · intro k m hk hm hk' hm' X hX j hj
    rw [hcm j hj, hrm j hj]
    exact graph_limits κ lam hκ hl M hM k m hk hm hk' hm' X
      (h2 κ lam hκ hκ' hl hl' k m hk hm hk' hm' X hX) j hj

end OMA.R_mo_480034_R1

end


section
-- Component from RootAssembly.lean
open Filter Matrix OMA.S_mo_480034 TwoRegularGraphCutoff TwoRegularSpectralLimit
open scoped Topology

namespace TwoRegularSpectralLimit

noncomputable section

private theorem bernoulli_limit_verified : OMA.R_mo_480034_R1.H1 := by
  intro κ lam hκ hκ' hl hl' j hj
  exact bernoulliTrace_exists_limit κ lam hκ.le hκ'.le hl.le hl'.le j hj

private theorem graph_limit_verified : OMA.R_mo_480034_R1.H2 := by
  classical
  intro κ lam hκ hκ' hl hl' k m hk hm hk' hm' X hX j hj
  let θ := 2 * Real.cos (Real.pi * lam)
  let Q (n : ℕ) (G : TwoRegularCycleCount.RegularGraphs (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
    let : Fintype G.val.ConnectedComponent := Fintype.ofFinite _
    cutoffKernel (G := G.val) G.property θ
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hr := ranked_cutoff_diff_tendsto k m hk hm lam θ hm' X Q (fun n G => by
    let : Fintype G.val.ConnectedComponent := Fintype.ofFinite _
    obtain ⟨d, horth, heig, hd⟩ := hX n G.val G.property
    exact ⟨d, horth, hd, cutoffKernel_eq_realBasis (G := G.val) G.property θ _ d horth heig,
      thresholdMask_rank_deviation (G := G.val) G.property hl.le hl' _ d horth heig⟩) (p+1) (Nat.succ_pos p)
  have hcut := mean_cycleMoment_tendsto k hk κ lam hκ hκ' hl hl' hk' p
  have hcut' : Tendsto (cutoffTraceMean k hk Q (p+1)) atTop (𝓝 (commonMoment κ lam p)) := by
    apply hcut.congr'
    exact Filter.Eventually.of_forall fun n => (cutoffTraceMean_eq_cycleMean k hk Q lam
      (fun n e G => by
        let : Fintype G.val.ConnectedComponent := Fintype.ofFinite _
        let : Fintype (TwoRegularCycleCount.regularEquiv e G).val.ConnectedComponent := Fintype.ofFinite _
        exact cutoffKernel_regularEquiv e G θ)
      (fun n G c d h u v => by
        let : Fintype G.val.ConnectedComponent := Fintype.ofFinite _
        exact cutoffKernel_offBlock (G := G.val) G.property θ h u v)
      (fun n G c u v => by
        let : Fintype G.val.ConnectedComponent := Fintype.ofFinite _
        exact cutoffKernel_apply_sameBlock (G := G.val) G.property hl.le hl' c u v)
      p n).symm
  have hber := bernoulliTrace_tendsto_common κ lam hκ.le hκ'.le hl.le hl'.le p
  have h := hr.add (hcut'.sub hber)
  simpa only [Pi.add_apply, Pi.sub_apply, sub_self, zero_add, sub_add_sub_cancel] using h

end

end TwoRegularSpectralLimit

/-- The positive trace moments of the two-regular graph blocks are the common sinc-kernel moments. -/
theorem OMA.solution : type_of% @OMA.S_mo_480034.main :=
  OMA.R_mo_480034_R1.main TwoRegularSpectralLimit.bernoulli_limit_verified
    TwoRegularSpectralLimit.graph_limit_verified

end
