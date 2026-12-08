import OMAReductions.R_mo_480034_R1

/-
Existence of the Bernoulli-masked sinc-kernel trace limits.
Credit: @sunidhiashtekar.
For one fixed moment, expand the trace into closed walks on the integer line.
Omitting any one increment is injective. An arithmetic–geometric mean bound
therefore gives an absolutely summable majorant, by a one-dimensional p-series.
The fraction of translations fitting in the finite interval tends to one.
-/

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
        (mem_sdiff.mp ((mem_powerset.mp ha) hxa)).2
      simp only [mem_sdiff, mem_union]
      exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, hxt h⟩⟩
    have right : (t ∪ b) \ t = b := by
      ext x
      have hxt (hxb : x ∈ b) : x ∉ t :=
        (mem_sdiff.mp ((mem_powerset.mp hb) hxb)).2
      simp only [mem_sdiff, mem_union]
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

end TwoRegularSpectralLimit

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
  classical
  let f (L : ℕ) (w : Fin r → ℤ) : ℝ :=
    if w ∈ relativeBox L r then fitFraction L w * momentTerm κ lam w else 0
  have hsum := summable_momentTerm κ lam hκ hκ' hl hl' r (Nat.pos_of_ne_zero hr)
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
  refine ⟨∑' w, momentTerm κ lam w, (tendsto_tsum_of_dominated_convergence hsum hpoint
    (Filter.Eventually.of_forall hdom)).congr' ?_⟩
  filter_upwards [] with L
  rw [bernoulliTrace_relative]
  have ht : (∑' w, f L w) = ∑ w ∈ relativeBox L r, f L w :=
    tsum_eq_sum fun w h => if_neg h
  rw [ht]
  simp only [f, fitFraction, div_mul_eq_mul_div]
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun w hw => if_pos hw

end TwoRegularSpectralLimit

/-- The Bernoulli trace limit from the closed-walk expansion. -/
theorem OMA.solution : OMA.R_mo_480034_R1.H1 := by
  intro κ lam hκ hκ' hlam hlam' j hj
  exact TwoRegularSpectralLimit.bernoulliTrace_exists_limit κ lam hκ.le hκ'.le hlam.le hlam'.le j hj
