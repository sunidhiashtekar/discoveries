import OMAReductions.R_oeis_a085807_R2_H1_R1
import Mathlib

-- Credit: @sunidhiashtekar
/-! Terminal distance bands in Spezia’s minimum-permanent conjecture. Inserting a row and column into a matching bounds changes to its permanent. Coupling adjacent diagonals and an endpoint exchange give the registered monotonicity at all orders. -/


namespace ToeplitzCofactors
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

def weight (A : I → I → ℝ) (σ : Equiv.Perm I) : ℝ := ∏ i, A i (σ i)

noncomputable def cofactor (A : I → I → ℝ) (r s : I) : ℝ :=
  ∑ σ : Equiv.Perm I, if σ r = s then ∏ i ∈ univ.erase r, A i (σ i) else 0

private def switchRows (r k : I) : Equiv.Perm (Equiv.Perm I) where
  toFun σ := (Equiv.swap r k).trans σ
  invFun σ := (Equiv.swap r k).trans σ
  left_inv σ := by ext i; simp
  right_inv σ := by ext i; simp

/-- Splitting off the two reassigned edges leaves all other factors unchanged. -/
theorem insert_weight (A : I → I → ℝ) (σ : Equiv.Perm I) {r k : I} (hk : k ≠ r) :
    weight A ((Equiv.swap r k).trans σ) =
      A r (σ k) * A k (σ r) * ∏ i ∈ (univ.erase r).erase k, A i (σ i) := by
  classical
  unfold weight
  rw [← mul_prod_erase univ _ (mem_univ r),
      ← mul_prod_erase (univ.erase r) _ (mem_erase.mpr ⟨hk,mem_univ _⟩)]
  simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, mul_assoc]
  congr 2
  apply prod_congr rfl
  intro i hi
  obtain ⟨hik, hir, _⟩ := mem_erase.mp hi |>.imp_right mem_erase.mp
  rw [Equiv.swap_apply_of_ne_of_ne hir hik]

/-- Every permutation not using the distinguished edge is obtained exactly once
by inserting the distinguished endpoints into a permutation containing that edge. -/
theorem sum_switch (r s : I) (W : Equiv.Perm I → ℝ) :
    (∑ σ : Equiv.Perm I, if σ r = s then
      ∑ k ∈ univ.erase r, W ((Equiv.swap r k).trans σ) else 0) =
    ∑ σ : Equiv.Perm I, if σ r ≠ s then W σ else 0 := by
  classical
  have distribute (σ : Equiv.Perm I) :
      (if σ r = s then ∑ k ∈ univ.erase r, W ((Equiv.swap r k).trans σ) else 0) =
      ∑ k ∈ univ.erase r, if σ r = s then W ((Equiv.swap r k).trans σ) else 0 := by
    by_cases h : σ r = s <;> simp [h]
  simp_rw [distribute]
  rw [Finset.sum_comm]
  have each (k : I) :
      (∑ σ : Equiv.Perm I, if σ r = s then W ((Equiv.swap r k).trans σ) else 0) =
      ∑ τ : Equiv.Perm I, if τ k = s then W τ else 0 := by
    simpa [switchRows] using
      Equiv.sum_comp (switchRows r k) (fun τ : Equiv.Perm I => if τ k = s then W τ else 0)
  simp_rw [each]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro σ _
  simp_rw [show ∀ k : I, σ k = s ↔ k = σ.symm s from fun _ => σ.eq_symm_apply.symm]
  simp only [Finset.sum_ite_eq', Finset.mem_erase, Finset.mem_univ, and_true]
  by_cases h : r = σ.symm s
  · simp [h]
  · have hh : σ r ≠ s := fun h0 => h (σ.eq_symm_apply.mpr h0)
    simp [Ne.symm h, hh]

theorem cofactor_bound (A : I → I → ℝ) (r s : I) (L : ℝ)
    (nonneg : ∀ i j, 0 ≤ A i j)
    (ins : ∀ σ : Equiv.Perm I, σ r = s →
      L * (∏ i ∈ univ.erase r, A i (σ i)) ≤
        ∑ k ∈ univ.erase r, weight A ((Equiv.swap r k).trans σ)) :
    L * cofactor A r s ≤ ∑ σ : Equiv.Perm I, weight A σ := by
  classical
  unfold cofactor
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ σ : Equiv.Perm I, if σ r = s then
          ∑ k ∈ univ.erase r, weight A ((Equiv.swap r k).trans σ) else 0 := by
        apply sum_le_sum
        intro σ _
        split_ifs with h
        · exact ins σ h
        · simp
    _ = _ := sum_switch r s (weight A)
    _ ≤ _ := by
      apply sum_le_sum
      intro σ _
      split_ifs
      · rfl
      · exact prod_nonneg fun _ _ => nonneg _ _

/-- A positive fraction of well-separated insertion sites uniformly controls
a cofactor. Each condition is on entries of the matrix before insertion. -/
theorem separated_cofactor_bound (A : I → I → ℝ) (r s : I) (n : ℝ)
    (hn : 0 ≤ n) (ha : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, A i j ≤ n)
    (many : ∀ σ : Equiv.Perm I, σ r = s →
      ∃ G : Finset I, G ⊆ univ.erase r ∧ n ≤ 4*(G.card:ℝ) ∧
        ∀ k ∈ G, n/6 ≤ A r (σ k) ∧ n/6 ≤ A k s) :
    (n^2/144) * cofactor A r s ≤ ∑ σ : Equiv.Perm I, weight A σ := by
  classical
  apply cofactor_bound A r s _ ha
  intro σ hσ
  obtain ⟨G, hG, hcard, hvals⟩ := many σ hσ
  let L := ∏ i ∈ univ.erase r, A i (σ i)
  have hL : 0 ≤ L := prod_nonneg fun _ _ => ha _ _
  calc
    _ ≤ (G.card:ℝ) * (n/36 * L) := by
      change n^2/144 * L ≤ _
      have hh := mul_le_mul_of_nonneg_right hcard hn
      nlinarith [mul_le_mul_of_nonneg_right hh hL]
    _ = ∑ k ∈ G, n/36 * L := by simp
    _ ≤ ∑ k ∈ G, weight A ((Equiv.swap r k).trans σ) := by
      apply sum_le_sum
      intro k hk
      have hkr := hG hk
      obtain ⟨v,w⟩ := hvals k hk
      have hpair := mul_le_mul v w (by positivity) (ha _ _)
      have he : n/36 * A k (σ k) ≤ A r (σ k) * A k (σ r) := by
        rw [hσ]
        nlinarith [mul_le_mul_of_nonneg_left (hb k (σ k)) hn]
      dsimp [L]
      rw [← mul_prod_erase (univ.erase r) _ hkr, insert_weight A σ (mem_erase.mp hkr).1,
          ← mul_assoc]
      exact mul_le_mul_of_nonneg_right he (prod_nonneg fun _ _ => ha _ _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hG fun _ _ _ => prod_nonneg fun _ _ => ha _ _

omit [DecidableEq I] in
/-- At most twice the radius plus one embedded coordinates lie in the
integer neighborhood of a given coordinate. -/
theorem close_card (x : I ↪ ℕ) (c rad : ℕ) :
    (univ.filter fun k => Nat.dist (x k) c ≤ rad).card ≤ 2*rad+1 := by
  classical
  let S := univ.filter fun k => Nat.dist (x k) c ≤ rad
  have incl : S.image x ⊆ Icc (c-rad) (c+rad) := by
    intro y hy
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    have hd : Nat.dist (x k) c ≤ rad := (mem_filter.mp hk).2
    simp only [Nat.dist] at hd
    apply mem_Icc.mpr
    omega
  have hh := card_le_card incl
  rw [card_image_of_injective S x.injective, Nat.card_Icc] at hh
  change S.card ≤ _
  omega

theorem many_far (x y : I ↪ ℕ) (r : I) (c d n : ℕ) (hn : 48 ≤ n)
    (hi : Fintype.card I = n-1) :
    ∃ G : Finset I, G ⊆ univ.erase r ∧ n ≤ 4*G.card ∧
      ∀ k ∈ G, n ≤ 6*Nat.dist (x k) c ∧ n ≤ 6*Nat.dist (y k) d := by
  classical
  let X := univ.filter fun k => Nat.dist (x k) c ≤ n/6
  let Y := univ.filter fun k => Nat.dist (y k) d ≤ n/6
  let U := (univ : Finset I).erase r
  refine ⟨U \ (X ∪ Y), sdiff_subset, ?_, ?_⟩
  · have hx : X.card ≤ 2*(n/6)+1 := close_card x c _
    have hy : Y.card ≤ 2*(n/6)+1 := close_card y d _
    have hu : U.card = (n-1)-1 := by simp [U,hi]
    have := card_union_le X Y
    have hdiff := card_le_card_sdiff_add_card (s := U) (t := X ∪ Y)
    omega
  · intro k hk
    have h := (mem_sdiff.mp hk).2
    simp only [X, Y, mem_union, mem_filter, mem_univ, true_and, not_or] at h
    omega

/-- Matrix obtained from the original distance array by omitting one row and
one column (in arbitrary order). Every cofactor satisfies the insertion bound. -/
theorem distance_cofactor_bound (x y : I ↪ ℕ) (r s : I) (n : ℕ)
    (hn : 48 ≤ n) (hi : Fintype.card I = n-1)
    (hx : ∀ i, x i < n) (hy : ∀ j, y j < n) :
    let A := fun i j => (Nat.dist (x i) (y j) : ℝ)
    ((n:ℝ)^2/144) * cofactor A r s ≤ ∑ σ : Equiv.Perm I, weight A σ := by
  dsimp only
  apply separated_cofactor_bound _ r s n (Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _)
  · intro i j
    have h := hx i
    have h' := hy j
    exact_mod_cast (show Nat.dist (x i) (y j) ≤ n by simp [Nat.dist]; omega)
  · intro σ _
    obtain ⟨G, hG, hg, hfar⟩ := many_far x (σ.toEmbedding.trans y) r (y s) (x r) n hn hi
    refine ⟨G,hG,by exact_mod_cast hg,?_⟩
    intro k hk
    obtain ⟨a,b⟩ := hfar k hk
    change n ≤ 6*Nat.dist (y (σ k)) (x r) at b
    rw [Nat.dist_comm] at b
    constructor
    · apply (div_le_iff₀ (by norm_num : (0:ℝ)<6)).mpr
      rw [mul_comm]
      exact_mod_cast b
    · apply (div_le_iff₀ (by norm_num : (0:ℝ)<6)).mpr
      rw [mul_comm]
      exact_mod_cast a

theorem one_column_bound (A B : I → I → ℝ) (s : I)
    (ha : ∀ i j, 0 ≤ A i j) (hfix : ∀ i j, j ≠ s → B i j = A i j)
    (hcol : ∀ r, B r s ≤ A r s + 1) :
    (∑ σ : Equiv.Perm I, weight B σ) ≤
      (∑ σ : Equiv.Perm I, weight A σ) + ∑ r : I, cofactor A r s := by
  classical
  have point (σ : Equiv.Perm I) :
      weight B σ ≤ weight A σ + ∏ i ∈ univ.erase (σ.symm s), A i (σ i) := by
    let r := σ.symm s
    have hr : σ r = s := σ.apply_symm_apply _
    have hprod : (∏ i ∈ univ.erase r, B i (σ i)) = ∏ i ∈ univ.erase r, A i (σ i) := by
      apply prod_congr rfl
      intro i hi
      apply hfix
      exact fun v => (mem_erase.mp hi).1 (σ.injective (v.trans hr.symm))
    unfold weight
    rw [← mul_prod_erase univ _ (mem_univ r), hprod]
    conv_rhs => lhs; rw [← mul_prod_erase univ _ (mem_univ r)]
    rw [hr]
    have bound := mul_le_mul_of_nonneg_right (hcol r) (prod_nonneg
      (s := univ.erase r) (f := fun i => A i (σ i)) (fun i _ => ha i _))
    simpa [add_mul, r] using bound
  refine (sum_le_sum (fun σ _ => point σ)).trans_eq ?_
  rw [sum_add_distrib]
  congr 1
  simp only [cofactor]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  simp_rw [show ∀ k : I, σ k = s ↔ k = σ.symm s from fun _ => σ.eq_symm_apply.symm]
  simp

theorem neighboring_minor_bound (x y : I ↪ ℕ) (s : I) (n : ℕ) (B : I → I → ℝ)
    (hn : 48 ≤ n) (hi : Fintype.card I = n-1)
    (hx : ∀ i, x i < n) (hy : ∀ j, y j < n)
    (hfix : ∀ i j, j ≠ s → B i j = (Nat.dist (x i) (y j) : ℝ))
    (hcol : ∀ r, B r s ≤ (Nat.dist (x r) (y s) : ℝ) + 1) :
    let A := fun i j => (Nat.dist (x i) (y j) : ℝ)
    (∑ σ : Equiv.Perm I, weight B σ) ≤ (1+144/(n:ℝ)) * ∑ σ : Equiv.Perm I, weight A σ := by
  let A := fun i j => (Nat.dist (x i) (y j) : ℝ)
  let V := ∑ σ : Equiv.Perm I, weight A σ
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hv : 0 ≤ V := sum_nonneg fun σ _ => prod_nonneg fun _ _ => Nat.cast_nonneg _
  have bound (r : I) : cofactor A r s ≤ 144*V/(n:ℝ)^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    have h : (n:ℝ)^2/144 * cofactor A r s ≤ V := distance_cofactor_bound x y r s n hn hi hx hy
    linarith
  calc
    _ ≤ V + ∑ r : I, cofactor A r s :=
      one_column_bound A B s (fun _ _ => Nat.cast_nonneg _) hfix hcol
    _ ≤ V + ∑ _r : I, 144*V/(n:ℝ)^2 := add_le_add le_rfl (sum_le_sum fun r _ => bound r)
    _ ≤ (1+144/(n:ℝ))*V := by
      simp only [sum_const,card_univ,nsmul_eq_mul]
      have hcard : (Fintype.card I:ℝ) ≤ n := by exact_mod_cast (show Fintype.card I ≤ n by omega)
      calc
        _ ≤ V + (n:ℝ)*(144*V/(n:ℝ)^2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard (show 0 ≤ 144*V/(n:ℝ)^2 by positivity))
        _ = _ := by field_simp

end ToeplitzCofactors

namespace ToeplitzCofactors
open Finset

variable {m : ℕ}

/-- Insert the row at r, with image s. The other coordinates keep their order. -/
def insertPerm (r s : Fin (m+1)) (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m+1)) :=
  ((finSuccEquiv' r).trans τ.optionCongr).trans (finSuccEquiv' s).symm

@[simp] theorem insertPerm_at (r s : Fin (m+1)) (τ : Equiv.Perm (Fin m)) :
    insertPerm r s τ r = s := by simp [insertPerm]

@[simp] theorem insertPerm_off (r s : Fin (m+1)) (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    insertPerm r s τ (r.succAbove i) = s.succAbove (τ i) := by simp [insertPerm]

/-- Partition permutations by the image of an arbitrary row. -/
noncomputable def insertEquiv (r : Fin (m+1)) :
    Fin (m+1) × Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin (m+1)) :=
  Equiv.ofBijective (fun x => insertPerm r x.1 x.2) (by
    constructor
    · rintro ⟨s,τ⟩ ⟨t,υ⟩ h
      obtain rfl : s = t := by simpa using DFunLike.congr_fun h r
      congr 1
      apply Equiv.ext
      intro i
      apply Fin.succAbove_right_injective (p := s)
      simpa using DFunLike.congr_fun h (r.succAbove i)
    · intro σ
      let e := ((finSuccEquiv' r).symm.trans σ).trans (finSuccEquiv' (σ r))
      have he : e none = none := by simp [e]
      have hm : (Equiv.removeNone e).optionCongr = e := by simp [he, ← Equiv.Perm.one_def]
      refine ⟨⟨σ r, Equiv.removeNone e⟩, ?_⟩
      apply Equiv.ext
      intro i
      simp [insertPerm, hm, e])

@[simp] theorem insertEquiv_apply (r s : Fin (m+1)) (τ : Equiv.Perm (Fin m)) :
    insertEquiv r (s,τ) = insertPerm r s τ := rfl

noncomputable def minorPerm (A : Fin (m+1) → Fin (m+1) → ℝ) (r s : Fin (m+1)) : ℝ :=
  ∑ τ : Equiv.Perm (Fin m), weight (fun i j => A (r.succAbove i) (s.succAbove j)) τ

theorem fiber_weight (A : Fin (m+1) → Fin (m+1) → ℝ) (r s : Fin (m+1)) :
    (∑ σ : Equiv.Perm (Fin (m+1)), if σ r = s then weight A σ else 0) =
      A r s * minorPerm A r s := by
  classical
  rw [← Equiv.sum_comp (insertEquiv r), Fintype.sum_prod_type]
  simp only [insertEquiv_apply,insertPerm_at]
  rw [sum_eq_single s (fun t _ ht => by simp [ht]) (by simp)]
  simp only [if_true]
  rw [minorPerm, Finset.mul_sum]
  apply sum_congr rfl
  intro τ _
  unfold weight
  rw [Fin.prod_univ_succAbove _ r]
  simp

noncomputable def distA {n : ℕ} (i j : Fin n) : ℝ := Nat.dist i.val j.val

noncomputable def distMinor (r s : Fin (m+1)) := minorPerm distA r s

def omitLabel (r : Fin (m+1)) : Fin m ↪ ℕ :=
  r.succAboveEmb.trans Fin.valEmbedding

@[simp] theorem omit_val (r : Fin (m+1)) (i : Fin m) : omitLabel r i = (r.succAbove i).val := rfl

theorem adjacent_label (j k : Fin m) (hk : k ≠ j) :
    j.castSucc.succAbove k = j.succ.succAbove k := by
  rcases lt_or_gt_of_ne hk with h|h
  · rw [Fin.succAbove_of_castSucc_lt, Fin.succAbove_of_castSucc_lt] <;> (simp_all only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; try omega)
  · rw [Fin.succAbove_of_le_castSucc, Fin.succAbove_of_le_castSucc] <;> simp_all only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] <;> omega

theorem at_label (j : Fin m) :
    j.castSucc.succAbove j = j.succ ∧ j.succ.succAbove j = j.castSucc := by
  constructor
  · apply Fin.succAbove_of_le_castSucc; exact le_rfl
  · apply Fin.succAbove_of_castSucc_lt; exact Fin.castSucc_lt_succ

/-- Moving the omitted column by one, in either direction. -/
theorem distMinor_adj_col (r : Fin (m+1)) (s t : Fin (m+1))
    (hst : Nat.dist s.val t.val = 1) (hm : 48 ≤ m+1) :
    distMinor r t ≤ (1+144/(m+1:ℝ))*distMinor r s := by
  suffices ∃ k : Fin m, (s = k.castSucc ∧ t = k.succ) ∨
      (s = k.succ ∧ t = k.castSucc) by
    obtain ⟨k,hk⟩ := this
    have b := neighboring_minor_bound (omitLabel r) (omitLabel s) k (m+1)
      (fun i j => distA (r.succAbove i) (t.succAbove j)) hm (by simp)
      (fun i => (r.succAbove i).isLt) (fun i => (s.succAbove i).isLt)
    unfold distMinor minorPerm
    simp only [Nat.cast_add, Nat.cast_one] at b
    apply b
    · intro i j hj
      rcases hk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [distA,omit_val,adjacent_label k j hj]
    · intro i
      rcases hk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        simp only [distA,omit_val,(at_label k).1,(at_label k).2] <;>
        norm_cast <;> simp only [Fin.val_castSucc,Fin.val_succ,Nat.dist] <;> omega
  simp only [Nat.dist] at hst
  by_cases h : s.val < t.val
  · use ⟨s.val,by omega⟩
    exact Or.inl ⟨by ext; rfl, by ext; simp; omega⟩
  · use ⟨t.val,by omega⟩
    exact Or.inr ⟨by ext; simp; omega, by ext; rfl⟩

theorem perm_transpose {I : Type*} [Fintype I] [DecidableEq I] (A : I → I → ℝ) :
    (∑ σ : Equiv.Perm I, weight (fun i j => A j i) σ) = ∑ σ : Equiv.Perm I, weight A σ := by
  classical
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm I)) (weight A)]
  apply sum_congr rfl
  intro σ _
  simpa [weight] using (Equiv.prod_comp σ (fun j => A j (σ.symm j)))

theorem distMinor_symm (r s : Fin (m+1)) : distMinor r s = distMinor s r := by
  unfold distMinor minorPerm
  rw [← perm_transpose (fun i j => distA (s.succAbove i) (r.succAbove j))]
  simp [distA,Nat.dist_comm]

theorem distMinor_adj_row (s r t : Fin (m+1)) (hrt : Nat.dist r.val t.val = 1)
    (hm : 48 ≤ m+1) : distMinor t s ≤ (1+144/(m+1:ℝ))*distMinor r s := by
  rw [distMinor_symm t s, distMinor_symm r s]
  exact distMinor_adj_col s r t hrt hm

/-- The registered score is definitionally equal to this expression after
rewriting the absolute integer difference as natural distance. -/
noncomputable def bandScore {n : ℕ} (d : ℕ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
    if Nat.dist i.val (σ i).val = d then weight distA σ else 0

theorem bandScore_minor (d : ℕ) : bandScore (n := m+1) d =
    ∑ i : Fin (m+1), ∑ j : Fin (m+1),
      if Nat.dist i.val j.val = d then (d:ℝ) * distMinor i j else 0 := by
  classical
  unfold bandScore
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have h (j : Fin (m+1)) :
      (if Nat.dist i.val j.val = d then (d:ℝ) * distMinor i j else 0) =
      ∑ σ : Equiv.Perm (Fin (m+1)), if σ i = j ∧ Nat.dist i.val j.val = d
        then weight distA σ else 0 := by
    by_cases hd : Nat.dist i.val j.val = d
    · simp only [hd,if_true,and_true]
      rw [fiber_weight]
      simp [distA,hd,distMinor]
    · simp [hd]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [sum_eq_single (σ i) (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp

/-- Natural-number indexing makes adjacent diagonals comparable across lengths.
All uses of these indices in the diagonal sums are strictly below the order. -/
noncomputable def entry (m i j : ℕ) : ℝ := distMinor (Fin.ofNat (m+1) i) (Fin.ofNat (m+1) j)

noncomputable def diagTotal (m d : ℕ) := ∑ i ∈ range (m+1-d), entry m i (i+d)

private theorem upper_sum (n d : ℕ) (w : ℕ → ℕ → ℝ) :
    (∑ i ∈ range n, ∑ j ∈ range n, if j = i+d then w i j else 0) =
      ∑ i ∈ range (n-d), w i (i+d) := by
  simp only [sum_ite_eq', mem_range]
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  omega

theorem bandScore_diagonal (d : ℕ) (hd : 0 < d) :
    bandScore (n := m+1) d = 2*d*diagTotal m d := by
  classical
  rw [bandScore_minor]
  let w := fun i j => (d:ℝ)*entry m i j
  let a := fun i j : ℕ => if j = i+d then w i j else 0
  have split (i j : Fin (m+1)) :
      (if Nat.dist i.val j.val = d then (d:ℝ)*distMinor i j else 0) =
      a i.val j.val + a j.val i.val := by
    have val (i : Fin (m+1)) : Fin.ofNat (m+1) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simp only [a,w,entry,val]
    rw [distMinor_symm j i]
    by_cases h : j.val = i.val+d
    · have h' : i.val ≠ j.val+d := by omega
      rw [if_pos (show Nat.dist i.val j.val = d by simp only [Nat.dist]; omega),if_pos h,if_neg h',add_zero]
    · by_cases h' : i.val = j.val+d
      · rw [if_pos (show Nat.dist i.val j.val = d by simp only [Nat.dist]; omega),if_neg h,if_pos h',zero_add]
      · simp [h,h',show Nat.dist i.val j.val ≠ d by simp only [Nat.dist]; omega]
  simp_rw [split,sum_add_distrib]
  have eq := Finset.sum_comm (s := (univ : Finset (Fin (m+1)))) (t := univ)
    (f := fun i j : Fin (m+1) => a j.val i.val)
  rw [eq]
  have convert : (∑ i : Fin (m+1), ∑ j : Fin (m+1), a i.val j.val) =
      ∑ i ∈ range (m+1-d), w i (i+d) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (m+1), a i j.val)]
    have inner (i : ℕ) : (∑ j : Fin (m+1), a i j.val) = ∑ j ∈ range (m+1), a i j :=
      Fin.sum_univ_eq_sum_range (a i) _
    simp_rw [inner]
    exact upper_sum _ _ _
  rw [convert]
  simp only [w, ← mul_sum,diagTotal]
  ring

/-- The two weights allocated to each interior index add to k. The endpoint
indices receive the same total from their single neighboring index. -/
private theorem transport_identity (k : ℕ) (a : ℕ → ℝ) :
    (∑ i ∈ range k, (((k:ℝ)-i)*a i + (i+1:ℝ)*a (i+1))) =
      k * ∑ i ∈ range (k+1), a i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    push_cast
    have step (i : ℕ) : (k+1-(i:ℝ))*a i + ((i:ℝ)+1)*a (i+1) =
        ((k-i:ℝ)*a i + (i+1:ℝ)*a (i+1)) + a i := by ring
    simp_rw [step]
    rw [sum_add_distrib, ih, sum_range_succ (n := k+1)]
    rw [sum_range_succ (n := k)]
    ring

theorem transport_bound (k : ℕ) (a b : ℕ → ℝ) (c : ℝ)
    (left : ∀ i < k, b i ≤ c * a i) (right : ∀ i < k, b i ≤ c * a (i+1)) :
    ((k:ℝ)+1) * (∑ i ∈ range k, b i) ≤ c*k*∑ i ∈ range (k+1), a i := by
  rw [mul_assoc, ← transport_identity, mul_sum, mul_sum]
  apply sum_le_sum
  intro i hi
  have h := mem_range.mp hi
  have h' : (i:ℝ) ≤ k := by exact_mod_cast h.le
  have l := mul_le_mul_of_nonneg_left (left i h) (sub_nonneg.mpr h')
  have r := mul_le_mul_of_nonneg_left (right i h) (show 0 ≤ (i:ℝ)+1 by positivity)
  linarith

private theorem entry_nonneg (m i j : ℕ) : 0 ≤ entry m i j :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => Nat.cast_nonneg _

theorem diagTransport {d k : ℕ} (hk : d+1+k = m+1) (hm : 48 ≤ m+1) :
    ((k:ℝ)+1)*diagTotal m (d+1) ≤
      (1+144/(m+1:ℝ))*k*diagTotal m d := by
  unfold diagTotal
  rw [show m+1-(d+1) = k by omega, show m+1-d = k+1 by omega]
  apply transport_bound
  · intro i hi
    apply distMinor_adj_col _ _ _ _ hm
    simp [Nat.mod_eq_of_lt (show i+d < m+1 by omega),
      Nat.mod_eq_of_lt (show i+(d+1) < m+1 by omega),Nat.dist]
    omega
  · intro i hi
    rw [show i+(d+1) = (i+1)+d by omega]
    apply distMinor_adj_row _ _ _ _ hm
    simp [Nat.mod_eq_of_lt (show i < m+1 by omega),
      Nat.mod_eq_of_lt (show i+1 < m+1 by omega),Nat.dist]

private theorem terminal_coeff {n d k : ℝ} (hn : 48 ≤ n) (hd : n ≤ 2*d)
    (hk : 0 ≤ k) (hkn : 152*k ≤ n) :
    (d+1)*(1+144/n)*k ≤ d*(k+1) := by
  have hn' : 0 < n := by linarith
  have hd' : 0 ≤ d := by linarith
  have h : (d+1)*(1+144/n) ≤ d*(1+152/n) := by
    apply (le_of_mul_le_mul_right _ hn')
    field_simp
    nlinarith
  have hk' : (1+152/n)*k ≤ k+1 := by
    apply (le_of_mul_le_mul_right _ hn')
    field_simp
    linarith
  calc
    _ ≤ d*(1+152/n)*k := mul_le_mul_of_nonneg_right h hk
    _ = d*((1+152/n)*k) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hk' hd'

theorem bandScore_adjacent_large {d k : ℕ} (hk : d+1+k = m+1) (hm : 48 ≤ m+1)
    (hd : m+1 ≤ 2*d) (hkn : 152*k ≤ m+1) :
    bandScore (n := m+1) (d+1) ≤ bandScore (n := m+1) d := by
  have dp : 0 < d := by omega
  rw [bandScore_diagonal _ (by omega),bandScore_diagonal _ dp]
  have h := diagTransport hk hm
  have hc := terminal_coeff (n := (m:ℝ)+1) (d := d) (k := k) (by exact_mod_cast hm)
    (by exact_mod_cast hd) (Nat.cast_nonneg _) (by exact_mod_cast hkn)
  have hpos : 0 ≤ diagTotal m d := sum_nonneg fun _ _ => entry_nonneg _ _ _
  apply (le_of_mul_le_mul_right _ (show (0:ℝ)<k+1 by positivity))
  push_cast
  calc
    _ = 2*((d:ℝ)+1)*(((k:ℝ)+1)*diagTotal m (d+1)) := by ring
    _ ≤ 2*((d:ℝ)+1)*((1+144/(m+1:ℝ))*k*diagTotal m d) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = 2*(((d:ℝ)+1)*(1+144/(m+1:ℝ))*k)*diagTotal m d := by ring
    _ ≤ 2*((d:ℝ)*(k+1))*diagTotal m d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) hpos
    _ = _ := by ring

end ToeplitzCofactors

namespace ToeplitzCofactors
open Finset
variable {p : ℕ}

private theorem expand_col (A : Fin (p+1) → Fin (p+1) → ℝ) (s : Fin (p+1)) :
    (∑ σ : Equiv.Perm (Fin (p+1)), weight A σ) = ∑ i, A i s * minorPerm A i s := by
  classical
  simp_rw [← fiber_weight]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  simp_rw [show ∀ i, σ i = s ↔ i = σ.symm s from fun _ => σ.eq_symm_apply.symm]
  simp

private theorem dist_rev {n : ℕ} (i j : Fin n) : distA i.rev j.rev = distA i j := by
  simp only [distA,Nat.cast_inj,Nat.dist,Fin.val_rev]
  have := i.isLt
  have := j.isLt
  omega

theorem minor_rev (r s : Fin (p+1)) : distMinor r.rev s.rev = distMinor r s := by
  classical
  unfold distMinor minorPerm
  rw [← Equiv.sum_comp (Fin.revPerm.permCongr) (weight _)]
  apply sum_congr rfl
  intro σ _
  unfold weight
  rw [← Equiv.prod_comp Fin.revPerm (fun i => distA (r.succAbove i)
    (s.succAbove (σ i)))]
  simp [Fin.succAbove_rev_left,dist_rev]

/-- When the first row is missing, moving the deleted last column to the
penultimate position increases the minor permanent. -/
theorem corner_minor (p : ℕ) :
    distMinor (0 : Fin (p+3)) (Fin.last (p+2)) ≤
      distMinor 0 (Fin.last (p+1)).castSucc := by
  classical
  let l := Fin.last (p+1)
  let e := (Fin.last p).castSucc
  let A (i j : Fin (p+2)) := (Nat.dist (i.val+1) j.val : ℝ)
  let B (i j : Fin (p+2)) := (Nat.dist (i.val+1) (l.castSucc.succAbove j).val : ℝ)
  have bcol (i : Fin (p+2)) : B i l = (Nat.dist (i.val+1) (p+2) : ℝ) := by
    simp [B,(at_label l).1,l]
  have other (i j : Fin (p+2)) (hj : j ≠ l) : B i j = A i j := by
    have h : j.castSucc < l.castSucc := by
      have jj := j.isLt
      have ne : j.val ≠ p+1 := fun v => hj (Fin.ext v)
      change j.val < p+1
      omega
    simp [B,A,Fin.succAbove_of_castSucc_lt _ _ h]
  have cof (i : Fin (p+2)) : minorPerm B i l = minorPerm A i l := by
    unfold minorPerm weight
    simp_rw [other _ _ (Fin.succAbove_ne _ _)]
  have cmp : minorPerm A l l ≤ minorPerm A e l := by
    apply sum_le_sum
    intro σ _
    apply prod_le_prod
    · intro i _
      exact Nat.cast_nonneg _
    · intro i _
      by_cases hi : i = Fin.last p
      · subst i
        have a := at_label (Fin.last p)
        change A ((Fin.last p).succ.succAbove (Fin.last p)) (l.succAbove _) ≤
          A ((Fin.last p).castSucc.succAbove (Fin.last p)) (l.succAbove _)
        rw [a.1,a.2]
        simp only [A, l, Fin.succAbove_last, Fin.val_castSucc,Fin.val_succ,Fin.val_last,Nat.cast_le,Nat.dist]
        have := (σ (Fin.last p)).isLt
        omega
      · have eq := adjacent_label (Fin.last p) i hi
        change A ((Fin.last p).succ.succAbove i) _ ≤ A ((Fin.last p).castSucc.succAbove i) _
        rw [eq]
  change (∑ σ : Equiv.Perm (Fin (p+2)), weight (fun i j =>
    distA ((0 : Fin (p+3)).succAbove i) ((Fin.last (p+2)).succAbove j)) σ) ≤ _
  simp only [Fin.succAbove_zero,Fin.succAbove_last]
  change (∑ σ : Equiv.Perm (Fin (p+2)), weight A σ) ≤ ∑ σ : Equiv.Perm (Fin (p+2)), weight B σ
  rw [expand_col A l,expand_col B l,← Equiv.sum_comp (Equiv.swap e l) (fun i => B i l * minorPerm B i l)]
  apply sum_le_sum
  intro i _
  by_cases he : i = e
  · subst i
    rw [Equiv.swap_apply_left,bcol,cof]
    simp [A,e,l,Nat.dist]
  by_cases hl : i = l
  · subst i
    rw [Equiv.swap_apply_right,bcol,cof]
    simpa [A,l,e,Nat.dist] using cmp
  rw [Equiv.swap_apply_of_ne_of_ne he hl,cof,bcol]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => prod_nonneg fun _ _ => Nat.cast_nonneg _)
  have hi : i.val ≠ p+1 := fun v => hl (Fin.ext v)
  have := i.isLt
  simp only [A,l,Fin.val_last,Nat.cast_le,Nat.dist]
  omega

theorem bandScore_last_two (p : ℕ) :
    bandScore (n := p+3) (p+2) ≤ bandScore (n := p+3) (p+1) := by
  rw [bandScore_diagonal _ (by omega),bandScore_diagonal _ (by omega)]
  simp only [diagTotal,show p+2+1-(p+2) = 1 by omega,show p+2+1-(p+1) = 2 by omega,
    sum_range_succ,sum_range_zero,zero_add]
  let r : Fin (p+3) := 0
  let s := (Fin.last (p+1)).castSucc
  have h₁ : entry (p+2) 0 (p+2) ≤ entry (p+2) 0 (p+1) := by
    unfold entry
    convert corner_minor p using 3 <;> apply Fin.ext <;>
      simp [Fin.ofNat,Fin.last,Fin.castSucc]
  have h₂ : entry (p+2) 1 (1+(p+1)) = entry (p+2) 0 (p+1) := by
    have h' := (distMinor_symm s.rev r.rev).trans (minor_rev r s)
    unfold entry
    convert h' using 3 <;> apply Fin.ext <;>
      (simp [r,s,Fin.ofNat,Fin.val_rev,Fin.last,Fin.castSucc,Nat.mod_eq_of_lt (show 1<p+3 by omega),Nat.mod_eq_of_lt (show 1+(p+1)<p+3 by omega)]; try omega)
  have hn : 0 ≤ entry (p+2) 0 (p+1) := sum_nonneg fun _ _ => prod_nonneg fun _ _ => Nat.cast_nonneg _
  rw [h₂]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*((p:ℝ)+2) by positivity),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) p) hn]

theorem bandScore_terminal_step {n d : ℕ} (hn : 6 < n)
    (hd : n-max 2 (1+n/152) ≤ d) (he : d+1 < n) :
    bandScore (n := n) (d+1) ≤ bandScore (n := n) d := by
  by_cases h : d+2 = n
  · obtain ⟨p, rfl⟩ : ∃ p, d = p+1 := ⟨d-1,by omega⟩
    subst n
    exact bandScore_last_two p
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  apply bandScore_adjacent_large (k := m-d) <;> omega

theorem bandScore_terminal {n i j : ℕ} (hn : 6 < n) (hi : n-max 2 (1+n/152) ≤ i)
    (hij : i ≤ j) (hj : j < n) : bandScore (n := n) j ≤ bandScore (n := n) i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    exact (bandScore_terminal_step hn (hi.trans hij) hj).trans (ih (by omega))

end ToeplitzCofactors

namespace ToeplitzCofactors

/-- Match the registered score, including its integer absolute difference, to
the diagonal formula proved for natural distances. -/
private def label {n : ℕ} (i j : Fin n) : Fin n :=
  ⟨((i.val : ℤ)-j.val).natAbs,by have := i.isLt; have := j.isLt; omega⟩

private noncomputable def registered {n : ℕ} (d : Fin n) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n, if label i (σ i) = d
    then ∏ j : Fin n, ((label j (σ j)).val : ℝ) else 0

private theorem registered_eq {n : ℕ} (d : Fin n) : registered d = bandScore (n := n) d.val := by
  have val (i j : Fin n) : (label i j).val = Nat.dist i.val j.val := by
    simp only [label,Nat.dist]
    omega
  unfold registered bandScore weight distA
  simp_rw [Fin.ext_iff,val]

theorem terminal_hypothesis : OMA.R_oeis_a085807_R2_H1_R1.H1 := by
  intro n hn i hi j _ hlog
  change registered j ≤ registered i
  rw [registered_eq,registered_eq]
  change n-max 2 (1+n/152) ≤ i.val at hi
  have ip : 0 < i.val := by omega
  have jp : 0 < j.val := by
    by_contra! h
    have h₀ : j.val = 0 := by omega
    simp [h₀] at hlog
    have := Real.log_nonneg (show (1:ℝ) ≤ i.val by exact_mod_cast ip)
    linarith
  apply bandScore_terminal hn hi _ j.isLt
  by_contra! h
  exact (not_lt_of_ge (Real.log_le_log (by exact_mod_cast jp) (by exact_mod_cast h.le))) hlog

end ToeplitzCofactors

theorem OMA.solution : OMA.R_oeis_a085807_R2_H1_R1.H1 :=
  ToeplitzCofactors.terminal_hypothesis
