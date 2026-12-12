import OMAReductions.R_mo_506044_R3

/-!
# Two-class scores on complementary slices

The complement identity in R3, following @bobjones523's observation, can
be evaluated within the three edge classes. A nonzero internal coefficient
allows normalization. If both internal coefficients vanish, the resulting
cut score is dominated by the single-edge score via double counting and
Cauchy–Schwarz.
-/

namespace FourthMomentComplement

open OMA.S_mo_506044
open scoped BigOperators

def threeClass {v : ℕ} (A : Finset (Fin v)) (a m b : ℝ) (e : Finset (Fin v)) : ℝ :=
  if e ⊆ A then a else if Disjoint e A then b else m

private theorem cast_choose_two (n : ℕ) :
    (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    rw [ih]
    ring

private theorem card_inter_compl (A W : Finset (Fin v)) :
    (W ∩ A).card + (W ∩ Aᶜ).card = W.card := by
  have dis : Disjoint (W ∩ A) (W ∩ Aᶜ) := by
    rw [Finset.disjoint_left]
    intro i hi hci
    exact (Finset.mem_compl.mp (Finset.mem_inter.mp hci).2) (Finset.mem_inter.mp hi).2
  have all : (W ∩ A) ∪ (W ∩ Aᶜ) = W := by
    ext i
    simp [← and_or_left, em]
  rw [← Finset.card_union_of_disjoint dis, all]

private theorem card_compl_inter (A W : Finset (Fin v)) :
    (Wᶜ ∩ A).card = A.card - (W ∩ A).card := by
  have same : Wᶜ ∩ A = A \ (W ∩ A) := by ext i; simp; tauto
  rw [same, Finset.card_sdiff_of_subset Finset.inter_subset_right]

private theorem sum_inside (W A : Finset (Fin v)) :
    (∑ e ∈ W.powersetCard 2, if e ⊆ A then (1 : ℝ) else 0) = (W ∩ A).card.choose 2 := by
  have same : (W.powersetCard 2).filter (· ⊆ A) = (W ∩ A).powersetCard 2 := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
    tauto
  rw [← Finset.sum_filter, same, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, mul_one]

private theorem pair_disjoint_or_inside {A e : Finset (Fin v)} (h : e.card = 2) :
    ¬ (e ⊆ A ∧ Disjoint e A) := by
  rintro ⟨ha, hd⟩
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
  exact Finset.disjoint_left.mp hd hj (ha hj)

/-- On a fixed slice the three edge classes give a polynomial in the
two class counts. The coefficients count pairs inside, across, and outside. -/
theorem sum_threeClass (A W : Finset (Fin v)) (a m b : ℝ) :
    (∑ e ∈ W.powersetCard 2, threeClass A a m b e) =
      a * (W ∩ A).card.choose 2 + m * (W ∩ A).card * (W ∩ Aᶜ).card +
      b * (W ∩ Aᶜ).card.choose 2 := by
  classical
  have split :
      (∑ e ∈ W.powersetCard 2, threeClass A a m b e) =
      (∑ e ∈ W.powersetCard 2,
        (m + (a - m) * (if e ⊆ A then (1 : ℝ) else 0) +
          (b - m) * (if e ⊆ Aᶜ then (1 : ℝ) else 0))) := by
    apply Finset.sum_congr rfl
    intro e he
    simp only [Finset.subset_compl_iff_disjoint_right]
    by_cases ha : e ⊆ A <;> by_cases hb : Disjoint e A
    · exact (pair_disjoint_or_inside (Finset.mem_powersetCard.mp he).2 ⟨ha, hb⟩).elim
    · simp [threeClass, ha, hb]
    · simp [threeClass, ha, hb]
    · simp [threeClass, ha, hb]
  rw [split]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    Finset.card_powersetCard, sum_inside, cast_choose_two]
  have cards := congrArg (fun n : ℕ => (n : ℝ)) (card_inter_compl A W)
  push_cast at cards
  rw [← cards]
  ring

private theorem complement_polynomial (k t u xa xb : ℝ) (a m b : ℝ)
    (hk : k = t + u) (hne : k ≠ 0) (hm : k - 1 ≠ 0) :
    let c := (a * xa * (xa - 1) / 2 + m * xa * xb + b * xb * (xb - 1) / 2) /
      (k * (k - 1) / 2)
    let da := (a * (xa - 1) + m * xb) / (k - 1)
    let db := (b * (xb - 1) + m * xa) / (k - 1)
    (a - 2 * da + c) * (t * (t - 1) / 2) +
      (m - da - db + c) * t * u + (b - 2 * db + c) * (u * (u - 1) / 2) =
      a * ((xa - t) * (xa - t - 1) / 2) + m * (xa - t) * (xb - u) +
        b * ((xb - u) * (xb - u - 1) / 2) := by
  dsimp
  field_simp [hne, hm]
  rw [hk]
  ring

/-- The within-class and cross-class form is preserved by complementing
the vertex subset, although the within-class coefficients can both be zero. -/
theorem complement_threeClass {v k : ℕ} (hk : 2 ≤ k)
    (A : Finset (Fin v)) (a m b : ℝ) :
    ∃ a' m' b' : ℝ, ∀ W : Finset (Fin v), W.card = k →
      (∑ e ∈ W.powersetCard 2, threeClass A a' m' b' e) =
        ∑ e ∈ Wᶜ.powersetCard 2, threeClass A a m b e := by
  let d : ℝ := k
  let xa : ℝ := A.card
  let xb : ℝ := Aᶜ.card
  let c := (a * xa * (xa - 1) / 2 + m * xa * xb + b * xb * (xb - 1) / 2) /
    (d * (d - 1) / 2)
  let da := (a * (xa - 1) + m * xb) / (d - 1)
  let db := (b * (xb - 1) + m * xa) / (d - 1)
  refine ⟨a - 2 * da + c, m - da - db + c, b - 2 * db + c, ?_⟩
  intro W hW
  let t : ℝ := (W ∩ A).card
  let u : ℝ := (W ∩ Aᶜ).card
  have cards : d = t + u := by
    change (k : ℝ) = ((W ∩ A).card : ℝ) + ((W ∩ Aᶜ).card : ℝ)
    exact_mod_cast ((card_inter_compl A W).trans hW).symm
  have hva : (Wᶜ ∩ A).card = A.card - (W ∩ A).card := card_compl_inter A W
  have hvb : (Wᶜ ∩ Aᶜ).card = Aᶜ.card - (W ∩ Aᶜ).card := card_compl_inter Aᶜ W
  have hta : (W ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
  have hub : (W ∩ Aᶜ).card ≤ Aᶜ.card := Finset.card_le_card Finset.inter_subset_right
  have dge : 2 ≤ d := by
    change (2 : ℝ) ≤ (k : ℝ)
    exact_mod_cast hk
  rw [sum_threeClass, sum_threeClass, hva, hvb]
  simp only [cast_choose_two, Nat.cast_sub hta, Nat.cast_sub hub]
  exact complement_polynomial d t u xa xb a m b cards (by linarith) (by linarith)

theorem complement_moments {v k : ℕ} (hk : 2 ≤ k) (hv : k ≤ v)
    (A : Finset (Fin v)) (a m b : ℝ) :
    ∃ a' m' b' : ℝ, ∀ p : ℕ,
      moment k p (threeClass A a' m' b') = moment (v-k) p (threeClass A a m b) := by
  classical
  obtain ⟨a', m', b', h⟩ := complement_threeClass hk A a m b
  refine ⟨a', m', b', fun p => ?_⟩
  unfold moment
  apply Finset.sum_nbij' (fun S => Sᶜ) (fun S => Sᶜ)
  · intro S hS
    simp [Finset.card_compl, (Finset.mem_powersetCard.mp hS).2]
  · intro S hS
    simp [Finset.card_compl, (Finset.mem_powersetCard.mp hS).2, Nat.sub_sub_self hv]
  · simp
  · simp
  · intro S hS
    rw [h S (Finset.mem_powersetCard.mp hS).2]

end FourthMomentComplement

namespace FourthMomentCut

open OMA.S_mo_506044
open scoped BigOperators

def cutWeight {v : ℕ} (A : Finset (Fin v)) (e : Finset (Fin v)) : ℝ :=
  if e ⊆ A ∨ Disjoint e A then 0 else 1

private theorem cut_edges_card {v : ℕ} (A W : Finset (Fin v)) :
    ((W.powersetCard 2).filter fun e => ¬ (e ⊆ A ∨ Disjoint e A)).card =
      (W ∩ A).card * (W \ A).card := by
  classical
  let P := (W ∩ A) ×ˢ (W \ A)
  let f (p : Fin v × Fin v) : Finset (Fin v) := {p.1, p.2}
  have hP : P.image f = (W.powersetCard 2).filter fun e => ¬ (e ⊆ A ∨ Disjoint e A) := by
    ext e
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩
      have hx : x ∈ W ∧ x ∈ A := Finset.mem_inter.mp (Finset.mem_product.mp hxy).1
      have hy : y ∈ W ∧ y ∉ A := Finset.mem_sdiff.mp (Finset.mem_product.mp hxy).2
      have hn : x ≠ y := fun h => hy.2 (h ▸ hx.2)
      simp [f, Finset.insert_subset_iff, Finset.disjoint_insert_left, hx.1, hx.2, hy.1,
        hy.2, hn]
    · rintro ⟨⟨he, hc⟩, hcut⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
      have hW : x ∈ W ∧ y ∈ W := by simpa [Finset.insert_subset_iff] using he
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
      · exact False.elim (hcut (Or.inl (by simp [Finset.insert_subset_iff, hx, hy])))
      · exact ⟨(x, y), by simp [P, hW.1, hW.2, hx, hy], rfl⟩
      · exact ⟨(y, x), by simp [P, hW.1, hW.2, hx, hy], by simp [f, Finset.pair_comm]⟩
      · exact False.elim (hcut (Or.inr (by simp [Finset.disjoint_insert_left, hx, hy])))
  have hf : Set.InjOn f P := by
    rintro ⟨x, y⟩ hp ⟨z, w⟩ hq h
    have hx : x ∈ A := (Finset.mem_inter.mp (Finset.mem_product.mp hp).1).2
    have hy : y ∉ A := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).2).2
    have hz : z ∈ A := (Finset.mem_inter.mp (Finset.mem_product.mp hq).1).2
    have hw : w ∉ A := (Finset.mem_sdiff.mp (Finset.mem_product.mp hq).2).2
    change ({x, y} : Finset (Fin v)) = {z, w} at h
    have hx' : x = z ∨ x = w := by
      have : x ∈ ({z, w} : Finset (Fin v)) := h ▸ Finset.mem_insert_self _ _
      simpa using this
    have hy' : y = z ∨ y = w := by
      have : y ∈ ({z, w} : Finset (Fin v)) := h ▸ (by simp : y ∈ ({x, y} : Finset (Fin v)))
      simpa using this
    have hxz := hx'.resolve_right fun h => hw (h ▸ hx)
    have hyw := hy'.resolve_left fun h => hy (h.symm ▸ hz)
    exact Prod.ext hxz hyw
  rw [← hP, Finset.card_image_of_injOn hf, Finset.card_product]

theorem cut_score {v : ℕ} (A W : Finset (Fin v)) :
    (∑ e ∈ W.powersetCard 2, cutWeight A e) =
      ((W ∩ A).card : ℝ) * ((W \ A).card : ℝ) := by
  classical
  have h := cut_edges_card A W
  have hw (e : Finset (Fin v)) :
      cutWeight A e = if ¬ (e ⊆ A ∨ Disjoint e A) then 1 else 0 := by
    by_cases h : e ⊆ A ∨ Disjoint e A <;> simp [cutWeight, h]
  simp_rw [hw]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast h

private theorem filter_pairs_subset {v : ℕ} (W : Finset (Fin v)) :
    ((Finset.univ : Finset (Fin v)).powersetCard 2).filter (· ⊆ W) = W.powersetCard 2 := by
  classical
  ext e
  simp [Finset.mem_powersetCard, and_comm]

private theorem sum_cut_scores {v k : ℕ} (hk : 2 ≤ k) (A : Finset (Fin v)) :
    (∑ W ∈ (Finset.univ : Finset (Fin v)).powersetCard k,
      ∑ e ∈ W.powersetCard 2, cutWeight A e) =
      (A.card : ℝ) * ((Finset.univ \ A).card : ℝ) * ((v-2).choose (k-2) : ℝ) := by
  classical
  let B := (Finset.univ : Finset (Fin v)).powersetCard k
  let E := (Finset.univ : Finset (Fin v)).powersetCard 2
  have he (W : Finset (Fin v)) :
      (∑ e ∈ E, if e ⊆ W then cutWeight A e else 0) = ∑ e ∈ W.powersetCard 2, cutWeight A e := by
    rw [← Finset.sum_filter, filter_pairs_subset]
  have hstar (e : Finset (Fin v)) (hec : e ∈ E) :
      (B.filter (e ⊆ ·)).card = (v-2).choose (k-2) := by
    have hc := (Finset.mem_powersetCard.mp hec).2
    dsimp [B]
    rw [Finset.card_filter_powersetCard_subset _ _ _ (Finset.subset_univ _) (hc ▸ hk), hc]
    simp
  calc
    _ = ∑ W ∈ B, ∑ e ∈ E, if e ⊆ W then cutWeight A e else 0 := by
      simp only [he, B]
    _ = ∑ e ∈ E, ∑ W ∈ B, if e ⊆ W then cutWeight A e else 0 := Finset.sum_comm
    _ = ∑ e ∈ E, ((v-2).choose (k-2) : ℝ) * cutWeight A e := by
      apply Finset.sum_congr rfl
      intro e hec
      rw [← Finset.sum_filter]
      simp [hstar e hec, nsmul_eq_mul]
    _ = _ := by
      rw [← Finset.mul_sum]
      change ((v-2).choose (k-2) : ℝ) *
        (∑ e ∈ (Finset.univ : Finset (Fin v)).powersetCard 2, cutWeight A e) = _
      rw [cut_score, Finset.univ_inter]
      ring

private theorem cut_score_max {v k : ℕ} (hk : 2 ≤ k) (hkv : k ≤ v)
    (A W : Finset (Fin v)) (hW : W.card = k) :
    (∑ e ∈ W.powersetCard 2, cutWeight A e) ≤
      (A.card : ℝ) * ((Finset.univ \ A).card : ℝ) * ((k : ℝ) - 1) / ((v : ℝ) - 1) := by
  classical
  let a : ℝ := A.card
  let b : ℝ := (Finset.univ \ A).card
  let t : ℝ := (W ∩ A).card
  let u : ℝ := (W \ A).card
  have hv : (1 : ℝ) < v := by exact_mod_cast (show 1 < v by omega)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hab : a + b = v := by
    have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin v)) A
    simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h
    have h' : b + a = v := by dsimp [a, b]; exact_mod_cast h
    linarith
  have htu : t + u = k := by
    have h := Finset.card_sdiff_add_card_inter W A
    rw [hW] at h
    have h' : u + t = k := by dsimp [u, t]; exact_mod_cast h
    linarith
  have hta : t ≤ a := by
    dsimp [t, a]
    exact_mod_cast Finset.card_le_card (show W ∩ A ⊆ A from Finset.inter_subset_right)
  have hub : u ≤ b := by
    dsimp [u, b]
    have hs : W \ A ⊆ Finset.univ \ A := by
      intro i hi
      simpa using (Finset.mem_sdiff.mp hi).2
    exact_mod_cast Finset.card_le_card hs
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  rw [cut_score]
  change t * u ≤ a * b * ((k : ℝ) - 1) / ((v : ℝ) - 1)
  rw [le_div_iff₀ (by linarith : 0 < (v : ℝ) - 1)]
  by_cases ht0 : (W ∩ A).card = 0
  · have : t = 0 := by simp [t, ht0]
    rw [this, zero_mul, zero_mul]
    exact mul_nonneg (mul_nonneg ha hb) (by linarith)
  by_cases hu0 : (W \ A).card = 0
  · have : u = 0 := by simp [u, hu0]
    rw [this, mul_zero, zero_mul]
    exact mul_nonneg (mul_nonneg ha hb) (by linarith)
  have ht' : 1 ≤ t := by dsimp [t]; exact_mod_cast (Nat.one_le_iff_ne_zero.mpr ht0)
  have hu' : 1 ≤ u := by dsimp [u]; exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hu0)
  have h₁ := mul_nonneg (mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr hub))
    (sub_nonneg.mpr ht')
  have h₂ := mul_nonneg (mul_nonneg (show 0 ≤ u by linarith) (sub_nonneg.mpr hta))
    (sub_nonneg.mpr hu')
  have h₃ := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hta))
    (sub_nonneg.mpr hub)
  have h₄ := mul_nonneg (mul_nonneg (show 0 ≤ u by linarith) (sub_nonneg.mpr hta))
    (sub_nonneg.mpr hub)
  rw [← hab, ← htu]
  nlinarith only [h₁, h₂, h₃, h₄]

private theorem cut_fraction {v k : ℕ} (hk : 2 ≤ k) (hkv : k ≤ v) :
    ((((k : ℝ) - 1) / ((v : ℝ) - 1)) ^ 2) ≤
      ((v-2).choose (k-2) : ℝ) / (v.choose k : ℝ) := by
  have htwice (n : ℕ) (hn : 1 ≤ n) : 2 * n.choose 2 = n * (n-1) := by
    simpa [Nat.choose_one_right, Nat.mul_comm] using Nat.choose_succ_right_eq n 1
  have hn : (v.choose k : ℝ) * (k : ℝ) * ((k : ℝ) - 1) =
      ((v-2).choose (k-2) : ℝ) * (v : ℝ) * ((v : ℝ) - 1) := by
    have hnat : v.choose k * k * (k-1) = (v-2).choose (k-2) * v * (v-1) := by
      rw [Nat.mul_assoc, Nat.mul_assoc, ← htwice k (by omega), ← htwice v (by omega)]
      calc
        v.choose k * (2 * k.choose 2) = 2 * (v.choose k * k.choose 2) := by ring
        _ = 2 * (v.choose 2 * (v-2).choose (k-2)) := by rw [Nat.choose_mul hk]
        _ = _ := by ring
    have hreal : (↑(v.choose k * k * (k-1)) : ℝ) = ↑((v-2).choose (k-2) * v * (v-1)) :=
      congrArg (fun m : ℕ => (m : ℝ)) hnat
    simpa only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ k by omega),
      Nat.cast_sub (show 1 ≤ v by omega), Nat.cast_one] using hreal
  have hV : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have hK1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hV1 : (1 : ℝ) < v := by exact_mod_cast (show 1 < v by omega)
  have hN : (0 : ℝ) < (v.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkv
  have hkv' : (k : ℝ) ≤ v := by exact_mod_cast hkv
  have hcross : ((k : ℝ) - 1) / ((v : ℝ) - 1) ≤ (k : ℝ) / v := by
    apply (div_le_div_iff₀ (by linarith : 0 < (v : ℝ) - 1) hV).2
    nlinarith only [hkv']
  calc
    _ ≤ ((k : ℝ) / v) * (((k : ℝ) - 1) / ((v : ℝ) - 1)) := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hcross (div_nonneg (by linarith) (by linarith))
    _ = _ := by
      apply (eq_div_iff hN.ne').2
      field_simp [(show (v : ℝ) - 1 ≠ 0 by linarith), hV.ne']
      linear_combination hn

theorem cut_bound {v k : ℕ} (hk : 2 ≤ k) (hkv : k ≤ v) (A : Finset (Fin v)) :
    moment k 4 (cutWeight A) ≤ (1 / ((v-2).choose (k-2) : ℝ)) * moment k 2 (cutWeight A)^2 := by
  classical
  let B := (Finset.univ : Finset (Fin v)).powersetCard k
  let X (W : Finset (Fin v)) := ∑ e ∈ W.powersetCard 2, cutWeight A e
  let N : ℝ := v.choose k
  let D : ℝ := (v-2).choose (k-2)
  let C : ℝ := (A.card : ℝ) * ((Finset.univ \ A).card : ℝ)
  let r : ℝ := ((k : ℝ) - 1) / ((v : ℝ) - 1)
  let M₂ : ℝ := ∑ W ∈ B, X W ^ 2
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast (Nat.choose_pos (show k-2 ≤ v-2 by omega))
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (Nat.choose_pos hkv)
  have hX (W : Finset (Fin v)) : 0 ≤ X W := by
    dsimp [X]
    rw [cut_score]
    positivity
  have hfirst : (∑ W ∈ B, X W) = C * D := sum_cut_scores hk A
  have hcard : (B.card : ℝ) = N := by simp [B, N]
  have hcs : (C * D) ^ 2 ≤ N * M₂ := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ)) X
    simpa [hcard, hfirst, M₂] using h
  have hcap (W : Finset (Fin v)) (hW : W ∈ B) : D * X W ^ 2 ≤ M₂ := by
    have hm : X W ≤ C * r := by
      have hW' := (Finset.mem_powersetCard.mp hW).2
      simpa [X, C, r, mul_div_assoc] using cut_score_max hk hkv A W hW'
    have he : r ^ 2 ≤ D / N := cut_fraction hk hkv
    calc
      _ ≤ D * (C * r) ^ 2 := mul_le_mul_of_nonneg_left (by gcongr; exact hX W) hD.le
      _ ≤ D * (C ^ 2 * (D / N)) := by
        rw [mul_pow]
        gcongr
      _ = (C * D) ^ 2 / N := by ring
      _ ≤ M₂ := (div_le_iff₀ hN).2 (by simpa [mul_comm] using hcs)
  have hfour : D * (∑ W ∈ B, X W ^ 4) ≤ M₂ ^ 2 := by
    rw [Finset.mul_sum, pow_two, Finset.mul_sum]
    refine Finset.sum_le_sum fun W hW => ?_
    have h := mul_le_mul_of_nonneg_right (hcap W hW) (sq_nonneg (X W))
    convert h using 1
    ring
  change (∑ W ∈ B, X W ^ 4) ≤ (1 / D) * M₂ ^ 2
  rw [one_div, inv_mul_eq_div]
  exact (le_div_iff₀ hD).2 (by simpa [mul_comm] using hfour)


end FourthMomentCut

namespace FourthMomentComplement

open OMA.S_mo_506044
open scoped BigOperators

private noncomputable def momentRatio {v : ℕ} (k : ℕ) (w : Finset (Fin v) → ℝ) : ℝ :=
  moment k 4 w / (moment k 2 w) ^ 2

private theorem moment_scale_on_edges {v k p : ℕ} {w z : Finset (Fin v) → ℝ} {c : ℝ}
    (he : ∀ e : Finset (Fin v), e.card = 2 → w e = c * z e) :
    moment k p w = c ^ p * moment k p z := by
  unfold moment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro W _
  rw [← mul_pow, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun e h => he e (Finset.mem_powersetCard.mp h).2

private theorem ratio_scale_on_edges {v k : ℕ} {w z : Finset (Fin v) → ℝ} {c : ℝ}
    (hc : c ≠ 0) (he : ∀ e : Finset (Fin v), e.card = 2 → w e = c * z e)
    (hw : 0 < moment k 2 w) :
    0 < moment k 2 z ∧ momentRatio k w = momentRatio k z := by
  have h2 := moment_scale_on_edges (k := k) (p := 2) he
  have h4 := moment_scale_on_edges (k := k) (p := 4) he
  have hz : 0 < moment k 2 z := by
    rw [h2] at hw
    exact pos_of_mul_pos_right hw (sq_nonneg c)
  refine ⟨hz, ?_⟩
  unfold momentRatio
  rw [h2, h4]
  field_simp [hc, hz.ne']

private theorem single_edge_moment {v k p : ℕ} (hk : 2 ≤ k)
    (B : Finset (Fin v)) (hB : B.card = 2) (hp : p ≠ 0) :
    moment k p (twoClass B 0 0) = ((v - 2).choose (k - 2) : ℝ) := by
  classical
  have score (W : Finset (Fin v)) :
      (∑ e ∈ W.powersetCard 2, twoClass B 0 0 e) = if B ⊆ W then 1 else 0 := by
    simp_rw [twoClass, ite_self]
    have equiv (e : Finset (Fin v)) (he : e ∈ W.powersetCard 2) :
        (if e ⊆ B then (1 : ℝ) else 0) = if e = B then 1 else 0 := by
      have card := (Finset.mem_powersetCard.mp he).2
      have iff := Finset.subset_iff_eq_of_card_le (s := e) (t := B) (by rw [card, hB])
      simp [iff]
    rw [Finset.sum_congr rfl equiv, Finset.sum_ite_eq']
    simp only [Finset.mem_powersetCard, hB, and_true]
  unfold moment
  simp_rw [score, ite_pow, one_pow, zero_pow hp]
  rw [Finset.sum_boole, Finset.card_filter_powersetCard_subset B Finset.univ k
      (Finset.subset_univ B) (by rwa [hB]), hB, Finset.card_univ, Fintype.card_fin]

private theorem threeClass_swap {v : ℕ} (A : Finset (Fin v)) (a m b : ℝ)
    {e : Finset (Fin v)} (he : e.card = 2) :
    threeClass A a m b e = threeClass Aᶜ b m a e := by
  have h₁ : Disjoint e A ↔ e ⊆ Aᶜ := Finset.subset_compl_iff_disjoint_right.symm
  have h₂ : Disjoint e Aᶜ ↔ e ⊆ A := by
    rw [← Finset.subset_compl_iff_disjoint_right, compl_compl]
  have nb : ¬ (e ⊆ A ∧ e ⊆ Aᶜ) := by
    rintro ⟨hA, hAc⟩
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
    exact (Finset.mem_compl.mp (hAc hi)) (hA hi)
  unfold threeClass
  simp only [h₁, h₂]
  by_cases hA : e ⊆ A <;> by_cases hAc : e ⊆ Aᶜ
  · exact (nb ⟨hA, hAc⟩).elim
  · simp [hA, hAc]
  · simp [hA, hAc]
  · simp [hA, hAc]

private theorem normalizes {v : ℕ} (A : Finset (Fin v)) {a : ℝ} (m b : ℝ)
    (ha : a ≠ 0) (e : Finset (Fin v)) :
    threeClass A a m b e = a * twoClass A (m / a) (b / a) e := by
  unfold threeClass twoClass
  split <;> (try split) <;> field_simp

theorem transfer_of_complements (v k : ℕ) (hk : 2 ≤ k) (hkv : k ≤ v)
    (A : Finset (Fin v)) (α β : ℝ) (hp : 0 < moment (v-k) 2 (twoClass A α β)) :
    ∃ (B : Finset (Fin v)) (γ δ : ℝ), 0 < moment k 2 (twoClass B γ δ) ∧
      moment (v-k) 4 (twoClass A α β) / moment (v-k) 2 (twoClass A α β)^2 ≤
        moment k 4 (twoClass B γ δ) / moment k 2 (twoClass B γ δ)^2 := by
  classical
  obtain ⟨a, m, b, hm⟩ := complement_moments hk hkv A 1 α β
  change ∀ p, moment k p (threeClass A a m b) = moment (v-k) p (twoClass A α β) at hm
  let w := threeClass A a m b
  have hw : 0 < moment k 2 w := (hm 2).symm ▸ hp
  have eq : momentRatio (v-k) (twoClass A α β) = momentRatio k w := by
    unfold momentRatio
    rw [hm 2, hm 4]
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hm0 : m ≠ 0 := by
        intro h
        have zero : moment k 2 w = 0 := by simp [w, threeClass, ha, hb, h, moment]
        exact hw.ne' zero
      have cut_eq (e : Finset (Fin v)) (_ : e.card = 2) :
          w e = m * FourthMomentCut.cutWeight A e := by
        by_cases hA : e ⊆ A <;> by_cases hAc : Disjoint e A <;>
          simp [w, FourthMomentCut.cutWeight, threeClass, hA, hAc, ha, hb]
      obtain ⟨hcut, hratio⟩ := ratio_scale_on_edges hm0 cut_eq hw
      obtain ⟨B, _, hB⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset (Fin v))) (n := 2) (by simpa using hk.trans hkv)
      let D : ℝ := (v - 2).choose (k - 2)
      have hD : 0 < D := by
        change (0 : ℝ) < ((v - 2).choose (k - 2) : ℝ)
        exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hkv 2)
      have hB2 : moment k 2 (twoClass B 0 0) = D := single_edge_moment hk B hB (by decide)
      have hB4 : moment k 4 (twoClass B 0 0) = D := single_edge_moment hk B hB (by decide)
      refine ⟨B, 0, 0, hB2.symm ▸ hD, ?_⟩
      change momentRatio (v-k) _ ≤ momentRatio k _
      rw [eq, hratio, show momentRatio k (twoClass B 0 0) = 1 / D by
        unfold momentRatio; rw [hB4, hB2]; field_simp [hD.ne']]
      exact (div_le_iff₀ (sq_pos_of_pos hcut)).2 (FourthMomentCut.cut_bound hk hkv A)
    · have scaled (e : Finset (Fin v)) (he : e.card = 2) :
          w e = b * twoClass Aᶜ (m / b) (a / b) e :=
        (threeClass_swap A a m b he).trans (normalizes Aᶜ m a hb e)
      obtain ⟨hz, hratio⟩ := ratio_scale_on_edges hb scaled hw
      exact ⟨Aᶜ, m / b, a / b, hz, (eq.trans hratio).le⟩
  · obtain ⟨hz, hratio⟩ := ratio_scale_on_edges ha (fun e _ => normalizes A m b ha e) hw
    exact ⟨A, m / a, b / a, hz, (eq.trans hratio).le⟩


end FourthMomentComplement

theorem OMA.solution : OMA.R_mo_506044_R3.H2 := by
  intro v k hk hlt hkv A α β hp
  exact FourthMomentComplement.transfer_of_complements v k
    (hk.trans (by omega)) hkv A α β hp
