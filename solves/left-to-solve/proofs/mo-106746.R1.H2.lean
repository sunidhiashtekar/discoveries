import OMAReductions.R_mo_106746_R1

namespace JohnsonGenusDartCount

open OMA.S_mo_106746 Finset SimpleGraph

abbrev johnsonDecidableRel (n k : ℕ) : DecidableRel (johnson n k).Adj := fun s t =>
  inferInstanceAs (Decidable (s ≠ t ∧ (s.val ∩ t.val).card + 1 = k))

theorem vertex_card (n k : ℕ) : Nat.card (Vertex n k) = n.choose k := by
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype ((univ : Finset (Fin n)).powersetCard k)
    (fun s => by simp), card_powersetCard, card_univ, Fintype.card_fin]

private def exchange {n k : ℕ} (s : Vertex n k) (p : s.val × ↥s.valᶜ) :
    (johnson n k).neighborSet s := by
  let t := insert p.2.val (s.val.erase p.1.val)
  have hnew : p.2.val ∉ s.val := mem_compl.mp p.2.property
  have ht : t.card = k := by
    have h := card_erase_add_one p.1.property
    rw [card_insert_of_notMem (fun hn => hnew (mem_of_mem_erase hn))]
    simpa [s.property] using h
  refine ⟨⟨t, ht⟩, ?_⟩
  change s ≠ (⟨t, ht⟩ : Vertex n k) ∧ (s.val ∩ t).card + 1 = k
  constructor
  · intro h
    have hst : s.val = t := congrArg Subtype.val h
    exact hnew (Eq.mpr (congrArg (fun u => p.2.val ∈ u) hst) (mem_insert_self _ _))
  · have hst : s.val ∩ t = s.val.erase p.1.val := by
      ext x
      simp only [mem_inter, t, mem_insert, mem_erase]
      grind
    rw [hst, card_erase_add_one p.1.property, s.property]

private theorem delete_add_sdiff_left {n k : ℕ} (s : Vertex n k) (p : s.val × ↥s.valᶜ) :
    s.val \ (exchange s p).val.val = {p.1.val} := by
  have hnew : p.2.val ∉ s.val := mem_compl.mp p.2.property
  have hin := p.1.property
  ext x
  change x ∈ s.val \ insert p.2.val (s.val.erase p.1.val) ↔ x ∈ ({p.1.val} : Finset (Fin n))
  simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton]
  grind

private theorem delete_add_sdiff_right {n k : ℕ} (s : Vertex n k) (p : s.val × ↥s.valᶜ) :
    (exchange s p).val.val \ s.val = {p.2.val} := by
  have hnew : p.2.val ∉ s.val := mem_compl.mp p.2.property
  ext x
  change x ∈ insert p.2.val (s.val.erase p.1.val) \ s.val ↔ x ∈ ({p.2.val} : Finset (Fin n))
  simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton]
  grind

private theorem exchange_injective {n k : ℕ} (s : Vertex n k) :
    Function.Injective (exchange s) := by
  intro p q h
  have h₁ := delete_add_sdiff_left s p
  have h₂ := delete_add_sdiff_right s p
  rw [h, delete_add_sdiff_left] at h₁
  rw [h, delete_add_sdiff_right] at h₂
  exact Prod.ext (Subtype.ext (singleton_inj.mp h₁.symm))
    (Subtype.ext (singleton_inj.mp h₂.symm))

private theorem exchange_surjective {n k : ℕ} (s : Vertex n k) :
    Function.Surjective (exchange s) := by
  intro t
  have ht := t.val.property
  have hs := s.property
  have hi : (s.val ∩ t.val.val).card + 1 = k := t.property.2
  have hd₁ := card_sdiff_add_card_inter s.val t.val.val
  have hd₂ := card_sdiff_add_card_inter t.val.val s.val
  rw [inter_comm t.val.val s.val] at hd₂
  obtain ⟨a, ha⟩ := card_eq_one.mp (show (s.val \ t.val.val).card = 1 by omega)
  obtain ⟨b, hb⟩ := card_eq_one.mp (show (t.val.val \ s.val).card = 1 by omega)
  have hsa : a ∈ s.val ∧ a ∉ t.val.val := mem_sdiff.mp (by rw [ha]; exact mem_singleton_self _)
  have htb : b ∈ t.val.val ∧ b ∉ s.val := mem_sdiff.mp (by rw [hb]; exact mem_singleton_self _)
  refine ⟨(⟨a, hsa.1⟩, ⟨b, mem_compl.mpr htb.2⟩), Subtype.ext (Subtype.ext ?_)⟩
  change insert b (s.val.erase a) = t.val.val
  ext x
  simp only [mem_insert, mem_erase]
  have h₁ : x ∈ s.val ∧ x ∉ t.val.val ↔ x = a := by rw [← mem_sdiff, ha, mem_singleton]
  have h₂ : x ∈ t.val.val ∧ x ∉ s.val ↔ x = b := by rw [← mem_sdiff, hb, mem_singleton]
  grind

/-- A neighbor is specified by its deleted element and its inserted element. -/
theorem neighbor_card (n k : ℕ) (s : Vertex n k) :
    Nat.card ((johnson n k).neighborSet s) = k * (n - k) := by
  let e := Equiv.ofBijective (exchange s) ⟨exchange_injective s, exchange_surjective s⟩
  rw [← Nat.card_congr e, Nat.card_prod]
  simp [Nat.card_eq_fintype_card, Fintype.card_coe, s.property]

theorem dart_card (n k : ℕ) : Nat.card (johnson n k).Dart = n.choose k * (k * (n - k)) := by
  let _ := johnsonDecidableRel n k
  rw [Nat.card_eq_fintype_card, dart_card_eq_sum_degrees]
  have h (s : Vertex n k) : (johnson n k).degree s = k * (n - k) := by
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, neighbor_card]
  simp only [h, sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, vertex_card]

end JohnsonGenusDartCount


namespace JohnsonGenusEuler

open OMA.S_mo_106746 Equiv Equiv.Perm Finset

/-! The sign argument for Euler parity is adapted from @L-sky's path-complement
reduction `oeis-a393289.R1` in Left to Solve PR #193078. Here the rotation and
face permutations act directly on `SimpleGraph.Dart`. -/

private abbrev Orbit {α : Type*} (p : Perm α) := Quotient (SameCycle.setoid p)

private theorem orbit_card_eq {α β : Type*} (p : Perm α) (label : α → β)
    (hlabel : ∀ x y, p.SameCycle x y ↔ label x = label y) (hs : Function.Surjective label) :
    Nat.card (Orbit p) = Nat.card β := by
  let lift : Orbit p → β := Quotient.lift label (fun a b h => (hlabel a b).mp h)
  have hbi : Function.Bijective lift := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn with
      | _ a =>
        induction b using Quotient.inductionOn with
        | _ b => exact fun h => Quotient.sound ((hlabel a b).mpr h)
    · intro b
      obtain ⟨a, rfl⟩ := hs b
      exact ⟨Quotient.mk _ a, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective lift hbi)

private theorem sign_orbits {α : Type*} [Fintype α] [DecidableEq α]
    (f : Perm α) (hf : ∀ x, f x ≠ x) :
    sign f = (-1) ^ (Fintype.card α + Nat.card (Orbit f)) := by
  have hsupp (x : α) : x ∈ f.support := mem_support.2 (hf x)
  have hmem (x : α) : f.cycleOf x ∈ f.cycleFactorsFinset :=
    cycleOf_mem_cycleFactorsFinset_iff.2 (hsupp x)
  have hcount : Nat.card (Orbit f) = Nat.card ↥f.cycleFactorsFinset := by
    apply orbit_card_eq f (fun x => ⟨f.cycleOf x, hmem x⟩)
    · intro x y
      constructor
      · exact fun h => Subtype.ext h.cycleOf_eq
      · intro h
        have heq : f.cycleOf x = f.cycleOf y := congrArg Subtype.val h
        have hy : y ∈ (f.cycleOf x).support := by
          rw [heq, mem_support_cycleOf_iff]
          exact ⟨SameCycle.refl _ _, hsupp y⟩
        exact (mem_support_cycleOf_iff.1 hy).1
    · rintro ⟨c, hc⟩
      obtain ⟨x, hx, -⟩ := (mem_cycleFactorsFinset_iff.1 hc).1
      exact ⟨x, Subtype.ext (cycle_is_cycleOf (mem_support.2 hx) hc).symm⟩
  have huniv : f.support = Finset.univ := by ext x; simp [hf x]
  rw [sign_of_cycleType, sum_cycleType, huniv, Finset.card_univ, hcount,
    Nat.card_eq_fintype_card, Fintype.card_coe, cycleType_def, Multiset.card_map]
  rfl

section Rotation

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem rot_tail {r : Perm G.Dart} (hr : isRotation G r) (d : G.Dart) : (r d).fst = d.fst :=
  (hr _ _).mp (sameCycle_apply_left.mpr (SameCycle.refl _ _))

private abbrev face (r : Perm G.Dart) := r * reverseDart G

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem face_tail {r : Perm G.Dart} (hr : isRotation G r) (d : G.Dart) :
    (face G r d).fst = d.snd := rot_tail G hr d.symm

omit [DecidableEq V] in
private theorem has_dart (hdegree : ∀ v, 2 ≤ G.degree v) :
    Function.Surjective (fun d : G.Dart => d.fst) := by
  intro v
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset v).card from by
    rw [G.card_neighborFinset_eq_degree]
    exact zero_lt_two.trans_le (hdegree v))
  exact ⟨⟨(v, w), (G.mem_neighborFinset v w).mp hw⟩, rfl⟩

omit [DecidableEq V] in
private theorem rotation_moves (hdegree : ∀ v, 2 ≤ G.degree v) {r : Perm G.Dart}
    (hr : isRotation G r) (d : G.Dart) : r d ≠ d := by
  intro h
  have hgt : 1 < (G.neighborFinset d.fst).card := by
    rw [G.card_neighborFinset_eq_degree]
    exact one_lt_two.trans_le (hdegree d.fst)
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
  let a : G.Dart := ⟨(d.fst, u), (G.mem_neighborFinset _ _).1 hu⟩
  let b : G.Dart := ⟨(d.fst, v), (G.mem_neighborFinset _ _).1 hv⟩
  have h₁ := ((hr d a).mpr rfl).eq_of_left h
  have h₂ := ((hr d b).mpr rfl).eq_of_left h
  exact huv (congrArg (fun e : G.Dart => e.snd) (h₁.symm.trans h₂))

private theorem face_moves {r : Perm G.Dart} (hr : isRotation G r) (d : G.Dart) :
    face G r d ≠ d := by
  intro h
  have he := face_tail G hr d
  rw [h] at he
  exact d.fst_ne_snd he

private theorem face_sq_moves (hdegree : ∀ v, 2 ≤ G.degree v) {r : Perm G.Dart}
    (hr : isRotation G r) (d : G.Dart) : face G r (face G r d) ≠ d := by
  intro h
  have h₁ := face_tail G hr d
  have h₂ := face_tail G hr (face G r d)
  rw [h] at h₂
  have hs : face G r d = d.symm := SimpleGraph.Dart.ext _ _ (Prod.ext h₁ h₂.symm)
  exact rotation_moves G hdegree hr d.symm hs

theorem face_bound (hdegree : ∀ v, 2 ≤ G.degree v) {r : Perm G.Dart}
    (hr : isRotation G r) : 3 * faces G r ≤ Nat.card G.Dart := by
  classical
  let f := face G r
  let _ := Fintype.ofFinite (Orbit f)
  let label : G.Dart → Orbit f := Quotient.mk _
  have hstep (d : G.Dart) : label (f d) = label d :=
    Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl _ _))
  have lower (c : Orbit f) : 3 ≤ (Finset.univ.filter fun d => label d = c).card := by
    induction c using Quotient.inductionOn with
    | _ d =>
      change 3 ≤ (Finset.univ.filter fun e => label e = label d).card
      have hsub : ({f (f d), f d, d} : Finset G.Dart) ⊆ Finset.univ.filter fun e => label e = label d := by
        simp [Finset.insert_subset_iff, hstep]
      have h₁ : f d ≠ d := face_moves G hr d
      have h₂ : f (f d) ≠ d := face_sq_moves G hdegree hr d
      have h₃ : f (f d) ≠ f d := fun h => h₁ (f.injective h)
      simpa [Finset.card_insert_of_notMem, h₁, h₂, h₃] using Finset.card_le_card hsub
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Orbit f))) (fun c _ => lower c)
  have ht := Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ label
  simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ] at ht
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ht] at h
  change 3 * Nat.card (Orbit f) ≤ Nat.card G.Dart
  simpa only [Nat.card_eq_fintype_card, Nat.mul_comm 3] using h

theorem rotation_parity (hdegree : ∀ v, 2 ≤ G.degree v) {r : Perm G.Dart}
    (hr : isRotation G r) : ∃ e, Nat.card G.Dart = 2 * e ∧ Even (faces G r + Nat.card V + e) := by
  classical
  let rev := reverseDart G
  have hrev₂ : rev ^ 2 = 1 := by
    apply Equiv.ext
    intro d
    exact d.symm_symm
  have hrev_ne (d : G.Dart) : rev d ≠ d := by
    intro h
    exact d.snd_ne_fst (congrArg (fun d : G.Dart => d.fst) h)
  have hno : IsEmpty (Function.fixedPoints rev) := ⟨fun d => hrev_ne d.val d.property⟩
  have hrev := sign_of_pow_two_eq_one (σ := rev) hrev₂
  simp only [Fintype.card_of_isEmpty, Nat.sub_zero] at hrev
  let e := G.edgeFinset.card
  have hc : Fintype.card G.Dart = 2 * e := G.dart_card_eq_twice_card_edges
  rw [hc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hrev
  have htail : Nat.card (Orbit r) = Nat.card V := orbit_card_eq r (fun d => d.fst) hr (has_dart G hdegree)
  have hR := sign_orbits r (rotation_moves G hdegree hr)
  have hF := sign_orbits (face G r) (face_moves G hr)
  rw [htail] at hR
  change sign (r * rev) = (-1) ^ (Fintype.card G.Dart + faces G r) at hF
  rw [Equiv.Perm.sign_mul, hR, hrev, hc, pow_add, pow_add, pow_mul] at hF
  have hsign : (-1 : ℤˣ) ^ (Nat.card V + e) = (-1) ^ faces G r := by
    rw [pow_add]
    simpa using hF
  refine ⟨e, by simpa only [Nat.card_eq_fintype_card] using hc, ?_⟩
  apply (neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1)).mp
  rw [add_assoc, pow_add, ← hsign, ← pow_add, ← two_mul, pow_mul]
  simp

theorem rotation_exists (hdegree : ∀ v, 2 ≤ G.degree v) : ∃ r : Perm G.Dart, isRotation G r := by
  classical
  let order (v : V) := (G.neighborFinset v).toList.formPerm
  have hs (v : V) : (order v).support = G.neighborFinset v := by
    have hlen : 2 ≤ (G.neighborFinset v).toList.length := by
      rw [Finset.length_toList, G.card_neighborFinset_eq_degree]
      exact hdegree v
    rw [List.support_formPerm_of_nodup _ (G.neighborFinset v).nodup_toList, Finset.toList_toFinset]
    intro x h
    rw [h] at hlen
    simp at hlen
  have hc (v : V) : (order v).IsCycle := by
    apply List.isCycle_formPerm (G.neighborFinset v).nodup_toList
    rw [Finset.length_toList, G.card_neighborFinset_eq_degree]
    exact hdegree v
  have hm (v w : V) (hw : G.Adj v w) : w ∈ (order v).support := by
    rw [hs]
    exact (G.mem_neighborFinset v w).mpr hw
  have hin (v w : V) (hw : G.Adj v w) : G.Adj v (order v w) := by
    apply (G.mem_neighborFinset v _).mp
    rw [← hs]
    exact apply_mem_support.mpr (hm v w hw)
  have hinv (v w : V) (hw : G.Adj v w) : G.Adj v ((order v)⁻¹ w) := by
    apply (G.mem_neighborFinset v _).mp
    rw [← hs, ← support_inv]
    exact apply_mem_support.mpr (by simpa only [support_inv] using hm v w hw)
  let r : Perm G.Dart := {
    toFun := fun d => ⟨(d.fst, order d.fst d.snd), hin d.fst d.snd d.adj⟩
    invFun := fun d => ⟨(d.fst, (order d.fst)⁻¹ d.snd), hinv d.fst d.snd d.adj⟩
    left_inv := fun d => SimpleGraph.Dart.ext _ _ (Prod.ext rfl (by simp))
    right_inv := fun d => SimpleGraph.Dart.ext _ _ (Prod.ext rfl (by simp)) }
  have hr (d : G.Dart) (j : ℕ) : ((r ^ j) d).toProd = (d.fst, (order d.fst ^ j) d.snd) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
      change (((r ^ j) d).fst, order ((r ^ j) d).fst ((r ^ j) d).snd) = _
      have hf := congrArg (fun p : V × V => p.1) ih
      have hs := congrArg (fun p : V × V => p.2) ih
      exact Prod.ext hf (by rw [show ((r ^ j) d).fst = d.fst from hf,
        show ((r ^ j) d).snd = (order d.fst ^ j) d.snd from hs])
  refine ⟨r, ?_⟩
  intro d q
  constructor
  · intro h
    obtain ⟨j, rfl⟩ := h.exists_nat_pow_eq
    exact (congrArg Prod.fst (hr d j)).symm
  · intro he
    have h₁ := mem_support.mp (hm d.fst d.snd d.adj)
    have h₂ := mem_support.mp (hm q.fst q.snd q.adj)
    rw [← he] at h₂
    obtain ⟨j, hj⟩ := ((hc d.fst).sameCycle h₁ h₂).exists_nat_pow_eq
    refine ⟨j, ?_⟩
    rw [zpow_natCast]
    apply SimpleGraph.Dart.ext
    rw [hr, hj, he]

theorem euler_bound (hdegree : ∀ v, 2 ≤ G.degree v)
    (hnumeric : 6 * Nat.card V ≤ Nat.card G.Dart + 12) (hDpos : Nat.card G.Dart ≠ 0) :
    12 + Nat.card G.Dart ≤ 12 * orientableGenus G + 6 * Nat.card V := by
  obtain ⟨r, hr⟩ := rotation_exists G hdegree
  obtain ⟨e, hD, hparity⟩ := rotation_parity G hdegree hr
  let S : Set ℕ := {g | ∃ r : Perm G.Dart, isRotation G r ∧
    2 + Nat.card G.Dart / 2 = 2*g + Nat.card V + faces G r}
  have hnonempty : S.Nonempty := by
    have hF := face_bound G hdegree hr
    refine ⟨(2 + e - (Nat.card V + faces G r)) / 2, r, hr, ?_⟩
    rw [hD] at hnumeric hF ⊢
    obtain ⟨z, hz⟩ := hparity
    omega
  unfold orientableGenus
  rw [if_neg hDpos]
  change 12 + Nat.card G.Dart ≤ 12 * sInf S + 6 * Nat.card V
  obtain ⟨rot, hrot, hEuler⟩ := Nat.sInf_mem hnonempty
  have hF := face_bound G hdegree hrot
  omega

end Rotation

private theorem sum_le_prod_add_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : a + b ≤ a * b + 1 := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  nlinarith [Nat.zero_le (x * y)]

private theorem johnson_numeric (n k : ℕ) (h : 2 ≤ k * (n - k)) :
    6 * n.choose k ≤ n.choose k * (k * (n - k)) + 12 := by
  by_cases hb : 6 ≤ k * (n - k)
  · rw [Nat.mul_comm 6]
    exact (Nat.mul_le_mul_left (n.choose k) hb).trans (Nat.le_add_right _ _)
  · have ha : 0 < k := by by_contra! h'; simp [Nat.eq_zero_of_le_zero h'] at h
    have hc : 0 < n - k := by
      by_contra! h'
      simp [Nat.eq_zero_of_le_zero h'] at h
    have hu := sum_le_prod_add_one ha hc
    have hn : n < 7 := by omega
    have hk : k < 7 := by omega
    have small : ∀ i j : Fin 7, 2 ≤ j.val * (i.val - j.val) →
        6 * i.val.choose j.val ≤ i.val.choose j.val * (j.val * (i.val - j.val)) + 12 := by
      decide +kernel
    exact small ⟨n, hn⟩ ⟨k, hk⟩ h

theorem johnson_bound (n k : ℕ) (h : 2 ≤ k * (n - k)) :
    12 + Nat.card (johnson n k).Dart ≤ 12 * genus n k + 6 * n.choose k := by
  let _ : DecidableRel (johnson n k).Adj := JohnsonGenusDartCount.johnsonDecidableRel n k
  rw [← JohnsonGenusDartCount.vertex_card n k]
  apply euler_bound (johnson n k)
  · intro v
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
      JohnsonGenusDartCount.neighbor_card]
    exact h
  · rw [JohnsonGenusDartCount.vertex_card, JohnsonGenusDartCount.dart_card]
    exact johnson_numeric n k h
  · rw [JohnsonGenusDartCount.dart_card]
    have hk : k ≤ n := by by_contra! h'; simp [Nat.sub_eq_zero_of_le h'.le] at h
    exact (Nat.mul_pos (Nat.choose_pos hk) (zero_lt_two.trans_le h)).ne'

end JohnsonGenusEuler

theorem OMA.solution : OMA.R_mo_106746_R1.H2 :=
  fun n k => ⟨JohnsonGenusDartCount.dart_card n k, JohnsonGenusEuler.johnson_bound n k⟩

#print axioms OMA.solution
