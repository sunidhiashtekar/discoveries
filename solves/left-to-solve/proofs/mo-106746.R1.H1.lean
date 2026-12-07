import OMAReductions.R_mo_106746_R1

namespace JohnsonGenusFirstCase

open OMA.S_mo_106746 Equiv Equiv.Perm Finset

private abbrev G := johnson 5 2
private abbrev V := Vertex 5 2
private abbrev D := G.Dart

private instance : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

private def vertex : Fin 10 → V := ![
  ⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 3}, by decide⟩, ⟨{0, 4}, by decide⟩,
  ⟨{1, 2}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{1, 4}, by decide⟩,
  ⟨{2, 3}, by decide⟩, ⟨{2, 4}, by decide⟩, ⟨{3, 4}, by decide⟩]

private theorem vertex_injective : Function.Injective vertex := by decide +kernel

private theorem vertex_surjective : Function.Surjective vertex := by decide +kernel

private def neighbor : Fin 10 → Fin 6 → Fin 10 := ![
  ![1, 2, 3, 4, 5, 6], ![0, 2, 3, 4, 7, 8], ![0, 1, 3, 5, 7, 9],
  ![0, 1, 2, 6, 8, 9], ![0, 5, 6, 1, 7, 8], ![0, 4, 6, 2, 7, 9],
  ![0, 4, 5, 3, 8, 9], ![1, 4, 8, 2, 5, 9], ![1, 4, 7, 3, 6, 9],
  ![2, 5, 7, 3, 6, 8]]

private theorem adjacent_neighbor : ∀ i j, G.Adj (vertex i) (vertex (neighbor i j)) := by
  decide +kernel

private def outgoing (i : Fin 10) (j : Fin 6) : D :=
  ⟨(vertex i, vertex (neighbor i j)), adjacent_neighbor i j⟩

private theorem outgoing_injective : ∀ i, Function.Injective (outgoing i) := by
  decide +kernel

private theorem outgoing_surjective : ∀ i (d : D), d.fst = vertex i → ∃ j, outgoing i j = d := by
  decide +kernel

private noncomputable def localDarts (i : Fin 10) : Fin 6 ≃ {d : D // d.fst = vertex i} :=
  Equiv.ofBijective (fun j => ⟨outgoing i j, rfl⟩) ⟨
    fun _ _ h => outgoing_injective i (congrArg Subtype.val h),
    fun d => by
      obtain ⟨j, h⟩ := outgoing_surjective i d.val d.property
      exact ⟨j, Subtype.ext h⟩⟩

private theorem num_vertices : Nat.card V = 10 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

private theorem num_darts : Nat.card D = 60 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

private theorem rot_tail (r : Perm D) (hr : isRotation G r) (d : D) : (r d).fst = d.fst :=
  (hr _ _).mp (sameCycle_apply_left.mpr (SameCycle.refl _ _))

private abbrev face (r : Perm D) : Perm D := r * reverseDart G

private theorem face_tail (r : Perm D) (hr : isRotation G r) (d : D) : (face r d).fst = d.snd :=
  rot_tail r hr d.symm

private theorem rot_ne (r : Perm D) (hr : isRotation G r) (d : D) : r d ≠ d := by
  obtain ⟨i, hi⟩ := vertex_surjective d.fst
  intro h
  have ha := ((hr d (outgoing i 0)).mpr hi.symm).eq_of_left h
  have hb := ((hr d (outgoing i 1)).mpr hi.symm).eq_of_left h
  exact (by decide : (0 : Fin 6) ≠ 1) (outgoing_injective i (ha.symm.trans hb))

private theorem face_ne (r : Perm D) (hr : isRotation G r) (d : D) : face r d ≠ d := by
  intro h
  have ht := face_tail r hr d
  rw [h] at ht
  exact d.adj.ne ht

private theorem face_sq_ne (r : Perm D) (hr : isRotation G r) (d : D) :
    face r (face r d) ≠ d := by
  intro h
  have h₁ := face_tail r hr d
  have h₂ := face_tail r hr (face r d)
  rw [h] at h₂
  have hs : face r d = d.symm := SimpleGraph.Dart.ext _ _ (Prod.ext h₁ h₂.symm)
  exact rot_ne r hr d.symm hs

private abbrev Face (f : Perm D) := Quotient (SameCycle.setoid f)

private def faceOf (f : Perm D) (d : D) : Face f := Quotient.mk _ d

private theorem faceOf_step (f : Perm D) (d : D) : faceOf f (f d) = faceOf f d :=
  Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl _ _))

private noncomputable def faceDarts {f : Perm D} (c : Face f) : Finset D := by
  classical exact Finset.univ.filter fun d => faceOf f d = c

private theorem faceDarts_total (f : Perm D) [Fintype (Face f)] :
    ∑ c : Face f, (faceDarts c).card = 60 := by
  classical
  simpa only [faceDarts, Finset.mem_univ, Finset.filter_true, Finset.card_univ,
    ← Nat.card_eq_fintype_card, num_darts] using
    Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ (faceOf f)

private theorem faceDarts_lower (r : Perm D) (hr : isRotation G r) (c : Face (face r)) :
    3 ≤ (faceDarts c).card := by
  classical
  induction c using Quotient.inductionOn with
  | _ d =>
    let f := face r
    let A := faceDarts (faceOf f d)
    change 3 ≤ A.card
    have hsub : ({f (f d), f d, d} : Finset D) ⊆ A := by
      simp [A, faceDarts, Finset.insert_subset_iff, faceOf_step]
    have h₁ : f d ≠ d := face_ne r hr d
    have h₂ : f (f d) ≠ d := face_sq_ne r hr d
    have h₃ : f (f d) ≠ f d := fun h => h₁ (f.injective h)
    simpa [Finset.card_insert_of_notMem, h₁, h₂, h₃] using Finset.card_le_card hsub

private theorem face_card_bound (r : Perm D) (hr : isRotation G r) : faces G r ≤ 20 := by
  classical
  let _ := Fintype.ofFinite (Face (face r))
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Face (face r))))
    (fun c _ => faceDarts_lower r hr c)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, faceDarts_total] at h
  change Nat.card (Face (face r)) ≤ 20
  rw [Nat.card_eq_fintype_card]
  omega

private theorem triangular_of_twenty (r : Perm D) (hr : isRotation G r)
    (hf : faces G r = 20) (d : D) : face r (face r (face r d)) = d := by
  classical
  let f := face r
  let _ := Fintype.ofFinite (Face f)
  change Nat.card (Face f) = 20 at hf
  rw [Nat.card_eq_fintype_card] at hf
  change f (f (f d)) = d
  by_contra h₄
  let A := faceDarts (faceOf f d)
  have hsub : ({f (f (f d)), f (f d), f d, d} : Finset D) ⊆ A := by
    simp [A, faceDarts, Finset.insert_subset_iff, faceOf_step]
  have h₁ : f d ≠ d := face_ne r hr d
  have h₂ : f (f d) ≠ d := face_sq_ne r hr d
  have h₃ : f (f d) ≠ f d := fun h => h₁ (f.injective h)
  have h₅ : f (f (f d)) ≠ f d := fun h => h₂ (f.injective h)
  have h₆ : f (f (f d)) ≠ f (f d) := fun h => h₃ (f.injective h)
  have hcard : 4 ≤ A.card := by
    simpa [Finset.card_insert_of_notMem, h₁, h₂, h₃, h₄, h₅, h₆] using
      Finset.card_le_card hsub
  have hlt : (∑ _ : Face f, (3 : ℕ)) < ∑ c : Face f, (faceDarts c).card :=
    Finset.sum_lt_sum (fun c _ => faceDarts_lower r hr c)
      ⟨faceOf f d, Finset.mem_univ _, by change 3 < A.card; omega⟩
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hf, faceDarts_total] at hlt
  omega

private def cross (a b : Fin 6) : Prop := (a.val < 3) ≠ (b.val < 3)

private instance (a b : Fin 6) : Decidable (cross a b) := by
  unfold cross
  infer_instance

private def triangleCorner (a b c : V) : Prop := (a.val ∪ b.val ∪ c.val).card = 3

private theorem triangleCorner_cross : ∀ i a b,
    G.Adj (vertex (neighbor i a)) (vertex (neighbor i b)) →
    (triangleCorner (vertex (neighbor i a)) (vertex i) (vertex (neighbor i b)) ↔ cross a b) := by
  unfold triangleCorner
  decide +kernel

private theorem prism_matchings : ∀ p : Perm (Fin 6),
    (∀ v : Fin 6, ∃ j : Fin 6, (p ^ j.val) 0 = v) →
    (∀ a : Fin 6, p a ≠ a ∧ ((a.val < 3 ↔ (p a).val < 3) ∨ a.val % 3 = (p a).val % 3)) →
    (Finset.univ.filter fun a : Fin 6 => cross a (p a)).card = 2 := by
  decide +kernel

private noncomputable def localPerm (r : Perm D) (hr : isRotation G r) (i : Fin 10) : Perm (Fin 6) :=
  (localDarts i).symm.permCongrHom (r.subtypePerm (fun d => by rw [rot_tail r hr d]))

private theorem localPerm_apply (r : Perm D) (hr : isRotation G r) (i : Fin 10) (a : Fin 6) :
    outgoing i (localPerm r hr i a) = r (outgoing i a) := by
  have h := (localDarts i).apply_symm_apply
    ((r.subtypePerm (fun d => by rw [rot_tail r hr d])) (localDarts i a))
  exact congrArg Subtype.val h

private theorem localPerm_reaches (r : Perm D) (hr : isRotation G r) (i : Fin 10) :
    ∀ v : Fin 6, ∃ j : Fin 6, (localPerm r hr i ^ j.val) 0 = v := by
  let p := localPerm r hr i
  have hc : p.IsCycleOn (Finset.univ : Finset (Fin 6)) := by
    refine ⟨p.bijOn (by simp), ?_⟩
    intro a _ b _
    obtain ⟨z, hz⟩ := (hr (outgoing i a) (outgoing i b)).mpr rfl
    refine ⟨z, outgoing_injective i ?_⟩
    unfold p localPerm
    rw [← map_zpow, subtypePerm_zpow]
    have hz' (d : D) : ((r ^ z) d).fst = vertex i ↔ d.fst = vertex i := by
      rw [(hr d ((r ^ z) d)).mp ⟨z, rfl⟩]
    have h := (localDarts i).apply_symm_apply
      ((r ^ z).subtypePerm hz' (localDarts i a))
    exact (congrArg Subtype.val h).trans hz
  intro v
  obtain ⟨j, hj, hv⟩ := hc.exists_pow_eq (a := 0) (b := v) (by simp) (by simp)
  exact ⟨⟨j, by simpa using hj⟩, hv⟩

private theorem prism_edges : ∀ i a b,
    G.Adj (vertex (neighbor i a)) (vertex (neighbor i b)) →
    (b ≠ a ∧ ((a.val < 3 ↔ b.val < 3) ∨ a.val % 3 = b.val % 3)) := by
  decide +kernel

private def corner (r : Perm D) (d : D) : Prop :=
  triangleCorner d.fst d.snd (face r d).snd

private instance (r : Perm D) (d : D) : Decidable (corner r d) := by
  unfold corner triangleCorner
  infer_instance

private theorem triangle_adjacency (r : Perm D) (hr : isRotation G r)
    (ht : ∀ d, face r (face r (face r d)) = d) (d : D) :
    G.Adj d.fst (face r d).snd := by
  have h₁ := face_tail r hr (face r d)
  have h₂ := face_tail r hr (face r (face r d))
  rw [ht d] at h₂
  simpa only [h₂.symm, h₁] using (face r (face r d)).adj.symm

private theorem corner_step (r : Perm D) (hr : isRotation G r)
    (ht : ∀ d, face r (face r (face r d)) = d) (d : D) :
    corner r (face r d) ↔ corner r d := by
  have h := face_tail r hr (face r (face r d))
  rw [ht d] at h
  unfold corner triangleCorner
  rw [face_tail r hr d, ← h]
  rw [Finset.union_right_comm]
  rw [Finset.union_comm d.snd.val d.fst.val]

private theorem corner_local (r : Perm D) (hr : isRotation G r)
    (ht : ∀ d, face r (face r (face r d)) = d) (i : Fin 10) :
    ((Finset.univ : Finset D).filter fun d => corner r d ∧ d.snd = vertex i).card = 2 := by
  let p := localPerm r hr i
  have h_adj (a : Fin 6) : G.Adj (vertex (neighbor i a)) (vertex (neighbor i (p a))) := by
    have he := triangle_adjacency r hr ht (outgoing i a).symm
    change G.Adj (vertex (neighbor i a)) (r (outgoing i a)).snd at he
    rwa [← localPerm_apply r hr i a] at he
  have heq (a : Fin 6) : corner r (outgoing i a).symm ↔ cross a (p a) := by
    change triangleCorner (vertex (neighbor i a)) (vertex i) (r (outgoing i a)).snd ↔ cross a (p a)
    rw [← localPerm_apply r hr i a]
    exact triangleCorner_cross _ _ _ (h_adj a)
  have h := prism_matchings p (localPerm_reaches r hr i) (fun a => prism_edges _ _ _ (h_adj a))
  refine Eq.trans ?_ h
  symm
  apply Finset.card_bij (fun a _ => (outgoing i a).symm)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ⟨(heq a).mpr ha, rfl⟩
  · intro a _ b _ hab
    exact outgoing_injective i (SimpleGraph.Dart.symm_involutive.injective hab)
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    obtain ⟨a, h₁⟩ := outgoing_surjective i d.symm hd.2
    have h₂ := congrArg SimpleGraph.Dart.symm h₁
    rw [SimpleGraph.Dart.symm_symm] at h₂
    exact ⟨a, by simpa [← heq a, h₂] using hd.1, h₂⟩

private theorem corner_count (r : Perm D) (hr : isRotation G r)
    (ht : ∀ d, face r (face r (face r d)) = d) :
    ((Finset.univ : Finset D).filter (corner r)).card = 20 := by
  classical
  let W := (Finset.univ : Finset D).filter (corner r)
  have hf := Finset.sum_card_fiberwise_eq_card_filter W (Finset.univ : Finset V)
    (fun d : D => d.snd)
  have hcard (v : V) : (W.filter fun d => d.snd = v).card = 2 := by
    obtain ⟨i, rfl⟩ := vertex_surjective v
    simpa only [W, Finset.filter_filter] using corner_local r hr ht i
  simp only [Finset.mem_univ, Finset.filter_true, hcard, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, num_vertices] at hf
  exact hf.symm

private theorem no_triangular_rotation (r : Perm D) (hr : isRotation G r)
    (ht : ∀ d, face r (face r (face r d)) = d) : False := by
  classical
  let f := face r
  let W := (Finset.univ : Finset D).filter (corner r)
  let _ := Fintype.ofFinite (Face f)
  have hp : f ^ 3 = 1 := by
    apply Equiv.ext
    intro d
    rw [show (f ^ 3) d = f (f (f d)) by simp [pow_succ', Equiv.Perm.mul_apply]]
    exact ht d
  have horder : orderOf f ≤ 3 := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hp)
  have hreach (d e : D) (he : faceOf f e = faceOf f d) : ∃ j < 3, (f ^ j) d = e := by
    obtain ⟨j, hj, hje⟩ := (Quotient.exact he).symm.exists_pow_eq'
    exact ⟨j, hj.trans_le horder, hje⟩
  have hnat (d : D) (j : ℕ) : corner r ((f ^ j) d) ↔ corner r d := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (corner_step r hr ht _).trans ih
  have hsame (d e : D) (he : faceOf f e = faceOf f d) : corner r e ↔ corner r d := by
    obtain ⟨j, _, rfl⟩ := hreach d e he
    exact hnat d j
  have hdiv (c : Face f) : 3 ∣ (W.filter fun d => faceOf f d = c).card := by
    induction c using Quotient.inductionOn with
    | _ d =>
      change 3 ∣ (W.filter fun e => faceOf f e = faceOf f d).card
      by_cases hd : corner r d
      · have hset : (W.filter fun e => faceOf f e = faceOf f d) = {f (f d), f d, d} := by
          ext e
          simp only [Finset.mem_filter, W, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨_, he⟩
            obtain ⟨j, hj, rfl⟩ := hreach d e he
            interval_cases j <;> simp [pow_succ', Equiv.Perm.mul_apply]
          · intro he
            have hh : faceOf f e = faceOf f d := by
              rcases he with rfl | rfl | rfl <;> simp only [faceOf_step]
            exact ⟨(hsame d e hh).mpr hd, hh⟩
        have h₁ : f d ≠ d := face_ne r hr d
        have h₂ : f (f d) ≠ d := face_sq_ne r hr d
        have h₃ : f (f d) ≠ f d := fun h => h₁ (f.injective h)
        simp [hset, Finset.card_insert_of_notMem, h₁, h₂, h₃]
      · have hempty : (W.filter fun e => faceOf f e = faceOf f d) = ∅ := by
          simp only [Finset.eq_empty_iff_forall_notMem, Finset.mem_filter, W,
            Finset.mem_univ, true_and]
          exact fun e he => hd ((hsame d e he.2).mp he.1)
        simp [hempty]
  have hsum := Finset.sum_card_fiberwise_eq_card_filter W (Finset.univ : Finset (Face f)) (faceOf f)
  simp only [Finset.mem_univ, Finset.filter_true, W, corner_count r hr ht] at hsum
  have hthree : 3 ∣ 20 := hsum ▸ Finset.dvd_sum (fun c _ => hdiv c)
  omega

private def index (v : V) : Fin 10 := ((List.finRange 10).find? fun i => vertex i == v).getD 0

private def dart (i j : Fin 10) : D :=
  if h : G.Adj (vertex i) (vertex j) then ⟨(vertex i, vertex j), h⟩ else outgoing 0 0

/-! The following rotation was found by an independent simulated annealing search. See
the ten rows below in lexicographic order on the two-element subsets of `Fin 5`. -/
private def order : Fin 10 → List (Fin 10) := ![
  [1,4,6,3,5,2], [0,2,3,8,7,4], [0,7,9,5,3,1], [0,6,9,8,1,2], [0,1,5,6,7,8],
  [0,2,9,6,4,7], [0,8,4,5,9,3], [1,4,8,9,2,5], [1,3,9,7,6,4], [2,7,8,3,6,5]]

private def advance (orders : Fin 10 → List (Fin 10)) (d : D) : D :=
  let i := index d.fst
  let j := index d.snd
  let row := orders i
  dart i (((row.zip (row.drop 1 ++ row.take 1)).lookup j).getD j)

private def witnessRotation : Perm D where
  toFun := advance order
  invFun := advance (fun i => (order i).reverse)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def faceLists : Fin 18 → List (Fin 10) := ![
  [0,1,2], [0,2,7,5], [0,3,6], [0,4,1], [0,5,2,3], [0,6,8,4], [1,3,2], [1,4,5,7],
  [1,7,4,8], [1,8,3], [2,5,9], [2,9,7], [3,8,9], [3,9,6], [4,6,5], [4,7,8,6],
  [5,6,9], [7,9,8]]

private def faceRep (i : Fin 18) : D := dart ((faceLists i)[0]?.getD 0) ((faceLists i)[1]?.getD 0)

private def faceLabel (d : D) : Fin 18 :=
  ((List.finRange 18).find? fun i =>
    let row := faceLists i
    (row.zip (row.drop 1 ++ row.take 1)).contains (index d.fst, index d.snd)).getD 0

private theorem cycle_label_iff {β : Type*} (p : Perm D) (label : D → β) (rep : β → D)
    (hstep : ∀ d, label (p d) = label d)
    (hrep : ∀ d, ∃ j : ℕ, (p ^ j) d = rep (label d)) (x y : D) :
    p.SameCycle x y ↔ label x = label y := by
  have hnat (j : ℕ) (d : D) : label ((p ^ j) d) = label d := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
  constructor
  · intro h
    obtain ⟨j, rfl⟩ := h.exists_nat_pow_eq
    exact (hnat j x).symm
  · intro h
    obtain ⟨j, hj⟩ := hrep x
    obtain ⟨k, hk⟩ := hrep y
    have hx : p.SameCycle x (rep (label x)) := ⟨j, by simpa only [zpow_natCast] using hj⟩
    have hy : p.SameCycle y (rep (label y)) := ⟨k, by simpa only [zpow_natCast] using hk⟩
    rw [h] at hx
    exact hx.trans hy.symm

private theorem witness_isRotation : isRotation G witnessRotation := by
  apply cycle_label_iff witnessRotation (fun d => d.fst) (fun v => outgoing (index v) 0)
  · decide +kernel
  · have h : ∀ d : D, ∃ j : Fin 6, (witnessRotation ^ j.val) d = outgoing (index d.fst) 0 := by
      decide +kernel
    intro d
    obtain ⟨j, hj⟩ := h d
    exact ⟨j.val, hj⟩

private theorem witness_faces : faces G witnessRotation = 18 := by
  let f := face witnessRotation
  have hstep : ∀ d, faceLabel (f d) = faceLabel d := by decide +kernel
  have hrep : ∀ d : D, ∃ j : Fin 4, (f ^ j.val) d = faceRep (faceLabel d) := by decide +kernel
  have hsurj : ∀ i, faceLabel (faceRep i) = i := by decide +kernel
  have hiff := cycle_label_iff f faceLabel faceRep hstep (fun d =>
    let ⟨j, hj⟩ := hrep d
    ⟨j.val, hj⟩)
  let label : Face f → Fin 18 := Quotient.lift faceLabel (fun a b h => (hiff a b).mp h)
  have hinj : Function.Injective label := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b =>
        intro h
        exact Quotient.sound ((hiff a b).mpr h)
  have honto : Function.Surjective label := fun i => ⟨faceOf f (faceRep i), hsurj i⟩
  change Nat.card (Face f) = 18
  simpa using Nat.card_congr (Equiv.ofBijective label ⟨hinj, honto⟩)

theorem firstCase : genus 5 2 = 2 := by
  unfold genus orientableGenus
  rw [num_darts, if_neg (by decide : (60 : ℕ) ≠ 0), num_vertices]
  let S : Set ℕ := {g | ∃ r : Perm D, isRotation G r ∧ 2 + 60 / 2 = 2 * g + 10 + faces G r}
  change sInf S = 2
  have hupper : 2 ∈ S := by
    exact ⟨witnessRotation, witness_isRotation, by rw [witness_faces]⟩
  refine le_antisymm (Nat.sInf_le hupper) ?_
  obtain ⟨r, hr, hg⟩ := Nat.sInf_mem (show S.Nonempty from ⟨2, hupper⟩)
  have hbound := face_card_bound r hr
  by_contra hlt
  have hf : faces G r = 20 := by omega
  exact no_triangular_rotation r hr (triangular_of_twenty r hr hf)

end JohnsonGenusFirstCase

-- A genus-two embedding was previously given by Parcly Taxel (Mathematics SE 4651074).
theorem OMA.solution : OMA.R_mo_106746_R1.H1 := JohnsonGenusFirstCase.firstCase

#print axioms OMA.solution
