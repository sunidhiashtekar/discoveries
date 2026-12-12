import OMAReductions.R_mo_157894_R1

/- The general face bounds are direct dart counts. The exceptional genus-two case
   uses the octahedral rotation obstruction, following the triangular-embedding
   approach of Timothy Sun (MathOverflow 161567). -/

namespace MultipartiteGenus

open OMA.S_mo_157894 Equiv Equiv.Perm
open scoped BigOperators

abbrev RightDart := {p : Fin 6 × Fin 6 // p.1.val / 2 ≠ p.2.val / 2}

def dartCases (m : ℕ) : Dart m ≃ (Fin m × Fin 6) ⊕ (Fin 6 × Fin m) ⊕ RightDart where
  toFun
    | ⟨(.inl a, .inr b), _⟩ => .inl (a,b)
    | ⟨(.inr a, .inl b), _⟩ => .inr (.inl (a,b))
    | ⟨(.inr a, .inr b), h⟩ => .inr (.inr ⟨(a,b), by simpa [part] using h⟩)
    | ⟨(.inl _, .inl _), h⟩ => False.elim (h rfl)
  invFun
    | .inl (a,b) => ⟨(.inl a, .inr b), by simp [part, Nat.add_comm 1]⟩
    | .inr (.inl (a,b)) => ⟨(.inr a, .inl b), by simp [part]⟩
    | .inr (.inr ⟨(a,b), h⟩) => ⟨(.inr a, .inr b), by simpa [part] using h⟩
  left_inv d := by
    rcases d with ⟨⟨a,b⟩,h⟩
    cases a <;> cases b
    · exact (h rfl).elim
    · rfl
    · rfl
    · rfl
  right_inv d := by
    rcases d with ⟨a,b⟩ | (⟨a,b⟩ | ⟨⟨a,b⟩,h⟩) <;> rfl

theorem dartCard (m : ℕ) : Fintype.card (Dart m) = 12 * m + 24 := by
  have hr : Fintype.card RightDart = 24 := by decide
  rw [Fintype.card_congr (dartCases m)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hr]
  omega

def isRight {m : ℕ} : Vertex m → Bool
  | .inl _ => false
  | .inr _ => true

def rightDarts (m : ℕ) : Finset (Dart m) :=
  Finset.univ.filter fun d => isRight d.val.1 && isRight d.val.2

theorem rightDarts_mem {m : ℕ} (d : Dart m) : d ∈ rightDarts m ↔
    isRight d.val.1 = true ∧ isRight d.val.2 = true := by simp [rightDarts]

theorem rightDartsCard (m : ℕ) : (rightDarts m).card = 24 := by
  have hr : Fintype.card RightDart = 24 := by decide
  rw [← hr]
  let e : ↥(rightDarts m) ≃ RightDart :=
    { toFun := fun d => by
        have hd := (rightDarts_mem d.val).mp d.property
        rcases d with ⟨⟨⟨a | a, b | b⟩, h⟩, hm⟩
        · exact (Bool.false_ne_true hd.1).elim
        · exact (Bool.false_ne_true hd.1).elim
        · exact (Bool.false_ne_true hd.2).elim
        · exact ⟨(a,b), by simpa [part] using h⟩
      invFun := fun d => ⟨(dartCases m).symm (.inr (.inr d)), by
        rcases d with ⟨⟨a,b⟩,h⟩
        exact (rightDarts_mem _).mpr ⟨rfl, rfl⟩⟩
      left_inv := fun d => by
        have hd := (rightDarts_mem d.val).mp d.property
        rcases d with ⟨⟨⟨a | a, b | b⟩, h⟩, hm⟩
        · exact (Bool.false_ne_true hd.1).elim
        · exact (Bool.false_ne_true hd.1).elim
        · exact (Bool.false_ne_true hd.2).elim
        · rfl
      right_inv := fun d => by
        rcases d with ⟨⟨a,b⟩,h⟩
        rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

def facePerm {m : ℕ} (rot : Perm (Dart m)) : Perm (Dart m) := (reverse m).trans rot

theorem face_source {m : ℕ} (rot : Perm (Dart m))
    (hrot : ∀ d e, rot.SameCycle d e ↔ d.val.1 = e.val.1) (d : Dart m) :
    (facePerm rot d).val.1 = d.val.2 := by
  exact (hrot (rot (reverse m d)) (reverse m d)).mp
    (sameCycle_apply_left.mpr (SameCycle.refl _ _))

theorem rot_ne_self {m : ℕ} (rot : Perm (Dart m))
    (hrot : ∀ d e, rot.SameCycle d e ↔ d.val.1 = e.val.1) (d : Dart m) : rot d ≠ d := by
  intro hf
  let a : Fin 6 := match d.val.1 with | .inl _ => 0 | .inr b => if b.val < 2 then 2 else 0
  let b : Fin 6 := match d.val.1 with | .inl _ => 1 | .inr b => if b.val < 2 then 3 else 1
  have h₀ : ∀ i : Fin 6, i.val / 2 ≠ ((if i.val < 2 then 2 else 0) : Fin 6).val / 2 :=
    by decide
  have h₃ : ∀ i : Fin 6, i.val / 2 ≠ ((if i.val < 2 then 3 else 1) : Fin 6).val / 2 :=
    by decide
  have ha : part d.val.1 ≠ part (Sum.inr a : Vertex m) := by
    cases h : d.val.1 with
    | inl i => simp [a, h, part]
    | inr i => simpa [a, h, part] using h₀ i
  have hb : part d.val.1 ≠ part (Sum.inr b : Vertex m) := by
    cases h : d.val.1 with
    | inl i => simp [b, h, part]
    | inr i => simpa [b, h, part] using h₃ i
  have hab : a ≠ b := by
    cases h : d.val.1 with
    | inl i => simp [a, b, h]
    | inr i => fin_cases i <;> simp [a,b,h]
  let ea : Dart m := ⟨(d.val.1,.inr a), ha⟩
  let eb : Dart m := ⟨(d.val.1,.inr b), hb⟩
  have h₁ : d = ea := ((hrot d ea).mpr rfl).eq_of_left hf
  have h₂ : d = eb := ((hrot d eb).mpr rfl).eq_of_left hf
  exact hab (Sum.inr.inj (congrArg (fun e : Dart m => e.val.2) (h₁.symm.trans h₂)))

theorem face_ne_self {m : ℕ} (rot : Perm (Dart m))
    (hrot : ∀ d e, rot.SameCycle d e ↔ d.val.1 = e.val.1) (d : Dart m) :
    facePerm rot d ≠ d := by
  intro h
  have hst := face_source rot hrot d
  rw [h] at hst
  exact d.property (congrArg part hst)

theorem face_sq_ne_self {m : ℕ} (rot : Perm (Dart m))
    (hrot : ∀ d e, rot.SameCycle d e ↔ d.val.1 = e.val.1) (d : Dart m) :
    facePerm rot (facePerm rot d) ≠ d := by
  intro h
  have h₁ := face_source rot hrot d
  have h₂ := face_source rot hrot (facePerm rot d)
  rw [h] at h₂
  have hrev : facePerm rot d = reverse m d := Subtype.ext (Prod.ext h₁ h₂.symm)
  exact rot_ne_self rot hrot (reverse m d) hrev

theorem crossRight {m : ℕ} {d : Dart m} (h : d ∉ rightDarts m) :
    isRight d.val.1 = !isRight d.val.2 := by
  rw [rightDarts_mem] at h
  rcases d with ⟨⟨a | a, b | b⟩, hd⟩
  · exact (hd rfl).elim
  · rfl
  · rfl
  · exact (h ⟨rfl,rfl⟩).elim

abbrev Face {m : ℕ} (f : Perm (Dart m)) := Quotient (SameCycle.setoid f)

def faceOf {m : ℕ} (f : Perm (Dart m)) (d : Dart m) : Face f := Quotient.mk _ d

theorem faceOf_step {m : ℕ} (f : Perm (Dart m)) (d : Dart m) : faceOf f (f d) = faceOf f d :=
  Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl _ _))

noncomputable def faceDarts {m : ℕ} {f : Perm (Dart m)} (c : Face f) : Finset (Dart m) := by
  classical exact Finset.univ.filter fun d => faceOf f d = c

theorem faceDarts_mem {m : ℕ} {f : Perm (Dart m)} (c : Face f) (d : Dart m) :
    d ∈ faceDarts c ↔ faceOf f d = c := by classical simp [faceDarts]

theorem faceDarts_total {m : ℕ} (f : Perm (Dart m)) [Fintype (Face f)] :
    ∑ c : Face f, (faceDarts c).card = 12 * m + 24 := by
  classical
  simpa only [faceDarts, Finset.mem_univ, Finset.filter_true, Finset.card_univ, dartCard] using
    Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ (faceOf f)

theorem largeFace {m : ℕ} (rot : Perm (Dart m))
    (hrot : ∀ d e, rot.SameCycle d e ↔ d.val.1 = e.val.1) :
    ∀ c : Face (facePerm rot), 3 ≤ (faceDarts c).card ∧
      4 ≤ (faceDarts c).card + ((faceDarts c) ∩ rightDarts m).card := by
  classical
  intro c
  induction c using Quotient.inductionOn with
  | _ d =>
    let f := facePerm rot
    change 3 ≤ (faceDarts (faceOf f d)).card ∧
      4 ≤ (faceDarts (faceOf f d)).card + ((faceDarts (faceOf f d)) ∩ rightDarts m).card
    let A := faceDarts (faceOf f d)
    change 3 ≤ A.card ∧ 4 ≤ A.card + (A ∩ rightDarts m).card
    have hA (e : Dart m) : e ∈ A ↔ faceOf f e = faceOf f d := faceDarts_mem _ _
    have hd : d ∈ A := (hA _).mpr rfl
    have hfd : f d ∈ A := (hA _).mpr (faceOf_step _ _)
    have hffd : f (f d) ∈ A := (hA _).mpr (by rw [faceOf_step, faceOf_step])
    have hfffd : f (f (f d)) ∈ A := (hA _).mpr (by rw [faceOf_step, faceOf_step, faceOf_step])
    have h₁ : f d ≠ d := face_ne_self rot hrot d
    have h₂ : f (f d) ≠ d := face_sq_ne_self rot hrot d
    have h₃ : f (f d) ≠ f d := fun h => h₁ (f.injective h)
    have hcard : 3 ≤ A.card := by
      have hsub : ({f (f d),f d,d} : Finset (Dart m)) ⊆ A := by
        simp [Finset.insert_subset_iff, hd, hfd, hffd]
      simpa [Finset.card_insert_of_notMem, h₁,h₂,h₃] using Finset.card_le_card hsub
    refine ⟨hcard, ?_⟩
    by_cases hright : (A ∩ rightDarts m).Nonempty
    · have := Finset.card_pos.mpr hright
      omega
    have hcross (e : Dart m) (he : e ∈ A) : isRight e.val.1 = !isRight (f e).val.1 := by
      change isRight e.val.1 = !isRight (facePerm rot e).val.1
      rw [face_source rot hrot]
      exact crossRight (fun hr => hright ⟨e, Finset.mem_inter.mpr ⟨he,hr⟩⟩)
    have h₄ : f (f (f d)) ≠ d := by
      intro h
      have h₅ := hcross d hd
      have h₆ := hcross (f d) hfd
      have h₇ := hcross (f (f d)) hffd
      rw [h] at h₇
      simp [h₆,h₇] at h₅
    have h₅ : f (f (f d)) ≠ f d := fun h => h₂ (f.injective h)
    have h₆ : f (f (f d)) ≠ f (f d) := fun h => h₁ (f.injective (f.injective h))
    have hsub : ({f (f (f d)),f (f d),f d,d} : Finset (Dart m)) ⊆ A := by
      simp [Finset.insert_subset_iff, hd, hfd, hffd, hfffd]
    have hcard' : 4 ≤ A.card := by
      simpa [Finset.card_insert_of_notMem, h₁,h₂,h₃,h₄,h₅,h₆] using Finset.card_le_card hsub
    omega

theorem faceCount_bounds {m : ℕ} (rot : Perm (Dart m))
    (hrot : ∀ d e, rot.SameCycle d e ↔ d.val.1 = e.val.1) :
    3 * Nat.card (Face (facePerm rot)) ≤ 12 * m + 24 ∧
      4 * Nat.card (Face (facePerm rot)) ≤ 12 * m + 48 := by
  classical
  let f := facePerm rot
  let _ := Fintype.ofFinite (Face f)
  have hsum := faceDarts_total f
  have hright : ∑ c : Face f, (faceDarts c ∩ rightDarts m).card = 24 := by
    have hfilter (c : Face f) : (faceDarts c ∩ rightDarts m) =
        (rightDarts m).filter (fun d => faceOf f d = c) := by
      ext d
      simp [faceDarts, and_comm]
    simpa only [hfilter, Finset.mem_univ, Finset.filter_true, rightDartsCard] using
      Finset.sum_card_fiberwise_eq_card_filter (rightDarts m) Finset.univ (faceOf f)
  have h₃ := Finset.sum_le_sum (s := (Finset.univ : Finset (Face f)))
    (fun c _ => (largeFace rot hrot c).1)
  have h₄ := Finset.sum_le_sum (s := (Finset.univ : Finset (Face f)))
    (fun c _ => (largeFace rot hrot c).2)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib,
    hsum, hright] at h₃ h₄
  change 3 * Nat.card (Face f) ≤ 12 * m + 24 ∧ 4 * Nat.card (Face f) ≤ 12 * m + 48
  rw [Nat.card_eq_fintype_card]
  omega

def genusBound : ℕ → ℕ
  | 0 => 0
  | 1 | 2 => 1
  | 3 => 2
  | 4 => 3
  | m => m-2

/-- The sharp lower bound in every case except the genus-two triangulation question at `m = 4`. -/
theorem lower_except_four {m g : ℕ} (h : realizes m g) (hm : m ≠ 4) :
    genusBound m ≤ g := by
  obtain ⟨rot, hrot, hEuler⟩ := h
  have hf := faceCount_bounds rot hrot
  change m + 6 + Nat.card (Face (facePerm rot)) + 2*g = 2 + (6*m + 12) at hEuler
  rcases m with _ | _ | _ | _ | _ | m <;> simp_all [genusBound] <;> omega

theorem triangular_at_twenty_four_faces (rot : Perm (Dart 4))
    (hrot : ∀ d e, rot.SameCycle d e ↔ d.val.1 = e.val.1)
    (hfaces : Nat.card (Face (facePerm rot)) = 24) (d : Dart 4) :
    facePerm rot (facePerm rot (facePerm rot d)) = d := by
  classical
  let f := facePerm rot
  let _ := Fintype.ofFinite (Face f)
  change f (f (f d)) = d
  change Nat.card (Face f) = 24 at hfaces
  rw [Nat.card_eq_fintype_card] at hfaces
  by_contra h₄
  let A := faceDarts (faceOf f d)
  have hA (e : Dart 4) : e ∈ A ↔ faceOf f e = faceOf f d := faceDarts_mem _ _
  have hd : d ∈ A := (hA _).mpr rfl
  have hfd : f d ∈ A := (hA _).mpr (faceOf_step _ _)
  have hffd : f (f d) ∈ A := (hA _).mpr (by rw [faceOf_step, faceOf_step])
  have hfffd : f (f (f d)) ∈ A := (hA _).mpr (by rw [faceOf_step, faceOf_step, faceOf_step])
  have h₁ : f d ≠ d := face_ne_self rot hrot d
  have h₂ : f (f d) ≠ d := face_sq_ne_self rot hrot d
  have h₃ : f (f d) ≠ f d := fun h => h₁ (f.injective h)
  have h₅ : f (f (f d)) ≠ f d := fun h => h₂ (f.injective h)
  have h₆ : f (f (f d)) ≠ f (f d) := fun h => h₁ (f.injective (f.injective h))
  have hsub : ({f (f (f d)),f (f d),f d,d} : Finset (Dart 4)) ⊆ A := by
    simp [Finset.insert_subset_iff, hd, hfd, hffd, hfffd]
  have hcard : 4 ≤ A.card := by
    simpa [Finset.card_insert_of_notMem, h₁,h₂,h₃,h₄,h₅,h₆] using Finset.card_le_card hsub
  have hlt : (∑ _ : Face f, (3 : ℕ)) < ∑ c : Face f, (faceDarts c).card :=
    Finset.sum_lt_sum (fun c _ => (largeFace rot hrot c).1)
      ⟨faceOf f d, Finset.mem_univ _, by change 3 < A.card; omega⟩
  have hsum := faceDarts_total f
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hfaces, hsum] at hlt
  omega

end MultipartiteGenus

namespace MultipartiteGenus

abbrev OctahedronPerm := Equiv.Perm (Fin 6)

/-- A directed Hamilton cycle in the octahedral graph with opposite pairs `01`, `23`, `45`. -/
def octahedronCycle (p : OctahedronPerm) : Prop :=
  (∀ v : Fin 6, v.val / 2 ≠ (p v).val / 2) ∧
  ∀ i : Fin 5, (p ^ (i.val + 1)) 0 ≠ 0

instance (p : OctahedronPerm) : Decidable (octahedronCycle p) := by
  unfold octahedronCycle
  infer_instance

/-- Two cycles share neither a directed edge nor mutually reversed consecutive edges. -/
def fitAt (p q : OctahedronPerm) (v : Fin 6) : Prop :=
  p v ≠ q v ∧ ¬ (q (p (p v)) = p v ∧ q (p v) = v)

instance (p q : OctahedronPerm) (v : Fin 6) : Decidable (fitAt p q v) := by
  unfold fitAt
  infer_instance

def fit (p q : OctahedronPerm) : Bool := (List.finRange 6).all fun v => decide (fitAt p q v)

def octahedronOptions (v : Fin 6) : Finset OctahedronPerm :=
  Finset.univ.filter fun p => p 0 = v ∧ octahedronCycle p

def fourCover : Prop :=
  ∃ a ∈ octahedronOptions 2, ∃ b ∈ octahedronOptions 3, fit a b = true ∧
  ∃ c ∈ octahedronOptions 4, fit a c = true ∧ fit b c = true ∧
  ∃ d ∈ octahedronOptions 5, fit a d = true ∧ fit b d = true ∧ fit c d = true

instance : Decidable fourCover := by
  unfold fourCover
  infer_instance

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem no_fourCover : ¬ fourCover := by decide

theorem fit_true {p q : OctahedronPerm} (h : ∀ v, fitAt p q v) : fit p q = true := by
  simp [fit, h]

theorem options_mem {p : OctahedronPerm} {v : Fin 6}
    (hc : octahedronCycle p) (hv : p 0 = v) : p ∈ octahedronOptions v := by
  simp [octahedronOptions, hc, hv]

theorem no_octahedral_four_cover {a b c d : OctahedronPerm}
    (ha : octahedronCycle a) (hb : octahedronCycle b)
    (hc : octahedronCycle c) (hd : octahedronCycle d)
    (h₂ : a 0 = 2) (h₃ : b 0 = 3) (h₄ : c 0 = 4) (h₅ : d 0 = 5)
    (hab : ∀ v, fitAt a b v) (hac : ∀ v, fitAt a c v) (had : ∀ v, fitAt a d v)
    (hbc : ∀ v, fitAt b c v) (hbd : ∀ v, fitAt b d v) (hcd : ∀ v, fitAt c d v) : False := by
  exact no_fourCover ⟨a, options_mem ha h₂, b, options_mem hb h₃, fit_true hab,
    c, options_mem hc h₄, fit_true hac, fit_true hbc, d, options_mem hd h₅,
    fit_true had, fit_true hbd, fit_true hcd⟩

end MultipartiteGenus

namespace MultipartiteGenus

open OMA.S_mo_157894 Equiv Equiv.Perm

abbrev RotationConditions (rot : Perm (Dart 4)) :=
  ∀ d e, rot.SameCycle d e ↔ d.val.1 = e.val.1

theorem rotation_period (rot : Perm (Dart 4)) (hrot : RotationConditions rot)
    (d : Dart 4) (k : ℕ) (h : (rot ^ k) d = d) :
    (if isRight d.val.1 then 8 else 6) ∣ k := by
  classical
  have hmove := rot_ne_self rot hrot d
  have hmem : d ∈ (rot.cycleOf d).support := (mem_support_cycleOf_iff' hmove).mpr SameCycle.rfl
  have hcard : (rot.cycleOf d).support.card = if isRight d.val.1 then 8 else 6 := by
    have hs : (rot.cycleOf d).support = Finset.univ.filter (fun e : Dart 4 => d.val.1 = e.val.1) := by
      ext e
      simp [mem_support_cycleOf_iff' hmove, hrot]
    rw [hs]
    exact (show ∀ d : Dart 4, (Finset.univ.filter (fun e : Dart 4 => d.val.1 = e.val.1)).card =
      if isRight d.val.1 then 8 else 6 by decide) d
  simpa only [hcard] using ((isCycleOn_support_cycleOf rot d).pow_apply_eq hmem).mp h

def leftToRight (a : Fin 4) (u : Fin 6) : Dart 4 :=
  ⟨(.inl a, .inr u), by simp [part, Nat.add_comm 1]⟩

def rightToLeft (u : Fin 6) (a : Fin 4) : Dart 4 :=
  ⟨(.inr u, .inl a), by simp [part]⟩

def rightToRight (u v : Fin 6) (h : u.val / 2 ≠ v.val / 2) : Dart 4 :=
  ⟨(.inr u, .inr v), by simpa [part] using h⟩

def leftNeighbors (i : Fin 4) : Fin 6 ≃ {d : Dart 4 // d.val.1 = Sum.inl i} where
  toFun u := ⟨leftToRight i u, rfl⟩
  invFun d := by
    rcases d with ⟨⟨⟨a,b⟩,h⟩,ha⟩
    change a = Sum.inl i at ha
    subst a
    cases b with
    | inl j => exact (h rfl).elim
    | inr u => exact u
  left_inv _ := rfl
  right_inv d := by
    rcases d with ⟨⟨⟨a,b⟩,h⟩,ha⟩
    change a = Sum.inl i at ha
    subst a
    cases b with
    | inl j => exact (h rfl).elim
    | inr u => rfl

theorem rotSource (rot : Perm (Dart 4)) (hrot : RotationConditions rot) (d : Dart 4) :
    (rot d).val.1 = d.val.1 :=
  (hrot _ _).mp (sameCycle_apply_left.mpr (SameCycle.refl _ _))

def leftCycle (rot : Perm (Dart 4)) (hrot : RotationConditions rot) (i : Fin 4) : OctahedronPerm :=
  ((leftNeighbors i).trans (rot.subtypePerm fun d => by rw [rotSource rot hrot d])).trans
    (leftNeighbors i).symm |>.symm

theorem leftCycle_rotate (rot : Perm (Dart 4)) (hrot : RotationConditions rot)
    (i : Fin 4) (u : Fin 6) : rot (leftToRight i (leftCycle rot hrot i u)) = leftToRight i u := by
  let R := rot.subtypePerm (p := fun d => d.val.1 = Sum.inl i) (fun d => by rw [rotSource rot hrot d])
  change rot (leftToRight i ((leftNeighbors i).symm (R.symm (leftNeighbors i u)))) = leftToRight i u
  have h := (leftNeighbors i).apply_symm_apply (R.symm (leftNeighbors i u))
  exact (congrArg (fun d => rot d.val) h).trans
    (congrArg Subtype.val (R.apply_symm_apply (leftNeighbors i u)))

theorem leftCycle_period (rot : Perm (Dart 4)) (hrot : RotationConditions rot)
    (i : Fin 4) (u : Fin 6) (k : ℕ) (h : (leftCycle rot hrot i ^ k) u = u) : 6 ∣ k := by
  let p := leftCycle rot hrot i
  have hpow (n : ℕ) : (rot ^ n) (leftToRight i ((p ^ n) u)) = leftToRight i u := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        (rot ^ (n + 1)) (leftToRight i ((p ^ (n + 1)) u)) =
            (rot ^ n) (rot (leftToRight i (p ((p ^ n) u)))) := by
              rw [pow_succ rot n, pow_succ' p n, mul_apply, mul_apply]
        _ = leftToRight i u := by rw [leftCycle_rotate rot hrot, ih]
  have hfix : (rot ^ k) (leftToRight i u) = leftToRight i u := by
    simpa only [p, h] using hpow k
  exact rotation_period rot hrot (leftToRight i u) k hfix

structure TriangleLink (rot : Perm (Dart 4)) (i : Fin 4) (u v : Fin 6) : Prop where
  adjacent : u.val / 2 ≠ v.val / 2
  outward : rot (rightToLeft u i) = rightToRight u v adjacent
  inward : rot (rightToRight v u (Ne.symm adjacent)) = rightToLeft v i

theorem triangleLink (rot : Perm (Dart 4)) (hrot : RotationConditions rot)
    (htri : ∀ d, facePerm rot (facePerm rot (facePerm rot d)) = d)
    (i : Fin 4) (u : Fin 6) : TriangleLink rot i u (leftCycle rot hrot i u) := by
  let d := leftToRight i u
  let f := facePerm rot
  let e := f d
  let t := f e
  have hef : e.val.1 = Sum.inr u := face_source rot hrot d
  have hnotice : f t = d := htri d
  have htf : t.val.2 = Sum.inl i := by
    have h := face_source rot hrot t
    change (f t).val.1 = t.val.2 at h
    rw [hnotice] at h
    exact h.symm
  have htt : t.val.1 = e.val.2 := face_source rot hrot e
  have ⟨v, hv⟩ : ∃ v : Fin 6, t.val.1 = Sum.inr v := by
    cases heq : t.val.1 with
    | inl a => exact (t.property (by rw [heq, htf]; rfl)).elim
    | inr v => exact ⟨v, rfl⟩
  have ht : t = rightToLeft v i := Subtype.ext (Prod.ext hv htf)
  have hback : rot (leftToRight i v) = leftToRight i u := by
    rw [ht] at hnotice
    exact hnotice
  have hvp : v = leftCycle rot hrot i u := by
    apply Sum.inr.inj (α := Fin 4)
    exact congrArg (fun d : Dart 4 => d.val.2)
      (rot.injective (hback.trans (leftCycle_rotate rot hrot i u).symm))
  have hadj : u.val / 2 ≠ v.val / 2 := by
    have h := e.property
    rw [hef, ← htt, hv] at h
    simpa [part] using h
  have he : e = rightToRight u v hadj := Subtype.ext (Prod.ext hef (htt.symm.trans hv))
  have hout : rot (rightToLeft u i) = rightToRight u v hadj := he
  have hin : rot (rightToRight v u (Ne.symm hadj)) = rightToLeft v i := by
    have he' : f e = rightToLeft v i := ht
    rw [he] at he'
    exact he'
  rw [← hvp]
  exact ⟨hadj, hout, hin⟩

theorem fit_cycles (rot : Perm (Dart 4)) (hrot : RotationConditions rot)
    (htri : ∀ d, facePerm rot (facePerm rot (facePerm rot d)) = d)
    {i j : Fin 4} (hij : i ≠ j) (u : Fin 6) :
    fitAt (leftCycle rot hrot i) (leftCycle rot hrot j) u := by
  let p := leftCycle rot hrot i
  let q := leftCycle rot hrot j
  have a := triangleLink rot hrot htri i u
  constructor
  · intro h
    have b := triangleLink rot hrot htri j u
    change p u = q u at h
    have ex : rightToRight u (p u) a.adjacent = rightToRight u (q u) b.adjacent :=
      Subtype.ext (Prod.ext rfl (congrArg Sum.inr h))
    have he := rot.injective (a.outward.trans (ex.trans b.outward.symm))
    exact hij (Sum.inl.inj (congrArg (fun d : Dart 4 => d.val.2) he))
  · rintro ⟨hc, hd⟩
    change q (p (p u)) = p u at hc
    change q (p u) = u at hd
    let v := p u
    let w := p v
    have b := triangleLink rot hrot htri i v
    have c := triangleLink rot hrot htri j w
    have d := triangleLink rot hrot htri j v
    let X := rightToRight v u (Ne.symm a.adjacent)
    let Y := rightToRight v w b.adjacent
    have hX : rot X = rightToLeft v i := a.inward
    have hY : rot (rightToLeft v i) = Y := b.outward
    have hZ : rot Y = rightToLeft v j := by
      have he : Y = rightToRight (q w) w (Ne.symm c.adjacent) :=
        Subtype.ext (Prod.ext (congrArg Sum.inr hc.symm) rfl)
      have he' : rightToLeft (q w) j = rightToLeft v j := congrArg (fun a => rightToLeft a j) hc
      exact (congrArg rot he).trans (c.inward.trans he')
    have hW : rot (rightToLeft v j) = X := by
      have he : rightToRight v (q v) d.adjacent = X :=
        Subtype.ext (Prod.ext rfl (congrArg Sum.inr hd))
      exact d.outward.trans he
    have hp : (rot ^ 4) X = X := by
      change rot (rot (rot (rot X))) = X
      rw [hX, hY, hZ, hW]
    exact (by decide : ¬ 8 ∣ 4) (rotation_period rot hrot X 4 hp)

theorem no_triangular_rotation (rot : Perm (Dart 4)) (hrot : RotationConditions rot)
    (htri : ∀ d, facePerm rot (facePerm rot (facePerm rot d)) = d) : False := by
  let p := leftCycle rot hrot
  have hcycle (i : Fin 4) : octahedronCycle (p i) := by
    refine ⟨fun u => (triangleLink rot hrot htri i u).adjacent, ?_⟩
    intro k h
    have hdvd := leftCycle_period rot hrot i 0 (k.val + 1) h
    have hval := k.isLt
    omega
  have hval (i : Fin 4) : 2 ≤ (p i 0).val := by
    have h := (hcycle i).1 0
    change 0 ≠ (p i 0).val / 2 at h
    omega
  let choices (i : Fin 4) : Fin 4 := ⟨(p i 0).val - 2, by have := (p i 0).isLt; omega⟩
  have chooseInj : Function.Injective choices := by
    intro i j h
    by_contra hne
    have heq := congrArg Fin.val h
    change (p i 0).val - 2 = (p j 0).val - 2 at heq
    have hi := hval i
    have hj := hval j
    have he : p i 0 = p j 0 := Fin.ext (by omega)
    exact (fit_cycles rot hrot htri hne 0).1 he
  have hsurj := Finite.surjective_of_injective chooseInj
  obtain ⟨a, ha⟩ := hsurj 0
  obtain ⟨b, hb⟩ := hsurj 1
  obtain ⟨c, hc⟩ := hsurj 2
  obtain ⟨d, hd⟩ := hsurj 3
  have hnext (i k : Fin 4) (h : choices i = k) : (p i 0).val = k.val + 2 := by
    have hx := congrArg Fin.val h
    change (p i 0).val - 2 = k.val at hx
    have := hval i
    omega
  have hne {i j k l : Fin 4} (h₁ : choices i = k) (h₂ : choices j = l) (h : k ≠ l) : i ≠ j :=
    fun h' => h (h₁.symm.trans (h' ▸ h₂))
  exact no_octahedral_four_cover (hcycle a) (hcycle b) (hcycle c) (hcycle d)
    (Fin.ext (hnext a 0 ha)) (Fin.ext (hnext b 1 hb))
    (Fin.ext (hnext c 2 hc)) (Fin.ext (hnext d 3 hd))
    (fit_cycles rot hrot htri (hne ha hb (by decide)))
    (fit_cycles rot hrot htri (hne ha hc (by decide)))
    (fit_cycles rot hrot htri (hne ha hd (by decide)))
    (fit_cycles rot hrot htri (hne hb hc (by decide)))
    (fit_cycles rot hrot htri (hne hb hd (by decide)))
    (fit_cycles rot hrot htri (hne hc hd (by decide)))

theorem lower_bound {m g : ℕ} (h : realizes m g) : genusBound m ≤ g := by
  by_cases hm : m = 4
  · subst m
    obtain ⟨rot, hrot, hEuler⟩ := h
    have hCount := (faceCount_bounds rot hrot).1
    change 10 + Nat.card (Face (facePerm rot)) + 2*g = 38 at hEuler
    change 3 ≤ g
    by_contra hg
    have hfaces : Nat.card (Face (facePerm rot)) = 24 := by omega
    exact no_triangular_rotation rot hrot (triangular_at_twenty_four_faces rot hrot hfaces)
  · exact lower_except_four h hm

end MultipartiteGenus

/-- The exact lower-bound step of the genus reduction. -/
theorem OMA.solution : OMA.R_mo_157894_R1.H3 := by
  intro m g h
  have bound := MultipartiteGenus.lower_bound h
  rcases m with _ | _ | _ | _ | _ | m <;> exact bound
