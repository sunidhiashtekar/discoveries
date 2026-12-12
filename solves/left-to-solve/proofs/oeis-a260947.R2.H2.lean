import OMAReductions.R_oeis_a260947_R2

-- uses note #1937577
-- uses note #50078

-- uses note #50078
/- The modular starting triple is due to @i-kacba. The private proof sections
below are from upstream reductions/oeis-a260947.R1.lean, Git blob
c228e33c80cc5409f2d3b9dbfe786fb49611c8ea. -/
namespace PrimitiveRootSums.StartingTriple

open Finset Function

private def avoids (q x y a : ℕ) : Prop :=
  ¬ q ∣ a ∧ ¬ q ∣ a + x ∧ ¬ q ∣ a + y ∧ ¬ q ∣ 3 * a + x + y

private theorem local_avoid {q x y : ℕ} (hq : q.Prime) (hx : 2 ∣ x) (hy : 2 ∣ y)
    (h3 : q = 3 → ¬ 3 ∣ x + y) : ∃ a : ℕ, avoids q x y a := by
  by_cases h2 : q = 2
  · subst q
    refine ⟨1, ?_⟩
    unfold avoids
    omega
  by_cases hq3 : q = 3
  · have hsum := h3 hq3
    subst q
    by_cases h : x % 3 ≠ 2 ∧ y % 3 ≠ 2
    · refine ⟨1, ?_⟩
      unfold avoids
      omega
    · refine ⟨2, ?_⟩
      unfold avoids
      omega
  have hq5 : 5 ≤ q := by
    have := hq.two_le
    have h4 : q ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hq)
    omega
  let : Fact q.Prime := ⟨hq⟩
  let bad : Finset (ZMod q) := {0, -(x : ZMod q), -(y : ZMod q), -((x : ZMod q) + y) / 3}
  have hbad : bad.card ≤ 4 := by
    unfold bad
    calc
      _ ≤ (({-(x : ZMod q), -(y : ZMod q), -((x : ZMod q) + y) / 3} : Finset _).card + 1) :=
        Finset.card_insert_le _ _
      _ ≤ 4 := by
        have h₁ := Finset.card_insert_le (-(x : ZMod q)) ({-(y : ZMod q), -((x : ZMod q) + y) / 3} : Finset _)
        have h₂ := Finset.card_insert_le (-(y : ZMod q)) ({-((x : ZMod q) + y) / 3} : Finset _)
        simp only [Finset.card_singleton] at h₂
        omega
  obtain ⟨a, ha⟩ : ∃ a : ZMod q, a ∉ bad := by
    by_contra! h
    have he : bad = Finset.univ := Finset.eq_univ_of_forall h
    rw [he, Finset.card_univ, ZMod.card] at hbad
    omega
  have hthree : (3 : ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  refine ⟨a.val, ?_⟩
  unfold avoids
  simp only [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    ZMod.natCast_zmod_val]
  refine ⟨ha.1, ?_, ?_, ?_⟩
  · intro h
    exact ha.2.1 (eq_neg_of_add_eq_zero_left h)
  · intro h
    exact ha.2.2.1 (eq_neg_of_add_eq_zero_left h)
  · intro h
    apply ha.2.2.2
    apply (eq_div_iff hthree).mpr
    have he : (3 : ZMod q) * a + ((x : ZMod q) + y) = 0 := by simpa only [add_assoc] using h
    rw [mul_comm]
    exact eq_neg_of_add_eq_zero_left he

private theorem simultaneous_coprime {n x y : ℕ} (hn : n ≠ 0) (hx : 2 ∣ x) (hy : 2 ∣ y)
    (h3 : 3 ∣ n → ¬ 3 ∣ x + y) :
    ∃ a : ℕ, a.Coprime n ∧ (a + x).Coprime n ∧ (a + y).Coprime n ∧ (3 * a + x + y).Coprime n := by
  classical
  have hcand : ∀ q : ℕ, ∃ a, q ∈ n.primeFactors → avoids q x y a := by
    intro q
    by_cases hq : q ∈ n.primeFactors
    · have hp := Nat.mem_primeFactors.mp hq
      obtain ⟨a, ha⟩ := local_avoid hp.1 hx hy (fun h => h3 (h ▸ hp.2.1))
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => (hq h).elim⟩
  choose a ha using hcand
  have hne : ∀ q ∈ n.primeFactors, id q ≠ 0 := fun _ h => (Nat.mem_primeFactors.mp h).1.ne_zero
  have hpair : Set.Pairwise (n.primeFactors : Set ℕ) (Nat.Coprime on id) := by
    intro q hq r hr hqr
    exact (Nat.coprime_primes (Nat.mem_primeFactors.mp (Finset.mem_coe.mp hq)).1
      (Nat.mem_primeFactors.mp (Finset.mem_coe.mp hr)).1).mpr hqr
  let A := Nat.chineseRemainderOfFinset a id n.primeFactors hne hpair
  have hav : ∀ q, q.Prime → q ∣ n → avoids q x y A.val := by
    intro q hp hq
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, hq, hn⟩
    have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (A.property q hmem)
    have h := ha q hmem
    simp only [avoids, ← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_add] at h ⊢
    rwa [he]
  have hc (u : ℕ) (h : ∀ q, q.Prime → q ∣ n → ¬ q ∣ u) : u.Coprime n :=
    (Nat.coprime_of_dvd h).symm
  exact ⟨A.val, hc _ (fun q hp hq => (hav q hp hq).1),
    hc _ (fun q hp hq => (hav q hp hq).2.1), hc _ (fun q hp hq => (hav q hp hq).2.2.1),
    hc _ (fun q hp hq => (hav q hp hq).2.2.2)⟩

private theorem primitive_generator {p : ℕ} [Fact p.Prime] :
    ∃ g : ZMod p, IsPrimitiveRoot g (p - 1) ∧ ∀ x : ZMod p, x ≠ 0 → ∃ k : ℕ, g ^ k = x := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  refine ⟨g, ?_, ?_⟩
  · rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf,
      orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  · intro x hx
    have h : Units.mk0 x hx ∈ Submonoid.powers g := (mem_powers_iff_mem_zpowers).mpr (hg _)
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by simpa using congrArg Units.val hk⟩

private def ratioGood {p : ℕ} [Fact p.Prime] (x : ZMod p) : Prop :=
  x ≠ 0 ∧ x ≠ 1 ∧ 1 + x ≠ 0 ∧ IsSquare x ∧ IsSquare (1 + x) ∧
    (3 ∣ p - 1 → ¬ ∃ d : ZMod p, d ^ 3 = x * (1 + x))

private def fieldGood {p : ℕ} [Fact p.Prime] (a b : ZMod p) : Prop :=
  a ≠ b ∧ IsPrimitiveRoot a (p - 1) ∧ IsPrimitiveRoot b (p - 1) ∧
    IsPrimitiveRoot (a + b) (p - 1) ∧ IsPrimitiveRoot (a * b * (a + b)) (p - 1)

private theorem from_ratio {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : ratioGood x) :
    ∃ a b : ZMod p, fieldGood a b := by
  obtain ⟨g, hgp, hgen⟩ := primitive_generator (p := p)
  obtain ⟨hx0, hx1, hx2, hxsq, hysq, hxcube⟩ := hx
  obtain ⟨u, hu⟩ := (isSquare_iff_exists_sq x).mp hxsq
  obtain ⟨v, hv⟩ := (isSquare_iff_exists_sq (1 + x)).mp hysq
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu; exact hx0 hu
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv; exact hx2 hv
  obtain ⟨i, hi⟩ := hgen u hu0
  obtain ⟨j, hj⟩ := hgen v hv0
  let m := 2 * i
  let n := 2 * j
  have hm : g ^ m = x := by rw [show m = i * 2 by dsimp [m]; omega, pow_mul, hi, ← hu]
  have hn : g ^ n = 1 + x := by rw [show n = j * 2 by dsimp [n]; omega, pow_mul, hj, ← hv]
  have hc (h : 3 ∣ p - 1) : ¬ 3 ∣ m + n := by
    intro hd
    obtain ⟨k, hk⟩ := hd
    apply hxcube h
    refine ⟨g ^ k, ?_⟩
    rw [← pow_mul, mul_comm k 3, ← hk, pow_add, hm, hn]
  have hp : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
  obtain ⟨a, ha, hb, hc, hd⟩ := simultaneous_coprime hp (by dsimp [m]; omega) (by dsimp [n]; omega) hc
  let A := g ^ a
  let B := g ^ (a + m)
  have hA := hgp.pow_of_coprime _ ha
  have hB := hgp.pow_of_coprime _ hb
  have he : B = A * x := by simp only [B, A, pow_add, hm]
  have hf : A + B = g ^ (a + n) := by rw [he, pow_add, hn]; ring
  have hg : A * B * (A + B) = g ^ (3 * a + m + n) := by
    rw [hf]
    dsimp [A, B]
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  refine ⟨A, B, ?_, hA, hB, hf ▸ ?_, hg ▸ ?_⟩
  · intro h
    apply hx1
    have hA0 : A ≠ 0 := hA.ne_zero hp
    exact mul_left_cancel₀ hA0 (by rw [← he, ← h, mul_one])
  · exact hgp.pow_of_coprime _ hc
  · exact hgp.pow_of_coprime _ hd

open Polynomial

private theorem small_cast_ne_zero {p n : ℕ} (hn : 0 < n) (hlt : n < p) : (n : ZMod p) ≠ 0 := by
  intro h
  exact (Nat.not_dvd_of_pos_of_lt hn hlt) ((ZMod.natCast_eq_zero_iff _ _).mp h)

private theorem half_root {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ g : ZMod p, IsPrimitiveRoot g (p / 2) := by
  obtain ⟨g, hg, _⟩ := primitive_generator (p := p)
  have he : p - 1 = 2 * (p / 2) := by
    have := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp)
    omega
  refine ⟨g ^ 2, ?_, ?_⟩
  · rw [← pow_mul, ← he, hg.pow_eq_one]
  · intro l hl
    rw [← pow_mul] at hl
    obtain ⟨k, hk⟩ := hg.dvd_of_pow_eq_one _ hl
    refine ⟨k, ?_⟩
    rw [he, mul_assoc] at hk
    omega

private noncomputable abbrev badRatio {p : ℕ} [Fact p.Prime] : (ZMod p)[X] :=
  (X ^ 2 - 1) * (X ^ 2 - C 6 * X + 1)

private theorem badRatio_degree {p : ℕ} [Fact p.Prime] :
    (badRatio (p := p)).natDegree ≤ 4 := by
  unfold badRatio
  compute_degree

private theorem ratio_of_v {p : ℕ} [Fact p.Prime] (hp : 6 < p)
    {v : ZMod p} (hv : v ^ (p / 2) = 1) (hb : (badRatio (p := p)).eval v ≠ 0) :
    ∃ x : ZMod p, x ≠ 0 ∧ x ≠ 1 ∧ 1 + x ≠ 0 ∧ IsSquare x ∧ IsSquare (1 + x) ∧
      x * (1 + x) = ((v ^ 2 - 1) / (4 * v)) ^ 2 := by
  have hm : 0 < p / 2 := by omega
  have hv0 : v ≠ 0 := by intro h; rw [h, zero_pow hm.ne'] at hv; exact zero_ne_one hv
  obtain ⟨u, hu⟩ := (isSquare_iff_exists_sq v).mp ((ZMod.euler_criterion p hv0).mpr hv)
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu; exact hv0 hu
  have htwo : (2 : ZMod p) ≠ 0 := small_cast_ne_zero (n := 2) (by decide : 0 < 2) (by omega)
  have hfour : (4 : ZMod p) ≠ 0 := small_cast_ne_zero (n := 4) (by decide : 0 < 4) (by omega)
  let x := ((u - u⁻¹) / 2) ^ 2
  have hx1 : 1 + x = ((u + u⁻¹) / 2) ^ 2 := by
    dsimp [x]
    field_simp [hu0, htwo]
    ring
  have hxp : x * (1 + x) = ((v ^ 2 - 1) / (4 * v)) ^ 2 := by
    rw [hx1, hu]
    dsimp [x]
    field_simp [hu0, htwo, hfour]
    ring
  simp only [badRatio, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, mul_ne_zero_iff] at hb
  have hp0 : x * (1 + x) ≠ 0 := by
    rw [hxp]
    exact pow_ne_zero _ (div_ne_zero hb.1 (mul_ne_zero hfour hv0))
  refine ⟨x, (mul_ne_zero_iff.mp hp0).1, ?_, (mul_ne_zero_iff.mp hp0).2, ?_, ?_, hxp⟩
  · intro he
    apply hb.2
    rw [hu]
    dsimp [x] at he
    field_simp [hu0, htwo] at he
    linear_combination he
  · exact (isSquare_iff_exists_sq x).mpr ⟨_, rfl⟩
  · exact (isSquare_iff_exists_sq (1 + x)).mpr ⟨_, hx1⟩

/-- Vanishing at every square unit forces divisibility by X^(p/2)-1. -/
private theorem divides_of_vanishes {p : ℕ} [Fact p.Prime] (hp : 6 < p) (P : (ZMod p)[X])
    (hP : P ≠ 0) (hvan : ∀ v : ZMod p, v ^ (p / 2) = 1 → P.eval v = 0) :
    (X ^ (p / 2) - 1 : (ZMod p)[X]) ∣ P := by
  have hm : 0 < p / 2 := by omega
  let D : (ZMod p)[X] := X ^ (p / 2) - 1
  obtain ⟨v, hv⟩ := half_root (p := p) (by omega)
  have hcard : D.roots.card = p / 2 := by
    simpa [nthRoots, D] using hv.card_nthRoots_one
  have hnodup : D.roots.Nodup := by
    simpa [nthRoots, D] using hv.nthRoots_one_nodup
  have hdegree : D.natDegree = p / 2 := by
    unfold D
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  have hD : D ≠ 0 := fun he => by simp [he] at hdegree; omega
  have hsplit : D.Splits := Polynomial.splits_iff_card_roots.mpr (hcard.trans hdegree.symm)
  apply hsplit.dvd_of_roots_le_roots hD
  apply (Multiset.le_iff_subset hnodup).mpr
  intro x hx
  apply (Polynomial.mem_roots hP).mpr
  apply hvan
  have hx' := (Polynomial.mem_roots hD).mp hx
  simpa [Polynomial.IsRoot, D, sub_eq_zero] using hx'

private theorem coefficient_gap {p n : ℕ} [Fact p.Prime] (hp : 6 < p) (hn : 10 < n)
    (hlt : n + 1 < p) (hne : n % 2 = 0) :
    let P : (ZMod p)[X] := badRatio * ((X ^ 2 - 1) ^ n - C (4 ^ n) * X ^ n)
    P.coeff (n - 1) ≠ 0 := by
  intro P
  let F := ZMod p
  let T : F[X] := (X ^ 2 - 1) ^ n - C (4 ^ n) * X ^ n
  have hP : P = ((X ^ 4 - 1) : F[X]) * T -
      C 6 * X * ((X ^ 2 - 1) ^ (n + 1) - (X ^ 2 - 1) * (C (4 ^ n) * X ^ n)) := by
    dsimp [P, T, badRatio]
    rw [pow_succ]
    ring
  have hEven : (X ^ 4 - 1) * T = expand F 2 ((X ^ 2 - 1) * ((X - 1) ^ n - C (4 ^ n) * X ^ (n / 2))) := by
    have ha : ((X : F[X]) ^ 2) ^ 2 = X ^ 4 := by ring
    have hb : ((X : F[X]) ^ 2) ^ (n / 2) = X ^ n := by
      rw [← pow_mul, show 2 * (n / 2) = n by omega]
    simp only [map_mul, map_sub, map_pow, map_one, expand_X, expand_C, ha, hb, T]
  have hE0 : (((X ^ 4 - 1) : F[X]) * T).coeff (n - 1) = 0 := by
    rw [hEven, coeff_expand (by decide : 0 < 2), if_neg (by omega)]
  have hO : (((X ^ 2 - 1) : F[X]) ^ (n + 1)).coeff (n - 2) =
      (-1 : F) ^ (n + 1 - (n - 2) / 2) * ((n + 1).choose ((n - 2) / 2) : F) := by
    have he : (((X ^ 2 - 1) : F[X]) ^ (n + 1)) = expand F 2 (((X + C (-1)) : F[X]) ^ (n + 1)) := by
      simp only [map_pow, map_add, expand_X, map_one, map_neg, C_1, sub_eq_add_neg]
    rw [he, coeff_expand (by decide : 0 < 2), if_pos (by omega), coeff_X_add_C_pow]
  have hH0 : ((X ^ 2 - 1) * (C (4 ^ n) * X ^ n) : F[X]).coeff (n - 2) = 0 := by
    rw [← mul_assoc, coeff_mul_X_pow', if_neg (by omega)]
  have hc : ((n + 1).choose ((n - 2) / 2) : F) ≠ 0 := by
    intro h
    have hc := (Fact.out : p.Prime).coprime_choose_of_lt hlt (by omega : (n - 2) / 2 ≤ n + 1)
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hc) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have h6 : (6 : F) ≠ 0 := small_cast_ne_zero (n := 6) (by decide : 0 < 6) hp
  rw [hP, coeff_sub, hE0, zero_sub, neg_ne_zero]
  rw [mul_assoc, coeff_C_mul, show n - 1 = (n - 2) + 1 by omega, coeff_X_mul, coeff_sub, hO, hH0, sub_zero]
  exact mul_ne_zero h6 (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc)

private theorem ratio_large {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) : ∃ x : ZMod p, ratioGood x := by
  classical
  have hpodd := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  by_cases hthree : 3 ∣ p - 1
  · by_contra hnone
    let n := (p - 1) / 3
    have hn : p - 1 = 3 * n := by dsimp [n]; omega
    have hEven : n % 2 = 0 := by omega
    have hnum : 10 < n := by omega
    have hlt : n + 1 < p := by omega
    let F := ZMod p
    let P : F[X] := badRatio * ((X ^ 2 - 1) ^ n - C (4 ^ n) * X ^ n)
    have hC : P.coeff (n - 1) ≠ 0 := coefficient_gap (by omega) hnum hlt hEven
    have hP : P ≠ 0 := fun he => hC (by simp [he])
    have hvan (v : F) (hv : v ^ (p / 2) = 1) : P.eval v = 0 := by
      change ((badRatio (p := p)) * ((X ^ 2 - 1) ^ n - C (4 ^ n) * X ^ n)).eval v = 0
      rw [Polynomial.eval_mul]
      by_cases hb : (badRatio (p := p)).eval v = 0
      · rw [show Polynomial.eval v badRatio = 0 from hb, zero_mul]
      · obtain ⟨x, hx, hx1, hx2, hxs, hys, hxy⟩ := ratio_of_v (by omega) hv hb
        have hcube : ∃ d : F, d ^ 3 = x * (1 + x) := by
          by_contra hd
          exact hnone ⟨x, hx, hx1, hx2, hxs, hys, fun _ => hd⟩
        obtain ⟨d, hd⟩ := hcube
        let w := (v ^ 2 - 1) / (4 * v)
        have hd0 : d ≠ 0 := by
          intro hz
          rw [hz, zero_pow (by decide : 3 ≠ 0)] at hd
          exact mul_ne_zero hx hx2 hd.symm
        have hw0 : w ≠ 0 := by
          intro hz
          change x * (1 + x) = w ^ 2 at hxy
          rw [hz, zero_pow (by decide : 2 ≠ 0)] at hxy
          exact mul_ne_zero hx hx2 hxy
        have hw2 : (w ^ n) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm n 2, pow_mul]
          change x * (1 + x) = w ^ 2 at hxy
          rw [← hxy, ← hd, ← pow_mul, ← hn, ZMod.pow_card_sub_one_eq_one hd0]
        have hw3 : (w ^ n) ^ 3 = 1 := by
          rw [← pow_mul, mul_comm n 3, ← hn, ZMod.pow_card_sub_one_eq_one hw0]
        have hw : w ^ n = 1 := by
          rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, hw2, one_mul] at hw3
          exact hw3
        have hv0 : v ≠ 0 := by
          intro hz
          rw [hz, zero_pow (by omega : p / 2 ≠ 0)] at hv
          exact zero_ne_one hv
        have h4 : (4 : F) ≠ 0 := small_cast_ne_zero (n := 4) (by decide : 0 < 4) (by omega)
        change (((v ^ 2 - 1) / (4 * v)) : F) ^ n = 1 at hw
        rw [div_pow, div_eq_iff (pow_ne_zero _ (mul_ne_zero h4 hv0)), one_mul, mul_pow] at hw
        simp [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, hw]
    have hdiv := divides_of_vanishes (by omega) P hP hvan
    obtain ⟨Q, hQ⟩ := hdiv
    have hQ0 : Q ≠ 0 := fun he => hP (by rw [hQ, he, mul_zero])
    have hbound : P.natDegree ≤ 2 * n + 4 := by
      apply Polynomial.natDegree_mul_le.trans
      have hT : (((X ^ 2 - 1) : F[X]) ^ n - C (4 ^ n) * X ^ n).natDegree ≤ 2 * n := by
        have ha : (((X ^ 2 - 1) : F[X]) ^ n).natDegree ≤ 2 * n := by
          rw [Polynomial.natDegree_pow, ← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
          omega
        have hb : (C ((4 : F) ^ n) * X ^ n).natDegree ≤ 2 * n :=
          (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)
        simpa only [max_self] using Polynomial.natDegree_sub_le_of_le ha hb
      have hb := badRatio_degree (p := p)
      omega
    have hD : (X ^ (p / 2) - 1 : F[X]).natDegree = p / 2 := by rw [← C_1, natDegree_X_pow_sub_C]
    have hd0 : (X ^ (p / 2) - 1 : F[X]) ≠ 0 := by intro he; simp [he] at hD; omega
    rw [hQ, Polynomial.natDegree_mul hd0 hQ0, hD] at hbound
    have hQb : Q.natDegree < n - 1 := by omega
    apply hC
    rw [hQ, sub_mul, coeff_sub, coeff_X_pow_mul', if_neg (by omega), one_mul,
      coeff_eq_zero_of_natDegree_lt hQb, sub_zero]
  · have hQ0 : (badRatio (p := p)) ≠ 0 := by
      have hx : (badRatio (p := p)).coeff 4 = 1 := by
        rw [show (badRatio (p := p)) = X ^ 4 - C 6 * X ^ 3 + C 6 * X - 1 by unfold badRatio; ring]
        norm_num [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
      exact fun h => by simp [h] at hx
    have hsome : ∃ v : ZMod p, v ^ (p / 2) = 1 ∧ (badRatio (p := p)).eval v ≠ 0 := by
      by_contra! h
      have hd := divides_of_vanishes (by omega) _ hQ0 h
      have hdeg := Polynomial.natDegree_le_of_dvd hd hQ0
      rw [show (X ^ (p / 2) - 1 : (ZMod p)[X]).natDegree = p / 2 by rw [← C_1, natDegree_X_pow_sub_C]] at hdeg
      have hb := badRatio_degree (p := p)
      omega
    obtain ⟨v, hv, hb⟩ := hsome
    obtain ⟨x, hx, hx1, hx2, hxs, hys, _⟩ := ratio_of_v (by omega) hv hb
    exact ⟨x, hx, hx1, hx2, hxs, hys, fun h => (hthree h).elim⟩

theorem exists_pair {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) :
    ∃ a b : ZMod p, a ≠ b ∧ IsPrimitiveRoot a (p-1) ∧ IsPrimitiveRoot b (p-1) ∧
      IsPrimitiveRoot (a+b) (p-1) ∧ IsPrimitiveRoot (a*b*(a+b)) (p-1) := by
  obtain ⟨r,hr⟩ := ratio_large hp
  exact from_ratio hr

end PrimitiveRootSums.StartingTriple

namespace PrimitiveRootSums

open Finset

/-- The normalized residue used to count carries. -/
noncomputable def centered {p : ℕ} (x : ZMod p) : ℝ :=
  if x = 0 then 0 else (x.val : ℝ) / p - 1/2

theorem centered_neg {p : ℕ} [NeZero p] (x : ZMod p) :
    centered (-x) = -centered x := by
  by_cases h : x = 0
  · simp [centered,h]
  let _ : NeZero x := ⟨h⟩
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [centered, if_neg h, if_neg (neg_ne_zero.mpr h), ZMod.val_neg_of_ne_zero,
    Nat.cast_sub (ZMod.val_lt x).le]
  field_simp
  ring

theorem even_weight_cancels {p : ℕ} [NeZero p] (w : ZMod p → ℂ)
    (hw : ∀ x, w (-x) = w x) :
    ∑ x, w x * (centered x : ℂ) = 0 := by
  have h := Equiv.sum_comp (Equiv.neg (ZMod p)) (fun x => w x * (centered x : ℂ))
  simp only [Equiv.neg_apply,hw,centered_neg,Complex.ofReal_neg,mul_neg,sum_neg_distrib] at h
  linear_combination -(1/2 : ℂ) * h

theorem gauss_norm {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ)
    (hχ : χ ≠ 1) {ψ : AddChar (ZMod p) ℂ} (hψ : ψ.IsPrimitive) :
    ‖gaussSum χ ψ‖ = Real.sqrt p := by
  have h := gaussSum_mul_gaussSum_eq_card hχ hψ
  rw [← star_gaussSum_eq, ZMod.card] at h
  have hm := congrArg norm h
  rw [norm_mul, norm_star, Complex.norm_natCast] at hm
  rw [← Real.sqrt_sq (norm_nonneg (gaussSum χ ψ)), pow_two, hm]

/-- A finite expansion by additive characters can be estimated by its
coefficient mass times the largest character sum in its support. -/
theorem expansion_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w f : ι → ℂ) (c : κ → ℂ) (ψ : κ → ι → ℂ) (B : ℝ)
    (hf : ∀ x, f x = ∑ k, c k * ψ k x)
    (hw : ∀ k, c k ≠ 0 → ‖∑ x, w x * ψ k x‖ ≤ B) :
    ‖∑ x, w x * f x‖ ≤ (∑ k, ‖c k‖) * B := by
  have eqn : (∑ x, w x * f x) = ∑ k, c k * ∑ x, w x * ψ k x := by
    simp_rw [hf, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [eqn, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro k _
  by_cases h : c k = 0
  · simp [h]
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hw k h) (norm_nonneg _)


/-- Discrete integration by parts for the Fourier transform of the residue. -/
theorem weighted_geometric (z : ℂ) (n : ℕ) :
    (1-z) * (∑ i ∈ range n, (i : ℂ)*z^i) =
      z * (∑ i ∈ range n, z^i) - (n : ℂ)*z^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ, Nat.cast_succ, pow_succ, mul_add, ih]
    ring

/-- The unnormalized nonzero-frequency coefficient. The summand at index
zero is corrected by +1/2 because the centered residue is zero there. -/
theorem centered_coefficient (z : ℂ) (n : ℕ) (hn : 0 < n)
    (hz : z ≠ 1) (hpow : z^n = 1) :
    (∑ i ∈ range n, ((i : ℂ) / n - 1/2)*z^i) + 1/2 =
      -(1+z)/(2*(1-z)) := by
  have h := geom_sum_mul z n
  rw [hpow, sub_self] at h
  have hsum : ∑ i ∈ range n, z^i = 0 :=
    (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hz)
  have ht := weighted_geometric z n
  rw [hsum, hpow, mul_zero, mul_one, zero_sub] at ht
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hz' : (1-z) ≠ 0 := sub_ne_zero.mpr hz.symm
  simp_rw [sub_mul, div_mul_eq_mul_div]
  simp only [one_mul, sum_sub_distrib, ← sum_div, hsum, zero_div, sub_zero]
  field_simp
  linear_combination 2 * ht


/-- The mean and Parseval energy of a 0/1 mask control the total absolute
mass of all its nonconstant coefficients. -/
theorem mask_mass {ι : Type*} (s : Finset ι) (z : ι → ℂ) (h : ℝ)
    (hh : 0 < h) (energy : (∑ i ∈ s, ‖z i‖^2) = h - h^2) :
    (h + ∑ i ∈ s, ‖z i‖) / h ≤
      1 + Real.sqrt ((s.card : ℝ) * (1-h)/h) := by
  have sqbound : (∑ i ∈ s, ‖z i‖)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖z i‖^2 :=
    sq_sum_le_card_mul_sum_sq
  rw [energy] at sqbound
  have hb : ((∑ i ∈ s, ‖z i‖)/h)^2 ≤ (s.card : ℝ)*(1-h)/h := by
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hh)).mpr
    calc
      _ ≤ (s.card : ℝ) * (h-h^2) := sqbound
      _ = _ := by field_simp
  have hs := Real.le_sqrt_of_sq_le hb
  rw [add_div, div_self hh.ne']
  linarith


/-- For the positive half of the additive frequencies, the chord bound gives
the reciprocal-frequency estimate needed to sum the Fourier coefficients. -/
theorem chord_bound (u : ℝ) (hu : 0 ≤ u) (hhalf : u ≤ 1/2) :
    4*u ≤ ‖1 - Complex.exp (Complex.I * ((2*Real.pi*u : ℝ) : ℂ))‖ := by
  rw [norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hv : 0 ≤ Real.pi*u := mul_nonneg Real.pi_pos.le hu
  have hw : Real.pi*u ≤ Real.pi/2 := by nlinarith [mul_le_mul_of_nonneg_left hhalf Real.pi_pos.le]
  have h := Real.mul_le_sin hv hw
  have cancel : 2 / Real.pi * (Real.pi*u) = 2*u := by field_simp
  rw [cancel] at h
  rw [show 2*Real.pi*u/2 = Real.pi*u by ring,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  linarith

theorem coefficient_norm_bound (p j : ℕ) (hj : 0 < j) (hjhalf : 2*j ≤ p) :
    let z := Complex.exp (Complex.I * ((2*Real.pi*((j : ℝ)/p) : ℝ) : ℂ))
    ‖-(1+z) / (2*(1-z))‖ / p ≤ 1/(4*(j : ℝ)) := by
  intro z
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hjp : (2:ℝ)*j ≤ p := by exact_mod_cast hjhalf
  have half : (j:ℝ)/p ≤ 1/2 := by apply (div_le_iff₀ hp).mpr; linarith
  have lower := chord_bound ((j:ℝ)/p) (by positivity) half
  change 4*((j:ℝ)/p) ≤ ‖1-z‖ at lower
  have pos : 0 < ‖1-z‖ := lt_of_lt_of_le (by positivity) lower
  have hz : ‖z‖ = 1 := by simp [z,Complex.norm_exp]
  have top : ‖1+z‖ ≤ 2 := by
    calc
      _ ≤ ‖(1:ℂ)‖+‖z‖ := norm_add_le _ _
      _ = _ := by simp [hz]; norm_num
  rw [norm_div,norm_neg,norm_mul,Complex.norm_ofNat]
  apply (div_le_iff₀ hp).mpr
  apply (div_le_iff₀ (by positivity)).mpr
  have hl : 4*j ≤ ‖1-z‖ * (p:ℝ) := by
    apply (div_le_iff₀ hp).mp
    simpa only [mul_div_assoc] using lower
  apply top.trans
  field_simp
  nlinarith


/-- Pairing positive and negative nonzero frequencies turns their reciprocal
bounds into the precise logarithmic factor in the discrepancy estimate. -/
theorem paired_mass (m : ℕ) (w : ℕ → ℝ)
    (hw : ∀ j ∈ Icc 1 m, w j ≤ 1/(4*(j : ℝ))) :
    2 * (∑ j ∈ Icc 1 m, w j) ≤ (1 + Real.log m)/2 := by
  have h := sum_le_sum hw
  have eqn : (∑ j ∈ Icc 1 m, 1/(4*(j : ℝ))) = (harmonic m : ℝ)/4 := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum, sum_div]
    apply sum_congr rfl
    intro j hj
    simp [Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv, mul_inv_rev]
  rw [eqn] at h
  linarith [harmonic_le_one_add_log m]

end PrimitiveRootSums

namespace PrimitiveRootSums

open Finset
open scoped ZMod

noncomputable def residueCoeff {p : ℕ} [NeZero p] (k : ZMod p) : ℂ :=
  (p : ℂ)⁻¹ * ZMod.dft (fun x : ZMod p => (centered x : ℂ)) k

theorem residueCoeff_neg {p : ℕ} [NeZero p] (k : ZMod p) :
    residueCoeff (-k) = -residueCoeff k := by
  have h := ((ZMod.dft_odd_iff (Φ := fun x : ZMod p => (centered x : ℂ))).mpr
    (fun x => by simp [centered_neg])) k
  simp [residueCoeff,h]

@[simp] theorem residueCoeff_zero {p : ℕ} [NeZero p] : residueCoeff (0 : ZMod p) = 0 := by
  have h := residueCoeff_neg (0 : ZMod p)
  rw [neg_zero] at h
  linear_combination (1/2 : ℂ) * h

theorem residue_inversion {p : ℕ} [NeZero p] (x : ZMod p) :
    (centered x : ℂ) = ∑ k : ZMod p, residueCoeff k * ZMod.stdAddChar (k*x) := by
  have h := congrFun (ZMod.dft.symm_apply_apply (fun t : ZMod p => (centered t : ℂ))) x
  rw [ZMod.invDFT_apply, smul_eq_mul, Finset.mul_sum] at h
  rw [← h]
  apply sum_congr rfl
  intro k _
  simp only [smul_eq_mul, residueCoeff]
  ring

theorem char_residue_le_mass {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ)
    (hχ : χ ≠ 1) :
    ‖∑ x, χ x * (centered x : ℂ)‖ ≤
      (∑ k : ZMod p, ‖residueCoeff k‖) * Real.sqrt p := by
  apply expansion_bound _ _ _ (fun k x : ZMod p => ZMod.stdAddChar (k*x)) _
    residue_inversion
  intro k hk
  have hk' : k ≠ 0 := by intro e; simp [e] at hk
  exact (gauss_norm χ hχ (AddChar.IsPrimitive.of_ne_one (ZMod.isPrimitive_stdAddChar p hk'))).le

theorem sum_zmod_range {p : ℕ} [NeZero p] {R : Type*} [AddCommMonoid R] (f : ZMod p → R) :
    ∑ x, f x = ∑ i ∈ range p, f (i : ZMod p) := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    congr 1
    exact (ZMod.natCast_zmod_val (i : ZMod (n+1))).symm

theorem dft_centered_neg {p : ℕ} [NeZero p] {k : ZMod p} (hk : k ≠ 0) :
    ZMod.dft (fun x : ZMod p => (centered x : ℂ)) (-k) =
      -(1+ZMod.stdAddChar k)/(2*(1-ZMod.stdAddChar k)) := by
  let z := ZMod.stdAddChar k
  have hz : z ≠ 1 := by
    rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one]
    exact ZMod.injective_stdAddChar.ne hk
  have hpow : z^p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  rw [← centered_coefficient z p (NeZero.pos _) hz hpow, ZMod.dft_apply, sum_zmod_range]
  have he (i : ℕ) (hi : i ∈ range p) :
      ZMod.stdAddChar (-((i : ZMod p) * -k)) • (centered (i : ZMod p) : ℂ) =
      ((i : ℂ)/p - 1/2)*z^i + (if i = 0 then 1/2 else 0) := by
    rw [mul_neg, neg_neg, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, smul_eq_mul]
    have hv := ZMod.val_natCast_of_lt (mem_range.mp hi)
    by_cases h : i = 0
    · simp [h,centered]
    · have h' : (i : ZMod p) ≠ 0 := by intro e; simp [e] at hv; omega
      simp [centered, h', hv, h, z, mul_comm]
  rw [sum_congr rfl he, sum_add_distrib]
  simp [NeZero.pos p]

theorem residueCoeff_half {p : ℕ} [NeZero p] (j : ℕ) (hj : 0 < j) (hhalf : 2*j ≤ p) :
    ‖residueCoeff (j : ZMod p)‖ ≤ 1/(4*(j : ℝ)) := by
  have hv := ZMod.val_natCast_of_lt (show j < p by omega)
  have hj' : (j : ZMod p) ≠ 0 := by intro e; simp [e] at hv; omega
  have hc : ZMod.stdAddChar (j : ZMod p) =
      Complex.exp (Complex.I * ((2*Real.pi*((j:ℝ)/p) : ℝ) : ℂ)) := by
    have h := ZMod.stdAddChar_coe (N := p) (j : ℤ)
    push_cast at h ⊢
    rw [h]
    congr 1
    ring
  rw [← norm_neg, ← residueCoeff_neg, residueCoeff, dft_centered_neg hj', hc, norm_mul,
    norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
  exact coefficient_norm_bound p j hj hhalf

/-- The total normalized Fourier mass of the centered residue on an odd cycle. -/
theorem residue_mass {p : ℕ} [NeZero p] (hodd : Odd p) (hp : 2 < p) :
    (∑ k : ZMod p, ‖residueCoeff k‖) ≤ (1+Real.log p)/2 := by
  obtain ⟨m, hm⟩ := hodd
  let w := fun j : ℕ => ‖residueCoeff (j : ZMod p)‖
  have href : (∑ j ∈ Ico 1 (m+1), w j) = ∑ j ∈ Ico (m+1) p, w j := by
    have eqn := sum_Ico_reflect w 1 (n := p) (m := m+1) (by omega)
    rw [show p+1-(m+1) = m+1 by omega, show p+1-1 = p by omega] at eqn
    rw [← eqn]
    apply sum_congr rfl
    intro j hj
    have hjp : j ≤ p := by have := (mem_Ico.mp hj).2; omega
    simp [w, Nat.cast_sub hjp, residueCoeff_neg]
  have hseg : Ico 1 (m+1) = Icc 1 m := by ext j; simp
  have hmass := paired_mass m w (fun j hj =>
    residueCoeff_half j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega))
  have hlog : Real.log (m:ℝ) ≤ Real.log (p:ℝ) := by
    apply Real.log_le_log <;> exact_mod_cast (by omega)
  rw [sum_zmod_range]
  change (∑ j ∈ range p, w j) ≤ _
  rw [← sum_range_add_sum_Ico w (m := 1) (by omega : 1 ≤ p),
      ← sum_Ico_consecutive w (n := m+1) (by omega) (by omega),
      ← href, hseg]
  simp only [sum_range_one, w, Nat.cast_zero, residueCoeff_zero, norm_zero, zero_add] at *
  linarith

/-- The completed character-sum estimate used for each of the three residues
in the no-carry count. -/
theorem char_residue_bound {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) :
    ‖∑ x, χ x * (centered x : ℂ)‖ ≤ Real.sqrt p * (1+Real.log p)/2 := by
  have h := residue_mass ((Fact.out : p.Prime).odd_of_ne_two (by omega)) hp
  calc
    _ ≤ _ := char_residue_le_mass χ hχ
    _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- Changing the nonzero scale preserves the absolute value of the character sum. -/
theorem char_residue_scaled {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    (a : (ZMod p)ˣ) :
    ‖∑ x : ZMod p, χ x * (centered (a.val*x) : ℂ)‖ =
      ‖∑ x : ZMod p, χ x * (centered x : ℂ)‖ := by
  have perm := Equiv.sum_comp a.mulLeft (fun x : ZMod p => χ x * (centered x : ℂ))
  simp only [Units.mulLeft_apply, map_mul, mul_assoc, ← mul_sum] at perm
  have e := congrArg norm perm
  rwa [norm_mul, DirichletCharacter.unit_norm_eq_one, one_mul] at e

/-- A weighted selection of scales contributes only its non-even characters
to the error in the centered-residue sum. -/
theorem selected_residue_bound {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {ι : Type*} [Fintype ι] (c : ι → ℂ) (χ : ι → DirichletCharacter ℂ p)
    [DecidablePred (fun i => DirichletCharacter.Even (χ i))] (a : (ZMod p)ˣ) :
    ‖∑ x : ZMod p, (∑ i, c i * χ i x) * (centered (a.val*x) : ℂ)‖ ≤
      (∑ i, if DirichletCharacter.Even (χ i) then 0 else ‖c i‖) *
        (Real.sqrt p * (1+Real.log p)/2) := by
  classical
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [norm_mul, char_residue_scaled]
  by_cases h : (χ i).Even
  · rw [if_pos h, even_weight_cancels _ h.to_fun, norm_zero, mul_zero, zero_mul]
  · rw [if_neg h]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply char_residue_bound hp
    intro hi
    apply h
    rw [hi]
    simp [DirichletCharacter.Even, MulChar.one_apply]

end PrimitiveRootSums

namespace PrimitiveRootSums

open Finset
open scoped ComplexConjugate

noncomputable def maskCoeff {q : ℕ} [NeZero q] (A : Finset (ZMod q)) (k : ZMod q) : ℂ :=
  (q : ℂ)⁻¹ * ∑ x ∈ A, ZMod.stdAddChar (-(x*k))

theorem maskCoeff_eq_dft {q : ℕ} [NeZero q] (A : Finset (ZMod q)) (k : ZMod q) :
    maskCoeff A k = (q : ℂ)⁻¹ * ZMod.dft (fun x => if x ∈ A then (1:ℂ) else 0) k := by
  simp [maskCoeff, ZMod.dft_apply, smul_eq_mul, mul_ite, sum_ite_mem]

theorem mask_inversion {q : ℕ} [NeZero q] (A : Finset (ZMod q)) (x : ZMod q) :
    (∑ k, maskCoeff A k * ZMod.stdAddChar (k*x)) = if x ∈ A then (1:ℂ) else 0 := by
  have h := congrFun (ZMod.dft.symm_apply_apply (fun t => if t ∈ A then (1:ℂ) else 0)) x
  rw [ZMod.invDFT_apply, smul_eq_mul, mul_sum] at h
  rw [← h]
  apply sum_congr rfl
  intro k _
  rw [maskCoeff_eq_dft, smul_eq_mul]
  ring

theorem mask_conj {q : ℕ} [NeZero q] (A : Finset (ZMod q)) (k : ZMod q) :
    conj (maskCoeff A k) = (q : ℂ)⁻¹ * ∑ x ∈ A, ZMod.stdAddChar (k*x) := by
  simp [maskCoeff, ← AddChar.map_neg_eq_conj, mul_comm k]

theorem mask_energy {q : ℕ} [NeZero q] (A : Finset (ZMod q)) :
    ∑ k, ‖maskCoeff A k‖^2 = (A.card : ℝ)/q := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
    mask_conj, mul_assoc, sum_mul, mul_sum]
  rw [sum_comm]
  have h (x : ZMod q) (hx : x ∈ A) :
      (∑ k : ZMod q, (q : ℂ)⁻¹ * (ZMod.stdAddChar (k*x) * maskCoeff A k)) = (q:ℂ)⁻¹ := by
    rw [← mul_sum]
    simp_rw [mul_comm (ZMod.stdAddChar _)]
    rw [mask_inversion, if_pos hx, mul_one]
  rw [sum_congr rfl h]
  simp [div_eq_mul_inv]

theorem mask_zero {q : ℕ} [NeZero q] (A : Finset (ZMod q)) :
    maskCoeff A 0 = ((A.card : ℝ)/q : ℝ) := by
  simp [maskCoeff, div_eq_inv_mul]

/-- Relative total coefficient mass of an arbitrary nonempty set of accepted
residues, in terms of its cardinality alone. -/
theorem mask_relative_mass {q : ℕ} [NeZero q] (A : Finset (ZMod q)) (ha : A.Nonempty) :
    (∑ k, ‖maskCoeff A k‖) / ((A.card : ℝ)/q) ≤
      1 + Real.sqrt (((q-1 : ℕ) : ℝ) * (q - (A.card : ℝ)) / A.card) := by
  let h := (A.card : ℝ)/q
  have hh : 0 < h := div_pos (by exact_mod_cast ha.card_pos) (by exact_mod_cast NeZero.pos q)
  have hz : ‖maskCoeff A 0‖ = h := by rw [mask_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  let s := (univ : Finset (ZMod q)).erase 0
  have split (f : ZMod q → ℝ) : (∑ i ∈ s, f i) + f 0 = ∑ i, f i :=
    sum_erase_add _ _ (mem_univ _)
  have he : ∑ k ∈ s, ‖maskCoeff A k‖^2 = h - h^2 := by
    have ht := split (fun k => ‖maskCoeff A k‖^2)
    rw [mask_energy, hz] at ht
    linarith
  have hm := mask_mass s (maskCoeff A) h hh he
  rw [← split, hz, add_comm]
  have hs : s.card = q-1 := by simp [s,card_erase_of_mem,ZMod.card]
  rw [hs] at hm
  convert hm using 3
  dsimp [h]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  field_simp [hq]

/-- Simultaneous residue filters on any finite family of moduli. -/
theorem mask_product_expansion {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℕ)
    [∀ i, NeZero (q i)] (A : ∀ i, Finset (ZMod (q i))) (x : ∀ i, ZMod (q i)) :
    (∏ i, if x i ∈ A i then (1:ℂ) else 0) =
      ∑ k : ∀ i, ZMod (q i), (∏ i, maskCoeff (A i) (k i)) *
        ∏ i, ZMod.stdAddChar (k i * x i) := by
  classical
  simp_rw [← mask_inversion]
  rw [Fintype.prod_sum]
  simp_rw [prod_mul_distrib]

theorem mask_product_mass {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℕ)
    [∀ i, NeZero (q i)] (A : ∀ i, Finset (ZMod (q i))) :
    (∑ k : ∀ i, ZMod (q i), ‖∏ i, maskCoeff (A i) (k i)‖) =
      ∏ i, ∑ k, ‖maskCoeff (A i) k‖ := by
  classical
  simp_rw [norm_prod]
  rw [Fintype.prod_sum]

/-- Form of the coefficient estimate that uses only an upper bound on the
number of rejected classes. -/
theorem mask_budget {q : ℕ} [NeZero q] (A : Finset (ZMod q)) (b : ℕ)
    (hb : b < q) (hA : q-b ≤ A.card) :
    (∑ k, ‖maskCoeff A k‖) ≤ ((A.card : ℝ)/q) *
      (1 + Real.sqrt (((q-1 : ℕ) : ℝ) * b / (q-b : ℕ))) := by
  have ha : A.Nonempty := card_pos.mp (by omega)
  have h := mask_relative_mass A ha
  have hbq : (0 : ℝ) < (q-b : ℕ) := by exact_mod_cast (show 0 < q-b by omega)
  have ha' : (0 : ℝ) < A.card := by exact_mod_cast ha.card_pos
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hAc : ((q-b : ℕ) : ℝ) ≤ A.card := by exact_mod_cast hA
  have bound : (q : ℝ) - A.card ≤ b := by
    rw [Nat.cast_sub hb.le] at hAc
    linarith
  have hr : ((q : ℝ)-A.card)/A.card ≤ (b : ℝ)/(q-b : ℕ) :=
    div_le_div₀ (by positivity) bound hbq hAc
  rw [mul_div_assoc] at h
  have hh := h.trans (add_le_add_right (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hr (show (0 : ℝ) ≤ (q-1 : ℕ) by positivity))) 1)
  rw [← mul_div_assoc] at hh
  rw [mul_comm]
  exact (div_le_iff₀ (div_pos ha' hq)).mp hh

end PrimitiveRootSums

namespace PrimitiveRootSums

/-- An additive Fourier mode modulo any divisor of the size of the unit group
becomes a multiplicative character when evaluated on discrete exponents. -/
theorem exponent_mode {p q : ℕ} [NeZero q] (g : (ZMod p)ˣ)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) [NeZero p]
    (hq : q ∣ Fintype.card (ZMod p)ˣ) (k : ZMod q) :
    ∃ χ : DirichletCharacter ℂ p, ∀ t : ℕ,
      χ (g.val ^ t) = ZMod.stdAddChar ((t : ZMod q) * k) := by
  let ψ := ZMod.stdAddChar (N := q)
  have hz : ψ k ≠ 0 := by
    have h := AddChar.norm_apply ψ k
    intro e
    rw [e,norm_zero] at h
    norm_num at h
  let z := Units.mk0 (ψ k) hz
  have hpow : (ψ k)^q = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  have hzq : z^q = 1 := by apply Units.ext; exact hpow
  have hζ : z ∈ rootsOfUnity (Fintype.card (ZMod p)ˣ) ℂ := by
    rw [mem_rootsOfUnity]
    obtain ⟨d,hd⟩ := hq
    rw [hd, pow_mul, hzq, one_pow]
  refine ⟨MulChar.ofRootOfUnity hζ hg, fun t => ?_⟩
  rw [map_pow, MulChar.ofRootOfUnity_spec, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  rfl

/-- A mode from an odd modulus takes value one on minus one. -/
theorem odd_modulus_even {p q : ℕ} [NeZero p] [NeZero q] (hq : Odd q)
    (χ : DirichletCharacter ℂ p) (hχ : χ (-1) ^ q = 1) : χ.Even := by
  rcases χ.even_or_odd with he | ho
  · exact he
  · rw [show χ (-1) = -1 from ho, hq.neg_one_pow] at hχ
    norm_num at hχ

theorem exponent_mode_even {p q : ℕ} [NeZero p] [NeZero q] (hq : Odd q)
    (g : (ZMod p)ˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g) (k : ZMod q)
    (χ : DirichletCharacter ℂ p) (hχ : ∀ t : ℕ,
      χ (g.val^t) = ZMod.stdAddChar ((t : ZMod q)*k)) : χ.Even := by
  obtain ⟨t, ht⟩ := mem_powers_iff_mem_zpowers.mpr (hg (-1))
  have e := congrArg Units.val ht
  change g.val^t = -1 at e
  apply odd_modulus_even hq
  rw [← e, hχ, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self,
    zero_mul, AddChar.map_zero_eq_one]

end PrimitiveRootSums

namespace PrimitiveRootSums

open Finset

/-- The simultaneous primitive-order test at a prime divisor q of p−1,
written in exponent coordinates. The fourth exponent shifts by 3k. -/
def admissible {q : ℕ} (a b c d : ZMod q) [NeZero q] : Finset (ZMod q) :=
  univ.filter fun k => a+k ≠ 0 ∧ b+k ≠ 0 ∧ c+k ≠ 0 ∧ d+3*k ≠ 0

theorem order_filter_card {q : ℕ} [Fact q.Prime] (a b c d : ZMod q)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    q - min 4 (q-1) ≤ (admissible a b c d).card := by
  let A := admissible a b c d
  have base : 0 ∈ A := by simp [A, admissible, ha, hb, hc, hd]
  have hfour : Aᶜ ⊆ ({-a,-b,-c,-d/3} : Finset (ZMod q)) := by
    intro k hk
    by_contra! h
    have hk' : k ∉ A := mem_compl.mp hk
    apply hk'
    simp only [A, admissible, mem_filter, mem_univ, true_and]
    simp only [mem_insert, mem_singleton, not_or] at h
    refine ⟨fun e => h.1 (by linear_combination e),
      fun e => h.2.1 (by linear_combination e), fun e => h.2.2.1 (by linear_combination e), ?_⟩
    intro e
    by_cases h3 : (3 : ZMod q) = 0
    · exact hd (by simpa [h3] using e)
    · apply h.2.2.2
      apply (eq_div_iff h3).mpr
      linear_combination e
  have hbad := (card_le_card hfour).trans card_le_four
  have htotal := card_compl A
  rw [ZMod.card] at htotal
  have hpos := card_pos.mpr ⟨_, base⟩
  change q - min 4 (q-1) ≤ A.card
  omega

theorem order_filter_budget {q : ℕ} [Fact q.Prime] (a b c d : ZMod q)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    let A := admissible a b c d
    let B := min 4 (q-1)
    (∑ k, ‖maskCoeff A k‖) ≤ ((A.card : ℝ)/q) *
      (1 + Real.sqrt (((q-1 : ℕ) : ℝ)*B/(q-B : ℕ))) := by
  apply mask_budget
  · have := (Fact.out : q.Prime).pos
    omega
  · exact order_filter_card a b c d ha hb hc hd

end PrimitiveRootSums

namespace PrimitiveRootSums

open Finset

theorem prod_character_at_unit {p : ℕ} [NeZero p] {ι : Type*} (s : Finset ι)
    (χ : ι → DirichletCharacter ℂ p) (u : (ZMod p)ˣ) :
    (∏ i ∈ s, χ i) u.val = ∏ i ∈ s, χ i u.val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MulChar.one_apply_coe]
  | insert i s hi ih => simp [prod_insert hi, MulChar.coeToFun_mul, ih]

/-- A simultaneous collection of odd-modulus tests has a genuine expansion
by even multiplicative characters on every power of the generator. -/
theorem scale_expansion {p : ℕ} [NeZero p] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℕ) [∀ i, NeZero (q i)] (hq : ∀ i, Odd (q i))
    (hd : ∀ i, q i ∣ Fintype.card (ZMod p)ˣ)
    (A : ∀ i, Finset (ZMod (q i))) (g : (ZMod p)ˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    ∃ χ : (∀ i, ZMod (q i)) → DirichletCharacter ℂ p,
      (∀ k, (χ k).Even) ∧ ∀ t : ℕ,
      (if ∀ i, (t : ZMod (q i)) ∈ A i then (1:ℂ) else 0) =
        ∑ k, (∏ i, maskCoeff (A i) (k i)) * χ k (g.val^t) := by
  classical
  choose ψ hψ using fun (i : ι) (z : ZMod (q i)) => exponent_mode g hg (hd i) z
  let χ := fun k : ∀ i, ZMod (q i) => ∏ i, ψ i (k i)
  refine ⟨χ, ?_, ?_⟩
  · intro k
    change (∏ i, ψ i (k i)) ((-1 : (ZMod p)ˣ).val) = 1
    rw [prod_character_at_unit]
    exact prod_eq_one fun i _ => exponent_mode_even (hq i) g hg (k i) _ (hψ i (k i))
  · intro t
    have he := mask_product_expansion q A (fun i => (t : ZMod (q i)))
    have eqn : (∏ i, if (t : ZMod (q i)) ∈ A i then (1:ℂ) else 0) =
        (if ∀ i, (t : ZMod (q i)) ∈ A i then 1 else 0) := by
      split_ifs with h
      · simp [h]
      · obtain ⟨i,hi⟩ := not_forall.mp h
        exact prod_eq_zero (mem_univ i) (if_neg hi)
    rw [← eqn, he]
    apply sum_congr rfl
    intro k _
    congr 1
    change _ = (∏ i, ψ i (k i)) ((g^t).val)
    rw [prod_character_at_unit]
    simp only [Units.val_pow_eq_pow_val, hψ]
    apply prod_congr rfl
    intro i _
    rw [mul_comm]

theorem parity_mode {p : ℕ} [NeZero p] (g : (ZMod p)ˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hN : Even (Fintype.card (ZMod p)ˣ)) :
    ∃ η : DirichletCharacter ℂ p, ∀ t : ℕ,
      (1 + η (g.val^t))/2 = if Even t then (1:ℂ) else 0 := by
  have hz : (-1 : ℂˣ) ∈ rootsOfUnity (Fintype.card (ZMod p)ˣ) ℂ := by
    rw [mem_rootsOfUnity]
    exact hN.neg_one_pow
  refine ⟨MulChar.ofRootOfUnity hz hg, fun t => ?_⟩
  rw [map_pow, MulChar.ofRootOfUnity_spec]
  change (1+(-1:ℂ)^t)/2 = _
  by_cases he : Even t
  · rw [he.neg_one_pow, if_pos he]
    norm_num
  · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow, if_neg he]
    norm_num

end PrimitiveRootSums

namespace PrimitiveRootSums

open Finset

/-- The bound also holds for the principal character by exact cancellation. -/
theorem uniform_scaled_bound {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (χ : DirichletCharacter ℂ p) (a : (ZMod p)ˣ) :
    ‖∑ x : ZMod p, χ x * (centered (a.val*x) : ℂ)‖ ≤ Real.sqrt p*(1+Real.log p)/2 := by
  rw [char_residue_scaled]
  by_cases h : χ = 1
  · have he : χ.Even := by rw [h]; simp [DirichletCharacter.Even, MulChar.one_apply]
    rw [even_weight_cancels _ he.to_fun, norm_zero]
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
    positivity
  · exact char_residue_bound hp χ h

/-- Keeping the even exponents costs only half the total Fourier mass.
All modes coming from odd moduli already cancel before the parity twist. -/
theorem parity_selection_bound {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {ι : Type*} [Fintype ι] (c : ι → ℂ) (χ : ι → DirichletCharacter ℂ p)
    (he : ∀ i, (χ i).Even) (η : DirichletCharacter ℂ p) (a : (ZMod p)ˣ) :
    ‖∑ x : ZMod p, (∑ i, c i * χ i x) * ((1+η x)/2) * (centered (a.val*x) : ℂ)‖ ≤
      (∑ i, ‖c i‖)/2 * (Real.sqrt p*(1+Real.log p)/2) := by
  let F := fun x : ZMod p => (centered (a.val*x) : ℂ)
  have ev (i : ι) : (∑ x, χ i x * F x) = 0 := by
    have h := char_residue_scaled (χ i) a
    rw [even_weight_cancels _ (he i).to_fun, norm_zero] at h
    exact norm_eq_zero.mp h
  have eqn : (∑ x, (∑ i, c i * χ i x) * ((1+η x)/2) * F x) =
      (1/2 : ℂ) * ∑ i, c i * ∑ x : ZMod p, ((χ i)*η) x * F x := by
    simp_rw [sum_mul]
    rw [sum_comm]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    have e (x : ZMod p) : c i * χ i x * ((1+η x)/2) * F x =
        (c i/2)*(χ i x * F x) + (c i/2)*(((χ i)*η) x * F x) := by
      simp only [MulChar.coeToFun_mul, Pi.mul_apply]
      ring
    simp_rw [e]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ev, mul_zero, zero_add]
    ring
  change ‖∑ x, (∑ i, c i * χ i x) * ((1+η x)/2) * F x‖ ≤ _
  rw [eqn, norm_mul]
  have ht : ‖∑ i, c i * ∑ x, ((χ i)*η) x * F x‖ ≤
      (∑ i, ‖c i‖) * (Real.sqrt p*(1+Real.log p)/2) := by
    rw [sum_mul]
    apply (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro i _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (uniform_scaled_bound hp _ a) (norm_nonneg _)
  rw [norm_div, norm_one, Complex.norm_ofNat]
  linarith only [ht]

end PrimitiveRootSums

namespace PrimitiveRootSums

open Finset

/-- Discrepancy of the actual selected field multipliers. The exponent tests
and their parity projection are part of the hypothesis describing S. -/
theorem filtered_moment {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℕ) [∀ i, NeZero (q i)]
    (hq : ∀ i, Odd (q i)) (hd : ∀ i, q i ∣ Fintype.card (ZMod p)ˣ)
    (A : ∀ i, Finset (ZMod (q i))) (g : (ZMod p)ˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (S : Finset (ZMod p)) (hs : ∀ t : ℕ,
      g.val^t ∈ S ↔ (∀ i, (t : ZMod (q i)) ∈ A i) ∧ Even t)
    (a : (ZMod p)ˣ) :
    ‖∑ x ∈ S, (centered (a.val*x) : ℂ)‖ ≤
      (∏ i, ∑ k, ‖maskCoeff (A i) k‖)/2 * (Real.sqrt p*(1+Real.log p)/2) := by
  classical
  obtain ⟨χ,he,hex⟩ := scale_expansion q hq hd A g hg
  have hN : Even (Fintype.card (ZMod p)ˣ) := by
    rw [ZMod.card_units]
    obtain ⟨m,hm⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    exact ⟨m, by omega⟩
  obtain ⟨η,hη⟩ := parity_mode g hg hN
  let c := fun k : ∀ i, ZMod (q i) => ∏ i, maskCoeff (A i) (k i)
  have ht := parity_selection_bound hp c χ he η a
  rw [show (∑ k, ‖c k‖) = _ from mask_product_mass q A] at ht
  apply le_trans (le_of_eq ?_) ht
  congr 1
  calc
    _ = ∑ x : ZMod p, if x ∈ S then (centered (a.val*x) : ℂ) else 0 := by simp [sum_ite_mem]
    _ = _ := by
      apply sum_congr rfl
      intro x _
      by_cases hx : x = 0
      · simp [hx, centered]
      · obtain ⟨t,et⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 x hx))
        have eqx := congrArg Units.val et
        change g.val^t = x at eqx
        rw [← eqx, hη]
        simp only [hs, c, ← hex t]
        by_cases h₁ : ∀ i, (t : ZMod (q i)) ∈ A i <;> by_cases h₂ : Even t <;> simp [h₁,h₂]

/-- The discrepancy constant for the four simultaneous primitive-root tests.
Each q-factor has at most min(4,q−1) excluded residues. -/
theorem primitive_filter_moment {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℕ) [∀ i, Fact (q i).Prime]
    (hq : ∀ i, Odd (q i)) (hd : ∀ i, q i ∣ Fintype.card (ZMod p)ˣ)
    (a b c d : ∀ i, ZMod (q i)) (hn : ∀ i, a i ≠ 0 ∧ b i ≠ 0 ∧ c i ≠ 0 ∧ d i ≠ 0)
    (g : (ZMod p)ˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g) (S : Finset (ZMod p))
    (hs : ∀ t : ℕ, g.val^t ∈ S ↔
      (∀ i, (t : ZMod (q i)) ∈ admissible (a i) (b i) (c i) (d i)) ∧ Even t)
    (u : (ZMod p)ˣ) :
    let D := (∏ i, ((admissible (a i) (b i) (c i) (d i)).card : ℝ)/q i)/2
    let B := fun i => min 4 (q i - 1)
    ‖∑ x ∈ S, (centered (u.val*x) : ℂ)‖ ≤ D *
      (∏ i, (1+Real.sqrt (((q i-1 : ℕ) : ℝ)*B i/(q i-B i : ℕ)))) *
      (Real.sqrt p*(1+Real.log p)/2) := by
  intro D B
  let A := fun i => admissible (a i) (b i) (c i) (d i)
  have h := filtered_moment hp q hq hd A g hg S hs u
  have bound := prod_le_prod (s := univ) (fun i _ => sum_nonneg (fun k _ => norm_nonneg (maskCoeff (A i) k)))
    (fun i _ => order_filter_budget (a i) (b i) (c i) (d i)
      (hn i).1 (hn i).2.1 (hn i).2.2.1 (hn i).2.2.2)
  rw [prod_mul_distrib] at bound
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  dsimp [D,B]
  linarith only [bound]

end PrimitiveRootSums

namespace PrimitiveRootSums

open Finset
open scoped Function

/-- Every fiber of a surjective homomorphism has the same cardinality.
Consequently a filter on the codomain retains exactly its density upstairs. -/
theorem preimage_density {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H]
    [DecidableEq H] (f : G →+ H) (hs : Function.Surjective f) (A : Finset H) :
    (univ.filter fun x => f x ∈ A).card * Fintype.card H = A.card * Fintype.card G := by
  classical
  let K := (univ.filter fun x => f x = 0).card
  have fiber (y : H) : (univ.filter fun x => f x = y).card = K :=
    AddMonoidHom.card_fiber_eq_of_mem_range f (hs y) (hs 0)
  have count (S : Finset H) :
      (univ.filter fun x => f x ∈ S).card = S.card * K := by
    rw [← sum_card_fiberwise_eq_card_filter]
    simp [fiber]
  have total := count univ
  simp at total
  rw [count, total]
  ac_rfl

/-- Simultaneous independent residue tests on an exponent modulo N. The
moduli need only be pairwise coprime divisors with product dividing N;
prime powers in N therefore cause no loss. -/
theorem crt_filter_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ℕ} [NeZero N] (q : ι → ℕ) [∀ i, NeZero (q i)]
    (hc : Pairwise (Nat.Coprime on q)) (hd : (∏ i, q i) ∣ N)
    (A : ∀ i, Finset (ZMod (q i))) :
    (univ.filter fun x : ZMod N => ∀ i,
      ZMod.castHom ((dvd_prod_of_mem q (mem_univ i)).trans hd) (ZMod (q i)) x ∈ A i).card *
        (∏ i, q i) = (∏ i, (A i).card) * N := by
  classical
  let P := ∏ i, q i
  let f : ZMod N →+* (∀ i, ZMod (q i)) :=
    (ZMod.prodEquivPi q hc).toRingHom.comp (ZMod.castHom hd (ZMod P))
  have surj : Function.Surjective f :=
    (ZMod.prodEquivPi q hc).surjective.comp (ZMod.castHom_surjective hd)
  have term (i : ι) (x : ZMod N) : f x i =
      ZMod.castHom ((dvd_prod_of_mem q (mem_univ i)).trans hd) (ZMod (q i)) x := by
    obtain ⟨j,rfl⟩ := ZMod.intCast_surjective x
    simp [f]
  have h := preimage_density f.toAddMonoidHom surj (Fintype.piFinset A)
  change (univ.filter (fun x => f x ∈ Fintype.piFinset A)).card * _ = _ at h
  simpa only [Fintype.mem_piFinset,
    term, Fintype.card_piFinset, Fintype.card_pi, ZMod.card] using h

end PrimitiveRootSums

namespace PrimitiveRootSums

open Finset

/-- The exponent cycle embeds in the field as its nonzero residues, with
the expected value at every natural exponent. -/
theorem scale_embedding {p : ℕ} [Fact p.Prime] (g : (ZMod p)ˣ)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    ∃ e : ZMod (p-1) ↪ ZMod p,
      (∀ t : ℕ, e t = g.val^t) ∧ ∀ k, e k ≠ 0 := by
  have hn : Nat.card (ZMod p)ˣ = p-1 := by rw [Nat.card_eq_fintype_card, ZMod.card_units]
  let E := zmodMulEquivOfGenerator hg hn
  refine ⟨⟨fun k => (E (Multiplicative.ofAdd k)).val, fun {x y} h =>
      E.injective (Units.ext h)⟩, ?_, fun k => (E _).ne_zero⟩
  intro t
  have eqn := zmodMulEquivOfGenerator_apply_ofAdd_intCast hg hn (t : ℤ)
  change (E (Multiplicative.ofAdd (t : ZMod (p-1)))).val = g.val^t
  simpa only [Int.cast_natCast, zpow_natCast, Units.val_pow_eq_pow_val] using congrArg Units.val eqn

/-- From a set of exponents, obtain the scale set with the same cardinality
and exact membership on powers of the generator. -/
theorem construct_scales {p : ℕ} [Fact p.Prime] (g : (ZMod p)ˣ)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (K : Finset (ZMod (p-1))) :
    ∃ S : Finset (ZMod p), S.card = K.card ∧ (∀ x ∈ S, x ≠ 0) ∧
      ∀ t : ℕ, g.val^t ∈ S ↔ (t : ZMod (p-1)) ∈ K := by
  obtain ⟨e,he,hn⟩ := scale_embedding g hg
  refine ⟨K.map e, card_map _, ?_, ?_⟩
  · intro x hx
    obtain ⟨k,_,rfl⟩ := mem_map.mp hx
    exact hn k
  · intro t
    rw [← he, mem_map']

/-- Scale a fixed ordered pair injectively, preserving each index count. -/
def scaled_pair {p : ℕ} (a b : (ZMod p)ˣ) : ZMod p ↪ ZMod p × ZMod p where
  toFun x := (a.val*x,b.val*x)
  inj' := fun {_ _} h => a.mulLeft.injective (congrArg Prod.fst h)

end PrimitiveRootSums

namespace PrimitiveRootSums

open Finset
open scoped Function

def exponentBox {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N]
    (q : ι → ℕ) [∀ i, NeZero (q i)] (hd : (∏ i, q i) ∣ N)
    (A : ∀ i, Finset (ZMod (q i))) : Finset (ZMod N) :=
  univ.filter fun x => ∀ i, ZMod.castHom ((dvd_prod_of_mem q (mem_univ i)).trans hd) _ x ∈ A i

/-- An omitted test can discard exactly its local proportion of a retained
CRT box. The other moduli, their accepted classes and their powers are arbitrary. -/
theorem omitted_test_count {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N]
    (q : ι → ℕ) [∀ i, NeZero (q i)] (hc : Pairwise (Nat.Coprime on q))
    (hd : (∏ i, q i) ∣ N) (A : ∀ i, Finset (ZMod (q i))) (j : ι)
    (hu : A j = univ) (bad : Finset (ZMod (q j))) :
    (exponentBox q hd (Function.update A j bad)).card * q j =
      (exponentBox q hd A).card * bad.card := by
  classical
  let P := ∏ i, q i
  have hP : 0 < P := prod_pos fun i _ => NeZero.pos (q i)
  have total := crt_filter_count q hc hd A
  have cut := crt_filter_count q hc hd (Function.update A j bad)
  change (exponentBox q hd A).card * P = _ at total
  change (exponentBox q hd (Function.update A j bad)).card * P = _ at cut
  let T := ∏ i ∈ univ.erase j, (A i).card
  have eq1 : (∏ i, (A i).card) = T * q j := by
    rw [← prod_erase_mul _ _ (mem_univ j), hu, card_univ, ZMod.card]
  have eq2 : (∏ i, ((Function.update A j bad) i).card) = T * bad.card := by
    rw [← prod_erase_mul _ _ (mem_univ j), Function.update_self]
    congr 1
    apply prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (mem_erase.mp hi).1]
  rw [eq1] at total
  rw [eq2] at cut
  apply Nat.eq_of_mul_eq_mul_right hP
  calc
    _ = ((exponentBox q hd (Function.update A j bad)).card * P) * q j := by ac_rfl
    _ = ((exponentBox q hd A).card * P) * bad.card := by rw [cut, total]; ac_rfl
    _ = _ := by ac_rfl

/-- Summing the losses at omitted primes gives a certified upper bound for
the discarded union even when several local tests fail at the same exponent. -/
theorem omitted_union_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N]
    (q : ι → ℕ) [∀ i, NeZero (q i)] (hc : Pairwise (Nat.Coprime on q))
    (hd : (∏ i, q i) ∣ N) (A bad : ∀ i, Finset (ZMod (q i))) (J : Finset ι)
    (hu : ∀ i ∈ J, A i = univ) :
    ((J.biUnion fun i => exponentBox q hd (Function.update A i (bad i))).card : ℝ) ≤
      (exponentBox q hd A).card * ∑ i ∈ J, ((bad i).card : ℝ)/q i := by
  classical
  calc
    _ ≤ ∑ i ∈ J, ((exponentBox q hd (Function.update A i (bad i))).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [← mul_div_assoc, eq_div_iff (by exact_mod_cast NeZero.ne (q i))]
      exact_mod_cast omitted_test_count q hc hd A i (hu i hi) (bad i)

/-- In real-valued form the CRT count is the ambient size times the product
of the accepted proportions at the selected primes. -/
theorem box_density {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N]
    (q : ι → ℕ) [∀ i, NeZero (q i)] (hc : Pairwise (Nat.Coprime on q))
    (hd : (∏ i, q i) ∣ N) (A : ∀ i, Finset (ZMod (q i))) :
    ((exponentBox q hd A).card : ℝ) = N * ∏ i, ((A i).card : ℝ)/q i := by
  classical
  have h := crt_filter_count q hc hd A
  change (exponentBox q hd A).card * (∏ i, q i) = _ at h
  have h' : ((exponentBox q hd A).card : ℝ) * (∏ i, (q i : ℝ)) =
      (∏ i, ((A i).card : ℝ)) * N := by exact_mod_cast h
  have hpos : (∏ i, (q i : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast NeZero.ne (q i)
  rw [prod_div_distrib, ← mul_div_assoc, eq_div_iff hpos, mul_comm (N:ℝ)]
  exact h'

end PrimitiveRootSums

namespace PrimitiveRootSums

open Finset

/-- The integer amount lost when reducing a sum modulo p, in terms of the
three centered residues used in the character estimate. -/
theorem carry_identity {p : ℕ} [NeZero p] (a b : ZMod p)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : a+b ≠ 0) :
    ((a.val+b.val-(a+b).val : ℕ) : ℝ) =
      p * (1/2 + centered a + centered b - centered (a+b)) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [Nat.cast_sub (ZMod.val_add_le a b), Nat.cast_add]
  simp only [centered, if_neg ha, if_neg hb, if_neg hc]
  field_simp
  ring

/-- The three error terms can be estimated individually. A surplus over
the discarded count then gives exactly the strict inequality used in H3. -/
theorem carry_surplus {p : ℕ} [NeZero p] (s bad : Finset (ZMod p × ZMod p))
    (B : ℝ)
    (hn : ∀ e ∈ s, e.1 ≠ 0 ∧ e.2 ≠ 0 ∧ e.1+e.2 ≠ 0)
    (h₁ : ∑ e ∈ s, centered e.1 ≤ B)
    (h₂ : ∑ e ∈ s, centered e.2 ≤ B)
    (h₃ : - (∑ e ∈ s, centered (e.1+e.2)) ≤ B)
    (hs : 3*B + bad.card < (s.card : ℝ)/2) :
    (∑ e ∈ s, (e.1.val + e.2.val - (e.1+e.2).val)) + p*bad.card < p*s.card := by
  have ident : (∑ e ∈ s, ((e.1.val+e.2.val-(e.1+e.2).val : ℕ) : ℝ)) =
      p * ((s.card : ℝ)/2 + (∑ e ∈ s, centered e.1) + (∑ e ∈ s, centered e.2) -
        ∑ e ∈ s, centered (e.1+e.2)) := by
    rw [sum_congr rfl (fun e he => carry_identity _ _ (hn e he).1 (hn e he).2.1 (hn e he).2.2)]
    simp [← mul_sum, sum_sub_distrib, sum_add_distrib, div_eq_mul_inv]
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have h : (s.card : ℝ)/2 + (∑ e ∈ s, centered e.1) + (∑ e ∈ s, centered e.2) -
      (∑ e ∈ s, centered (e.1+e.2)) + bad.card < s.card := by linarith
  have h' := mul_lt_mul_of_pos_left h hp
  rw [mul_add, ← ident] at h'
  exact_mod_cast h'

end PrimitiveRootSums

namespace PrimitiveRootSums

open Finset

/-- Transform the strict numerical sieve test into a count surplus after
multiplication by the positive size of the selected family. -/
theorem count_surplus {N D R H L b s : ℝ} (hN : 0 < N) (hD : 0 < D)
    (hs : s = N*D) (hb : b ≤ s*L) (ht : 3*H/N*R < 1/2-L) :
    3*(D*R*H)+b < s/2 := by
  rw [hs] at hb ⊢
  have h := mul_lt_mul_of_pos_right ht (mul_pos hN hD)
  field_simp [hN.ne'] at h
  nlinarith

/-- Assemble the uniform moment on all nonzero scales into the exact
carry inequality for a pair and any discarded subset of scales. -/
theorem pair_carry_estimate {p : ℕ} [Fact p.Prime] (S T : Finset (ZMod p))
    (a b c : (ZMod p)ˣ) (hc : a.val+b.val = c.val) (hs : ∀ x ∈ S, x ≠ 0)
    (B : ℝ) (h : ∀ u : (ZMod p)ˣ, ‖∑ x ∈ S, (centered (u.val*x) : ℂ)‖ ≤ B)
    (hsur : 3*B + T.card < (S.card : ℝ)/2) :
    let s := S.map (scaled_pair a b)
    let bad := T.map (scaled_pair a b)
    (∑ e ∈ s, (e.1.val+e.2.val-(e.1+e.2).val)) + p*bad.card < p*s.card := by
  intro s bad
  have realBound (u : (ZMod p)ˣ) : |∑ x ∈ S, centered (u.val*x)| ≤ B := by
    simpa only [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] using h u
  apply carry_surplus s bad B
  · intro e he
    obtain ⟨x,hx,rfl⟩ := mem_map.mp he
    change a.val*x ≠ 0 ∧ b.val*x ≠ 0 ∧ a.val*x + b.val*x ≠ 0
    rw [← add_mul, hc]
    exact ⟨mul_ne_zero a.ne_zero (hs x hx), mul_ne_zero b.ne_zero (hs x hx),
      mul_ne_zero c.ne_zero (hs x hx)⟩
  · simp only [s, sum_map]
    change (∑ x ∈ S, centered (a.val*x)) ≤ B
    exact (le_abs_self _).trans (realBound a)
  · simp only [s, sum_map]
    change (∑ x ∈ S, centered (b.val*x)) ≤ B
    exact (le_abs_self _).trans (realBound b)
  · simp only [s, sum_map]
    change -(∑ x ∈ S, centered (a.val*x+b.val*x)) ≤ B
    simp_rw [← add_mul, hc]
    exact (neg_le_abs _).trans (realBound c)
  · simpa [s,bad] using hsur

end PrimitiveRootSums

namespace PrimitiveRootSums

/-- A power of a primitive root is again primitive precisely when its exponent
avoids zero at every prime divisor of the group order. -/
theorem root_power_test {G : Type*} [CommMonoid G] {g : G} {N : ℕ}
    (hN : 0 < N) (hg : IsPrimitiveRoot g N) (t : ℕ) :
    IsPrimitiveRoot (g^t) N ↔ ∀ q ∈ N.primeFactors, (t : ZMod q) ≠ 0 := by
  rw [hg.pow_iff_coprime hN]
  constructor
  · intro hc q hq hz
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hp,(ZMod.natCast_eq_zero_iff t q).mp hz,hd⟩) hc
  · intro he
    by_contra h
    obtain ⟨q,hp,ht,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact he q (Nat.mem_primeFactors.mpr ⟨hp,hd,hN.ne'⟩) ((ZMod.natCast_eq_zero_iff t q).mpr ht)

/-- All four order assertions for a scaled pair are exactly the four local
exponent tests. Assumes g^i+g^j = g^l, the starting modular triple. -/
theorem scaled_orders_iff {p N : ℕ} {g : ZMod p} (hN : 0 < N) (hg : IsPrimitiveRoot g N)
    (i j l t : ℕ) (hc : g^i+g^j = g^l) :
    let a := g^t*g^i
    let b := g^t*g^j
    (IsPrimitiveRoot a N ∧ IsPrimitiveRoot b N ∧ IsPrimitiveRoot (a+b) N ∧
      IsPrimitiveRoot (a*b*(a+b)) N) ↔
      ∀ q ∈ N.primeFactors,
        (i : ZMod q)+t ≠ 0 ∧ (j : ZMod q)+t ≠ 0 ∧ (l : ZMod q)+t ≠ 0 ∧
        (i+j+l : ℕ) + (3 : ZMod q)*t ≠ 0 := by
  intro a b
  have ha : a = g^(i+t) := by simp [a, pow_add, mul_comm]
  have hb : b = g^(j+t) := by simp [b, pow_add, mul_comm]
  have hs : a+b = g^(l+t) := by dsimp [a,b]; rw [← mul_add, hc, pow_add, mul_comm]
  have hd : a*b*(a+b) = g^(i+j+l+3*t) := by
    rw [hs,ha,hb,← pow_add,← pow_add]
    congr 1
    omega
  rw [hd, hs, ha, hb]
  simp only [root_power_test hN hg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  grind

end PrimitiveRootSums

namespace PrimitiveRootSums

open Finset

def primeBox (N : ℕ) [NeZero N] (F : Finset ℕ) (A : ∀ q : ℕ, Finset (ZMod q)) :
    Finset (ZMod N) := univ.filter fun x => ∀ q ∈ F, (x.val : ZMod q) ∈ A q

theorem primeBox_density (N : ℕ) [NeZero N] (F : Finset ℕ) (hf : F ⊆ N.primeFactors)
    (A : ∀ q : ℕ, Finset (ZMod q)) :
    ((primeBox N F A).card : ℝ) = N * ∏ q ∈ F, ((A q).card : ℝ)/q := by
  classical
  let (i : F) : NeZero (i : ℕ) := ⟨(Nat.prime_of_mem_primeFactors (hf i.2)).ne_zero⟩
  have hd : (∏ i : F, (i : ℕ)) ∣ N := by
    rw [prod_coe_sort F (fun q : ℕ => q)]
    exact (prod_dvd_prod_of_subset F N.primeFactors id hf).trans (Nat.prod_primeFactors_dvd N)
  have hc : Pairwise (fun i j : F => Nat.Coprime (i : ℕ) (j : ℕ)) := by
    intro i j hij
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hf i.2))
      (Nat.prime_of_mem_primeFactors (hf j.2))).mpr (fun h => hij (Subtype.ext h))
  have h := box_density (fun i : F => (i : ℕ)) hc hd (fun i => A i)
  rw [prod_coe_sort F (fun q : ℕ => ((A q).card : ℝ)/q)] at h
  apply Eq.trans _ h
  congr 2
  ext x
  simp only [primeBox, exponentBox, mem_filter, mem_univ, true_and, ZMod.castHom_apply, ZMod.cast_eq_val, Subtype.forall]

theorem primeBox_natCast (N : ℕ) [NeZero N] (F : Finset ℕ) (hf : F ⊆ N.primeFactors)
    (A : ∀ q : ℕ, Finset (ZMod q)) (t : ℕ) :
    (t : ZMod N) ∈ primeBox N F A ↔ ∀ q ∈ F, (t : ZMod q) ∈ A q := by
  simp only [primeBox, mem_filter, mem_univ, true_and]
  have eqn (q : ℕ) (hq : q ∈ F) : (((t : ZMod N).val : ℕ) : ZMod q) = t := by
    have h := congrArg (ZMod.castHom (Nat.dvd_of_mem_primeFactors (hf hq)) (ZMod q))
      (ZMod.natCast_zmod_val (t : ZMod N))
    simpa only [map_natCast] using h
  exact ⟨fun h q hq => eqn q hq ▸ h q hq, fun h q hq => (eqn q hq).symm ▸ h q hq⟩

theorem primeBox_antitone (N : ℕ) [NeZero N] (A : ∀ q : ℕ, Finset (ZMod q))
    {F G : Finset ℕ} (h : F ⊆ G) : primeBox N G A ⊆ primeBox N F A := by
  simp only [primeBox, subset_iff, mem_filter, mem_univ, true_and]
  exact fun _ hx q hq => hx q (h hq)

/-- Omitted tests can overlap. Count each rejected slice by subtracting the
box with one additional accepted prime test. -/
theorem primeBox_loss (N : ℕ) [NeZero N] (F : Finset ℕ) (hf : F ⊆ N.primeFactors)
    (A : ∀ q : ℕ, Finset (ZMod q)) :
    (((primeBox N F A) \ (primeBox N N.primeFactors A)).card : ℝ) ≤
      (primeBox N F A).card * ∑ q ∈ N.primeFactors \ F, (1-((A q).card : ℝ)/q) := by
  classical
  let K := primeBox N F A
  let cut := fun q => K \ primeBox N (insert q F) A
  have sub : K \ primeBox N N.primeFactors A ⊆ (N.primeFactors \ F).biUnion cut := by
    intro t ht
    obtain ⟨htK,htout⟩ := mem_sdiff.mp ht
    have hloc : ∀ q ∈ F, (t.val : ZMod q) ∈ A q := (mem_filter.mp htK).2
    simp only [primeBox, mem_filter, mem_univ, true_and, not_forall] at htout
    obtain ⟨q,hq,hn⟩ := htout
    refine mem_biUnion.mpr ⟨q, mem_sdiff.mpr ⟨hq,fun h => hn (hloc q h)⟩,
      mem_sdiff.mpr ⟨htK,fun h => hn ((mem_filter.mp h).2 q (mem_insert_self q F))⟩⟩
  calc
    _ ≤ ∑ q ∈ N.primeFactors \ F, ((cut q).card : ℝ) := by
      exact_mod_cast (card_le_card sub).trans card_biUnion_le
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro q hq
      obtain ⟨hp,hout⟩ := mem_sdiff.mp hq
      have hsub : primeBox N (insert q F) A ⊆ K := primeBox_antitone N A (subset_insert _ _)
      rw [show (cut q).card = K.card - (primeBox N (insert q F) A).card from card_sdiff_of_subset hsub,
        Nat.cast_sub (card_le_card hsub), primeBox_density N (insert q F) (insert_subset hp hf) A,
        prod_insert hout]
      dsimp [K]
      rw [primeBox_density N F hf A]
      ring

end PrimitiveRootSums

namespace PrimitiveRootSums

open Finset

def localSet (i j l q : ℕ) : Finset (ZMod q) :=
  if h : q = 0 then ∅ else
    let : NeZero q := ⟨h⟩
    admissible i j l (i+j+l : ℕ)

theorem localSet_eq (i j l q : ℕ) [NeZero q] :
    localSet i j l q = admissible i j l (i+j+l : ℕ) := by simp [localSet, NeZero.ne q]

def baseValid (N i j l : ℕ) : Prop :=
  ∀ q ∈ N.primeFactors, (i : ZMod q) ≠ 0 ∧ (j : ZMod q) ≠ 0 ∧
    (l : ZMod q) ≠ 0 ∧ ((i+j+l : ℕ) : ZMod q) ≠ 0

theorem parity_set (i j l : ℕ) (hi : (i : ZMod 2) ≠ 0) (hj : (j : ZMod 2) ≠ 0)
    (hl : (l : ZMod 2) ≠ 0) (ht : ((i+j+l : ℕ) : ZMod 2) ≠ 0) :
    localSet i j l 2 = {0} := by
  have all : ∀ a b c d : ZMod 2, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
      admissible a b c d = {0} := by decide
  exact (localSet_eq ..).trans (all _ _ _ _ hi hj hl ht)

noncomputable def density (J : Finset ℕ) (i j l : ℕ) : ℝ :=
  (∏ q ∈ J, ((localSet i j l q).card : ℝ)/q)/2

def rejectBound (q : ℕ) := min 4 (q-1)

noncomputable def momentFactor (q : ℕ) : ℝ :=
  1+Real.sqrt (((q-1 : ℕ) : ℝ)*rejectBound q/(q-rejectBound q : ℕ))

/-- Select parity and the retained odd primes. The removed set is exactly
the exponents in that selection that fail at least one primitive-order test. -/
theorem sieve_family (N i j l : ℕ) [NeZero N] (h2 : 2 ∈ N.primeFactors)
    (J : Finset ℕ) (hJ : J ⊆ N.primeFactors.erase 2) (hv : baseValid N i j l) :
    ∃ K L : Finset (ZMod N), L ⊆ K ∧
      (∀ t : ℕ, (t : ZMod N) ∈ K ↔ (∀ q ∈ J, (t : ZMod q) ∈ localSet i j l q) ∧ Even t) ∧
      (∀ t : ℕ, (t : ZMod N) ∈ K \ L → ∀ q ∈ N.primeFactors, (t : ZMod q) ∈ localSet i j l q) ∧
      0 < density J i j l ∧ (K.card : ℝ) = N*density J i j l ∧
      (L.card : ℝ) ≤ K.card * ∑ q ∈ N.primeFactors.erase 2 \ J, (rejectBound q : ℝ)/q := by
  classical
  let A := localSet i j l
  let F := insert 2 J
  let K := primeBox N F A
  let good := primeBox N N.primeFactors A
  have hout : 2 ∉ J := fun h => (mem_erase.mp (hJ h)).1 rfl
  have hF : F ⊆ N.primeFactors := insert_subset h2 (hJ.trans (erase_subset ..))
  have ht := hv 2 h2
  have hpar : A 2 = {0} := parity_set i j l ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
  have hp (q : ℕ) (hq : q ∈ N.primeFactors) : (A q).Nonempty := by
    let : NeZero q := ⟨(Nat.prime_of_mem_primeFactors hq).ne_zero⟩
    have h := hv q hq
    exact ⟨0, by simpa only [A,localSet_eq,admissible,mem_filter,mem_univ,true_and,mul_zero,add_zero] using h⟩
  refine ⟨K, K \ good, sdiff_subset, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [primeBox_natCast N F hF A t]
    simp [F, hpar, ZMod.natCast_eq_zero_iff, even_iff_two_dvd, A, and_comm]
  · intro t ht'
    have h := mem_sdiff.mp ht'
    have hgood : (t : ZMod N) ∈ good := by
      by_contra hc
      exact h.2 (mem_sdiff.mpr ⟨h.1,hc⟩)
    exact (primeBox_natCast N N.primeFactors (Subset.rfl) A t).mp hgood
  · apply div_pos _ (by norm_num)
    apply prod_pos
    intro q hq
    have hq' := (mem_erase.mp (hJ hq)).2
    exact div_pos (by exact_mod_cast (hp q hq').card_pos)
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq').pos)
  · rw [primeBox_density N F hF A]
    simp only [F,prod_insert hout,hpar,card_singleton,Nat.cast_one,Nat.cast_ofNat]
    dsimp [density,A]
    ring
  · have loss := primeBox_loss N F hF A
    have seteq : N.primeFactors \ F = N.primeFactors.erase 2 \ J := by
      ext q
      simp [F, and_assoc, and_left_comm, and_comm]
    rw [seteq] at loss
    apply loss.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro q hq
    have hq' := (mem_erase.mp (mem_sdiff.mp hq).1).2
    let : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq'⟩
    have h := hv q hq'
    have hcard := order_filter_card _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2
    have hqpos := (Fact.out : q.Prime).pos
    have hn : q ≤ (A q).card + rejectBound q := by
      dsimp [A,rejectBound]
      rw [localSet_eq]
      omega
    have hr : (q : ℝ) ≤ (A q).card + (rejectBound q : ℝ) := by exact_mod_cast hn
    have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
    apply (le_div_iff₀ hqR).mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hqR.ne']
    linarith

end PrimitiveRootSums

namespace PrimitiveRootSums

open Finset

/-- For any prime with a modular starting triple, the quantitative sieve
criterion produces a positive surplus of pairs over all possible discards. -/
theorem analytic_case {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) (J : Finset ℕ)
    (hJ : J ⊆ (p-1).primeFactors.erase 2)
    (works : 3*Real.sqrt p*(1+Real.log p)/(2*((p-1 : ℕ) : ℝ)) *
      (∏ q ∈ J, momentFactor q) < 1/2 - ∑ q ∈ (p-1).primeFactors.erase 2 \ J,
        (rejectBound q : ℝ)/q) :
    ∃ s bad : Finset (ZMod p × ZMod p), bad ⊆ s ∧
      (∀ e ∈ s \ bad, e.1 ≠ e.2 ∧ IsPrimitiveRoot e.1 (p-1) ∧
        IsPrimitiveRoot e.2 (p-1) ∧ IsPrimitiveRoot (e.1+e.2) (p-1) ∧
        IsPrimitiveRoot (e.1*e.2*(e.1+e.2)) (p-1)) ∧
      (∑ e ∈ s, (e.1.val+e.2.val-(e.1+e.2).val)) + p*bad.card < p*s.card := by
  classical
  let N := p-1
  have hN : 0 < N := by dsimp [N]; omega
  let : NeZero N := ⟨hN.ne'⟩
  have h2 : 2 ∈ N.primeFactors := by
    obtain ⟨m,hm⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ⟨m, by dsimp [N]; omega⟩,hN.ne'⟩
  obtain ⟨a,b,hab,ha,hb,hc,hd⟩ := StartingTriple.exists_pair hp
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have gr : IsPrimitiveRoot g.val N := by
    rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf,
      orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have ex (u : (ZMod p)ˣ) : ∃ t : ℕ, g.val^t = u.val := by
    obtain ⟨t,ht⟩ := mem_powers_iff_mem_zpowers.mpr (hg u)
    exact ⟨t, congrArg Units.val ht⟩
  let a' := Units.mk0 a (ha.ne_zero hN.ne')
  let b' := Units.mk0 b (hb.ne_zero hN.ne')
  let c' := Units.mk0 (a+b) (hc.ne_zero hN.ne')
  obtain ⟨i,hi⟩ := ex a'
  obtain ⟨j,hj⟩ := ex b'
  obtain ⟨l,hl⟩ := ex c'
  change g.val^i = a at hi
  change g.val^j = b at hj
  change g.val^l = a+b at hl
  have triple : g.val^i+g.val^j = g.val^l := by rw [hi,hj,hl]
  have hv : baseValid N i j l := by
    have hd' : g.val^(i+j+l) = a*b*(a+b) := by rw [pow_add,pow_add,hi,hj,hl]
    intro q hq
    exact ⟨(root_power_test hN gr i).mp (hi ▸ ha) q hq,
      (root_power_test hN gr j).mp (hj ▸ hb) q hq,
      (root_power_test hN gr l).mp (hl ▸ hc) q hq,
      (root_power_test hN gr _).mp (hd' ▸ hd) q hq⟩
  obtain ⟨K,L,hLK,hK,hL,hD,hsize,hloss⟩ := sieve_family N i j l h2 J hJ hv
  obtain ⟨E,hE,hnE⟩ := scale_embedding g hg
  let S := K.map E
  let T := L.map E
  let pair := scaled_pair a' b'
  have hS : S.card = K.card := card_map _
  have hT : T.card = L.card := card_map _
  have inc : T ⊆ S := map_subset_map.mpr hLK
  have nonzero : ∀ x ∈ S, x ≠ 0 := by
    intro x hx
    obtain ⟨k,_,rfl⟩ := mem_map.mp hx
    exact hnE k
  refine ⟨S.map pair,T.map pair,map_subset_map.mpr inc,?_,?_⟩
  · intro e he
    obtain ⟨hm,hnot⟩ := mem_sdiff.mp he
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hm
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hx
    have hkl : k ∈ K \ L := mem_sdiff.mpr ⟨hk,fun hl' =>
      hnot (mem_map_of_mem pair (mem_map_of_mem E hl'))⟩
    have hloc := hL k.val (by simpa using hkl)
    have eEq : E k = g.val^k.val := by simpa using hE k.val
    have hroot := (scaled_orders_iff hN gr i j l k.val triple).mpr (fun q hq => by
      let : NeZero q := ⟨(Nat.prime_of_mem_primeFactors hq).ne_zero⟩
      simpa only [localSet_eq,admissible,mem_filter,mem_univ,true_and] using hloc q hq)
    change a * E k ≠ b * E k ∧ _
    refine ⟨fun hh => hab (mul_right_cancel₀ (hnE k) hh), ?_⟩
    change IsPrimitiveRoot (a*E k) N ∧ IsPrimitiveRoot (b*E k) N ∧
      IsPrimitiveRoot (a*E k + b*E k) N ∧ IsPrimitiveRoot (a*E k*(b*E k)*(a*E k + b*E k)) N
    simpa only [hi,hj,← eEq,mul_comm (E k)] using hroot
  · let (q : J) : Fact (q : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors (mem_erase.mp (hJ q.2)).2⟩
    have hs (t : ℕ) : g.val^t ∈ S ↔
        (∀ q : J, (t : ZMod (q : ℕ)) ∈ admissible i j l (i+j+l : ℕ)) ∧ Even t := by
      rw [← hE, mem_map', hK]
      simp_rw [← localSet_eq]
      simp only [Subtype.forall]
    let H := Real.sqrt p*(1+Real.log p)/2
    let R := ∏ q ∈ J, momentFactor q
    let D := density J i j l
    have moment (u : (ZMod p)ˣ) : ‖∑ x ∈ S, (centered (u.val*x) : ℂ)‖ ≤ D*R*H := by
      have hm := primitive_filter_moment (p := p) (by omega) (fun q : J => (q : ℕ))
        (fun q => (Fact.out : (q : ℕ).Prime).odd_of_ne_two (mem_erase.mp (hJ q.2)).1)
        (fun q => by rw [ZMod.card_units]; exact Nat.dvd_of_mem_primeFactors (mem_erase.mp (hJ q.2)).2)
        (fun _ => i) (fun _ => j) (fun _ => l) (fun _ => (i+j+l : ℕ))
        (fun q => hv q (mem_erase.mp (hJ q.2)).2) g hg S hs u
      change _ ≤ ((∏ q : J, ((admissible (i : ZMod (q : ℕ)) j l (i+j+l : ℕ)).card : ℝ)/(q:ℕ))/2) *
        (∏ q : J, momentFactor q) * H at hm
      simp_rw [← localSet_eq] at hm
      simpa only [D,R,density,prod_coe_sort (s := J) (f := fun q => ((localSet i j l q).card : ℝ)/q),
        prod_coe_sort (s := J) (f := momentFactor)] using hm
    apply pair_carry_estimate S T a' b' c' rfl nonzero _ moment
    rw [hS,hT]
    apply count_surplus (N := (N:ℝ)) (by exact_mod_cast hN) hD hsize hloss
    dsimp [R,H,N]
    convert works using 1 <;> ring

end PrimitiveRootSums

namespace PrimitiveRootSums

open Finset

/-- A rational upper bound for each exceptional small prime's contribution to
the fourth power of the normalized character product. -/
def smallUpper (q : ℕ) : ℚ :=
  if q = 3 then 3 else if q = 5 then 5 else if q = 7 then 4
  else if q < 17 then 7/2 else 13/4

def premium (q : ℕ) : ℚ :=
  max 1 ((smallUpper q)^4/q)

def smallPrimes : Finset ℕ := (range 97).filter fun q => 2 < q ∧ Nat.Prime q

theorem small_product : (∏ q ∈ smallPrimes, premium q) ≤ (4096 : ℚ)^4  := by
  have primes : smallPrimes = {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89} := by decide
  rw [primes]
  norm_num [prod_insert, premium, smallUpper, max_def]

theorem ratio_bound {q : ℕ} (hq : 5 ≤ q) (u : ℝ) (hu : 0 ≤ u)
    (test : 4*((q:ℝ)-1) ≤ u^2*((q:ℝ)-4)) :
    1+Real.sqrt (((q-1 : ℕ) : ℝ)*(min 4 (q-1) : ℕ)/(q-min 4 (q-1) : ℕ)) ≤ 1+u := by
  rw [min_eq_left (by omega)]
  push_cast [Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_sub (show 4 ≤ q by omega)]
  apply add_le_add_right
  apply (Real.sqrt_le_iff).mpr
  refine ⟨hu, (div_le_iff₀ (by exact_mod_cast (show 0 < (q:ℤ)-4 by omega))).mpr ?_⟩
  linarith

set_option maxHeartbeats 800000 in
theorem factor_fourth {q : ℕ} (hp : q.Prime) (hq : q ≠ 2) :
    (1+Real.sqrt (((q-1 : ℕ) : ℝ)*(min 4 (q-1) : ℕ)/(q-min 4 (q-1) : ℕ)))^4 ≤
      (q : ℝ) * (if q ∈ smallPrimes then (premium q : ℝ) else 1) := by
  let R := 1+Real.sqrt (((q-1 : ℕ) : ℝ)*(min 4 (q-1) : ℕ)/(q-min 4 (q-1) : ℕ))
  change R^4 ≤ _
  have hr : 0 ≤ R := by dsimp [R]; positivity
  have hq' : 2 < q := by have := hp.two_le; omega
  by_cases hs : q < 97
  · rw [if_pos (by simp [smallPrimes,hs,hq',hp])]
    have hbound : R ≤ (smallUpper q : ℝ) := by
      by_cases h3 : q = 3
      · subst q; norm_num [smallUpper, R]
      by_cases h5 : q = 5
      · subst q; norm_num [smallUpper, R]
      by_cases h7 : q = 7
      · subst q
        norm_num [smallUpper]
        exact (ratio_bound (q := 7) (by decide) 3 (by norm_num) (by norm_num)).trans (by norm_num)
      have h11 : 11 ≤ q := by by_contra! hh; interval_cases q <;> norm_num at *
      have hQR : (11 : ℝ) ≤ q := by exact_mod_cast h11
      by_cases h17 : q < 17
      · simp only [smallUpper,if_neg h3,if_neg h5,if_neg h7,if_pos h17]
        push_cast
        have e := ratio_bound (q := q) (by omega) (5/2) (by norm_num) (by nlinarith)
        exact le_trans e (by norm_num)
      · simp only [smallUpper,if_neg h3,if_neg h5,if_neg h7,if_neg h17]
        push_cast
        have hh : (17:ℝ) ≤ q := by exact_mod_cast Nat.le_of_not_gt h17
        exact (ratio_bound (q := q) (by omega) (9/4) (by norm_num) (by nlinarith)).trans (by norm_num)
    have major : (smallUpper q : ℝ)^4/(q:ℝ) ≤ (premium q : ℝ) := by
      unfold premium
      push_cast
      exact le_max_right _ _
    rw [mul_comm (q:ℝ)]
    exact (pow_le_pow_left₀ hr hbound 4).trans ((div_le_iff₀ (by exact_mod_cast hp.pos)).mp major)
  · have hh : (97:ℝ) ≤ q := by exact_mod_cast Nat.le_of_not_gt hs
    rw [if_neg (by simp [smallPrimes,hs]),mul_one]
    have h := ratio_bound (q := q) (by omega) (21/10) (by norm_num) (by nlinarith)
    exact (pow_le_pow_left₀ hr h 4).trans (by linarith)

end PrimitiveRootSums

namespace PrimitiveRootSums

/-- For N≥2^80 the logarithm grows slowly enough compared with the fourth
root. A tangent bound for log at 2^20 makes this uniform in N. -/
theorem threshold_numeric {N p R : ℝ} (hN : (2:ℝ)^80 ≤ N) (hp : p = N+1)
    (hR : R^4 ≤ N*4096^4) :
    3*Real.sqrt p*(1+Real.log p)/(2*N)*R < 1/2 := by
  let r := Real.sqrt (Real.sqrt N)
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hp' : 0 < p := by linarith
  have hr : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hNpos)
  have hr4 : r^4 = N := by
    rw [show (4:ℕ)=2*2 by norm_num,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hNpos.le]
  have hrmin : (2:ℝ)^20 ≤ r := by
    by_contra! h
    have h' := pow_lt_pow_left₀ h hr.le (by decide : 4 ≠ 0)
    rw [hr4,←pow_mul] at h'
    exact (not_lt_of_ge hN) h'
  have Rle : R ≤ 4096*r := by
    by_contra! hh
    have e := pow_lt_pow_left₀ hh (by positivity) (by decide : 4 ≠ 0)
    rw [mul_pow, hr4] at e
    linarith
  have hs : Real.sqrt p ≤ (101/100)*r^2 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow,←pow_mul,show (2:ℕ)*2=4 by norm_num,hr4,hp]
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by simpa only [show (2:ℝ)-1=1 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have ht := Real.log_le_sub_one_of_pos (show 0 < r / (2:ℝ)^20 by positivity)
  rw [Real.log_div hr.ne' (by norm_num),Real.log_pow] at ht
  have hlog : Real.log p ≤ Real.log 2 + 4*Real.log r := by
    have : p ≤ 2*r^4 := by rw [hr4,hp]; linarith
    have h := Real.log_le_log hp' this
    rwa [Real.log_mul (by norm_num) (by positivity),Real.log_pow, Nat.cast_ofNat] at h
  have grow : (3*(101/100)*4096)*(1+Real.log p) < r := by linarith
  have logpos : 0 ≤ 1+Real.log p := by
    have := Real.log_nonneg (show 1 ≤ p by linarith)
    linarith
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  calc
    _ ≤ 3*((101/100)*r^2)*(1+Real.log p)*(4096*r) := by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [hs]) logpos) (by positivity)
        |>.trans' (mul_le_mul_of_nonneg_left Rle (by positivity))
    _ = r^3*((3*(101/100)*4096)*(1+Real.log p)) := by ring
    _ < r^3*r := mul_lt_mul_of_pos_left grow (by positivity)
    _ = 1/2*(2*N) := by rw [← hr4]; ring

end PrimitiveRootSums

namespace PrimitiveRootSums

open Finset

theorem product_fourth (N : ℕ) (hN : 0 < N) :
    (∏ q ∈ N.primeFactors.erase 2, momentFactor q)^4 ≤ (N : ℝ)*4096^4 := by
  classical
  let Q := N.primeFactors.erase 2
  have one (q : ℕ) : (1:ℝ) ≤ (premium q : ℝ) := by
    unfold premium
    push_cast
    exact le_max_left _ _
  have factors : (∏ q ∈ Q, (momentFactor q)^4) ≤
      ∏ q ∈ Q, ((q:ℝ)*(if q ∈ smallPrimes then (premium q : ℝ) else 1)) := by
    apply prod_le_prod (fun _ _ => by positivity)
    intro q hq
    exact factor_fourth (Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2) (mem_erase.mp hq).1
  have paid : (∏ q ∈ Q, if q ∈ smallPrimes then (premium q : ℝ) else 1) ≤ 4096^4 := by
    rw [prod_ite_mem]
    calc
      _ ≤ ∏ q ∈ smallPrimes, (premium q : ℝ) :=
        prod_le_prod_of_subset_of_one_le inter_subset_right (fun q _ => zero_le_one.trans (one q))
          (fun q _ _ => one q)
      _ ≤ _ := by exact_mod_cast small_product
  have hd : (∏ q ∈ Q, q) ∣ N :=
    (prod_dvd_prod_of_subset Q N.primeFactors id (erase_subset ..)).trans (Nat.prod_primeFactors_dvd N)
  have prodq : (∏ q ∈ Q, (q:ℝ)) ≤ N := by
    rw [← Nat.cast_prod (R := ℝ) (s := Q) (f := fun q => q)]
    exact_mod_cast Nat.le_of_dvd hN hd
  rw [prod_pow, prod_mul_distrib] at factors
  exact factors.trans (mul_le_mul prodq paid (prod_nonneg (fun q _ => by split <;> first | exact zero_le_one.trans (one q) | exact zero_le_one)) (by positivity))

theorem large_sieve {p : ℕ} (hp : 2^80 ≤ p-1) :
    3*Real.sqrt p*(1+Real.log p)/(2*((p-1 : ℕ) : ℝ)) *
      (∏ q ∈ (p-1).primeFactors.erase 2, momentFactor q) < 1/2 := by
  apply threshold_numeric
  · exact_mod_cast hp
  · have h : 1 ≤ p := by omega
    push_cast [Nat.cast_sub h]
    ring
  · exact product_fourth _ (by omega)

end PrimitiveRootSums

open Finset PrimitiveRootSums

private theorem short_pair {p : ℕ} [NeZero p] (s bad : Finset (ZMod p × ZMod p)) (hsub : bad ⊆ s)
    (hbound : (∑ e ∈ s, (e.1.val+e.2.val-(e.1+e.2).val)) + p*bad.card < p*s.card) :
    ∃ e ∈ s \ bad, e.1.val+e.2.val < p := by
  classical
  by_contra! hall
  let loss := fun e : ZMod p × ZMod p => e.1.val + e.2.val - (e.1+e.2).val
  have hl : ∀ e ∈ s \ bad, loss e = p := by
    intro e he
    have h := ZMod.val_add_val_of_le (hall e he)
    dsimp [loss]
    omega
  have heq : (∑ e ∈ s \ bad, loss e) = (s \ bad).card * p := by
    rw [sum_congr rfl hl, sum_const, Nat.nsmul_eq_mul]
  have hle : (∑ e ∈ s \ bad, loss e) ≤ ∑ e ∈ s, loss e :=
    sum_le_sum_of_subset (sdiff_subset)
  have hc := card_sdiff_add_card_eq_card hsub
  have total := congrArg (fun k : ℕ => k * p) hc
  change (∑ e ∈ s, loss e) + p * bad.card < p * s.card at hbound
  rw [heq] at hle
  simp only [Nat.add_mul] at total
  rw [Nat.mul_comm p bad.card, Nat.mul_comm p s.card] at hbound
  omega

theorem OMA.solution : OMA.R_oeis_a260947_R2.H2 := by
  intro p hp h37 h
  let : Fact p.Prime := ⟨hp⟩
  have ok : ∃ J : Finset ℕ, J ⊆ (p-1).primeFactors.erase 2 ∧
      3*Real.sqrt p*(1+Real.log p)/(2*((p-1 : ℕ) : ℝ)) *
        (∏ q ∈ J, momentFactor q) < 1/2 - ∑ q ∈ (p-1).primeFactors.erase 2 \ J, (rejectBound q : ℝ)/q := by
    rcases h with hl | hs
    · exact ⟨_,Subset.rfl, by simpa only [sdiff_self,bot_eq_empty,sum_empty,sub_zero] using large_sieve hl⟩
    · exact hs
  obtain ⟨J,hJ,hwork⟩ := ok
  obtain ⟨s,bad,hsub,hgood,hcarry⟩ := analytic_case h37 J hJ hwork
  obtain ⟨e,he,hs⟩ := short_pair s bad hsub hcarry
  obtain ⟨hne,ha,hb,hc,hd⟩ := hgood e he
  exact ⟨e.1,e.2,hne,ha,hb,hc,hd,hs⟩
