import OMAReductions.R_oeis_a260947_R2_H1_R1_H1_R1

-- uses note #1937577
-- uses note #50078


/-! Binary modular exponentiation is reused from the checked repunit-record
work. Each table entry certifies four full multiplicative orders; Lucas's
criterion also certifies the primality of its modulus. -/
namespace PrimitiveRootSums.Witness

private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e = 0 then acc
    else powModAux m fuel ((b * b) % m) (e / 2) (if e % 2 = 1 then (acc * b) % m else acc)

def powMod (a e m : ℕ) : ℕ :=
  if m = 0 then 0 else powModAux m (e.log2 + 1) (a % m) e 1

private lemma powModAux_eq (m : ℕ) (hm : m ≠ 0) :
    ∀ fuel b e acc, e < 2 ^ fuel → acc < m →
      powModAux m fuel b e acc = (acc * b ^ e) % m
  | 0, b, e, acc, he, hacc => by
    have : e = 0 := by omega
    subst this; simp [powModAux, Nat.mod_eq_of_lt hacc]
  | fuel + 1, b, e, acc, he, hacc => by
    unfold powModAux
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    split_ifs with h0 h1
    · subst h0; simp [Nat.mod_eq_of_lt hacc]
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      rw [powModAux_eq m hm fuel _ _ _ hlt (Nat.mod_lt _ hmpos)]
      have heq : e = 2 * (e / 2) + 1 := by omega
      have hmod : (acc * b % m) * (b * b % m) ^ (e / 2) ≡ acc * b ^ e [MOD m] := by
        have h1' : acc * b % m ≡ acc * b [MOD m] := Nat.mod_modEq _ _
        have h2' : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
        refine (h1'.mul h2').trans ?_
        conv_rhs => rw [heq, pow_add, pow_one, pow_mul, sq]
        rw [mul_assoc, mul_comm b ((b * b) ^ (e / 2)), ← mul_assoc]
      exact hmod
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      rw [powModAux_eq m hm fuel _ _ _ hlt hacc]
      have heq : e = 2 * (e / 2) := by omega
      have hmod : acc * (b * b % m) ^ (e / 2) ≡ acc * b ^ e [MOD m] := by
        have h2' : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
        refine (Nat.ModEq.refl acc |>.mul h2').trans ?_
        conv_rhs => rw [heq, pow_mul, sq]
      exact hmod

theorem powMod_eq (a e m : ℕ) (hm : 1 < m) : powMod a e m = a ^ e % m := by
  unfold powMod
  have hm0 : m ≠ 0 := by omega
  rw [if_neg hm0]
  have he : e < 2 ^ (e.log2 + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) e
  rw [powModAux_eq m hm0 _ _ _ _ he hm, one_mul]
  exact (Nat.mod_modEq a m).pow e

theorem cast_powMod (p a n : ℕ) (hp : 1 < p) :
    (powMod a n p : ZMod p) = (a : ZMod p)^n := by
  rw [powMod_eq _ _ _ hp, ZMod.natCast_mod, Nat.cast_pow]

theorem cast_test (p a n : ℕ) (hp : 1 < p) :
    (a : ZMod p)^n = 1 ↔ powMod a n p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff', powMod_eq _ _ _ hp,
    Nat.mod_eq_of_lt hp]


end PrimitiveRootSums.Witness

namespace PrimitiveRootSums.Witness

/-- The exact certificate required by the finite remainder of A260947. -/
def orderCertificate (p : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ a < b ∧ a+b < p ∧ ∀ x ∈ [a,b,a+b,a*b*(a+b)],
    (x : ZMod p)^(p-1) = 1 ∧ ∀ q ∈ (p-1).primeFactors, (x : ZMod p)^((p-1)/q) ≠ 1

/-- A row for p=d*k+1. Its low ten bits encode a; the rest encode b.
A zero value of a supplies a nontrivial divisor b of the composite p. -/
def rowOK (d k row : ℕ) : Bool :=
  let p := d*k+1
  let a := row%1024
  let b := row/1024
  if a=0 then decide (1 < b ∧ b < p ∧ b ∣ p) else
    decide (a < b ∧ a+b < p) &&
      [a,b,a+b,a*b*(a+b)].all (fun x =>
        (d.primeFactorsList ++ k.primeFactorsList).all (fun q => powMod x ((d*k)/q) p != 1))

theorem row_sound {d k row : ℕ} (ok : rowOK d k row = true) (hp : (d*k+1).Prime) :
    orderCertificate (d*k+1) := by
  let p := d*k+1
  let a := row%1024
  let b := row/1024
  change (if a=0 then decide (1 < b ∧ b < p ∧ b ∣ p) else _) = true at ok
  split_ifs at ok with hz
  · obtain ⟨h₁,h₂,hd⟩ := of_decide_eq_true ok
    rcases (Nat.dvd_prime hp).mp hd with he | he <;> omega
  · let : Fact p.Prime := ⟨hp⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hab,hs⟩,roots⟩ := ok
    have ha : 0 < a := by omega
    change a < b at hab
    change a+b < p at hs
    have eqn : p-1 = d*k := by simp [p]
    have hpos := hp.one_lt
    have hd : d ≠ 0 := by intro h; simp [h] at hpos
    have hk : k ≠ 0 := by intro h; simp [h] at hpos
    have nz (x : ℕ) (hx : 0 < x) (hy : x < p) : (x : ZMod p) ≠ 0 :=
      fun e => Nat.not_dvd_of_pos_of_lt hx hy ((ZMod.natCast_eq_zero_iff x p).mp e)
    have na := nz a ha (by omega)
    have nb := nz b (by omega) (by omega)
    have nc := nz (a+b) (by omega) hs
    change orderCertificate p
    refine ⟨a,b,ha,hab,hs,?_⟩
    intro x hx
    have hnon : (x : ZMod p) ≠ 0 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact na
      · exact nb
      · exact nc
      · simpa only [Nat.cast_mul] using mul_ne_zero (mul_ne_zero na nb) nc
    refine ⟨ZMod.pow_card_sub_one_eq_one hnon,?_⟩
    intro q hq hbad
    obtain ⟨hqprime,hqd,_⟩ := Nat.mem_primeFactors.mp hq
    rw [eqn] at hqd hbad
    have hm : q ∈ d.primeFactorsList ++ k.primeFactorsList := by
      rcases hqprime.dvd_mul.mp hqd with hd' | hk'
      · exact List.mem_append_left _ ((Nat.mem_primeFactorsList hd).mpr ⟨hqprime,hd'⟩)
      · exact List.mem_append_right _ ((Nat.mem_primeFactorsList hk).mpr ⟨hqprime,hk'⟩)
    have htest := List.all_eq_true.mp (List.all_eq_true.mp roots x hx) q hm
    have hne : powMod x (d*k/q) p ≠ 1 := by simpa using htest
    exact hne ((cast_test p x _ hp.one_lt).mp hbad)

/-- Verify a contiguous block of cofactors packed into 40-bit rows. -/
def chunkOK (d k : ℕ) : ℕ → ℕ → Bool
  | 0, bits => bits == 0
  | n+1, bits => rowOK d k (bits%2^40) && chunkOK d (k+1) n (bits/2^40)

theorem chunk_sound (d : ℕ) {n k bits : ℕ} (ok : chunkOK d k n bits = true) :
    ∀ m, k ≤ m → m < k+n → (d*m+1).Prime → orderCertificate (d*m+1) := by
  induction n generalizing k bits with
  | zero => omega
  | succ n ih =>
    simp only [chunkOK, Bool.and_eq_true] at ok
    intro m hm hlt hp
    by_cases he : m=k
    · subst m; exact row_sound ok.1 hp
    · exact ih ok.2 m (by omega) (by omega) hp

def chunksOK (d size k : ℕ) : List ℕ → Bool
  | [] => true
  | x::xs => chunkOK d k size x && chunksOK d size (k+size) xs

theorem chunks_sound (d size k : ℕ) (xs : List ℕ) (ok : chunksOK d size k xs = true) :
    ∀ t, k ≤ t → t < k+size*xs.length → (d*t+1).Prime → orderCertificate (d*t+1) := by
  induction xs generalizing k with
  | nil => simp; omega
  | cons x xs ih =>
    simp only [chunksOK, Bool.and_eq_true] at ok
    intro t h1 h2 hp
    by_cases h : t < k+size
    · exact chunk_sound d ok.1 t h1 h hp
    · apply ih (k := k+size) ok.2 t (by omega) _ hp
      simp only [List.length_cons, Nat.mul_succ] at h2
      omega

end PrimitiveRootSums.Witness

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

-- uses note #50078
-- The field and representative lemmas are from @i-kacba's upstream reduction
-- oeis-a260947.R1.lean (Git blob c228e33c80cc5409f2d3b9dbfe786fb49611c8ea).
namespace PrimitiveRootSums.Witness.OneModFour

private def fieldGood {p : ℕ} [Fact p.Prime] (a b : ZMod p) : Prop :=
  a ≠ b ∧ IsPrimitiveRoot a (p - 1) ∧ IsPrimitiveRoot b (p - 1) ∧
    IsPrimitiveRoot (a + b) (p - 1) ∧ IsPrimitiveRoot (a * b * (a + b)) (p - 1)

private def integerGood (p a b : ℕ) : Prop :=
  0 < a ∧ a < b ∧ a + b < p ∧
    IsPrimitiveRoot (a : ZMod p) (p - 1) ∧ IsPrimitiveRoot (b : ZMod p) (p - 1) ∧
    IsPrimitiveRoot ((a + b : ℕ) : ZMod p) (p - 1) ∧
    IsPrimitiveRoot ((a * b * (a + b) : ℕ) : ZMod p) (p - 1)

private theorem primitive_neg {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {a : ZMod p} (ha : IsPrimitiveRoot a (p - 1)) : IsPrimitiveRoot (-a) (p - 1) := by
  refine ⟨?_, ?_⟩
  · have he : Even (p - 1) := Nat.even_iff.mpr (by omega)
    rw [he.neg_pow, ha.pow_eq_one]
  · intro k hk
    rcases Nat.even_or_odd k with he | ho
    · rw [he.neg_pow] at hk
      exact ha.dvd_of_pow_eq_one k hk
    · have hs : a ^ (2 * k) = 1 := by
        rw [ho.neg_pow] at hk
        have hk' : a ^ k = -1 := by simpa only [neg_neg] using congrArg Neg.neg hk
        rw [mul_comm 2 k, pow_mul, hk', neg_one_sq]
      have hd := ha.dvd_of_pow_eq_one _ hs
      obtain ⟨t, ht⟩ : 4 ∣ p - 1 := by omega
      obtain ⟨u, hu⟩ := hd
      rw [ht, mul_assoc] at hu
      have he : k % 2 = 0 := by omega
      have ho' := Nat.odd_iff.mp ho
      omega

private theorem lift_short {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (hab : fieldGood a b) (hs : a.val + b.val < p) : ∃ i j : ℕ, integerGood p i j := by
  have hp0 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  obtain ⟨hne, ha, hb, hc, hd⟩ := hab
  have haz : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha.ne_zero hp0.ne' ((ZMod.val_eq_zero a).mp h))
  have hbz : 0 < b.val := Nat.pos_of_ne_zero (fun h => hb.ne_zero hp0.ne' ((ZMod.val_eq_zero b).mp h))
  have havb : a.val ≠ b.val := fun h => hne (ZMod.val_injective p h)
  rcases lt_or_gt_of_ne havb with hl | hl
  · refine ⟨a.val, b.val, haz, hl, hs, ?_, ?_, ?_, ?_⟩ <;>
      first | simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using ha
            | simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using hb
            | simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using hc
            | simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using hd
  · refine ⟨b.val, a.val, hbz, hl, by omega, ?_, ?_, ?_, ?_⟩ <;>
      first | simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using ha
            | simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using hb
            | simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, add_comm] using hc
            | simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, add_comm, mul_comm b a] using hd

private theorem negative_value {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    (-a).val = p - a.val := by
  have hlt := a.val_lt
  have hpos := Nat.pos_of_ne_zero (fun h => ha (ZMod.val_eq_zero a |>.mp h))
  have hcast : ((p - a.val : ℕ) : ZMod p) = -a := by
    rw [Nat.cast_sub hlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
  rw [← hcast, ZMod.val_natCast_of_lt (by omega)]

private theorem lift_one_mod_four {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {a b : ZMod p} (hab : fieldGood a b) : ∃ i j : ℕ, integerGood p i j := by
  by_cases hshort : a.val + b.val < p
  · exact lift_short hab hshort
  have hp0 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  obtain ⟨hne, ha, hb, hc, hd⟩ := hab
  have hsum : a.val + b.val ≠ p := by
    intro h
    have hc0 := hc.ne_zero hp0.ne'
    apply hc0
    rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ← Nat.cast_add, h, ZMod.natCast_self]
  have hneg : fieldGood (-a) (-b) := by
    refine ⟨neg_injective.ne hne, primitive_neg hp ha, primitive_neg hp hb, ?_, ?_⟩
    · rw [← neg_add]
      exact primitive_neg hp hc
    · rw [show (-a) * (-b) * (-a + -b) = -(a * b * (a + b)) by ring]
      exact primitive_neg hp hd
  apply lift_short hneg
  rw [negative_value (ha.ne_zero hp0.ne'), negative_value (hb.ne_zero hp0.ne')]
  have := a.val_lt
  have := b.val_lt
  omega

open Polynomial


theorem certificate {p : ℕ} (hp : p.Prime) (h37 : 37 ≤ p) (h4 : p%4=1) :
    orderCertificate p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,hab⟩ := StartingTriple.exists_pair h37
  obtain ⟨i,j,hi,hij,hs,h1,h2,h3,h4'⟩ := lift_one_mod_four h4 (show fieldGood a b from hab)
  refine ⟨i,j,hi,hij,hs,?_⟩
  intro x hx
  have hprim : IsPrimitiveRoot (x : ZMod p) (p-1) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  refine ⟨hprim.pow_eq_one,?_⟩
  intro q hq
  obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hq
  have hn : 0 < p-1 := by omega
  exact hprim.pow_ne_one_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd hn dvd) prime.pos).ne'
    (Nat.div_lt_self hn prime.one_lt)

end PrimitiveRootSums.Witness.OneModFour

namespace PrimitiveRootSums.Witness

/-- The modular negation argument handles an entire residue class without a table row. -/
def fastRowOK (d k row : ℕ) : Bool :=
  if 37 ≤ d*k+1 ∧ (d*k+1)%4=1 then row==0 else rowOK d k row

theorem fastRow_sound {d k row : ℕ} (ok : fastRowOK d k row = true) (hp : (d*k+1).Prime) :
    orderCertificate (d*k+1) := by
  unfold fastRowOK at ok
  split at ok
  next h => exact OneModFour.certificate hp h.1 h.2
  next => exact row_sound ok hp

/-- Verify a contiguous block of cofactors packed into 40-bit rows. -/
def fastChunkOK (d k : ℕ) : ℕ → ℕ → Bool
  | 0, bits => bits == 0
  | n+1, bits => fastRowOK d k (bits%2^40) && fastChunkOK d (k+1) n (bits/2^40)

theorem fastChunk_sound (d : ℕ) {n k bits : ℕ} (ok : fastChunkOK d k n bits = true) :
    ∀ m, k ≤ m → m < k+n → (d*m+1).Prime → orderCertificate (d*m+1) := by
  induction n generalizing k bits with
  | zero => omega
  | succ n ih =>
    simp only [fastChunkOK, Bool.and_eq_true] at ok
    intro m hm hlt hp
    by_cases he : m=k
    · subst m; exact fastRow_sound ok.1 hp
    · exact ih ok.2 m (by omega) (by omega) hp

def fastChunksOK (d size k : ℕ) : List ℕ → Bool
  | [] => true
  | x::xs => fastChunkOK d k size x && fastChunksOK d size (k+size) xs

theorem fastChunks_sound (d size k : ℕ) (xs : List ℕ) (ok : fastChunksOK d size k xs = true) :
    ∀ t, k ≤ t → t < k+size*xs.length → (d*t+1).Prime → orderCertificate (d*t+1) := by
  induction xs generalizing k with
  | nil => simp; omega
  | cons x xs ih =>
    simp only [fastChunksOK, Bool.and_eq_true] at ok
    intro t h1 h2 hp
    by_cases h : t < k+size
    · exact fastChunk_sound d ok.1 t h1 h hp
    · apply ih (k := k+size) ok.2 t (by omega) _ hp
      simp only [List.length_cons, Nat.mul_succ] at h2
      omega

end PrimitiveRootSums.Witness

namespace PrimitiveRootSums.Witness

/-- The low bit distinguishes a proper divisor from a pair of witnesses.
Moduli covered by negation consume no bits. A divisor needs nine bits in the
low range and twenty-five in the higher ranges. Each witness takes nine. -/
def compactStep (d k bits : ℕ) : Bool × ℕ :=
  let p := d*k+1
  if 37 ≤ p ∧ p%4=1 then (true,bits)
  else if bits%2=0 then
    let base := if p ≤ 2^18 then 512 else 2^25
    let factor := (bits/2)%base
    (decide (1 < factor ∧ factor < p ∧ factor ∣ p),bits/(2*base))
  else
    let a := (bits/2)%512
    let b := (bits/1024)%512
    (rowOK d k (a+1024*b),bits/2^19)

theorem compactStep_sound {d k bits : ℕ} (ok : (compactStep d k bits).1 = true)
    (hp : (d*k+1).Prime) : orderCertificate (d*k+1) := by
  unfold compactStep at ok
  dsimp only at ok
  split_ifs at ok with sym tag small
  · exact OneModFour.certificate hp sym.1 sym.2
  all_goals first | exact row_sound ok hp | skip
  all_goals
    obtain ⟨lo,hi,dvd⟩ := of_decide_eq_true ok
    rcases (Nat.dvd_prime hp).mp dvd with e | e <;> omega

def compactChunkOK (d k : ℕ) : ℕ → ℕ → Bool
  | 0, bits => bits == 0
  | n+1, bits =>
    let v := compactStep d k bits
    v.1 && compactChunkOK d (k+1) n v.2

theorem compactChunk_sound (d : ℕ) {n k bits : ℕ} (ok : compactChunkOK d k n bits = true) :
    ∀ m, k ≤ m → m < k+n → (d*m+1).Prime → orderCertificate (d*m+1) := by
  induction n generalizing k bits with
  | zero => omega
  | succ n ih =>
    simp only [compactChunkOK,Bool.and_eq_true] at ok
    intro m hm hlt hp
    by_cases he : m=k
    · subst m; exact compactStep_sound ok.1 hp
    · exact ih ok.2 m (by omega) (by omega) hp

def compactChunksOK (d size k : ℕ) : List ℕ → Bool
  | [] => true
  | x::xs => compactChunkOK d k size x && compactChunksOK d size (k+size) xs

theorem compactChunks_sound (d size k : ℕ) (xs : List ℕ) (ok : compactChunksOK d size k xs = true) :
    ∀ t, k ≤ t → t < k+size*xs.length → (d*t+1).Prime → orderCertificate (d*t+1) := by
  induction xs generalizing k with
  | nil => simp; omega
  | cons x xs ih =>
    simp only [compactChunksOK,Bool.and_eq_true] at ok
    intro t h1 h2 hp
    by_cases h : t < k+size
    · exact compactChunk_sound d ok.1 t h1 h hp
    · apply ih (k := k+size) ok.2 t (by omega) _ hp
      simp only [List.length_cons,Nat.mul_succ] at h2
      omega

end PrimitiveRootSums.Witness

namespace PrimitiveRootSums.Witness

private theorem chunk_12_2_2048 : ∀ t : ℕ, 2048 ≤ t → t < 2560 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 2048 [1105457039427707125415868932900983115837191932962239880898565,30688614952988552217342620021416761745542003640244270,301889842549457065037984979900697195295878797396864987575302,14219710873916590209081172127885491080084522128123918,3749484596358330446153772939034306633057725429323786,589439278182954426659066217582644712777528093054648462342,1373691630007064058322967665968925448143940280415759118341,1707666390636012686370419447927485627606563629901666807976965,590971213237228602407689287936066017994727946388917725190,981377259634949104094226812790342601221231927965891189770,1407542942817874437459363836959233762446297395783287544223758,4445883535894547057172993313579529578886868260870,4981742450469660037534813781350156350721287337675873342,703330112975603478250596456069379541919716144853151221046293,154567599002197584731395248354635713335218010100466792313920518,1205890669439860583737852555166079652885391606008187433527301] (by decide +kernel)

private theorem chunk_12_2_2560 : ∀ t : ℕ, 2560 ≤ t → t < 3072 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 2560 [13929236031274597074852253435226439474843657928634439571550,2249991049884563208412245944186298270037041486030854,35171774797100720778083228121728508233019438170908790,1930960454463199205096836387711501030972135023924221962,301795019668471270323364893138673127799428736461316230756358,703722527989911263427446186289476388146896552165807137754117,1908533646168385040083874458647890401942704316054996358535173,2257294281894475264807226531142893749908125746472966,502463433156218781546638329255908888873172720368867155655690,9731410797933992995612361948999177853626128346912850,590586404972088903035952294375714733851995914943202478086,360105852334472996734526349292345344572790353665235828771663877,2161393960762376734749885069776393369558940025564981893206,1152366654300735436553915908603320795900637894045456390,6682256371192662281176262808237140910611464854273897043994,3835359558176232972906515324411463987262161598274344974] (by decide +kernel)

private theorem chunk_12_2_3072 : ∀ t : ℕ, 3072 ≤ t → t < 3584 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 3072 [589437038256857574453902590417296939066998365925147685894,13151303171974177636652617004818907900789024111883914848261,983288013539059967865359441188310096296720344481001379850,589437407461394034021684748565733058328714606360285682694,17212839112242183158802555866026688328203919931037734,89167303790022816411134511551804814598886515546170,589824646933793633917039067328895708198624364680655677446,1916748073220520380119780362629919133056248519321480202,2211796602666668025927227786260367473783032027591942968711173,2249254594944646681135330522653533800117558069704710,8043112594711451098668973926383039460072859772486923889686,720661790754885061554446548143618031464158558625908968877201434,589628598368307011982747664035293162672450797852841498630,1911083828747940881154133992895508197578011811581731379620878,3835377096196587357312760719293542748474166251149595653,1154246509705746799788433719159821468371889379883378694] (by decide +kernel)

private theorem chunk_12_2_3584 : ∀ t : ℕ, 3584 ≤ t → t < 4096 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 3584 [1373696491509928183740621961245100933601491117364087892110,1924225845991826950663351817395691732393788158388475914,1151247863730614524103980950089444062801436413212628998,19003810065476368361468192954763049189581183363146,3835359558175553756681582252514932640750040220902103054,589629724085661061287518923461419920874012286711374030854,502463336818872429846012743877668654456684058695534293052426,5241677770878470148137365073694700180574174781118502,157831691377988880611855091857459858077460691970590880950137862,54079857662893501794866533426288654883330916923514,12730417866054008881122952000402956521064448001054866,301988591701971960382794167314504641815883018725807806749702,14219723716346029688572163013225936433900626580105250,4216984308141879613862286148306473778127876533666191466,1151618365456867946077734445552935964178874354672613382,3521356569836117742848294029657024862925214708549873249036382] (by decide +kernel)

private theorem band_12_2_2048_3072 : ∀ t : ℕ, 2048 ≤ t → t < 3072 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2560
  · exact chunk_12_2_2048 t h₁ h hp
  · exact chunk_12_2_2560 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_12_2_3072_4096 : ∀ t : ℕ, 3072 ≤ t → t < 4096 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 3584
  · exact chunk_12_2_3072 t h₁ h hp
  · exact chunk_12_2_3584 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_12_2_2048_4096 : ∀ t : ℕ, 2048 ≤ t → t < 4096 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 3072
  · exact band_12_2_2048_3072 t h₁ h hp
  · exact band_12_2_3072_4096 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_12_2 : ∀ t : ℕ, 2048 ≤ t → t < 4096 → (2*t+1).Prime → orderCertificate (2*t+1) := band_12_2_2048_4096


end PrimitiveRootSums.Witness

namespace PrimitiveRootSums.Witness

private theorem chunk_13_2_4096 : ∀ t : ℕ, 4096 ≤ t → t < 4608 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 4096 [1929463867503194011128712706279626005301196425313392650,589443402174490657601628203117321899977764309416804359174,121308924625502365944966964662536950293170854320142,514774227141768309687093776940466509794473659221030088976897029,4451600889402256492197962850811564589567895939078,981374267027658964407461995959646303882958490636891731978,20307437736837665649982760136787908830439739779843102766,1151618352611618277489783975029128855154143079000189958,2158331962652952822838805483604285741645017744014226508829,720662182882180941205572935106998915685744471513983869929920526,591736712718826018964703648324490736805659404233246538758,12723121076851744267694420602752110787771918721280022,705879995115639497518114275230748837957753517598565920151557,1160972691357957325020470284790098617650344335067076614,3337584863481586558354581834206718535233773188698793344039,1938443333919769726741639569952464818193444665609426954] (by decide +kernel)

private theorem chunk_13_2_4608 : ∀ t : ℕ, 4608 ≤ t → t < 5120 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 4608 [2248572365705257327662933081180346942572628381054982,603681219080359161881371909423879330075742406938725916356623,8815970431365091005979804318678052399189227122815146010,301889844046761566679856089764520543333553717328235698595846,1916744448725004752008669786454547145550389747498630154,5689581819538182351135654513525055360344504115615604152325,590969528857486393049437429048461510251813692640377989126,53130718351327234132417948046198405142193960912984078,2613532456159218016005121038232030959463387459462714308433994,591929598599230324057970110199476772211202767467534436358,703330689157003843184915205852646235534560440252293958348805,25675661865396179906451064801738670416381892054800668677,2252918353012810632229851332055987489543641031182342,1545121441566888540370416124678997797903501259870795303615473702,982138642066077698746952131053232649034566738751166355466,2248529548241104563132870445785590103991130236422150] (by decide +kernel)

private theorem chunk_13_2_5120 : ∀ t : ℕ, 5120 ≤ t → t < 5632 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 5120 [1080214178161107077012213948218693181093872009712462005332903993,5269446297760089180205223261906403798794586065737750,1151244209619707904565416854558057133780242863635834886,1916746979955408638399960178195857863220503513562896394,16497901818647087354506955980079597770717437343824877573,2249985340887664657788433038049367860417966131657734,316219849645493965824058618753091869157120839525785538464170158143,2552180324415713271914924594784496770200635104656347899921,2258822858619974359746126141125184669815212880181254,2158329719065608802574537471832771029996522451841958705214,6083053417143133203490510921079823325044290330332947814405,1151618361175119400834074506956774514017898374365280262,5887657433252636835107442734402857987331973487520391374862,984249190736148799125832981259921057406056448415954376714,2248533830013444293781274847623522735126216651593734,2682991469158103261910460052888590088933646232620906530] (by decide +kernel)

private theorem chunk_13_2_5632 : ∀ t : ℕ, 5632 ≤ t → t < 6144 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 5632 [9221984041236196866994042031380474827276677197556130781222,2287985817672220868497524575480648080895926486444038,502463336813939861820018284828812786045062929948307013786634,720661986725651512040358450568300207020060463938772470978320398,1152366641449956208089690568094261857266490409401476102,27772956420222133050120392066824710919465768848389,10263342347811718163643674458260451204112341538938,1178931623464932565991360448014168468851114048950920198,566295306411593357776648802873425977135943334866408970376457223,1963728787319687708197639615400579302283588714089746012186,589824650953105727161015272814675659198925329670401513478,10397026494135670282092312671951555868946305962052924010589,3819636700034468753956054781473550155861489523628042,1151252974709482787427339494908621503258456249085212678,6514230313098031813949848546642508628038973812215140379,2171355181595672900693094906436588487446093052277628606469] (by decide +kernel)

private theorem chunk_13_2_6144 : ∀ t : ℕ, 6144 ≤ t → t < 6656 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 6144 [1151618386160301148995362678917681359625830301440157702,3743650057933198296756719797277339892673794388559882,32210772476383830651956324689747202570948573547993110,154567598810634544926843821500478177928447667368257420481534982,5240244809961905986952644881945428256672783560363013,2111960648159043711619767693738468111172868082575230456829957,4425910430936205074281044787761963801925566658566,5130452369125427793531082051712392811935191407884277927924759,27778526121204565648085454601045684670279580653582,301791763025563699273773700867270123282346597962055382329350,2158330280102226619300007478782988570020748432450531633286,1927219000988257827674328392436883640029094468998141962,1151244936446989555290819156913204043592318666759220230,184579482413083211910745993854078231365973316430968577038613490710,9740179806416572031091483735074630916993020742080517,1152010032552399209220313128858731749142957322681722886] (by decide +kernel)

private theorem chunk_13_2_6656 : ∀ t : ℕ, 6656 ≤ t → t < 7168 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 6656 [981373704716152843072352704311117046159344822614830913546,66601362525090600332958809307230525206259905161336866,590971026713084929109319245902111852012059733676029655046,5246064418705739826851499295651833644641542230628378,16478445212691950717307380718857369646150607402937882706,1152366642169130067175438476474920537095378254304425990,2160245162761323852998588144052918317085564957408419264526,8816714336064706004311770387432639535136384132402124805,589437038987608372691778190647972147816056016955151252486,2683016321089737608816916308871355180227422961184811066,982713702041354465126982473410470108233366674109094696970,2248563119222687543864747393100889025927116077737990,3930660624643170812598176506084014845644322140632848549895,7490936637061617797189683402176401155128770380699662,2252916907645080524102988817919688623320983477954566,1916745517049555287160860928618960730408496773346846730] (by decide +kernel)

private theorem chunk_13_2_7168 : ∀ t : ℕ, 7168 ≤ t → t < 7680 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 7168 [5241677766646741895249445970039059499544500943984666,155220417056068021323154094948139170282532666704851959240797190,27969175563457992967410314127108267120206767759711856674,4322222962375680332096528546208740102192400872937741096982,2250050994287666154234164809977554897981977139374086,30682068168507422700681876729477027619564839801739478,134944846444808458491430793980629352090928365485375328873800296043525,1151618356893371566741673666201588411955627806141986822,1305932074967546470667848926848089753004914798955427403953157,982904891115677733135707417931107188077605483153718253578,2248545280020426323390536715538071440656800747105286,8233373055267347635375741018526020672699112710293518,11132668289956209778673722479043710973818224066096534533,1151244213901450968061739123675562077725680602259138566,981373704719720962314425609768222062167720632855228856330,2111951453203530283589130567252754303552563378401042741860357] (by decide +kernel)

private theorem chunk_13_2_7680 : ∀ t : ℕ, 7680 ≤ t → t < 8192 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 7680 [2257292849072318656336577499441351940298387396515846,1707668114599318504819573291533778338901731994231037303468037,10733086069773751107543110804932202585927584237502863374,1174441527912407070834886172928982019468432881702935558,1133042268664305579950418734771764222799290555686460083055639567,1375032560501949149865717880926377617453301265254868588549,589437035325304749212330522771643756575852433302454573062,44151254415011845644081808359620554081151605578672322,997846721359951319341092963968182699379643669425353136138,1151258099951069318885672138661760044835552369771239430,14975280815632689716989332979590589519013351599909914,669543035624534224984914614352437418405756359247426787979826181,1151618364032386725872774695720134069119340677247805446,3743641465177313957356596353417745883265442972370954,10487012139119062430347708998565210895603258243422350,2252908344164372783513829977588552589129077256939526] (by decide +kernel)

private theorem band_13_2_4096_5120 : ∀ t : ℕ, 4096 ≤ t → t < 5120 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 4608
  · exact chunk_13_2_4096 t h₁ h hp
  · exact chunk_13_2_4608 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_13_2_5120_6144 : ∀ t : ℕ, 5120 ≤ t → t < 6144 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 5632
  · exact chunk_13_2_5120 t h₁ h hp
  · exact chunk_13_2_5632 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_13_2_4096_6144 : ∀ t : ℕ, 4096 ≤ t → t < 6144 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 5120
  · exact band_13_2_4096_5120 t h₁ h hp
  · exact band_13_2_5120_6144 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_13_2_6144_7168 : ∀ t : ℕ, 6144 ≤ t → t < 7168 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 6656
  · exact chunk_13_2_6144 t h₁ h hp
  · exact chunk_13_2_6656 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_13_2_7168_8192 : ∀ t : ℕ, 7168 ≤ t → t < 8192 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 7680
  · exact chunk_13_2_7168 t h₁ h hp
  · exact chunk_13_2_7680 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_13_2_6144_8192 : ∀ t : ℕ, 6144 ≤ t → t < 8192 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 7168
  · exact band_13_2_6144_7168 t h₁ h hp
  · exact band_13_2_7168_8192 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_13_2_4096_8192 : ∀ t : ℕ, 4096 ≤ t → t < 8192 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 6144
  · exact band_13_2_4096_6144 t h₁ h hp
  · exact band_13_2_6144_8192 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_13_2 : ∀ t : ℕ, 4096 ≤ t → t < 8192 → (2*t+1).Prime → orderCertificate (2*t+1) := band_13_2_4096_8192


end PrimitiveRootSums.Witness

namespace PrimitiveRootSums.Witness

private theorem chunk_14_2_8192 : ∀ t : ℕ, 8192 ≤ t → t < 8704 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 8192 [3833860067486367045402739921883142949599558548525754382,8243602131118189805254891526509090433951525462101013,1176687854501743781561540600847744177667505181639586822,1373697806317085187302993719777818247360248661486520514678,1963716450782582936060875070036528328691010037349314730006,1151618357609772111236289003091921273497887198391863302,5889573051581163281335537417131437516997263426201558460478,982138642066081891025730138798770817218228540178133161994,589438155749696958567319238687612144506069093756017085446,5689199074186527110218678918457555631112911999454856365063,5246062271584572871845184316655973491172548851800069,1154238091798509824455199883632497421943121296806127622,257261228641702193431926032315776264167556327334066899126336522,27690342934206854555622252757163655283876901790161030,1151992494534484300799993728126523969447159291242993670,2550671024913255007210384677812993822670425564803858717718] (by decide +kernel)

private theorem chunk_14_2_8704 : ∀ t : ℕ, 8704 ≤ t → t < 9216 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 8704 [2211798136656415196227297806493454516047005376921964735633454,1166962655811245362233290765513457965023497428648605702,9028890165960221740675396824579363974416189563920926650375,6517604187498440206967145843590147482132279586346506298,2271913574492164281272227382501657317505965301516294,5757710665799019493137170976656664769525163899221977102,988849670514098327635184309258151550510027705854613002250,589438157575861948728832324808206552360746159153708291078,1373691628183396752141095904707632614760586053448677470213,5367862409404807276673546543393836659481716641017895949,4411682555496980138113164138846486648761063843846,981378761144479958347436967575392159360858412628091898890,2551030952945963389915835345185319847357460953470460762126,2266061858898304621042454727253902129670824557426694,6515727259719929470081761827680488802691179575625934871,2686735095313469857431954878502692115963369247617332247] (by decide +kernel)

private theorem chunk_14_2_9216 : ∀ t : ℕ, 9216 ≤ t → t < 9728 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 9216 [1153489802964366902867272233760677221975481889734007814,25670427498708284007215330624402519295567435323932683290,8262601673322690330072174380938135700816878253381670,2249990350189843906871745857046813371929144143706118,3335286855486158131549848099674469555725056744715063429187,3750946097270191960732639909579273738641864422070282,2248600910627784214433472757221004001064699402663942,7280478083173508602157952611641779586715116225391777838,31810882047873779649035227538798342062301344007030052869,2261681635726001776732463109314365695592444754667526,3743658575424067540355457810552510778254365837769738,27969915441530538650258207479466433873265336430762137605,301889841427022200515126128715632187710897586443409775678470,5240229836410042481184452173301105861176826918883335,7290207664594918822649746933316808872892232717654038554,598632381436091693065730010399988839054560474257479997446] (by decide +kernel)

private theorem chunk_14_2_9728 : ∀ t : ℕ, 9728 ≤ t → t < 10240 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 9728 [25697480307948350958303988778112822340494430678640630967318,1005416496018550418540298096557390944825082285981583155402766,4403116281829928813796971836273259768489852295174,17212847675739228417289621024069278244386338943019094,503835781883985773267173014555941940704582076114037238667274,4391650911172823721552675808328907452528868870150,4981734781153137969243954353496544765637577965726383149,15709203556154281947833663968673462467795200113985460258,589821468167910850108176911847553522290516607703213680646,981381748088451254745724857416568349632978054651496687626,3727987529058154484702193554816051806948353572072154208458,2249254594944572355999412548280181751259053164607494,10485547788537026780815658229536097479085997383865570,18011690503901274815650327765498384599493469806597773518,591164087064526149759683215353018159415471346157170504710,7290206207438436209533717668476303625296997315369789454] (by decide +kernel)

private theorem chunk_14_2_10240 : ∀ t : ℕ, 10240 ≤ t → t < 10752 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 10240 [3835368327186759288508789214658498978674897580993812491,1153498223008335536642229173504915511426784846097200134,1373692563201370012449874696724468959804448459790232880175,1925349010010217390506521069260305015736240532923357194,589439278182419206903580047789208791530379022318427991046,45310839508795749803880743773455758508492352138382,3336051792654462057742502413359041607363660193232049936398,304342313664942179994668894223040056554782429455820818229254,981374265930818940208417600415763759443572656643246151690,2683739016523150906180263909199459469955959724092430341,589628596537167368884677722265999346114598875242325682182,704114858444657672551459033566695639078981761115921450545157,147627369302298794950850594626547716200730493720734,1151999071292895585298262171587239671400693245076872198,1105066922875097185255000967666061300108954015129130046605343,1005417264511188611088398087573093432762776912373371033884754] (by decide +kernel)

private theorem chunk_14_2_10752 : ∀ t : ℕ, 10752 ≤ t → t < 11264 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 10752 [1151618371204863924180232795854897281663675183507978246,37164141861522742669803525492531035546614227301583300630,3821098175161088308029705616002080033121942322026506,1151250420644862793207233354295945626058303114997422086,27266736287380994411427526241006278016379700347045987494926,4326394579214085123591620473007951179457592499728915607066650,2257293568270628880673502389417972235227986495809542,3743678551317940905926963378122392685492410448361482,500619301787745359722878897655469717295943191243288481068496197826,1154237361048376488355335134317210801471388709219756038,20306717216172943500768704305502213467782970657075122205,13429170754192620197847318210806778292848993818829133838,314745754303104574992606638315960520258861179209118903180294,4981743553771152803331439451790313972590608746918456498,10283323822324554834456819220768640030396697811030,2318677345098084615385705079457206331349470732662790] (by decide +kernel)

private theorem chunk_14_2_11264 : ∀ t : ℕ, 11264 ≤ t → t < 11776 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 11264 [3727605911248586342552547197740015990358211882442321570821,984246571724853021138837580737218456121382444683522742282,1151247128721400217346161513341351465169215284503123974,1962936350169228641483811315002191182555085836093501746238,4234193489512712331272810662420253637800368126880125957,1151620567700035990693141054998321123075755123172976646,3743641449154098526516884212873720503323678692370442,2749107310190804193969043589587329032121939775422396897302,301889841427022381373673040427528963341347231430224711292934,4715681471666674889548055743941075439156027564821068142606,9740926257597551055387721912739308597687433046267938,1153494924995698996253862002288749187159918629514938374,2682996585108641505677442831287284795231133314395945006,44157081889002176440947586632277626973276483087243386,1157996343259601097902613208094545083538330849424466950,8233378757986033874724651163631533397724579202344986] (by decide +kernel)

private theorem chunk_14_2_11776 : ∀ t : ℕ, 11776 ≤ t → t < 12288 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 11776 [982138642066077350297816248145654206969496853202961700874,589438343551945299120788631518118132352758291947773244422,3833860058932637465860495674779310243516398073337097238,5247523773217820324052774433891865010672113521006597,1160224402505010397195555473319156013837483040253683718,981385122695731851797904534048636137932639729426873990154,150541809088114007561956504606507672564529931229258,589820157224671894481815210134615213567251862566920567814,2310276202740545929416677418138938287883779362530249993641042,12734796665429096790290711580593800792148641862129782,302676014447394110792745969725668744544506984409342288082950,236931499114230856239007174107688151566784698402,14186436500940732631872567393196200375575260631991851034,301889843302491859959788640692432594253001590077810940058630,185615138833954252318602254995593465891520845457422,988856030969233048002253755616932010781702840445483096074] (by decide +kernel)

private theorem chunk_14_2_12288 : ∀ t : ℕ, 12288 ≤ t → t < 12800 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 12288 [1151246764749893162277790376130757184692086846273906694,1373691627632479141051202686912315938746174959581170513958,9738740433330003827815182422676492961240343329642558,4400348201749780218234608098814152406292259416070,1916756892897637452611176938176218925808062068808603658,2158712094845032348058415987232304486619287885801367541774,1196889824835728772151476787823935220869444366039522310,15739646208192740561826241856470509515932229013900346,2686358758579136304017465182207552759244408373068699670,1155734669512758287557155080082464939373935908191754246,6514242004753624020022004342641236500384962735628103685,1963707088403135309921984350146639214552390455909739927814,2249989622635514743115215063325760280866889731876870,1543916238033691736472125766648065584636599898834994265072872463,7323212099476332110375298258965286993075109894154,2248632310074979400035281042834871852238566210942982] (by decide +kernel)

private theorem chunk_14_2_12800 : ∀ t : ℕ, 12800 ≤ t → t < 13312 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 12800 [4215487037836505527012943671576169798745390014752885765,4991461793882411195168859892252227046666904779889842181,608978970472523034216166031525711054269365890265267578886,1916745517048824359974035824166588381127101900868566026,8437334452302853949630176247215106240633358121467648038,604378864842200481491821707314345897498309975492913027078,5240223401246499466269309785023933330750467414702106,4122222567248912366011985929714627491669142508829256194266,2250716280563045720845047351499492570893424630176774,7280482468751602878074434536080696700214068459540065374,11113212800137347104516138061249928588313825951922264078,2274857986430497741822700715798451669403909444769798,617416021890621674855286562061262889779977392041774740558327815,3784560680235348220069231298493784498202248321439754,4391650911130285809256797028917177688887599859718,115462918078901041836112443814686410997102708586698] (by decide +kernel)

private theorem chunk_14_2_13312 : ∀ t : ℕ, 13312 ≤ t → t < 13824 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 13312 [3336818602555143727201715657945121381393525261337074079749,589828014233566220923908441268257047144255314973942622214,3743644298765750784589789931308944264635521758686218,9971326570887169922578595971639334227459549947611846682,1153489072211111142729778316015093303044020740937496582,22166591499331482817299831137207176077574793385101888079877,1105064624039072234422317034331069142799622997002754798393349,590971215794871100557782498792092755616543477907610167302,22605445929602932591480433572033780932816417562883533838,52492837981128534622599943980425907193599275306757134358,1182676721417562668154961715019577734599060180312273926,10234986957094893484744063215687668296526650681646,1951912535513360421796181521825542191303610638150932490,2248528120991433953603197538703275384820087696451590,3924530642503256848858344571046474949042516611630605806626,3835359558175550372459990378686289580739305951062923278] (by decide +kernel)

private theorem chunk_14_2_13824 : ∀ t : ℕ, 13824 ≤ t → t < 14336 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 13824 [4531529547786950451515794088468570286548479649798,502463336817045909611271292851769956606175638409342756169738,360205353342688486542089362152486406494481609363914669073375237,1157978805265033301297593214517478724544864212121302022,1374458087321541528269239090538363803122747087688210343958,4322979483102343806456929375045878943276804395914452015270,2249990341827102992029820994185291151821531282167814,5689202064781219601287249742509139552491380007743463108631,2553716934813903892619120348457295600574407451598637765637,2249254620081904647703428148751945591091523183720454,16485927738561835533574866099240679700860096239978424358,1919362699296035272351423706612589237267185877886441482,1151268320474233634693731748971684083602329740245030918,24849816686886679188244995130477722761999994185742,263565057017086140066403481237474748259318708076875454093798152197,311993871964398525218159367261994318012511212749297541982214] (by decide +kernel)

private theorem chunk_14_2_14336 : ∀ t : ℕ, 14336 ≤ t → t < 14848 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 14336 [981376135191770070710282574957821918959104489986266773514,11878712263894866442023367010515249301823002673529493562,1151618352611618284801836658040672367886382731639188486,3731819330405219730587619033306866314964492581852046444569,77469581701949957043089565464604792845213330577422,2252926898423842074282668497365679779878171633088518,27688909964939738501615027892353410929141839811860511,706274611598723946865846747639251919265673093899229041006597,589437035325300207122624494466959176497487419673434702854,6475752599991536182835914545531679571172270376245340944409,985203633147809126653721121452861561947515992420191836170,301793101991615275730897794398421848341160284033626692137990,121973276470543395758244979310696499549316142511192069,3835366865683739050075856754392403386031975506693330982,1154239553300138649628175917442126848822880921884567558,1916744430907406575301061919543092706834319642059823114] (by decide +kernel)

private theorem chunk_14_2_14848 : ∀ t : ℕ, 14848 ≤ t → t < 15360 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 14848 [10487012139293287002211231967723111426661247864543266,2255112019475477431227297811553454012766042072320006,2158332527159209259046090046733922091953748883711604078606,45675596338223433850744462268210087876733446970677390,1151618375447665741507638836284115360266580513824715782,2683008639002553026843405379926284912949957400970934294,8438496444447365962840177606903197728250446935304950519942,2249254606094939556614631689910860329025771478734854,3337201743980162762299786499253055534127468057034918745093,1918239535285308005365138349205506219181803262252685322,1151246764749902013599878057056005657650749164963796998,15709203567212966502452470837698336897141217605694027817,5333752369804010038720364145841866367217206608009221,2298216322163879625387661755384885273682824922146822,3743650004970290211846531278297787225807274534578186,4982482328178780469222959035055434115869234289373616174] (by decide +kernel)

private theorem chunk_14_2_15360 : ∀ t : ℕ, 15360 ≤ t → t < 15872 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 15360 [2249985340888339878999770375321871336593308548865030,81565685629813159339701987203151141692460326849693730,5697255334688596827541986497578888422457646297029167554565,2250722039730594262706148352527068415708440400246790,13043799082321486755259005949802366751794618121758714906,3753273704202194892604622807338107505327481598169005955146,302381199399925216911540099524829581309901242311184169936902,4710317732884863210860928114324179887052605421219380996110,983288013909049717533844370343133208480043568131492288522,1151281473988966792534057933449305393157279856116938758,2682991492688882441857184335341298080558111990554310814,65706366314418316238773489349516086737276770326,589628597269326272945526481512411083601624507239851108358,1916745517026523614771610980233248919406963112888260618,15497553281262558403568883614435197642819441589557130172430,591735776627738326146415578349071319259888953525659507718] (by decide +kernel)

private theorem chunk_14_2_15872 : ∀ t : ℕ, 15872 ≤ t → t < 16384 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 15872 [6514244566665669192263311050259702806635285854071839850,5246062272255614282272541226891889535675678347761690,1163217557877076256710162093724188102719579753668556806,8233379475130441732166399963362927354246105812469798,1005420711129580386015725861523823826289937645306156113991685,1151995053588310768125853500068195729910726804623091718,2944882869807355052423441727262719615317025651137187948566,3766294718976049390270464917506342629356003526711306,2248576647414963885798311786667138930834529245476870,1305931881443355227045732550135972166854997314931082550326287,27206287412420815229703715688799379774044307419805260054,301889841802625802565752169039273643933506354572896604530694,3743657147480838328744078232883760932232251211577354,24913205884527406554614440535262571988726585904343557362703,2258754350711650054528467749174210269804218514709510,5240226255741880945024201592896036260266477836316695] (by decide +kernel)

private theorem band_14_2_8192_9216 : ∀ t : ℕ, 8192 ≤ t → t < 9216 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 8704
  · exact chunk_14_2_8192 t h₁ h hp
  · exact chunk_14_2_8704 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_14_2_9216_10240 : ∀ t : ℕ, 9216 ≤ t → t < 10240 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 9728
  · exact chunk_14_2_9216 t h₁ h hp
  · exact chunk_14_2_9728 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_14_2_8192_10240 : ∀ t : ℕ, 8192 ≤ t → t < 10240 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 9216
  · exact band_14_2_8192_9216 t h₁ h hp
  · exact band_14_2_9216_10240 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_14_2_10240_11264 : ∀ t : ℕ, 10240 ≤ t → t < 11264 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 10752
  · exact chunk_14_2_10240 t h₁ h hp
  · exact chunk_14_2_10752 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_14_2_11264_12288 : ∀ t : ℕ, 11264 ≤ t → t < 12288 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 11776
  · exact chunk_14_2_11264 t h₁ h hp
  · exact chunk_14_2_11776 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_14_2_10240_12288 : ∀ t : ℕ, 10240 ≤ t → t < 12288 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 11264
  · exact band_14_2_10240_11264 t h₁ h hp
  · exact band_14_2_11264_12288 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_14_2_8192_12288 : ∀ t : ℕ, 8192 ≤ t → t < 12288 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 10240
  · exact band_14_2_8192_10240 t h₁ h hp
  · exact band_14_2_10240_12288 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_14_2_12288_13312 : ∀ t : ℕ, 12288 ≤ t → t < 13312 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 12800
  · exact chunk_14_2_12288 t h₁ h hp
  · exact chunk_14_2_12800 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_14_2_13312_14336 : ∀ t : ℕ, 13312 ≤ t → t < 14336 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 13824
  · exact chunk_14_2_13312 t h₁ h hp
  · exact chunk_14_2_13824 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_14_2_12288_14336 : ∀ t : ℕ, 12288 ≤ t → t < 14336 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 13312
  · exact band_14_2_12288_13312 t h₁ h hp
  · exact band_14_2_13312_14336 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_14_2_14336_15360 : ∀ t : ℕ, 14336 ≤ t → t < 15360 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 14848
  · exact chunk_14_2_14336 t h₁ h hp
  · exact chunk_14_2_14848 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_14_2_15360_16384 : ∀ t : ℕ, 15360 ≤ t → t < 16384 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 15872
  · exact chunk_14_2_15360 t h₁ h hp
  · exact chunk_14_2_15872 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_14_2_14336_16384 : ∀ t : ℕ, 14336 ≤ t → t < 16384 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 15360
  · exact band_14_2_14336_15360 t h₁ h hp
  · exact band_14_2_15360_16384 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_14_2_12288_16384 : ∀ t : ℕ, 12288 ≤ t → t < 16384 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 14336
  · exact band_14_2_12288_14336 t h₁ h hp
  · exact band_14_2_14336_16384 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_14_2_8192_16384 : ∀ t : ℕ, 8192 ≤ t → t < 16384 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 12288
  · exact band_14_2_8192_12288 t h₁ h hp
  · exact band_14_2_12288_16384 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_14_2 : ∀ t : ℕ, 8192 ≤ t → t < 16384 → (2*t+1).Prime → orderCertificate (2*t+1) := band_14_2_8192_16384


end PrimitiveRootSums.Witness

namespace PrimitiveRootSums.Witness

private theorem chunk_15_2_16384 : ∀ t : ℕ, 16384 ≤ t → t < 16896 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 16384 [2111953751934773132752987962537967552441811666922974116594703,1160980367081762622729972666244481570980300930465936390,17212894797200221611957855287230847405980021942151502,1005416496019465278911717192946586473393235895757209076766734,2248523863639073489194877618412361342013246080583686,10006622322489878726951598028125794462481396161932944227335,503345574873306957928244985552554954072061106787210556872714,2248525266511002356638551031737694008204857343759366,1374458062479588781888103590406524804287108915723153452198,2161203147109505465808051866636525322084552997853864138757,4394647573758364289363732412622510466616738719750,1916746611718883050546081599408295568029705042359520266,4319915239579056687948111043689768327076221112533660997654,1185665492258588304035406630386126657211222223057074182,21702573562398725085365855591305228595844760714893574,4122226307966275604083640397372164050765243404731458525362] (by decide +kernel)

private theorem chunk_15_2_16896 : ∀ t : ℕ, 16896 ≤ t → t < 17408 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 16896 [1152369568734953513791428022027007536768051808892504070,40995387659415888922381192794431657110993204602411691022,6517222735918149806479760983751625011041823471386498053,1171454950030151348810397678372779604948655610865424390,19990012903249458574554449795832323739989583906,502855367884461798655169009314270526744812186895431289018378,1151259934677975570138163871667708711474533602385992710,10409668647553204902282299867815677850549603945009224136726,1963704093785876555795606995156525014432490444075630073870,4631459187021563572593943965832732992325067745286,981373704723646590696653017503582587454589593561031793674,1374074408248571593287217025351935674857384495848478480389,590969528860701013861561738340791311336386522512378324998,603681222074977265615311112821351783076443227478507083807806,7280478081398131287864727303368387308281358033486878946,1151998341966895339061813552214360035834875915776586758] (by decide +kernel)

private theorem chunk_15_2_17408 : ∀ t : ℕ, 17408 ≤ t → t < 17920 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 17408 [2550650825501087925265029143200115911449645743611195698181,31801904043679123406780110715171860472203590225443689477,4408811334560618726866564539168339566002421381126,3335286295002956302871016770232151113735110751457667721530,984437386291168210618976346401080472937519867367938594826,2248529548337141273496615053538739401869531816364038,133945897889136061036481456553748844046742884429367310,514773246727746043947397758317396192817660343003928555913484293,2252934034617389660868899807428188628638558179043334,981373704721861833842511929518376573714746432764208232458,8234833120597321383816723316103456388523432333023350,1166958271299707388949396814060846941929501520122885126,32178724342363580841539345314992800435093776824831014,19009516240019809138350254949640502826773508003854,591737289829288202174692850584223206147398078177575221254,4989218037422967399199312387275097308050112278626850890] (by decide +kernel)

private theorem chunk_15_2_17920 : ∀ t : ℕ, 17920 ≤ t → t < 18432 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 17920 [1375032560505878249139372647950829054231120282047101278354,589437035325297763956374503879054255113782165338947875846,26874418955457787404262035237569976615623680361894655305754,3749484595628907933739734080997019292795375814973450,1151250053128602377574208930022646343573653688574703622,8233373046903230344555051022944195590739896192587834,98035339724069934625218562030686142823959511502428194,592121898052099173116566365285316735120819382138021357574,7311799766619289786928095293717509784471523768330,6521715026219084774291029665433486469894427244371122334,2289445885095599010620984778690760423139802104223750,94504695824173610433859881431927930716202505135784453504802479959054,29222047299968292799588152048015754936011115571714110,2261687344763032385495858654377969318301922252380166,703332893334491460037000527099059299827943525594886426339333,279188207153235823490861387029811162923081314342938] (by decide +kernel)

private theorem chunk_15_2_18432 : ∀ t : ℕ, 18432 ≤ t → t < 18944 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 18432 [301889842551280016977907965827574643890849707919740497853446,13927899962283646519592932301672119706493006606052027811847,1918239539216856628846038096094722590642813809344911370,4391664849096051763354135032702858615696381732870,3727604779868624620164754367464504737915128349824956505099,2682991458794199429200236692508037788068007172376631378,4391648138502914216774777561591739583782488909830,3743644302258409622441032297289170037707695378798602,21704032215121972649455337414589710198674143757473797,1151992494537617611197698760057454053456495356536691718,3930660631217073677374674800170692219835858885971449261119,1123503419011260802323105422416341035543635520043552974325777,1154617359680435190998133385229364632477426548286175238,45647816397490617898450036731539283061658718556929031,41782579109381411105889807091410904304649907568807778326,596720691987917344942339779810982146892935573347301864454] (by decide +kernel)

private theorem chunk_15_2_18944 : ∀ t : ℕ, 18944 ≤ t → t < 19456 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 18944 [8236296785418492956261846274434252157580056790575118,504034048495407747385027455644432101122243829417600349116426,2248528120998173139526616497751898029864827127691270,5240217700618541295970678389413556050788952329694215,9735795301559024502988884892308703902942742320257098,1155762438006243233992204150043535993727126332341495814,981373704720434586148476741641532161765975150833814415370,14221143839037706493202887436954859847602917817194510,1151618352611620313913155784140181134896957981729359878,168423625921418961220555981068877183553072302102,5272369418109579892520499292339046116084887249229930,589628597267915419014453456480788366171564452031591634950,6081519613735993545323540246654751409645660667573293856902,1963706338699500082812584739678473676202463257904746076165,1151996886887869927002863086265134690552905443134419974,32759201240841975029674699802410708163987727436713854778375] (by decide +kernel)

private theorem chunk_15_2_19456 : ∀ t : ℕ, 19456 ≤ t → t < 19968 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 19456 [1918240996817957994612173422784272310122058166687504394,2248536684479568098139778214367285912964720903600134,2748340314865137552270930537233957759743333555651823012869,10398557867061841231844383075825977979621063174639525566469,1151618392574552374601030491347655866416034072775108614,3743648689224961810209929795858520400832450567093258,8437334452302849847632581279723516159349154719278831642,589628596537200821362940047677815087711121582197201443846,2682993650687404022404134062425684352524323314468927666,5495364012959136734271915623839493087567277845905245476898,2252918350225217440875133737565589236595434269468678,606548557771540565756580379415568263242404231274071110704357197855,4216982868350359717504439930525901656623996983459190798,1169214850522500641767740781881502114238601997091862534,2550649138568532025482029859233748416446503410246789113938,3794791151268394498324418357588672123484022466680842] (by decide +kernel)

private theorem chunk_15_2_19968 : ∀ t : ℕ, 19968 ≤ t → t < 20480 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 19968 [1151244936446989542630701335379236309787689928462817286,5368600466307891415446438644243240725085104724510791898,1005418412386266232995008454150784387606586017459857900181710,2249989622627343911773621648245353747507180912781318,7312022703292542597405823775193443318803965536266,33621678101657724841647010644385481218262814431486,2353751957156646969265046281099432033195167821346822,4215487730051636489400236996339555068319962869374389253,874325192005731116928281852987403849713431195630373275041798182,594054723739634777164395836685593283589528986429224430598,5495338585021116270951464849169694802119038263299420466190,19016658022375679529478569193910536231066504534210,589437037153595094384895729272991304669298213863135664134,1373692563180676280354636927387720032319199466570759825439,1000528588556469412436380267750528394188664975384100476938,1151253705455767832024394562488996544543202467653884934] (by decide +kernel)

private theorem chunk_15_2_20480 : ∀ t : ℕ, 20480 ≤ t → t < 20992 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 20480 [15722108152325117249143159826234649347234294669654042,69348043333049202549942618789540864516031066185027033102,2261682354925699741090638938481455323089246120585222,1916774387756284127841879147324707043834703648854800394,1374074380850598377447439589622313025953045691678168455262,4480137480484932762576513946546479511871865001990,18007950159043060262081759139808407883093850591269502298,43306119297183629921888745610656919394087772562887022597,589843728300777151473113608170580598250586750767747570694,6514232503565731294472774999650693112210398897514232839,3137094923658759945617960050087619100228010078511208788044813317,2252926212631757868180644795325816320463181044529158,17212840557606509060765489130887531865641792716154938,3764119593473179444595427573480519218367422982526986,301794922765066528937971809786475198485173497730133606294534,2748723438752494902131022620690558094245450887644854627342] (by decide +kernel)

private theorem chunk_15_2_20992 : ∀ t : ℕ, 20992 ≤ t → t < 21504 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 20992 [3730864697996740849430401411998233609264343305136084359190,2254416944970111153185319378639694476237089233971206,3743742781644140637849469890047169587903434741266442,2614708070304425480811908918164102655625705623471741006256133,2249254594944566949522845076469454630934096170358790,2550649887581698546354087218713677973039946663592998225927,29621415311046618957696764256052092352097287556392654215182,154567598907163457801722618273321755610804952628522204756244486,16080823661961146621869002779958450963027116170247,5250446777167782449161885617990615405459984308246590,1151244209619752821872838237296432102685469851330463750,3516452584665860072531776980526653925932982306364544711141398,3764099623932373855813163515152640947491974319970314,1151258089961725536057366016898717895958645754516494342,8048222796305469046227540877644121138767804187799480358,11119202014192166119329423049726708835522391048588368006] (by decide +kernel)

private theorem chunk_15_2_21504 : ∀ t : ℕ, 21504 ≤ t → t < 22016 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 21504 [589628602021347465794709120107316303949272525414964668422,7311799725785405589085600447986275903826183632906,9731410806285189551665266737914131951711866465556838,2377135983368848707929028731105098155855975136893958,7258479934219654777629956823531409869909958110255541941262,44212678157557520267367814479369343787842480775370757,302086004223551379103254634111229830641290812234980484240390,5240223494630862643212973618645005740570434244458522,30695936733653500223680176627992823432011466961590414,1156486612068233512564231912486430538437442993046707206,12657682044655039123677978357715755310945230053608270855,7317503247549993907080069162587891172166640605194,2248558093197012327370829914122873083451094740249606,32178615878510629028181910936719005995879802316593186,2688610932589736091621050977033708003162932187911690286,1151244209619707892602350955138644932898598805628266502] (by decide +kernel)

private theorem chunk_15_2_22016 : ∀ t : ℕ, 22016 ≤ t → t < 22528 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 22016 [1916745517027917411353015851191261930895123618906339338,2211796602687129939485701983088847176296623836154299305433110,589820157201655966445895550205631437219063884941966239750,25670427863372504553873475265753918315855746711917975646,55592894930207275972749225869511391234366600386586,2309911189774236509665474431789292749482399862110214,54243794298994486359250076609511184452634605654,514773638280356274176121429856507102922630802333227316428150789,1154273167841980693143447968611649576809526187209549830,4215506733854665890109000454803296762927152967305930766,988651748331695719355064930237736117917114794304276011018,4391706663003912063029086655567273166126450944006,1373691632208948868055793490172990244182485454210587441174,2161839005549887729812751209810589007445883881490956162053,154567599002944410910698188588974170536609572124270026373998598,7311939108165155325635936762468059271311935965194] (by decide +kernel)

private theorem chunk_15_2_22528 : ∀ t : ℕ, 22528 ≤ t → t < 23040 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 22528 [10487012139146306287349385958923021350604946913892366,590396715029685648839133365965649688342230535246214900742,4497775597117876416067501249077114338333308011699346,2685985344962368731591516553315173518134457491713431626,2287985810744749013941046270307903171429398060491782,4216984069742730692709566341186267236052330605191391278,7491173560182666478675903315342847601344994225428538,4394536070040380754102794686169747332122668054534,16875786249006618018723392234434161713274960105206458766,1926100952598437967837572095084346837791689699909179402,2248528837402319899770397497356682250262933444507654,2748723438767481048501603865913695148577060080033595947049,3835366865683724077643868022946241498414908096478451723,4400232565636010123284279996951577096321276848134,1916746673090533832914671546429900209238606543337831434,8234833121340482786401036408669986972033081574168610] (by decide +kernel)

private theorem chunk_15_2_23040 : ∀ t : ℕ, 23040 ≤ t → t < 23552 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 23040 [1160223671819696767906057159347254029986507031353264134,703332893334856478458654569700675182201438858652728198958085,10487023557296604063041604761586688431296013008902166,1189408764753056988137440952276450173907104127958137862,14222607497501057525764833823055772576820239513180458,19028806132217648924914774593742739329178523030356505925646,301890417235286500626699643621527543713718333618849216265222,8816715456093498215974216149325297501620915773535954982,1919736112605124972458769380973011226301124381750859786,301791952619959627011151148071894707535119914002408709088262,1105064625909154582284260053978254970646464865471254928850987,15523222581389731320705846392649273642530489158785178802202,4394519344473475334577650654266740849249712351238,7311883323635051802556306124396657364901658909706,48540367767093839812371022449391699436163307738,1154237361049424687312874268093131348996261527390533638] (by decide +kernel)

private theorem chunk_15_2_23552 : ∀ t : ℕ, 23552 ≤ t → t < 24064 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 23552 [10144091314463476585007089296265706906851022838519717167127586,106808085296352860227106731462696763417818682103894,1156486614922389649420817938523194246685689242651396102,4981742450544925051907454092750861998215728063527791630,9221603162399649740992905757213092595170202185697227445253,2320190227662550679826949461903244768440318565573638,1373692563224205942864734895423778634900083992717771680773,1933205374496446854533549183576766792093875631291373578,1151247128698400523526000296920846137269204887041747974,4601604407070084675110499189238475854271775722126268498,3835359558175553084085162547920154495841416099819165710,2355226304001386302132013242182696485057213202704390,3743644305734733619541878947417072756832573713311754,1374074384134148253037560392776529976800816244080239450117,4400211609709448398826901295245774815618096293894,6514233602548893868927153656610403908524762884632324238] (by decide +kernel)

private theorem chunk_15_2_24064 : ∀ t : ℕ, 24064 ≤ t → t < 24576 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 24064 [2161778581229378748492540484142292069631747600071428944909,2249990350189843906856534006327467425279072027338758,41390218184792966442544750738808265741916130644109070179335,7491070798348791644372244536620562937455513671047190,4660045954791624879973892558347163726721031616518,27266736660429287340146482830779045316814845353995679049754,504228292304845698051151970957819093025695678398408546064394,1151246397948626884837249797618499250059859405433772038,84558834566022708820913294912300079632719983272799246,3835362481178832541745617900845670009739369745167161450,618554637125888792316554117344301721623222929091388778502,981375386902931757292308445732390565687611114108827482122,129457624927371738348215315745954529036273952568121558,1151618352611618299464882986550290936719320303817242630,142925372505411668049373848663347442602439975549037590,8814469469181803101370631946300602318806709867047294990] (by decide +kernel)

private theorem chunk_15_2_24576 : ∀ t : ℕ, 24576 ≤ t → t < 25088 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 24576 [589628601653831199222762474690767875592501358891473328134,15719185182501570583618969997724763357671753408064678,2688238249672896714512098891193828654098161797414524954,1196890555592134201146415092773260004177028864702187526,11966301741644635208737001620235159003672507669991037928529,1930596531631375195511436155624399183680542180661794826,2248592347254620320711372160974842294942251143424006,6671528899479672158109601422088068232561573011031080311819,3835368327185369592595134640071372233123008341150274565,589628598365452500965609971219730508913115213775152097286,502463050593550193804220735709408793299110911730787463239690,6523959892738207784716187289792157849177787082517518482,1157978805247614244276130153200018259899610848135486470,2748723440939751987804738012372532259289903653000937749518,13039372190999154643268041766087913077285288322605783045,302381005593845683171643677577237015135892725172180351988742] (by decide +kernel)

private theorem chunk_15_2_25088 : ∀ t : ℕ, 25088 ≤ t → t < 25600 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 25088 [2683001695372843626805448352531897995849361599450069030,4281335686679103800900065669113132319940226398495447134,1151618362605139035705848057706287801582156197864152070,5689200006298980847068001047254449956391292689659906238498,7317503127769266374953886109760167478922989017098,301793965142425697335451905261960854547285293742493703099398,8812973624039356627283253340470430897822276643119454326,704212830405689307064475956927498981570184200980779404105733,2267524787779982503998473471837610950649317121075206,7311822124531925785333155761409975002995555174410,62111629479163734535845564693588767721642846490466482,2249985340967290705037411238508909631230425299204102,8233378754500221850085015078291382364253071209483290,2211838363167781502657770834103509352210558193806317690296378,4400222834921476760273679304540856177904645584902,17993281699522208687524936869984670190678005170714646] (by decide +kernel)

private theorem chunk_15_2_25600 : ∀ t : ℕ, 25600 ≤ t → t < 26112 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 25600 [3835363942713900533648828567417177953877332469581092869,1155739053982832514454456919592101035394867720955648006,6514232139749631909517751617053590479584481860260997134,504424260265761637924245597931874570858632919172754584901642,589441901212305971836657305449586150035537747203359614982,2682991461289424691308729397982780549360746013845895302,3729918673832913916745096013033269106068855385531093096606,594061458336325802710598338764665110411565653094185314310,3743647158884643215976610893636071092726088297638922,2749107310191161020864644331184220250809205735162282776590,1152366641449934418055155665344551622240710569740228614,229460349627475724828102701307994970158558115583035,2686360950823229520998328303502333288445216866295617541,2254371273053471139514282158488984451505457652066310,16475453520982249889046107872935750230604804805344898154,3835412172306965563169096682912549204338572135836424197] (by decide +kernel)

private theorem chunk_15_2_26112 : ∀ t : ℕ, 26112 ≤ t → t < 26624 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 26112 [2249998186223752300328004798775671419517627785058310,19003826732453579043991033576063334044719513618453,984054262780961072723429072909769023670387562623125166090,8577797079494093558709970131381864372000274438,20960130020671517210623867018346709324287709909502014,6088796907934101294871619171338046406590407560337284929558,589628599460151141963388555159301333802731919470283991046,1916745517026523614795024484345548742197973086585772042,27690342917443869913922238949073728134384541236205614,2252915485276405571948106523196710015953360009581574,1373694810235874226521496792379676857461518636119117281338,7283470514912836786360582385383620585259789766807787602,590587905388348376022094545293672281961966481911308123142,16081040911835512183454322560245817640082200426690,9732872310033735274786659492798160241886058891974670,2271925708828711781867870808432870281241079717124102] (by decide +kernel)

private theorem chunk_15_2_26624 : ∀ t : ℕ, 26624 ≤ t → t < 27136 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 26624 [34099203391710431126096021955330105294001428998733703190,1922729272242903541472782741896067023519123732035541002,1151244936457791117493601556139732423996319226960828422,5243141412839487592408132359054955815287913629915162,6523957334759116267513905232336428621945247364050589701,1151994690353665400058133456674809642034600071282042886,7311841509737804762997421726192177998726513603594,6676127133683269938611854226594917664216687860382329477125,1151618352611622463228742707319283263150050994351519750,5246064418705739816507470397789481747581916243049510,1493003253665322759902466171401186357161518984695122412476307461,1152366675703879037681281432992093917355118580425825286,59926042629067728319454877412426651955019947100174,11114335944492134731085590309202698681382382866885777413,1174469658978706169120991280553104414420386287165912070,10234808575633514934662662460163745696822348228654] (by decide +kernel)

private theorem chunk_15_2_27136 : ∀ t : ℕ, 27136 ≤ t → t < 27648 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 27136 [502855367862355161757573795199911962093870611320131370883082,1151282204737696804814107978643030919974638327222564870,40995379984363893502665036547005370152510168751336861701,8236294621547266623979090077154217223653661452802062,302576495303835030644338317440543568820063395722416316491782,1916745517055793342847940282683483164426572493087717386,5241677921362221836317823734488054358750029813913622,589628596537149600714231165511158209613239539195060427782,9729967849108636036138626334061849987276945574866949,32178615872251477824296877109241322851475635599067149,2249989622633467669694121709960695784516391624784902,17212916178039701306222327865744381841589226402495495,3835362481237367874639415557959946496522560731058542630,1151618358320693437681198825415787559167278962201081862,4215487731836393350847183291443483858897616225881328671,1922362431443589830264848061592249188130919883285207050] (by decide +kernel)

private theorem chunk_15_2_27648 : ∀ t : ℕ, 27648 ≤ t → t < 28160 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 27648 [589444705468573647218517920548434398237504698565487814662,14219683768772292596000553080426775924697537416554510,7491087925317031336687566104505973924529279749593174,2248523930541286467036424970957998836384332265826310,3743648579116394080780865063786968573742495419086858,1306127847438095909788728435649433719765132364707802209327109,2346444448949523672766935937409054464271442920294406,1962936353460464257625454288085738925364656954379036141782,2749108058507473833657660386970108275342816180008624592910,1156113938083206492545686740565000093124669746180032518,21702577852507284309237980320816094890200853903398938,5282599825060653425256469505114535272588183272953861,1151244209619711981307619709155716004498739584483555334,16281810869100575388074788210103497902122909224429574706215,3750946100763536721053789368152359139615570363684874,589443959006612385230116932657422053040330549168143608838] (by decide +kernel)

private theorem chunk_15_2_28160 : ∀ t : ℕ, 28160 ≤ t → t < 28672 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 28160 [14975280815632689841574066143238253098440284727982382,35182006018698681713130576506035393327655639184316642,1153490900514011364865568123545205050877819882764773382,981373143862936877702635585553376597374729435298977057802,4216234561671448774933459700084960816002061648426702906,594417643824789541326029826904443292375470541533089966086,2748723514014833849918345849288236270692466435792563092494,3340075341921297470011337077537973301128959344547439056918,2250716316801777936105252525054787782608175133591558,2683003889055329524963970728505574890076860670107727906,48663843279390319138305973465138827782540762825805010955,2254374127540785479044272083927216377641701459650566,6729348258318991535678177328810163286490268557105950594443338,982138642066089893113493248756629368100990902903772289034,589438533547214948970762410475474336105950010092583691270,4215487007519339671181523893853920540770811675810481157] (by decide +kernel)

private theorem chunk_15_2_28672 : ∀ t : ℕ, 28672 ≤ t → t < 29184 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 28672 [2733126079860168592675814519727754360692998058875557893,2248523846913492058219491322290971221457933531359238,1916745517034886394227550334984481542239073708932540426,91568480387101545197859730727308887577532582880272718150,8583012927598802507354712337678858057144096774,3928361884620966718475360341935967926265177430353790376971,7660371647223042327419939936411106926002651861802432862213,1155736502775148795262949594858282650554288927828621318,12723107554208110219291278514176054921010435220056069,8825693809963873186807309085567827852110657013163235333,589628641112956167993986809351883807092781528688806093830,17646523791021880736622787035104298068629968167901341710,1925349010003244986206096880648552442704772498389473290,589442466448064556647719797706006783939360196151417673734,5240217738251115280537405882233205314640628736349207,10487009287388135010796185632719889484524631525169550] (by decide +kernel)

private theorem chunk_15_2_29184 : ∀ t : ℕ, 29184 ≤ t → t < 29696 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 29184 [301889847413330409862056408085431361971655600919366679406598,3743644456264763706375871143599974964849078406515722,23200609971194534796587434823423236146071962082351118,1153489072243517246400313068359410686924245512192283654,7675574966968145268314342907907082517986036141596390446,2686732223970914414758443423288138024888428136370280486,1157979535992853640041501943988506228863455179389933574,141769964309083344542085245031013762220244699568390,7490950909573918272204708834966397792929297559722006,589826891803163960258426488707103382166371804402149570566,3727605713947825681338639220965496687518772963375089461253,986353004620772241274714077774646902971629014821370861578,1151246397948626878847936012558137877965987387176663046,4323452475618639928843630575035220565845904106569414452718738,117064982506623956635678045410737377965894539290,1151618379729323073785881463419149066940967065072183302] (by decide +kernel)

private theorem chunk_15_2_29696 : ∀ t : ℕ, 29696 ≤ t → t < 30208 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 29696 [502463336815584051162047452082742497419083220542136541789194,39662964330561386577115438828291056436133491953899594,2254369845799657345773856670497455099451502955096070,5240230537484954989683232268828206830791497927899158,1492143634006575938596926131834522124989411723073235174630104077,589628616267420657278005651543342517791091570509911971846,9729960729595686167350812140007452781274027695033365,14178203864721949942985110904131046650883433538311428110,4471590719916849680787167841263504668153155528710,129456299042836665234086542630480629762626153329212423,3766310418681483264358529183678528489388376510699530,589437407483516895932386202769806629267084200242865777670,5243141412662540673371884096897058698812248110935074,7287960238668744719631309438235841329609798520559114698,2249996761654076553852413331931564891385224878893062,7311830359365205421626703721124587573180182325258] (by decide +kernel)

private theorem chunk_15_2_30208 : ∀ t : ℕ, 30208 ≤ t → t < 30720 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 30208 [147416557050383788758592488289363713667531814877534270,2249254594944570925591349981254971848411848785278982,10240510577013824320686896070311474711358230280574,1307500963442710672634686419863673029238555695605058446046229,590590709093700183241000520310819386490225177149560593414,121973295081909060506912519439660896105755126813202446,8239951230829567133877381472959587985854516356454482,589437037153595091648008146539336238578504221070175823878,10234811346893125463198964743148113189857562470426,503345766435433313839072673474892401687763402194865342126090,2248536684477526388995187297201638103575913342375942,24849816561662794107612188968271190696792294447142,27970663729652092864473778447546831017675071838834661390,2318680199581893028455991958579746042387474057013254,981392226510696095927686010925248241916798223731677759498,5241677776562546805184721168600555480856410291443717] (by decide +kernel)

private theorem chunk_15_2_30720 : ∀ t : ℕ, 30720 ≤ t → t < 31232 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 30720 [605528236495531318044481648419524967463840702089278871558,565793529297641405119354019693470060060218712353259951492714501,5105321450600509926235477617719620120017813096392921454638,589822965110974032225114405799129421842883001041583974406,57852834221557564443099668943223644195091706130395573270,308398263957254361163988784825829034292831022225434,1156484786618119123496103323419443150512772358149781510,59925858661531149415216205604727260328329232787574,258166356855800228655494681196040787513019338048764308677990410,1151250421358511284109276137883878336378423636192684038,7260773434943677555126105290379171511511431423844841256974,3835366865683727483117556377806761885302808777139951674,4485865984399798794716887512306498143835932076038,502463336816683745509248158943319328394503553795917164328970,8813721182846756834665613144596963151702928459794749474,2254375559665995960833104342642615508279574772353030] (by decide +kernel)

private theorem chunk_15_2_31232 : ∀ t : ℕ, 31232 ≤ t → t < 31744 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 31232 [11877999779669558057408600271443146751672260008889824267,6523961354239843754498721790210460045967779336318621710,1160974883601705495273033776098344432633418824000067590,7280480297548262993580383310830440566982151231509642247,2706935983362337380781639485445823710992247902396487685,1153489802987366930971073973025241739724132386826419206,39661507827013921714925463105898775204312411158903815,1921242190452517742307742450248533251114383078707959818,1151253706882676609142121431141729275061527899056122886,3930660624641029998908450438184565989401001440169771014190,9788409360387241148084596815259629484107154161932310,1157983189744161419829243718721051818779021612273379334,7311799701285075163172164949219301771158245890058,3335668668768177064697231861011633013357745225145087170565,1151618352611724445588263312783905347202983607194885126,703722529484296687772519326270369375945989356259832156669966] (by decide +kernel)

private theorem chunk_15_2_31744 : ∀ t : ℕ, 31744 ≤ t → t < 32256 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 31744 [77081790751041048155566757295122115485370179929512282,301889842363111683611381112083190030764486515535439790611462,1373694810240513415469836687579922389033382818631255079138,1005417645407563895318790467903351286632910937094012835731542,2249254614474051215402079461780137660258749362808838,8812975450928598704889873157266970147094130621847447574,7317503233977241742199737768899865051946693957642,8577666411288784131232122137496461077427279878,4601604407038027349906417781777006569442119925350018106,2685984614147473535320675129274861306732884592688109579,1151244209619707905906267311152139627213761228727920646,3743665714450124213498566380122904819982975138617354,2613923432605955207967239900657588615344903953678883371358234,4394502619161812843618314928268168643657032805382,6514236528406663874946630402069570260472705051288180798,11970751789187818337999860481118326506858003910659940357] (by decide +kernel)

private theorem chunk_15_2_32256 : ∀ t : ℕ, 32256 ≤ t → t < 32768 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 32256 [4403087061021437574301521484824243205713973753862,14176708749964445091242438819731019777459216218481236999,34106632205960230784137172310321085408849592119363377406,2249254631183365639209207140815550220709780420630534,9729955037330450981207716404403455353992231365126158,1928728001788756090061565910029417829897815598412339210,1151247863017054628239117628962823996443381251545581574,5240217696438472170952197675787015429109152835713358,4228207178807606908628832215419610147453311800570811397,301889842923597380155406765897728999708760190774465459660806,502481249539131917262257330214493285917914437168246189766666,21704032210238920019525887426641824965390194148644878,1232807689072333909895511390607698091638034124229325830,14222607489130111284117933799283153645843428155611338,2688228771675339712521526494332860106361490875974949162,2258755777967517510066287507077786914963962897396742] (by decide +kernel)

private theorem band_15_2_16384_17408 : ∀ t : ℕ, 16384 ≤ t → t < 17408 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 16896
  · exact chunk_15_2_16384 t h₁ h hp
  · exact chunk_15_2_16896 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_17408_18432 : ∀ t : ℕ, 17408 ≤ t → t < 18432 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 17920
  · exact chunk_15_2_17408 t h₁ h hp
  · exact chunk_15_2_17920 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_16384_18432 : ∀ t : ℕ, 16384 ≤ t → t < 18432 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 17408
  · exact band_15_2_16384_17408 t h₁ h hp
  · exact band_15_2_17408_18432 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_18432_19456 : ∀ t : ℕ, 18432 ≤ t → t < 19456 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 18944
  · exact chunk_15_2_18432 t h₁ h hp
  · exact chunk_15_2_18944 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_19456_20480 : ∀ t : ℕ, 19456 ≤ t → t < 20480 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 19968
  · exact chunk_15_2_19456 t h₁ h hp
  · exact chunk_15_2_19968 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_18432_20480 : ∀ t : ℕ, 18432 ≤ t → t < 20480 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 19456
  · exact band_15_2_18432_19456 t h₁ h hp
  · exact band_15_2_19456_20480 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_16384_20480 : ∀ t : ℕ, 16384 ≤ t → t < 20480 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 18432
  · exact band_15_2_16384_18432 t h₁ h hp
  · exact band_15_2_18432_20480 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_20480_21504 : ∀ t : ℕ, 20480 ≤ t → t < 21504 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 20992
  · exact chunk_15_2_20480 t h₁ h hp
  · exact chunk_15_2_20992 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_21504_22528 : ∀ t : ℕ, 21504 ≤ t → t < 22528 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 22016
  · exact chunk_15_2_21504 t h₁ h hp
  · exact chunk_15_2_22016 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_20480_22528 : ∀ t : ℕ, 20480 ≤ t → t < 22528 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 21504
  · exact band_15_2_20480_21504 t h₁ h hp
  · exact band_15_2_21504_22528 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_22528_23552 : ∀ t : ℕ, 22528 ≤ t → t < 23552 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 23040
  · exact chunk_15_2_22528 t h₁ h hp
  · exact chunk_15_2_23040 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_23552_24576 : ∀ t : ℕ, 23552 ≤ t → t < 24576 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 24064
  · exact chunk_15_2_23552 t h₁ h hp
  · exact chunk_15_2_24064 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_22528_24576 : ∀ t : ℕ, 22528 ≤ t → t < 24576 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 23552
  · exact band_15_2_22528_23552 t h₁ h hp
  · exact band_15_2_23552_24576 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_20480_24576 : ∀ t : ℕ, 20480 ≤ t → t < 24576 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 22528
  · exact band_15_2_20480_22528 t h₁ h hp
  · exact band_15_2_22528_24576 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_16384_24576 : ∀ t : ℕ, 16384 ≤ t → t < 24576 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 20480
  · exact band_15_2_16384_20480 t h₁ h hp
  · exact band_15_2_20480_24576 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_24576_25600 : ∀ t : ℕ, 24576 ≤ t → t < 25600 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 25088
  · exact chunk_15_2_24576 t h₁ h hp
  · exact chunk_15_2_25088 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_25600_26624 : ∀ t : ℕ, 25600 ≤ t → t < 26624 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 26112
  · exact chunk_15_2_25600 t h₁ h hp
  · exact chunk_15_2_26112 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_24576_26624 : ∀ t : ℕ, 24576 ≤ t → t < 26624 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 25600
  · exact band_15_2_24576_25600 t h₁ h hp
  · exact band_15_2_25600_26624 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_26624_27648 : ∀ t : ℕ, 26624 ≤ t → t < 27648 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 27136
  · exact chunk_15_2_26624 t h₁ h hp
  · exact chunk_15_2_27136 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_27648_28672 : ∀ t : ℕ, 27648 ≤ t → t < 28672 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 28160
  · exact chunk_15_2_27648 t h₁ h hp
  · exact chunk_15_2_28160 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_26624_28672 : ∀ t : ℕ, 26624 ≤ t → t < 28672 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 27648
  · exact band_15_2_26624_27648 t h₁ h hp
  · exact band_15_2_27648_28672 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_24576_28672 : ∀ t : ℕ, 24576 ≤ t → t < 28672 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 26624
  · exact band_15_2_24576_26624 t h₁ h hp
  · exact band_15_2_26624_28672 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_28672_29696 : ∀ t : ℕ, 28672 ≤ t → t < 29696 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 29184
  · exact chunk_15_2_28672 t h₁ h hp
  · exact chunk_15_2_29184 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_29696_30720 : ∀ t : ℕ, 29696 ≤ t → t < 30720 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 30208
  · exact chunk_15_2_29696 t h₁ h hp
  · exact chunk_15_2_30208 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_28672_30720 : ∀ t : ℕ, 28672 ≤ t → t < 30720 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 29696
  · exact band_15_2_28672_29696 t h₁ h hp
  · exact band_15_2_29696_30720 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_30720_31744 : ∀ t : ℕ, 30720 ≤ t → t < 31744 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 31232
  · exact chunk_15_2_30720 t h₁ h hp
  · exact chunk_15_2_31232 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_31744_32768 : ∀ t : ℕ, 31744 ≤ t → t < 32768 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 32256
  · exact chunk_15_2_31744 t h₁ h hp
  · exact chunk_15_2_32256 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_30720_32768 : ∀ t : ℕ, 30720 ≤ t → t < 32768 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 31744
  · exact band_15_2_30720_31744 t h₁ h hp
  · exact band_15_2_31744_32768 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_28672_32768 : ∀ t : ℕ, 28672 ≤ t → t < 32768 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 30720
  · exact band_15_2_28672_30720 t h₁ h hp
  · exact band_15_2_30720_32768 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_24576_32768 : ∀ t : ℕ, 24576 ≤ t → t < 32768 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 28672
  · exact band_15_2_24576_28672 t h₁ h hp
  · exact band_15_2_28672_32768 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_15_2_16384_32768 : ∀ t : ℕ, 16384 ≤ t → t < 32768 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 24576
  · exact band_15_2_16384_24576 t h₁ h hp
  · exact band_15_2_24576_32768 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_15_2 : ∀ t : ℕ, 16384 ≤ t → t < 32768 → (2*t+1).Prime → orderCertificate (2*t+1) := band_15_2_16384_32768


end PrimitiveRootSums.Witness

namespace PrimitiveRootSums.Witness

private theorem chunk_16_2_32768 : ∀ t : ℕ, 32768 ≤ t → t < 33280 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 32768 [632619525162974824615345104787907341612726305350288010463944387589,9735795303529956590141617008703534122698194284451874,589822776942633349625710650760126738012082391153830299654,16081018589312320064485213060112787619610434241589,503347298930790421942740967696320146557285556999331873036298,2248533830017531013041498813256874966716939611682822,1962936350179932996795180706682264768073734103358857292822,14631304288263493252874402597839756047791184418854,301889842363111680480100445525508215694804624071703576717318,14281185723173343876150595842606399833533130762,13039310807930415329061092670168300432263599655884953605,4622862249758156052892649956790178983438073264134,2682999139170826749324895244126195399668575478166337658,10738451242267667293257598356308360418513367229855176766,1151618361175104424420947285945386015534678969744943110,75579408462228002337408326946125583073919017726000133] (by decide +kernel)

private theorem chunk_16_2_33280 : ∀ t : ℕ, 33280 ≤ t → t < 33792 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 33280 [12726027689076641464827091452903594726393540575762446,2254374308036677168579147931688147339874684691855366,8984585640452034848365958417521446643284770239293474,3793329648275378585237822258320355195907302778476554,2248525266498026447849369500710155975011274504312838,3421315260553517705010527147655855755407673854818460606941209,14181946037156559822944731749256973767359525695324690437,4394773015450116408653197093832713325249361356806,3743650007756521568189015989053892124752533109365770,8234833119900436388642583074738830757223688871876613,608210103692046626268202756044537465781043668390012532742,9729952149383947106609279753406127554537194752341266,6524013968300181463581289661351029577624094370467682326,595567390354363399840450911379330228969076479933404965894,187822709242176227536931222357286298803394237725431822,978726438467349461033275959881924068609871717631963874756406289] (by decide +kernel)

private theorem chunk_16_2_33792 : ∀ t : ℕ, 33792 ≤ t → t < 34304 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 33792 [1155736130979902559683208968192735568112637080393746438,2683018498356788371968473744463111660475598637907390597,982904889836511690565261238036487323003279211465588873226,1151252974704958703119196285802374819593391074562814982,2158329344556171048113560103296726032565671749111063287855,1005416496018369152683037788682991472944060144773511656773646,1171453486387626831169438327041009407569249325779265542,1916745517090638257232327049291970717320193161857898506,2683739016523175406510682216757895373925417223120230405,1152366641449933736472083210548913621751014819311409158,8812976913847727120576816385429693283980099473898483717,21726011111129696439983887173394681886450064952399966,2250029585568863436570776486687368787100203965884422,23199155522162431068910574897043357768221936136071194,514773736743196329087615494243946498654708479161626107359269893,4429001871880381952925696276994531846408166717446] (by decide +kernel)

private theorem chunk_16_2_34304 : ∀ t : ℕ, 34304 ≤ t → t < 34816 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 34304 [16475452058763504216374341853481846248626515474128056343,983288016097020430623591519128877879287960403893262751754,589438531720281487233146194093905050561315491888680154118,5243141412678874268504716883524797654180201937147918,1005445230309782510438368952338902991955600528107378057418786,2353820465024003141021385799793284461989057158719494,1916745883108935920499482148062823743019799405620377610,12742109165528828360678046637545822826533082165680234,590586404971554206633914866078520634388003197177906084870,3729137464308401166904718175910580681274444930347443475542,8236294634081908008746011678014200231495804598097934,4393075560420290480851359821171585839508385642502,1080214180171198243230202868238641499949284138027148530119354373,1375224496588622511545834395024195063750580524204848846870,4403068892866009859675211873060990907572541220870,261613088778277164651562926790498773432245050943546] (by decide +kernel)

private theorem chunk_16_2_34816 : ∀ t : ℕ, 34816 ≤ t → t < 35328 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 34816 [7326091684599888879254858388198035321098430584842,4391656486430899052085531369191033089874347513862,4981734770447394338695173979552086829329682384482235399,6517222735238324170244877143489369595421809674126627845,1191658379720732662694036279396430764352146203038722054,1916744418039876595750194244088143175394009910216768522,1407542942817691747312150314299642249678285236486339449341965,589628596537154127817216094721543693337465212479742371846,1964468854489097524943553083914853958564041306496189917198,16479203106098608608326964700019822692962033974909050,4460197883845097167293392727880365627237715695622,5240244847594393565844992175769456059309062875002942,6082284550361768260586397511585224539665976024266413447214,2324587577783364124573307932581031208453782573717510,54627284593462036615663776943416220745115059183692278,982138648462645915295276949737902775453945659586324207626] (by decide +kernel)

private theorem chunk_16_2_35328 : ∀ t : ℕ, 35328 ≤ t → t < 35840 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 35328 [1151253705459255385408773781929462978559924213769051142,8784717925041128751816244124893614842062076860810,5248260233706034179021787936103599578501210253039758,1155734669475135989807979292400375415319111805725321222,3743645741345205779504144701449190651321820494445578,1133243329586716881904411725801760055957805442820854892563798021,4394502618997011937476848766916162340244393342982,3336052356976603888338924809215758744932361650984659749286,14226989989062326180816690775205216561785965856696337,2252916910433363536109722140557779788358866150897670,2947564735910958573247027659020109864833630135315268339786,1105947533032553595337738691193142764876507898687020910778373,589628598732968789976269989867495353495003998982118696966,22230541165990915639758596991262018714124026725670070286,7334630083748184245713432034661684731429174384650,1151257740284650071109275861639326497671800428374923270] (by decide +kernel)

private theorem chunk_16_2_35840 : ∀ t : ℕ, 35840 ≤ t → t < 36352 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 35840 [1373691627814811953841119696562201607760662146389125380290,19029657963024515485742747130196963991626228701210,2249254603307343731426781137040584168239544435484678,1916748096056483459427446872183756390230694223165807626,720661986722751710729307205973258744102737021563096785275066382,590969528857305380027123008201798809007085222516720953350,8233398735967879852795592573086639108184476416673830,5265061851383469229190446692376795032715342726043682,590589400136301472083080157833790404733601372253859121158,4981793961266486063745476718390125322091008761597786134,3835361751855950957837283368816706912074091522095585342,4394644786189163996746951868113622309294649137158,44151240856861788385608874101956777874830204052973674,1927219052371607443693019473975429295100057971698178058,4391659273908407578045985968279306297501955405830,4512242522180556517084173134290382601027023106590744513541] (by decide +kernel)

private theorem chunk_16_2_36352 : ∀ t : ℕ, 36352 ≤ t → t < 36864 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 36352 [514773638471918673503616648115289803499430423021876565947455493,4411632389710558885844596366700650187802523215878,1916750269399301665299264307848955317045006400504227850,3418177092434104730218691596417368962502365233547048077236762,4393075380751117674916654162873653113097558431750,1373695559255463304163399050419976448491658726204032170190,9868791954617747000113754091382862706911629160750093,9062517060966207659830169395255631571388246022,95034882596697813061187455407021920704608190941177890,13928660971301107471056644831195066053042855930632002869262,590590894717428967612607455062068063712924810196070456326,9737258958594566654588502379652571704518839430555674,3758253604755899359394377101737378069477523425597450,1151244936446989539969649188581101754930846400758929414,7280478083887788166970379558441557364382572719714090162,3835363942680452138089172822846344491494500106391001110] (by decide +kernel)

private theorem chunk_16_2_36864 : ∀ t : ℕ, 36864 ≤ t → t < 37376 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 36864 [1151994322837384518950695082094529737484358753745643526,1916745517023736021628285025892004534373604859742017546,37859728213395010468774870078973281900332647989832882067461,1160223671758379927081106213872395933422344681356802054,5367852178892644284155000319359071893627287359769852386,14179700439889040950213098522212254053102980440817420301,591736152232949504529109489902116636687491428103168759814,4215505282481399141672308070345895722943704545206794254,50274927719123077991299957138168191905329867258861594,1151244221037787432913247231171104456710648170782174214,2682996575475416480525861707870033151375005383019997206,7540154029248007572320716637377806844570804164618,589439281835995461008700270956809225847436189346699433990,3336052354791851451751031174647074606014667459960516914522,19020949522024676200523286456332933752480426104846,301791768447003831636992913674571628560477406279702735235078] (by decide +kernel)

private theorem chunk_16_2_37376 : ∀ t : ℕ, 37376 ≤ t → t < 37888 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 37376 [1916829190843135326672683963069101919532697716275567626,2683739019390856393025137382743746319507781493483116590,614723209744476144840547775663900429912336665210366475270,156385008514767651242427321865773741107779138455850,60308355500659794522946302066893791434034694342669,2249991049879112030777454044089610632535974215687174,203153033036147307787822855373484424222317580982330,14322895450109784600017639854736261920352207759376630421818,2249254739899570244763129575044679922962203821488134,11512051830310636888066130429184406918236523845468039310,1989326985986942499133399046447487175396444246161496074,1151247132266174034187074867044836183696321984944179206,1375224310248232091496491489462713488608607715746745701390,8280139670690332934546878501227412395031070607677702,301791764522141362643896840380634537505409084857365897947142,1916745517185416424315035892760592032682493846900193290] (by decide +kernel)

private theorem chunk_16_2_37888 : ∀ t : ℕ, 37888 ≤ t → t < 38400 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 37888 [264538937036737036454933789069475696000853376768022,4485846471250403346576017176465595779563535878150,12726029806928080611542482687962611445431432072157210,2110578720307442835284706981892578458585503877464206661916686,1152366645731684989035791446006142404889663328458191878,2411682728064175293166544902301847358805348478342089827429391,5246062279931701921449549425237857680922226249963525,589437035325293242897389220481607530365969659042722788358,8233376617940019875733818463404115708476431158749230,989034871999976636392765177685259333824795399503923386378,1151247863016992699708630070546408559509349945314399238,1908926061182327102446396037960438690267406122713620334783510,3835356636600209645891326981246655662663586615434156114,1151618371165836927537494399721584498945454657635362822,7311799785675102195059084426752077481362648480778,89158740339242654529062051498490838082880586913818] (by decide +kernel)

private theorem chunk_16_2_38400 : ∀ t : ℕ, 38400 ≤ t → t < 38912 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 38400 [1205869290894444499893106556779238836710770412376737798,8435435011565479154969639316736956066676137378936061443086,14961783215190192422077521538043299481617180430514001958,1154237729277959641317786754331885078305989056162457606,19989909643501676622501669831433879333919275534,59197395214325935441711668635117217066980244547705298,1151618366187196233243194693588907884717367939757519878,2550651571595711662670906416093447054251935058946070423686,502854985206150195528026159586745604501181693590399729276938,1151251157818379104077513359457544542481262996636062726,3335285919393110578017569505101767877482806991527497182294,1375415684386101104158765253000446489470451188965268527462,1153489802960187215201830181247443472563851281377011718,1916745517110151409268696982157860637059298309978490890,289737432604533760765479187286888060168160941166095257547136047109,4394502618946475312152729289412808779289726064646] (by decide +kernel)

private theorem chunk_16_2_38912 : ∀ t : ℕ, 38912 ≤ t → t < 39424 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 38912 [27202935458056343014089598918665794587685922234196584894,17227483380996653398944150034444117733340534092601366,1217095451770663833458494413271815757997625969412683782,11504568941905201908624715691271051364701703186168174714,19016658022418173287394669596796723682615536654562,301889842549457607581468539709615833580238730052167345960966,42387914282664050492876458644025155332986380494862,1919736113322921021582683177754699388424475187348510730,2248717944999831599362042797044670672651451228284934,5240217702012324578603955190510175046825820182034458,3730286270542391067891599824631466480529388859879425315845,1182673071222878376548536209967135136866699410565769222,1916753202778694928995282225204496693421810604650375178,166872066843043110924460657697354009783408284225509390,4393075380751123049755199163622763859965747681286,3716340959324403974193149927143836834319442244864366020668421] (by decide +kernel)

private theorem chunk_16_2_39424 : ∀ t : ℕ, 39424 ≤ t → t < 39936 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 39424 [10257633698684381631274189495986050561963034941498,4608592560437535954226894351463314296522888190982,5752472646788094904368621722929250480993445806976544775,1963732528809543869751823254487489688131803300469710788613,301988496108074117126353858761250105817803067368322394764294,17981589993045196584519057088124449329863793376766034,1929463867503199471586934178026937859991860642777667594,4391742901704233639765760248874415049358916466694,1408131038360397968891984628210303187097262936330694981332006,75621750613955040837087502552283480243845610498693125,4403082830629734486882111971523548431888066553862,3743644309916123348807095862092199289498970619919370,12724566151191071702834345019864403428215428234614990,1153489072228880680287026085641157325381309386672053254,19990372220161152194834431408880791503102818338,1106535819759582300441643259224472577148975426616266377404421] (by decide +kernel)

private theorem chunk_16_2_39936 : ∀ t : ℕ, 39936 ≤ t → t < 40448 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 39936 [2294010223214826986484811418853662702807999985006598,617416024859078655220282535844401688392840944815949645834891271,17215760681995717157737583120980021057625273346824206,1156485150571824966165802549459503539574915507677043718,5755465921313727688989463673394858526145852493667510726,982713702047777079744157310276501815468206396076556556298,1151244936489168213603968175935897720916332171496532998,23199149933038158376438819354912068325655091594946654,3835362481178816168315801529951701708423607706473994245,2249995331618110084613881672487950270861887307524102,3743643587936984417359368318457671754291220375029770,2551030952027540127358432206909494851077819199002974885926,591735776627738319682379834842695056457794085428059453446,24849819341089133365401085328922191978025661323286,1407567079622643072069442181425034372085730425092137525712970,4417397121488567480914440082753711473022619113478] (by decide +kernel)

private theorem chunk_16_2_40448 : ∀ t : ℕ, 40448 ≤ t → t < 40960 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 40448 [14219689500033879037355534681476368155248779302307854,3835363226202809416109056895521619589100852350012107791,301791777426472926217409004428183319460572067034521348891654,5240251971288684591943520343538454584710126351952038,1920484401800254409293148143397065536855736326649026570,2248568083926773892900305003941956273892504186686470,1207263782825465486059665678861856591606550190663006180871173,95037799866026754448544250400169687981452775569496078,2274841589802821308599409013515470119349005399894022,7311803882705373425926171659225112382394792531978,1374074377558104508894850240800420555995908716000812472454,1163216827109185636541026025902592779275970116641257478,3316762285894088970336325062083856417099277065007729095493639,254097486692895698423682574063752467942515677210,1151997976591483971292542316659105583632026165466635270,8814470635246302725292583322622078095339161867060918490] (by decide +kernel)

private theorem chunk_16_2_40960 : ∀ t : ℕ, 40960 ≤ t → t < 41472 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 40960 [2171738305663222184843608849588961115965193411440820623394,590972152982787333902082061267725906803126197346382133254,117483544876273398628122642418436934549822075283983385,1920111718884466378421275254783373830716008912956430346,301793773580483089099684228358404962918603887403153983859718,9729950726317711917286439450621512429287935473375246,11885446861268850438751382024366313536765266939767428101,4582907677131204801257747847348048799600669108230,981373704717580788002638385107361280989193928227684366346,4319915239584829786895689192119846454879912886125420632101,590011720422365029608794257978874523379688592962899422214,16080840180628374222886340390412032893078703478890,31801902586095064752696563311866368709274848022167033870,302086003101120801556676586969835445348325591131435716058118,97925001789657425830380072806319601776216571406358,1377139741913103140315488719051940240559390692075937732613] (by decide +kernel)

private theorem chunk_16_2_41472 : ∀ t : ℕ, 41472 ≤ t → t < 41984 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 41472 [2248523846913534538996234393434128061848616400082950,2918166326073009428447514916673072815756501269810529142056994,14436953358291265413120214831504254814549710858,8577486742417344379670513934686776415376959494,2725517819039557304177011226961115623457272201214373313354679321,39498053283870362624832708578319617766752107272667666437,2289446604291909077180977459877931926039771338516486,502463048722645410316338919910517677781614603809816827673610,35173231374449986572442520744348161944309308861716485,2249254594944572244367566567293815707948622803052550,174353518724375395456230874022972717380447216315939854,141784217232027041643959298413905971450686925183022,4411916713332102476217093695972855365041432572934,10234808559300053485688523837462284625758776211854,3835393172713891767107107568685780409521616733093239821,2252985415535767958572048737604355055956602901263366] (by decide +kernel)

private theorem chunk_16_2_41984 : ∀ t : ℕ, 41984 ≤ t → t < 42496 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 41984 [6514255158981983166598535538602373557518573950858176774,1918239549941768742546983335444410207735579675841271818,1151249320951901532678403799640447400302575304747055110,1081118080808290577289093235396762595953517684404069753733271577,2715167147734374373029840902787092160175617767056087062,589437035325290441692954789613751590229607686159234770950,3743643587942428935122382461714883416876778258454538,4512625244335867066856252154245395215641080303706634721338,1151992494594069435022781688330643425156906425962752006,14219702306236956861238740471579297111436747753962614,169869606704004278915404936734658260885715063930886566,1151618486772914327901411667588791173908663903417546758,8233374481818142068160318116265560249332921050241226,43296743033430728671944745347272046418055829435490244882,2363996046963003752249058869988090736304286211251206,4715298345957790935700796744553551029206916800501650565134] (by decide +kernel)

private theorem chunk_16_2_42496 : ∀ t : ℕ, 42496 ≤ t → t < 43008 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 42496 [7331775588716346985489280315003953310250332854282,1151247128700492242226226920100245105454706876672399366,5240217725706843756459817430997972405921591123261486,1963705594748414575461304357776127276703247634180744419362,2261693782663817394920843386637959582526756923385862,3743650014741838660313968707173929957676528204539914,5369350215217111347608610297771454735185901992634488846,1221583356497632611371564341375186938378557449710873606,30682082439590553931760759374642368697050177649199178,1373691626904408594560752969345242160983185320199169513477,589628597267900765772846844338354633375034109569434393606,73177794750475913372812925571578634888459191285421452374,27782810563393247011000115714764201934613158828310,1152048031608203728252077606451017851874701679107513350,17212843388407354028497277820908774731660643442632730,1926100952602615276765532958382905949042454989574772746] (by decide +kernel)

private theorem chunk_16_2_43008 : ∀ t : ℕ, 43008 ≤ t → t < 43520 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 43008 [4391664849199754912333985966577842516163570972678,3729137461018237377969472451065275928427117620427897196549,4219227712742959388636878860349822884845515406365956650,1254508798987343065112893421362942057455024810886178822,981404196023206824048634989511961061410796901614766561290,8437334452302843719890888765773250811921775975443994646,4428756563714969780546055039235414837252577179654,5240386107483469255452632989595734492341789057366023,25699186031443097417339390082771262501515940619847197535247,2298219176660616862174052318679955576546579541144582,22466938221146034639078425679017799747475847084406822,1963704093788018126617552829916381001606258620177624078350,4391648220170749584976263989592998853023797553158,16080859778170442157805556032721615802506834618373,505012739675978205352480747488455905972791378344247882160138,4391650911138472760795568872520247720757872846854] (by decide +kernel)

private theorem chunk_16_2_43520 : ∀ t : ℕ, 43520 ≤ t → t < 44032 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 43520 [2302861095741981654846348518376982525951919179794868246,25707089993752940313373647484826004490551842143749543941,589820345734653381675482917797835629900558440784741804038,7312056154410340627850951444342914008930572089354,15736892070054465033276871214881944264206405890957383685,1156482227564364834578994900313701159628266097952700422,66599903861204069466980669695828921461262875156810757,2912869923830436294407022402168934584682280495478174827690001,1178933815801016356836657258298938712641795111950228486,1307893575260007093873594161550659454770240151413230724459534,1005422819807524617894740213495209683237262669368642008781829,1151620554854810837069483330027641370066683572456020998,10234850490254409119225782557620806183067495444487,1922365354413417457687316471514675797697419948584867850,1151259189654680029467002235251385586056717682203442182,31800406801253839069273669546433530358936602657135528965] (by decide +kernel)

private theorem chunk_16_2_44032 : ∀ t : ℕ, 44032 ≤ t → t < 44544 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 44032 [19009516207368652512975889138627614597034266335246,8594593417078646327670365979879389849844721670,3743648630685505558923034520960776308132870894045194,10237652198614479577250314272534298160139777087493,1151618352611679522998917785571697231093912796327328774,92333983522092702181642593194609564119861970177139992602,23395625772557149924594651952930822894883946196885313558,2250003895113790902278243798586765934100202365421574,102517950789346786478330077776559500185396018772204086,20991549799856440168917353560557848074360637445702838916101,4437328412485850229018023879283231135275759450118,21191790369211897941614339754976646460889508150408757203978263,1919736112961931444584816815176011795650398056292030474,1151254817995012191696202625645984944726257775109231622,16080806740399603079514171353725260655266029983758,1963707835961175423795287004061669350683616642544412137726] (by decide +kernel)

private theorem chunk_16_2_44544 : ∀ t : ℕ, 44544 ≤ t → t < 45056 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 44544 [1238827614314756280535446128322600882716032135862429702,7311841516570037730153108957514898228346653521930,54628741103707619659795632865328624264447293232519194,4443029040469237528349901144803692861754676631558,5689200755275038924187932483290290627356074740048166533214,6515726157882969813839610016377208523399492846351292430,1154240652994852716926320626894039134260491138453497862,2355255217414247829134649562244110145905294211937800075298,1377142735036393497505090293061812364840624431609798465541,4417341369960671608797286034585065606802389890054,2550649138567106171249277339465191756765438328928584345722,3755330607072037629827945790323599081082698810267658,1151259551463712314005056586521618378061615502839662598,3516256424299779037174343754179643633456952693840461110986777,5335438683175846298916994600887551295956098035185688225257530,589628599460151137199417893627347546977235069788474058758] (by decide +kernel)

private theorem chunk_16_2_45056 : ∀ t : ℕ, 45056 ≤ t → t < 45568 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 45056 [3743641441484133976065690040878592520676726677116938,720661986722658174623820959921250464231723104684917910620084286,1153489072213593154670723336389067086679058352791628806,33618850096532811226486763644287668615855558649870,2163692704256362054321939927490719538149750965495128922117,4408825272741632647823089490232920476117364669446,703331838153601638057558306772265784595196054276884464150533,4991095688089880114666325658087114088966093925699819542,594039768556079138177797990347120123333792358893229208582,112993880348706866636853376268955795498219757769861298,3746561592354139789861405012953935491945320247465994,1151246397948626892140241312271796180843875081547428870,39036302042333212875845730251112411574175100737119735262234,5246062271568239268906159108887535517686863131318277,4411632378820288636715821759449902275294470875142,1916745517223048931945296483458692703019341279447249930] (by decide +kernel)

private theorem chunk_16_2_45568 : ∀ t : ℕ, 45568 ≤ t → t < 46080 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 45568 [1132439860569823762304621160659091509417234014665476259424770053,4394502618925219372242355923171752854004919891974,103827714693603245674453244979471916790434144322003884054,22605433490063281062357635400608898039113892771079926797,2324531915160094434169974947489489015326792675768326,27202920845894465090466481368904473716802153434505029637,7490950909542604333357582502407657404343745729533990,1191660945912431907691245278943655782632666816375188486,14952683914562586209918220604466862158342891922952038414,7334646807950168514104637432271730394769381136394,1151290242997746795301657511238671072028660664681662470,10234800231909882097300994822354356561359948232762,1963716814696134162184243622867285138922384214847173695634,4403091193409274773170590329339724303960706656262,3743687113410300566769207320242950677519746996434954,30797988762181923838509501185363097212049937314078176319502] (by decide +kernel)

private theorem chunk_16_2_46080 : ∀ t : ℕ, 46080 ≤ t → t < 46592 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 46080 [1152366641449939855928185104101781927752220809273354246,4981736961986219013782906624466816335170709402460101643,5252656156610207676342578512678293873807999727835218,590586779119365342045096354865383694184502322518866040838,1206675320250740679030608116310605898552244301696011900823557,8252371147953353108852151708434081693516083096459310,2249991049907699737298010799033775102755876002348038,1205890669438029782979945769810621983256891894171159196870730,989801119770406793254049864889379297694648916629072648202,1151255901276012310668924304662805598989306867272923142,33682501773473691803626436617442569818044065954945058,3835385865205009379409067399101852340439200706329581573,1151618356893360140693280540161382140814194459799463942,7311803882721324161860735034300225305677461161994,4982482328538018940640475298489755082202089913842671621,589628596537198730668077689236084106116982747163052259334] (by decide +kernel)

private theorem chunk_16_2_46592 : ∀ t : ℕ, 46592 ≤ t → t < 47104 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 46592 [2682997676241941756958060374589354990919325140581890059,2310268157246651142300537832223321677817793629176598151307269,1151618401138039820187831724876364150224325167798033414,8043113718423879488804031236519284825438564998841630731286,1005416496018550417498348177007615117683907571754403861895182,1151995421468265655606143293487644593428764859262064646,159308310078230035646811206026736895473483849410834,7326066594861769991497874815556738230546841212938,1151244936448035222698595426064080182236787169695933446,6514230314168467592843613839278769082561456889509448709,1963784908980421025937067767099789095384853701122648446981,2250008176847357064620050115458206720675072014559238,502463336814670255683669997466806836251678354649459590203402,19475247208821172521907034071399566452404917876300074,2261677353987025648658578241585985220674078971541510,20982052547847571648387686124934909392000353991408702] (by decide +kernel)

private theorem chunk_16_2_47104 : ∀ t : ℕ, 47104 ≤ t → t < 47616 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 47104 [45459270456746327175036936997354744404613201401882,590013220291274656506845080285371808416380892295087581190,2355255210833853000531229086476291428688892424856717503502,1963723549296387030283820428899878987674898702212454684806,4400247848428241571702127598049614458614085347334,703330592395273596218064224231624910637303692184605047140373,3750958942534143091360667081842427067881400485025802,4391715025767415968375067823968957205964982167558,2550648208500967483280164351788840751152668829167723753477,1963704093785876554435770723770368038758942637873516517390,2248523856683680624777575008532548632174819715065862,7311822002030273730569511016170237252756060526602,2683739016523232573948324934416727833713457541318449186,600164502102500707040227433813971559283970884725872035846,11573989055466005243092471971265311196003869262931520157737,4319917484445212024615279964754804565866521816626249078822] (by decide +kernel)

private theorem chunk_16_2_47616 : ∀ t : ℕ, 47616 ≤ t → t < 48128 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 47616 [589820345734656514989203677606190352441287425208760679430,4215520614552100621347995722354611617633837174348605754,27691807272974976973271567344820789988788954447485022,301889844426021265286965693140264613311921526568196266539014,3727605153460698921841724551491196538870478965324495464470,7340339085408058096671691591891045374866143320074,4391681575000542151754274101734941067902013429766,25670424573208018697740822978606111535572196782743173134,29235808228042295517552737782367712502698835675662651496459,4437336775254646342363845615592416627966885242886,1916746611721670979672896211872677124671281308186458122,3335668668950880798024206167137171762519892058115834648970,2249254594944566939138251359333686508825306611095558,141770326652636599816913500884962239657784052332578,32181537448264155064766452732538611527372418750355470,1160261670798848946670562578428997809990617451158576134] (by decide +kernel)

private theorem chunk_16_2_48128 : ∀ t : ℕ, 48128 ≤ t → t < 48640 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 48128 [45647825082931252830718124180681281017378538129991685,5260677292129743754524662875184281893131112953157637,1151244209619719470450094514917915384488975192010344454,39462886634323227243801877098102850554554355917616327687,7691442080707461798393782544396392624449459853322,4391740114127086482368231953257784482554816092166,3339500469752013341171303760029886261578360700146944068615,4222599397378159126661293342502728132342645254728456218,301889842740179102905348316147070856837225400048329155422214,3743641451239348247210849400888880547598291385554954,2749107310199368373280132663027777477292609987517753595926,1154237361051166820740302038209686968684770256660490246,24850078587252206506305426729504548471087900416014,14951947309170955445437357276995131617849526059773466782,1164715597047674551039326028393941280559540880311065606,5240364711312239858373984277311688186336248728664446] (by decide +kernel)

private theorem chunk_16_2_48640 : ∀ t : ℕ, 48640 ≤ t → t < 49152 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 48640 [119155644991709181436676382789301006882045034456476029957,1245589982391384968701877573312992432959002604231333894,4215488828324662726965353924476319326973599862700910650,1918239535285376739749980966958939126134933783383644170,589438529894116114258283817443043073849315364892348299270,95034878315652994366382753885895639869314785834183702,5295753327254517358678482543689213740804326863935690,2250723235607951856728361017090158632377924076972038,3743643587942431594858714755112859916074347839645706,4624557582205924691974380887642064818434104515414429564672005,589820157201656011690822359257795635502346861367848363014,17270134448242177795230989463456315879741042354820247557,37155837959865554742468664893928680505745610894,2337735383593900987851012668055803651307861586229254,11877965439027302009576674831898489031243791659038681093,147420213655788146349555128354582150889192932988950562] (by decide +kernel)

private theorem chunk_16_2_49152 : ∀ t : ℕ, 49152 ≤ t → t < 49664 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 49152 [1156495381079451634174387009780575606711011386515818502,50413550432832037759375266424128257971020973263732940482574,508157419310050388142603494161716400360833309221409589827594,1151293166001021457107513570894978317841957083468285958,10234800215576510093791547290344190127535740170245,11115457646664547588597619982297215421869502129752773637,2252918334892771890450605966892656573832759137544198,3743643587966929265519110462191110308884034145609738,16083658438666892558016283619251485726742585284622,302086000856251429335472836757498823242138337415222440012806,69346559555623647159421107159480126428996380824165173273,10454593553606731854557294776274379844047719110678,303067564624322593266154738023425773645785284708014971970566,14219710172837593569044524598310285343284666483890197,6516849321901380050531975528000236343328775132613187610,8583029261230182541675211845127796580943996934] (by decide +kernel)

private theorem chunk_16_2_49664 : ∀ t : ℕ, 49664 ≤ t → t < 50176 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 49664 [6481499458989059305958497063446548749259297351019318487074,3749484784494340645926857923542461154830084120516618,4391907369710727396265121998787049471794556712966,565793089519077821910135792593026140711989702247142939355005963,49238125228911347614788470202438026400659755083936559011946,1151618476782166256215643146918834440877565284901201926,3743643588018652185311375317567768407843791756606474,8437334452302867592826325149475590989550016844740434146,2451672566872674246093588004869484075869857235621894,5240227682989625412991465349819765585504315632528391,13147088245459501015920612283827521332625579243132991576069,4528675052404184001938698984217598825624581060614,27688889271263087695874226200805687160351050931645502,23202071400356485498490237404978311715603185768863758,1155740884425568127508339724186464387883214489589614598,12723113215833617267824663574085251350130822971706455] (by decide +kernel)

private theorem chunk_16_2_50176 : ∀ t : ℕ, 50176 ≤ t → t < 50688 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 50176 [503149415444258802090217944663726727191026507264607218833418,2248525266498706334339442915221677070425063632095238,5689199110719072675010922887877101256327345566026019384327,4994454949248224024615399524957420706621325013821691909,8583116373407679469360733800994109981672351750,3743644298765750745647565355194580684457840279197706,13039310807930392316802024761545262198038964036900493574,1153489072211111154692830304076076984175773654887446534,32212231129098229552424249046895824133827855818725402,4221099166111889255934200366379625506641611986666788869,1151618375447592240516288200385564326231467709301791750,1375607442911388805764878013725142257806790304758713302030,7490945200550480341149660451395776582616705707022358,2345000074288524826903873457750631991561895589017606,2682995845080778515125147767628872702842135331907577894,984054261492160059819915635302218367266793190965891831818] (by decide +kernel)

private theorem chunk_16_2_50688 : ∀ t : ℕ, 50688 ≤ t → t < 51200 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 50688 [589438155749161562885017787542481057767780710594528709638,8816715433257535131348982920994509320845846183082928250,35174692800935276181348934503635966088341283389052942,589437087939349384930866577006407298114788206373326825478,7311874982633674171172444471071889070288917309450,2683739016523167239733876114231742879623888705643616282,2266061858898304576907931582032525168039096080443398,53255349425835550679259883212756873845712240043299600406,201360582480777484167266862304540440703649953470224389,1152020993822685691148085145552383574012869809586329606,1816971425733536004416915273167403478051197841406809988762000956423,8815970431390218801139106681413317493791577067298494526,1151618364768311339917354546497988107467940708990597126,9729952160558820705435087094366571524071918678321238,7351757064222115656174746945617416073395260364810,2248532402758965879003694346292355770180962200168454] (by decide +kernel)

private theorem chunk_16_2_51200 : ∀ t : ℕ, 51200 ≤ t → t < 51712 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 51200 [59117014059884526484165649283711199275970752522759182,6514978599797229552872351281657998849540182245369714726,154517382762998764836645739720138198543797324795293670170437638,981373704723658437967536460041982221629338058815206078474,44152697363143762335228707196860671563483688534546934,4497264452792061410218200519709394389034418132998,27772828190937272586900648225280611070745939830830,5369351676744533899946232064817168193842576855701395470,2252909778376470506042242993710447174474514347272198,124966569022162936684408112575365067221550413631204410,361110531078588793962348044954432753987098918146077161941899269,4485849258859514280925355987625551775556478109702,5366355674164542593066074388773626152926705550093211685,7321790428800267540826200621868724921431786264586,2248649437052063780053290532714749081482372335048710,2161777646596577734467437714763163013273091835554263226394] (by decide +kernel)

private theorem chunk_16_2_51712 : ∀ t : ℕ, 51712 ≤ t → t < 52224 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 51712 [91567732829015745049863607892990017036860690810678548598,4408783458621093272644352447353396920935814014982,1916744528650875543542423123864075720698985765341816842,76243525005917812047407871944713208434876478519862368261,631963784576004167315376606488928016393911624823786724358,16080831817848915685010030026370893201481196931086,92333980599450073745122218786285433323265759448497397765,2276362305499288396376324145756226164841388030707718,703334140733811449093620490124203287763983281552898180266006,7284975852723945952493988642067091553267566571554870277,589628600930216606085470905643911111574256787649648941062,11877966532669455114704787076119394961428611936418801866,982138642066075958542930302326589422137359755646911649802,2248528842977357273944561759152295292307608967399430,3336818602563347863292854875733495285075259450603576260649,10257633355695706512180323160817888214450182297694] (by decide +kernel)

private theorem chunk_16_2_52224 : ∀ t : ℕ, 52224 ≤ t → t < 52736 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 52224 [590969903000833197861098161412308044024812386012632197126,1916748081784006544018061917698218202812286372038088714,9971326570856539757565626581329279112335696782532024325,1151992494534833422865393635226772300306810641487173638,1305932742441829656084295579158082845345637294679396739189765,8639641917310135270046506789452190819713936951156969314338,1151618386865573113566828634358698310497613103237183494,13430664411728148617096530495479230226304249129370433574,1005417837700498347454881607202772361002411173937979038111830,2252914053159225036313410574858238195401996807183366,53130706916677301018266000017492083628465887845033998,1920111718885866979978811844784133051224510813029013514,589440400616211896792511297945855136357901168145815853062,2682991460934006566341435065610787733993728591293069566,1963742256516630538975103495531552871645449736017525348374,4393076083093907448196098612232731098139800381446] (by decide +kernel)

private theorem chunk_16_2_52736 : ∀ t : ℕ, 52736 ≤ t → t < 53248 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 52736 [981373704717580090763064822833248395999431011811127744522,19006661728319452643888585173912105732479775676430,2258754350724632617223295968914223984550743100107782,3925680038247279186898779847520051585153359602776714266649,5246062364943081863957897448201055850105929998538798,8984431785928933208368028232403896724265338886,1105065391315648118686373092380553538150439540377975068306458,2944547633848375580942756455717106285002037478606849972370,2249995331638549252904869377952348811989244514048006,21702575707459119829202011786339002023148278576588822,3750946096569266112555451511067121880822440570918922,1151257359211958324825933264536268668135461506771859462,5493806076327091761054809069595838901098873606830677826571,1005417454202408767422861229808035437876860378097660151732229,1151618371165836923547214268804704849675158547289090054,3743643587945151194048846705872477205529686607992842] (by decide +kernel)

private theorem chunk_16_2_53248 : ∀ t : ℕ, 53248 ≤ t → t < 53760 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 53248 [17214299181065496336335853597343834191050512034437682,2249254594944580224925301598578805489853558757124102,5240290481888052628849096449097769023509864754711557,1184162982895837569156081221874941225310986461132089936762116122,1155742707734827998260878673043184612362042862146173958,3335287604509673586889987949641556493703001350760887757898,171363261378057438737537753616121069744780675953727502,2254414090537388207442849737133959111815738521839622,27812784180886772601542001641549318282167954974946,1971368042448751110753081835249208442932068857617061898,2248525266498026455637820997602630452234371094648838,4981734780098730825037792830662950708270484468464187438,8264850994074016361233976567187661445910001170258054,1152017340060576670160279326967591334292744125090375686,14281218119118057071843871495066665411322222602,59118474125213136438086129743325317068975855859931158] (by decide +kernel)

private theorem chunk_16_2_53760 : ∀ t : ℕ, 53760 ≤ t → t < 54272 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 53760 [4639989222402976192452616021859595289539643455494,19935539283178349511584688498116025436230719053192256030,7293198260890615577422146225351144289354970672901658790,2279219655504622423667995019266900197931577251994630,19565884604198228526157120616837842073529101123519014926,3835362481180209965037308415100212922422949670592451589,1189422282223620829057068710487096030546655760984635398,703330592365678188933923684269639863302140859148690019856391,7334630113698362418752712092853134327236645623818,589443019626610600129930870642761811549490676066323302406,1080214178159704400725799218683599784621761049339441834774009878,1963704093785877258138379211563646530107069876383699179534,2248523904064597395092435358668330490937853660375046,3743645751101781860963884298764291566381803203746826,5241677818221287256816599074574469134358071599962474,2472133589783083306299187856181184239398514556463110] (by decide +kernel)

private theorem chunk_16_2_54272 : ∀ t : ℕ, 54272 ≤ t → t < 54784 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 54272 [50137637907665699423238987418167212702510800273819686,202795777218956405935217147223911956182561409401363058,2249993909946294880089640186498849390817204117043206,2552564012808616389679390891971596445055012536890413819911,3835371250197054656180332506211799103555257009035023365,591162593040197379234028357483843899750542149951510558726,2470215586634076597118134461701122164684508722288686585813674178,14738013179116928255623565004723632881853798410,1151251156391046340868741134367155537834229825972229126,8043112221480827509456531971737192794938858959628945909774,80088099617646446938306686686060774677935770761697306,1153491632692077716376907980331749436606497022084655110,1916745517031416875874507224766185193937971954652821514,2158712105806829149026637895075174439910589640871727077381,2254369845797615644432312542098204978297479216785414,4516457075827836709101766138590332331994605228975750929437] (by decide +kernel)

private theorem chunk_16_2_54784 : ∀ t : ℕ, 54784 ≤ t → t < 55296 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 54784 [14178203862212414105644322723910057615907989673166772238,2412222013404031997671597335415131421465362975212550,19003843512482863956294004279324500019096460482886,5246795877583958344669735955678985558419316527863846,301791762086550876288055164704145669732906922493438851030022,8435432204390491064484462682881410077094848260561706167301,7323212148891682227009454599774957660622209161226,301792527305787452419433862669369791401552974040089474642950,8233373046903211710707301079093179420317133304777735,279422275723224335631346282168819203989481264781358,4428848554113498483190930641457079113054662174726,1916744420895068879446317832070334996607905228008744970,39662964441963027859678328836704894964951534862866437,1151618352611626550604829770092348184915769789975123974,6477285098443216961792288558475997636196358696506654582798,2553716560669841503256384942972080308195527676657116649686] (by decide +kernel)

private theorem chunk_16_2_55296 : ∀ t : ℕ, 55296 ≤ t → t < 55808 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 55296 [590971777200595887891571033421883991059305543445221775366,10234850398089658700235660794374253749156446222418,104046495959099648324134241296641071266345005576362510,2390479322012524825402026331014120380874915093460998,75476532575786897935097791967233106322987228683856521242,502854987638545284847309834446285451664736355061820281591818,4391690016373261963943567614154185556880573655046,4988469736450263037449055215706226962936685005198330885,2686732171888917800165081240186274096452559037429455122,589437035325290446127913972335041995467567364971576698886,3743644307128530205503956127748520833390562194581514,14221143827104713029058955646787784025186569677707298,8583012927650831958590479785238326372351379462,1902966460266457765175117132610344928958436523809772839813794823,8473057895850471892990068840450645149432990089091077,2249254912730205970904722519301735350437580579551238] (by decide +kernel)

private theorem chunk_16_2_55808 : ∀ t : ℕ, 55808 ≤ t → t < 56320 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 55808 [11111717673597390382707290248681785986131094023381724206,191483836388795120309124901900732229113715980507158,303559400005503915622044879337361849333505524251332221875206,3337584852154241859960276361951961942652302411406893918222,7554426228430231951269294836660447428563945134090,4391656486452162800767945540393278532191927691270,5240217750795186200877439137896453137918915453663294,6083050049658714978443704705642276284824448175241065141253,2276300933842382269864918567703906127381871876646918,981373704751834035388007859024985514919630747184247381002,6514977871544429527784491365926971797801530207506536462,609359475401753046721092077927250245606859529624688305158,33619138587914183100886346977619658152514569975830,5251178955256423784899962817864148197488132440987926,1155736865652877390670641002627400248035454551775533062,54627293891259170066744814969405302262181201874791630] (by decide +kernel)

private theorem chunk_16_2_56320 : ∀ t : ℕ, 56320 ≤ t → t < 56832 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 56320 [8482938066834170021805845341853935212837460117105337702405,4394512380936786764443406222195004942322529495046,2915616299137162850312018462365363019222310174419600396010501,3799175756535101667659913909390321145055752076924938,589438343551960291265027353258211724464071853543331477510,3336818602559424325575274586276136667984461829690712145062,1307404990909921022418520862657902882109536660610167933507589,301889843113958146651366936910599909660102917298790581938182,1916770730064018238886060722570398226903689728188496906,16479168852154230901451222493677619926699907914668118,2257292849074319151610264032909353643377412517403654,1373692749151952600187358628278869471179303039990996416538,340539887571939579932787600708884078451027523672102,8594440970583376914681273347973886315738507270,18007950159107174935764357724370833796269881609296042005,8236294638286443459165184684997764832282974951053326] (by decide +kernel)

private theorem chunk_16_2_56832 : ∀ t : ℕ, 56832 ≤ t → t < 57344 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 56832 [1151620546298290273524558538480594026819745253500794886,3727605713950684354366279742077293920704179925001108995079,3929249296323580440985053361296447660875438188664842,1151244936446989553927841225336491415147958005670148102,7665098911091784424787663966105947412072460798463596618,44157814042623357183044132699576324222275082436745278,2249989622627512723729086332561229802272123598678022,3743643587936984417488668402799518082712444831291402,53132163487009944404223340436807449713636072467994650,2249254594944588208081721858208645748223858769410054,4215487730051644656506426894903990961796227214566505774,15714440847269870075451851978623776516146649715497256973,590972897617871202821728539015507076912215003017204754438,159307986735169849504916430258377437716829169653774,62152551525723569531794523375535069501000417100699682,602465119788939809379889735176340987557239634487194703878] (by decide +kernel)

private theorem chunk_16_2_57344 : ∀ t : ℕ, 57344 ≤ t → t < 57856 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 57344 [5240221264797943307712882217604227575390537857907719,7348902568857984358896584611760279128156930054154,1151356741321201362756576521141867110702031718034323462,200230013052260193014266657207634930209207270520839,27778526031409897587904518458819661828088869689358,2248523855276271546610716229376545350372096589441030,981373704718296502543873839853704383330827851121129720842,2683739096453871742289741384369254391254641635695270082,1151618352611620998419491424742143164232908170549311494,1179064884307562106616366498703319548735869788259860113554,8818959203995740869370944969400799160175063423524025357,4394519344787162756791103324324331084005126452230,126815132461538006675603016541778386645672126230060604423,4995951533697403365505604695485158497742788098245274629,2253045359957175766083063234541150010798393654261766,187822695690279207614238671379206033427221825357621282] (by decide +kernel)

private theorem chunk_16_2_57856 : ∀ t : ℕ, 57856 ≤ t → t < 58368 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 57856 [984437759522685281791557507672672109059120865016222324746,301793391391959100667454149193674935642151719199642288692230,1005023411287927802084132181799548076374135594890585029277710,66601363936295353196395298174619096457808222816835606,1151244316663284842891033084220177134923351543637878790,7311830364809723150385173480500641556106376656906,2749107310195810707522676328735309522335274254026253801477,2261677353984282122075272604494231820714717808172038,39462887731165504429967258254759840353653803036967008398,32185882240373670335970109346473321394584491661326,590011740152640613984032833332530536554902455515073229830,2158334584956369116683074007469052906608795455121048743006,704114942253190613746699962016063461585939623784350764505093,4408777883469358760175833419193811571108051216390,12723131059250036544108005892501807302133651846735894,983671885948766731415281129133537853395673355150839257098] (by decide +kernel)

private theorem chunk_16_2_58368 : ∀ t : ℕ, 58368 ≤ t → t < 58880 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 58368 [2248551684515616235111363027651863196105628196034566,8812973622612219186062879346078203000749604708870528011,1005418607315508608410014965390078922522031869357404244153349,4403085618222912832955000927342439960203772307462,3743641447060681405191382472442018871557125772048394,10487012139334120886241744583557139413385750679394342,1163216827109185643215724270986938336516692565315052550,2550651572693086386843459004428724422101974898256363142158,27981896831593075192976728503491959067291439891204806661,1153118752457568901592949664456619561768304446717047814,5240234848520223144369284341060891579637471794706646,5367857294149084790607002705822818939010424676088288261,1151618358320609062935132081774116407977959861722821638,59117018337455742786086787995890202362114513348606983,982138665999412888597735665695754537206294231088739915786,589444154482458554671108675649968082067431376765410352134] (by decide +kernel)

private theorem chunk_16_2_58880 : ∀ t : ℕ, 58880 ≤ t → t < 59392 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 58880 [11573981953116466522617508714928781834747309970660363602949,2682991458794187179056440685853591344679134855922980898,2302600827075867017230295233719661655143039840036870,1916814639339284341068116414049594177108320120836471818,9731410818832080984770308042209994215525881722443798,4394502618921220024601828475614493897645458208774,16475456441483682490829654779166005053612502828855593989,19855587475599929493355359857929130736343781423273080790029,9235326058629874578572234043327136109120468998,11899665448529115054802634067898389724443304852268792858,3835362481196931440407611316022221999045713904865909070,4425927156534996388980314562432391931379898670086,4215492120277735316897948056626868703029437934759585806,3750946097979327844966549220271214530582213427206154,2248532402738528998467718725568102850272461479696390,2682991482698176524647951733376910497447990767147563030] (by decide +kernel)

private theorem chunk_16_2_59392 : ∀ t : ℕ, 59392 ≤ t → t < 59904 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 59392 [1709333745784474773448320306632104528017651495971443763581957,1151618353330816623624081471516613630832830167170164742,1916745517027917411346519144842060868664261206337611786,10487012139095920673490223125787867229271294180595726,589628596537149600700940184248346383045494671816407391238,103061459991744317019859421023084636900539188305697184779,1375419051694431069595326431844315534197169140638917072922,1151618354038984379154837001072982765701612082989979654,4603101010412081648727144581330838912729741536372208645,229734908873288932317068593026856185271265438404188165,4394722838781620947654039666195366165980226021382,32982442723344569107388697826722398296662885187725350,1927987020461537360789002311753528687481352087980218378,1151250783879400610853348020835537630996779982098806790,4981734774015505331251669882715393594029200504935955514,4520670845743080520556440250024002530366819337087805822981] (by decide +kernel)

private theorem chunk_16_2_59904 : ∀ t : ℕ, 59904 ≤ t → t < 60416 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 59904 [590598003448191426980879488345291390427365046199005489158,3743667137519150112436282602359106053803754669066250,4216234558105423641169689146519183703191007287675197502,2399058507895416734676021483443486455240131938961414,1373711830517319486749461263560279760523941482520105732103,196822619925437855742157786018519004325764811204859926,1156482961168286101724984856988105204123809411406820358,8058698858598864556672314312809522786737413339945654754,3835359558177626772139871874024182017079893282796869646,1165463885881115828683355545887993740073152043461688326,17981589690596889349726862824121208743705328679397422,1919736112605135854853556196859490349954873537448646666,589437407460858647196023932697195721369992371336100521990,4215487005374286749032316769489357727137328781076737470,3835363226202806638022418946179418866287066935480817702,1151999077713072766862196945511466667521043920344590342] (by decide +kernel)

private theorem chunk_16_2_60416 : ∀ t : ℕ, 60416 ≤ t → t < 60928 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 60416 [981374265200068122730963662547919962907446426743035176970,2913065891697086718109431290530488705767680643381666859980805,2249254594944570925576138174056956183114493036869638,7280478811783414546415536575767560517567420360441460810,5369356061223660660586527588219992653838169952367941666,4460234065397868887492194938284469903457477756934,8812985336759048016154266320343763922360320194865760270,1963728039029419345197632904374022283843992261517468769293,589437059440072333899160854725157464526306528042964509702,5240230543060145278166747811863154315608880561793658,986165558450707874265260163553071608792698453683158915082,301793582018539946343780780459857922231105204071912344426502,66599902597030613151496607261485715057251141938064938,4986227791501592498358288011151833319370008084982274062,2249254856978320364712620617184084027516247705921542,7311805288726858211289326646156693498156015482890] (by decide +kernel)

private theorem chunk_16_2_60928 : ∀ t : ℕ, 60928 ≤ t → t < 61440 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 60928 [5241677775100693756892369528348588940193961337690578,590586404972088904740022909184455909114547327440732055558,11877970553207370157728455069944850331563036260434008462,8247986635333288876259109384071220316788705159288837,1151996880465349203833206073445040810054105861713881094,2550654572060535221333250392837620161198093190570757449762,1908926156590251531132470715244106098409939211736436960139286,589628608229169327714036704376730567072841388562168428550,142925365373354612919692666616490281278943349801232542,3995016903455937384786939449083039425556098065635338,2248528121007884479267630871724124743760494265906182,18007946879594082478512238522731224386544783384297650190,59122858630163228146866715631222966497875153712585002,2340617025889190944948420170218947817045437817300998,14281457757658049070485849097890004175576643594,20205379582802571412867151219176133786500846423060664817669] (by decide +kernel)

private theorem chunk_16_2_61440 : ∀ t : ℕ, 61440 ≤ t → t < 61952 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 61440 [1151618352611618320025079843860257493915888548242809862,4601604437004653718400820228119406858479034250804930582,9732872298861486241182013287838233498913883522340878,1155742349495322633824931901951011453153764317915535366,12723135363299304183599280659387850506813607594961958,2685610469765932998143177319494421338468927461145974789,1151244209619724254089830016566544031347059476043929606,238229066756907986282501442366152716556938996885530,988651750494691336151073594951904447925484391128912369674,589441523049469367947460295420410454914174086315877488646,1179064881016326489801468897030188750817176201882207530186,45655121042133800784197884851923980809551970954123430,2249254731536628654131648229282074729144111830411270,1916744425175417832990914009891182258605111885452819466,14177455575158854815188831859580621045740453480916588626,2258754350711650101259139444555508076333877112109062] (by decide +kernel)

private theorem chunk_16_2_61952 : ∀ t : ℕ, 61952 ≤ t → t < 62464 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 61952 [20306692370645110928411734337607129574673741326045953038,23250300943231900971317374956272181507233445894428974,2252918350225376948234596957434184961767183417915398,2682995849375696985542905130172214553421281297157863810,4220724368212251369853334808783626507694698723416217626,2271917856179435421253562485954523852393159925439494,2111558752513873928249737161364010371140462724950229402003461,3746561609780643841254383506528100891463098989287434,589441528894785117530179426983966632633137432708070270982,8784717925025178016426373913553973046905426434610,10306159777255684526252218920969319277444330428954,4468722286528459531897208282310382153069309732870,1916755446382100996142161046634414716484404115040924682,2211796602665575111703436484611644321600639235181018432411653,1151992494534484376565989487866728134099211148549441542,8233379475097774486048116983311772640064317054912558] (by decide +kernel)

private theorem chunk_16_2_62464 : ∀ t : ℕ, 62464 ≤ t → t < 62976 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 62464 [4516075420021376279247598639158831518362589810618001267230,4417349732389069867160600566105288412329396942854,13432160989400580460551139208151343335554064448665697302,7491142160745679741686127601733025058821922817579430,591162593040200862760778409318985998716852163338202798086,2356787706000072993313038656359139785441450685382636087310,3755339165670385258010691878315428156019084290430986,301795400734926573518837567945172027973721069006238540389382,10234800264577012737752985634715583878128256170018,2608882658516988203090484974458701129514753476238353896453,2249254962906860117444515479348177606252089340602374,502463336816862865094680090678852965255184089750841390558218,13143640136886978718530897527516147708539787051782223435790,2279215373634965252012043574105385345747468242974726,14975280826780339987182726902844629680874742482003994,5259215790476079196099238045552632752087126447757374] (by decide +kernel)

private theorem chunk_16_2_62976 : ∀ t : ℕ, 62976 ≤ t → t < 63488 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 62976 [1151995421461403501942531373746103473696892184330001414,360607235788914501140976400536505873655307786022224314691496981,1963706338652746224442014398322620145795166218177895995510,2249998906707016252972107255687503958571930597006342,4519138921833291960446664442549471734723965900862191071269,1922729267958408599867946813893849644770222830325340170,4391776352869881047400401806231394439673656915974,24849816564385019291073061847100836609701422602322,11119199090831026362724257169642627679137322203820857366,1187911092377448504862330507019539550152676016650201094,3743699964213359443492620217561189426094182250862602,5105319204272827511706807644879494915024866004167953487898,1185665492293083397833078317346077934684439633659103238,2682997676241941725051401893840018775227344199440414758,133951742536732361117098640809251516110828426671178767,1154238093226098142136618479986188788054978674056783878] (by decide +kernel)

private theorem chunk_16_2_63488 : ∀ t : ℕ, 63488 ≤ t → t < 64000 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 63488 [16080819287443897581401944471289207145429129541718,3835359558185402889513656402312156113945345872393934862,1152370363711938799854568926463995956579217145281542150,9729967863758404003321340133946298363493325585000470,1926480212274719133662643278531396038111655611540183050,2248525266498026468618571800146077066237089243224070,2748340314897250623633445556380881635932789303937059533835,7490950909538539539869135198849927363303320412231838,4394513769287253586174197006428915914314482722822,981373704716152843072686307800330924424883489390427781130,9971326570870445041585975973432508382894881212683261986,302086000856251429446404888368012288021671980055217008818182,5371593623084211399644341277494474573190209403821763599,13930576964872854695550421489624179061308203124150668105774,4403077303084283749470157725648568767647209048070,23199252661420915407739109017497885118146686866360334] (by decide +kernel)

private theorem chunk_16_2_64000 : ∀ t : ℕ, 64000 ≤ t → t < 64512 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 64000 [19112278043968409384022842186724159067446174554150,1160975617915075358772744655939434116114350176077006854,5240221986543009139221325098986807501691547673438282,3943864488328182656921496187252477264519573699303434,1151255909125858291649091350898973860483879439467378694,3727604782238572374525908722564915539302243468156038294554,4216982846244067516518693966706149621905546551435991054,2323068986236963187880095542545109268456575766374406,1916772195493374657178961148497020026123836218352385034,2683739119287044509843063745252963857867901402246813718,1164713404786859865270044394790031765386237292839122950,8994816570049596065383754142698562320376074592081954,25467463866140769141931658824880267645917710853871738,4394510981705991542371350807580098021296837793798,1507780030653063506329289612172281908950083349901900163067046,1507585401099450778445587236832184572755342897622599387322426] (by decide +kernel)

private theorem chunk_16_2_64512 : ∀ t : ℕ, 64512 ≤ t → t < 65024 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 64512 [4393075446086178498548399466756021642258047580166,8233374531296647730558641845859750784003842412390734,7531590319781468517335582828962796971522976126986,2248703672459617351290507338701686961343990374374406,308381134574085237769346840453935677032459623476238,57854329699895292060143341786561490812634855071015769093,1154249053060779597756078789940396094316760486523185158,1916745517030705004535277699129639428263225987537319946,14221143827104816708842629346108331003212013914560517,1155733938725008778126060444826575751698754765498362886,4981738061683004965371167522825166449722129546667384062,156390670127346611819515302145313543442475721431054,4511587106595194111334319480213982817836628256774,14234299705766614586836302586192956914127018964060222,2688977042676553381299282743411661028336320974860327258,1151620546291324678176531291313217998316632964449036294] (by decide +kernel)

private theorem chunk_16_2_65024 : ∀ t : ℕ, 65024 ≤ t → t < 65536 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 65024 [4512294126707956849415439295265777982671523242506015748103,1926485327529094106863949856468586138155752915594123274,589441897193888557665332330679708878273995199046688463878,4519138912333531259268565369182220832141617953573334706454,1963708217413102754877555332793770001583944935030064681989,590587341063173824597300020708659112493527165225095145478,1916744424114042069191517664162512863031041340691471370,4216234557389012541949278204728317492772406029073782858,2249254594944731762109117974995192416320258891175942,704114849091047199732895686224018999135031253713525705554958,77483854180238137054625658073010557472685796890646,591928841544233983936783068482439588612452697589349296134,5240223405427883178318476853134021609108675225466906,54108391882899245387510940539520579829349518153762,4768449877185654949695035787535386789985053083654,5230689836713361052233722406797952574550220826115783529607173] (by decide +kernel)

private theorem band_16_2_32768_33792 : ∀ t : ℕ, 32768 ≤ t → t < 33792 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 33280
  · exact chunk_16_2_32768 t h₁ h hp
  · exact chunk_16_2_33280 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_33792_34816 : ∀ t : ℕ, 33792 ≤ t → t < 34816 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 34304
  · exact chunk_16_2_33792 t h₁ h hp
  · exact chunk_16_2_34304 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_32768_34816 : ∀ t : ℕ, 32768 ≤ t → t < 34816 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 33792
  · exact band_16_2_32768_33792 t h₁ h hp
  · exact band_16_2_33792_34816 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_34816_35840 : ∀ t : ℕ, 34816 ≤ t → t < 35840 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 35328
  · exact chunk_16_2_34816 t h₁ h hp
  · exact chunk_16_2_35328 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_35840_36864 : ∀ t : ℕ, 35840 ≤ t → t < 36864 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 36352
  · exact chunk_16_2_35840 t h₁ h hp
  · exact chunk_16_2_36352 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_34816_36864 : ∀ t : ℕ, 34816 ≤ t → t < 36864 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 35840
  · exact band_16_2_34816_35840 t h₁ h hp
  · exact band_16_2_35840_36864 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_32768_36864 : ∀ t : ℕ, 32768 ≤ t → t < 36864 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 34816
  · exact band_16_2_32768_34816 t h₁ h hp
  · exact band_16_2_34816_36864 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_36864_37888 : ∀ t : ℕ, 36864 ≤ t → t < 37888 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 37376
  · exact chunk_16_2_36864 t h₁ h hp
  · exact chunk_16_2_37376 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_37888_38912 : ∀ t : ℕ, 37888 ≤ t → t < 38912 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 38400
  · exact chunk_16_2_37888 t h₁ h hp
  · exact chunk_16_2_38400 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_36864_38912 : ∀ t : ℕ, 36864 ≤ t → t < 38912 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 37888
  · exact band_16_2_36864_37888 t h₁ h hp
  · exact band_16_2_37888_38912 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_38912_39936 : ∀ t : ℕ, 38912 ≤ t → t < 39936 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 39424
  · exact chunk_16_2_38912 t h₁ h hp
  · exact chunk_16_2_39424 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_39936_40960 : ∀ t : ℕ, 39936 ≤ t → t < 40960 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 40448
  · exact chunk_16_2_39936 t h₁ h hp
  · exact chunk_16_2_40448 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_38912_40960 : ∀ t : ℕ, 38912 ≤ t → t < 40960 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 39936
  · exact band_16_2_38912_39936 t h₁ h hp
  · exact band_16_2_39936_40960 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_36864_40960 : ∀ t : ℕ, 36864 ≤ t → t < 40960 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 38912
  · exact band_16_2_36864_38912 t h₁ h hp
  · exact band_16_2_38912_40960 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_32768_40960 : ∀ t : ℕ, 32768 ≤ t → t < 40960 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 36864
  · exact band_16_2_32768_36864 t h₁ h hp
  · exact band_16_2_36864_40960 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_40960_41984 : ∀ t : ℕ, 40960 ≤ t → t < 41984 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 41472
  · exact chunk_16_2_40960 t h₁ h hp
  · exact chunk_16_2_41472 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_41984_43008 : ∀ t : ℕ, 41984 ≤ t → t < 43008 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 42496
  · exact chunk_16_2_41984 t h₁ h hp
  · exact chunk_16_2_42496 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_40960_43008 : ∀ t : ℕ, 40960 ≤ t → t < 43008 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 41984
  · exact band_16_2_40960_41984 t h₁ h hp
  · exact band_16_2_41984_43008 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_43008_44032 : ∀ t : ℕ, 43008 ≤ t → t < 44032 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 43520
  · exact chunk_16_2_43008 t h₁ h hp
  · exact chunk_16_2_43520 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_44032_45056 : ∀ t : ℕ, 44032 ≤ t → t < 45056 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 44544
  · exact chunk_16_2_44032 t h₁ h hp
  · exact chunk_16_2_44544 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_43008_45056 : ∀ t : ℕ, 43008 ≤ t → t < 45056 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 44032
  · exact band_16_2_43008_44032 t h₁ h hp
  · exact band_16_2_44032_45056 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_40960_45056 : ∀ t : ℕ, 40960 ≤ t → t < 45056 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 43008
  · exact band_16_2_40960_43008 t h₁ h hp
  · exact band_16_2_43008_45056 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_45056_46080 : ∀ t : ℕ, 45056 ≤ t → t < 46080 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 45568
  · exact chunk_16_2_45056 t h₁ h hp
  · exact chunk_16_2_45568 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_46080_47104 : ∀ t : ℕ, 46080 ≤ t → t < 47104 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 46592
  · exact chunk_16_2_46080 t h₁ h hp
  · exact chunk_16_2_46592 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_45056_47104 : ∀ t : ℕ, 45056 ≤ t → t < 47104 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 46080
  · exact band_16_2_45056_46080 t h₁ h hp
  · exact band_16_2_46080_47104 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_47104_48128 : ∀ t : ℕ, 47104 ≤ t → t < 48128 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 47616
  · exact chunk_16_2_47104 t h₁ h hp
  · exact chunk_16_2_47616 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_48128_49152 : ∀ t : ℕ, 48128 ≤ t → t < 49152 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 48640
  · exact chunk_16_2_48128 t h₁ h hp
  · exact chunk_16_2_48640 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_47104_49152 : ∀ t : ℕ, 47104 ≤ t → t < 49152 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 48128
  · exact band_16_2_47104_48128 t h₁ h hp
  · exact band_16_2_48128_49152 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_45056_49152 : ∀ t : ℕ, 45056 ≤ t → t < 49152 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 47104
  · exact band_16_2_45056_47104 t h₁ h hp
  · exact band_16_2_47104_49152 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_40960_49152 : ∀ t : ℕ, 40960 ≤ t → t < 49152 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 45056
  · exact band_16_2_40960_45056 t h₁ h hp
  · exact band_16_2_45056_49152 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_32768_49152 : ∀ t : ℕ, 32768 ≤ t → t < 49152 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 40960
  · exact band_16_2_32768_40960 t h₁ h hp
  · exact band_16_2_40960_49152 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_49152_50176 : ∀ t : ℕ, 49152 ≤ t → t < 50176 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 49664
  · exact chunk_16_2_49152 t h₁ h hp
  · exact chunk_16_2_49664 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_50176_51200 : ∀ t : ℕ, 50176 ≤ t → t < 51200 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 50688
  · exact chunk_16_2_50176 t h₁ h hp
  · exact chunk_16_2_50688 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_49152_51200 : ∀ t : ℕ, 49152 ≤ t → t < 51200 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 50176
  · exact band_16_2_49152_50176 t h₁ h hp
  · exact band_16_2_50176_51200 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_51200_52224 : ∀ t : ℕ, 51200 ≤ t → t < 52224 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 51712
  · exact chunk_16_2_51200 t h₁ h hp
  · exact chunk_16_2_51712 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_52224_53248 : ∀ t : ℕ, 52224 ≤ t → t < 53248 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 52736
  · exact chunk_16_2_52224 t h₁ h hp
  · exact chunk_16_2_52736 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_51200_53248 : ∀ t : ℕ, 51200 ≤ t → t < 53248 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 52224
  · exact band_16_2_51200_52224 t h₁ h hp
  · exact band_16_2_52224_53248 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_49152_53248 : ∀ t : ℕ, 49152 ≤ t → t < 53248 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 51200
  · exact band_16_2_49152_51200 t h₁ h hp
  · exact band_16_2_51200_53248 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_53248_54272 : ∀ t : ℕ, 53248 ≤ t → t < 54272 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 53760
  · exact chunk_16_2_53248 t h₁ h hp
  · exact chunk_16_2_53760 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_54272_55296 : ∀ t : ℕ, 54272 ≤ t → t < 55296 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 54784
  · exact chunk_16_2_54272 t h₁ h hp
  · exact chunk_16_2_54784 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_53248_55296 : ∀ t : ℕ, 53248 ≤ t → t < 55296 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 54272
  · exact band_16_2_53248_54272 t h₁ h hp
  · exact band_16_2_54272_55296 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_55296_56320 : ∀ t : ℕ, 55296 ≤ t → t < 56320 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 55808
  · exact chunk_16_2_55296 t h₁ h hp
  · exact chunk_16_2_55808 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_56320_57344 : ∀ t : ℕ, 56320 ≤ t → t < 57344 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 56832
  · exact chunk_16_2_56320 t h₁ h hp
  · exact chunk_16_2_56832 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_55296_57344 : ∀ t : ℕ, 55296 ≤ t → t < 57344 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 56320
  · exact band_16_2_55296_56320 t h₁ h hp
  · exact band_16_2_56320_57344 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_53248_57344 : ∀ t : ℕ, 53248 ≤ t → t < 57344 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 55296
  · exact band_16_2_53248_55296 t h₁ h hp
  · exact band_16_2_55296_57344 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_49152_57344 : ∀ t : ℕ, 49152 ≤ t → t < 57344 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 53248
  · exact band_16_2_49152_53248 t h₁ h hp
  · exact band_16_2_53248_57344 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_57344_58368 : ∀ t : ℕ, 57344 ≤ t → t < 58368 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 57856
  · exact chunk_16_2_57344 t h₁ h hp
  · exact chunk_16_2_57856 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_58368_59392 : ∀ t : ℕ, 58368 ≤ t → t < 59392 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 58880
  · exact chunk_16_2_58368 t h₁ h hp
  · exact chunk_16_2_58880 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_57344_59392 : ∀ t : ℕ, 57344 ≤ t → t < 59392 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 58368
  · exact band_16_2_57344_58368 t h₁ h hp
  · exact band_16_2_58368_59392 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_59392_60416 : ∀ t : ℕ, 59392 ≤ t → t < 60416 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 59904
  · exact chunk_16_2_59392 t h₁ h hp
  · exact chunk_16_2_59904 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_60416_61440 : ∀ t : ℕ, 60416 ≤ t → t < 61440 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 60928
  · exact chunk_16_2_60416 t h₁ h hp
  · exact chunk_16_2_60928 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_59392_61440 : ∀ t : ℕ, 59392 ≤ t → t < 61440 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 60416
  · exact band_16_2_59392_60416 t h₁ h hp
  · exact band_16_2_60416_61440 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_57344_61440 : ∀ t : ℕ, 57344 ≤ t → t < 61440 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 59392
  · exact band_16_2_57344_59392 t h₁ h hp
  · exact band_16_2_59392_61440 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_61440_62464 : ∀ t : ℕ, 61440 ≤ t → t < 62464 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 61952
  · exact chunk_16_2_61440 t h₁ h hp
  · exact chunk_16_2_61952 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_62464_63488 : ∀ t : ℕ, 62464 ≤ t → t < 63488 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 62976
  · exact chunk_16_2_62464 t h₁ h hp
  · exact chunk_16_2_62976 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_61440_63488 : ∀ t : ℕ, 61440 ≤ t → t < 63488 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 62464
  · exact band_16_2_61440_62464 t h₁ h hp
  · exact band_16_2_62464_63488 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_63488_64512 : ∀ t : ℕ, 63488 ≤ t → t < 64512 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 64000
  · exact chunk_16_2_63488 t h₁ h hp
  · exact chunk_16_2_64000 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_64512_65536 : ∀ t : ℕ, 64512 ≤ t → t < 65536 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 65024
  · exact chunk_16_2_64512 t h₁ h hp
  · exact chunk_16_2_65024 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_63488_65536 : ∀ t : ℕ, 63488 ≤ t → t < 65536 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 64512
  · exact band_16_2_63488_64512 t h₁ h hp
  · exact band_16_2_64512_65536 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_61440_65536 : ∀ t : ℕ, 61440 ≤ t → t < 65536 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 63488
  · exact band_16_2_61440_63488 t h₁ h hp
  · exact band_16_2_63488_65536 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_57344_65536 : ∀ t : ℕ, 57344 ≤ t → t < 65536 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 61440
  · exact band_16_2_57344_61440 t h₁ h hp
  · exact band_16_2_61440_65536 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_49152_65536 : ∀ t : ℕ, 49152 ≤ t → t < 65536 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 57344
  · exact band_16_2_49152_57344 t h₁ h hp
  · exact band_16_2_57344_65536 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_16_2_32768_65536 : ∀ t : ℕ, 32768 ≤ t → t < 65536 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 49152
  · exact band_16_2_32768_49152 t h₁ h hp
  · exact band_16_2_49152_65536 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_16_2 : ∀ t : ℕ, 32768 ≤ t → t < 65536 → (2*t+1).Prime → orderCertificate (2*t+1) := band_16_2_32768_65536


end PrimitiveRootSums.Witness

namespace PrimitiveRootSums.Witness

private theorem chunk_17_2_65536 : ∀ t : ℕ, 65536 ≤ t → t < 66048 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 65536 [7317503133224418044210661625594430023913586038794,2248610901361778029031043837586544490112603048127494,4215487010014932438558485533064690075784172647178322971,2697208215614855639468318446154260389037788338832021509,2271909292691937337537948536267879511683128241432582,3743643587945151194065353397158265068076335416522762,8441824185332023412213938835810183096285148264485886046,4394502619105990460092206996402708831286228703238,9220070481430046854185869766101428429474340361557669600618,6674595389330987008325267797245283640378014909444323809306,590397093558610415804732528787777295208836921927862859782,8440326149172024344599393950863568172262211731759572997,12731158607582036250440433866785436737088168724011070,590971777376866887282679489582988131134280902182329935878,27772878377165769225918866585555985856730232793102,1927219001793864431739061997107647895495371433990690826] (by decide +kernel)

private theorem chunk_17_2_66048 : ∀ t : ℕ, 66048 ≤ t → t < 66560 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 66048 [2248571001142323953463185477723494944217323197707270,10234800212854149863012240020696558324979964328234,2748340314862642541705059088407097429920788853366299039790,1151618412556020034614330725567963181695660768854288390,981373891970514908207530521890081450600973217128067061770,200232864923425160294287588531385468594262156253198,302380239345984443858366081478797675133607033508302542641158,12730414428918985397107616208757161020388576439848965,360959880639838398642397043267829932385197845053030489635428357,2486750033387723574041618263408232401389166693219334,15709208675332464122991589931425624701604785226198842389,3835362484034010498385610045098530897282232382016985110,2250025303825785349844916936500658893695724046825478,6514254426090292962088141677762777421275533278206503526,3769217722541870625992591891620826533442863627245578,2248528120993412059672561945096120101285335400462342] (by decide +kernel)

private theorem chunk_17_2_66560 : ∀ t : ℕ, 66560 ≤ t → t < 67072 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 66560 [10246219562377348658062104416976122941894658394590,27784235022111601718782061401832889404962806700037,609365837628984965802646670132437930902476801241704835078,1916746678085900759387810290558582591168511396672453642,2211796602664478804978624837695144866262705560455703442759685,1151618352611633241938560521612026611491640547889697798,2683004622656462176799332270614222292514554210081060886,6521720872250722428951333501543172942014391157450086405,4393075484196946829218459387525896623975124981766,135442565526966321535280455177733570781142248260147246,238234761819259612588639009169591610363773930444814,2261733016679842540349715069060560325631266174016518,42387852937914756048998980380261154394464803891582,984054279214292742320035407803138688096034263451288213514,1151244936471040700654403762608825152508088669830576134,77463875644410478986333059997562441289519534713894] (by decide +kernel)

private theorem chunk_17_2_67072 : ∀ t : ℕ, 67072 ≤ t → t < 67584 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 67072 [3835385865205014145984955757703288640558256450399377434,589825029482025614475146038559892729264749662562035968006,1916745517023736021629583099485243872129234557774952458,2211796602665216335223817849293418951969196396079806430582789,4403066105105364345276236693217396663535506831366,8812974352649303064481772251815451838591470621834624094,20971843470191498143443817656241502974406690661734458,4400245060847096354526679928217424483413490452486,4981741348633395920430203939691634567382402405124126734,16152166329296238219913549314684490555693089167758,2258761493916463922823072894202987599066952858937350,2683104091113859480179731269599390526348526526152060935,1942184782038352225313059815472530747778447448434808842,1151247128698399842961305740454509049198326576380041222,124966431826584682738088449053462732922763171297505285,6515726157532782848146513528781491755960840118192838670] (by decide +kernel)

private theorem chunk_17_2_67584 : ∀ t : ℕ, 67584 ≤ t → t < 68096 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 67584 [4425910430933563523565326970757942394852919486470,3743678568058472229007501351737680211864128587851786,5241677766646733919881471260635826379084438054115366,1220835067670815241706214156230487009648823698476512262,1105065486909455869373740316800987914132858922388003921347609,19126550542654920890428432730279129981289005848890,589823151087049371657355192398168845824910353729482406918,7280483930611097569972527509230787854633074104671951894,1963757222295182263897639995758353088031564711637446302178,2346455869718243114432992736340049047625006485354502,62110170835507620363430996004952988590155594618382362,1983340672425939738361232163668111775832848703273572362,4391974271943646364173355723695088402952276285446,77075946178707040985553389166836180724424663217252366,75480270363014806991409382044103133179403282230902003717,2257305694300148015985853973563093688347402936788998] (by decide +kernel)

private theorem chunk_17_2_68096 : ∀ t : ℕ, 68096 ≤ t → t < 68608 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 68096 [1916745517047430563428983369009099207039748116251162634,10487012139129955458966729828199650679808319364798642,591164085233367700622304227517130510719731015921700983814,9203580772650733267596856256191070951649709757067987002,4122224063097619792278698280760746329916071888006359816206,305325695776350953055491045819441326294573679849213060492294,80069106022773295180717910806022192526735948782913658,5400981448607152591727289378764675736012915530012698,590586779123123368782451751791156611981576756107615960070,428224346528489197676113018688049073284105403115986,2052931526181720619470792043612391585245061050426988554,2248528848552507681849262420641367399291669039835142,26414338821210883708659721915683397835152419637340345778324487,14630796946310237065637917887024659780344200828950,589628605314721516708395931740180654856042314784430893062,3743641447057958494591701778907852874250039154726922] (by decide +kernel)

private theorem chunk_17_2_68608 : ∀ t : ℕ, 68608 ≤ t → t < 69120 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 68608 [2749107310193659382509303631206666451644295349991684186117,2249254594944675989052412044904825356073597394794502,31436021839293956591486131600595252489598335595776753566521358,17218683685967264625943658189636855890539704060221474,604380361418272849669841680998776487405980432571604961286,5240373271319348518557080265910291520189256672753822,11114335944611964486040516378085669550860566878327150666,1151618378302076740882746635054327544406979798758389766,14964656675858275431798599529775223861522040928017066006,1918239642688477328709702054207517967042428787894523914,2248530983849164868093315513352464488884022583252998,8821205166474184407489706155891301401235211317585915094,5260677287994632334347120223872801848462654400632918,589437035325290443054075818227452205134280956712131241990,1916753187049700581160546313333974734794418419576985610,13039310807937540841824396839047073798611674508743940101] (by decide +kernel)

private theorem chunk_17_2_69120 : ∀ t : ℕ, 69120 ≤ t → t < 69632 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 69120 [1151992494552252475234234481494092181183988364950379526,68580302638671426589127695276052744724796042792602221594,3335669043129001955918293841663636962889661171164515407877,4411732732181556142490525169417230718080615725062,2686733271226824355694276867072208982528363882168277026,13145172626947212776121875740938358949909572185631061186565,1151618357609772119225933638868876079390771954653128710,34099152243086418483542220737131561417154458481575602190,3834251691302451883526009069560103135939998556100618,4391667636687856788711389948283518501096635033606,2682991461289424693279206061363830373356133508419956747,8398521303367220098110259944671506976666148401059878,4393075527753084618012728864511319342860753446918,1916750267257733227939225479460278658133996559143037962,10487012139095920595605770170394795037301113360488462,9001151900071135067403356893633485918389360646] (by decide +kernel)

private theorem chunk_17_2_69632 : ∀ t : ℕ, 69632 ≤ t → t < 70144 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 69632 [7280522656832534818751541821460941704768936655931342895,1375415684397513154580083804878186284279869554794230192682,2254371273055524801311743277167966526100926476871686,3335288914030482219951185212649773595479472163140181962757,72592057723259683743699997302352027944449304772483154,1152104299412882285240147878895496652196431838045027334,8233376617817518387090613534699425399992020627368654,1924225848492985036159093347241869120763193896055347210,2248541711901133499675914001573779315884300038060038,11877964705415018971851123765887337923363895429373847574,1963726542451024563308019433732638763140561201662566340613,1160974883595780496434097139244506691923644420685047814,7311816508511742181868082243253639797575480776714,5105319204272824027895935112113219230228942558136153151546,642308129476312652005546506857093463693608885282411668486,5240321881337296147650467086273664265335865586233349] (by decide +kernel)

private theorem chunk_17_2_70144 : ∀ t : ℕ, 70144 ≤ t → t < 70656 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 70144 [41956476441440421531236381039969162116500769908725866,1151618353330816626259136641721256893343388479146625030,22605437879191765083117245876177781283398159649992092679,19009516321690245886759511984178221767873324390414,1152370308049256983656371160270619064666358380168772614,4118073936398860591058035082040808867919101254679650750180367,3748756699317197494713723372510612317577994642135050,2248525266506876435513616532023386563725998495401990,1962936350196346386438746849840312066324394611182152210458,39673194840541794037981999881135793370544737231058955,2250002502702168627788643331968497539569675490306054,7311855447703553616459664700734497029465032398858,4216234557389109182141584502246634548304500802928515118,2249254594944574913205615323490074692247110332463110,102517768100248320892488273341275188703996045110573174,2749110678952503696743639081806518580268603856771063224342] (by decide +kernel)

private theorem chunk_17_2_70656 : ∀ t : ℕ, 70656 ≤ t → t < 71168 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 70656 [1151618615225198496685627009649788416672172081639601158,8984585922004382306675489912304893714872811189721102,53171682480772302870258654652248474666940622493985809,1169205330071286406696009332543981652926207031079083014,2682995114339315912713874040371173955451181437663848582,1919736117603970596940665353935754223490952153486333962,1151326049786816731901327158464670813776738124611762182,4215487001799198526412322935242183948371100106699582498,8814469468828482134994440729486087711193333140914444302,2254396963502434550376085870952523619540384394258438,981373704788942475400363147051411122949754682673773698058,1374074376459843507388270764356904221455837162953883262981,1156482227669245294930716465292480496765693162153859078,4981752307753418411348973206083169427780481239914404946,9032379435341071929684817250430269229504087541894710564869,2249996070330987329961369766717874853417566114838534] (by decide +kernel)

private theorem chunk_17_2_71168 : ∀ t : ℕ, 71168 ≤ t → t < 71680 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 71168 [229460058337617484186179021248190452400384328878154,81594907918742381753434086049569296277588459226403845,9564267494405561877215163797733446769260378118,2817340378326289597080056417409005334441230238438420939548718,3762638152876899848500067677994006373681473326684170,2248543852772637898758947532474311923366311561107462,12723106080269593856545202558650747507050419597633550,80870194865380462783779276467086755736777801767354110981,589437037521111364353016014249808448758559826280154408966,3743644309921568525655220007926324634284385965717514,19006661918970624079093763738562841052217311500293,4400211609688071712660470570255664611246804674566,23371684552073671290927954870078318226446535803073482781,31418971082085456644194482419702337420887332878,301889843674078654036041604060322888584704711738752719920134,65661792110392793250267451596190815883016370202] (by decide +kernel)

private theorem chunk_17_2_71680 : ∀ t : ℕ, 71680 ≤ t → t < 72192 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 71680 [5257042088835235281096969549703872043543459501447190,1151244209619740581695012105758768900659426353284683782,1375607440710561353563871922701174919954511397733955283030,7326066809936120805612518096290422332943186794506,4391656486319255578039160624305697011284301641734,2310660572247074678652214967123073626244933263822879742504042,3835362481178818898549443804034327497304820586710571070,2279420897298686679602071883473661928181065020614662,7311799704007334111216311641048741237683067591690,5369350215308406369107803772196093116490374605976901666,4485846471617304020805712193439722304468452149254,75579387047937453363468471346511449254452809177250830,7287960239379231165551068388622531439792185235932715034,1174446647449933891162359901520412104850377153075763206,703332126339164010034605546449033141410634037612041443748869,4986229985182008080062769529207973900196381866071168005] (by decide +kernel)

private theorem chunk_17_2_72192 : ∀ t : ℕ, 72192 ≤ t → t < 72704 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 72192 [1154244313171542963352338611245381828918905239926499334,8058698895859228410308904685098337012661257633486899245,3746561592354150423492695819015032797387267076265994,2248563802198664211477970980674326212931189147214854,4981734859650367622014853227176401873705995966494054618,1375415684386106681386786993235367374557061432496831338570,2428289967886436323395617643607201140636139650033670,981374266662105846349570501905067052340257496486429867018,12724566154090277469003292082517687955579310812700677,1151992494534484314092273685975682107736244831417019398,11111719125449776405835044910521289400840743338044877858,27813109061953411922239166941704217420812512547318789,4400233940376819168911948579997660108170798839814,50190353955315375634690394582195606271491191813029501959,4252152426624116899360743451705873393002917694748497925,2315760067528870745015642144250283273710843749332998] (by decide +kernel)

private theorem chunk_17_2_72704 : ∀ t : ℕ, 72704 ≤ t → t < 73216 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 72704 [2815967262881798010216371516116718957596931929100911093229582,1936958448259377569017025192880429995149245541104228362,2248549529836065381018912321513032813404050839057414,5240217696437114354821458713265191707842099742257157,8438308249795956894396950995392800478175822454014267627578,2258758632451344651751591970953090892608413808732166,981374267026945165820963491243294821915991281684447255562,30683498306951242462160075300532626360835660088088590,1155733938726051408948823881746731548284753995967383558,2158335329952725583050897601111048776272270444979021155333,1375606872183392222738628791223460853157343828857867745301,9436021875949948077784211210409192898236037126,4219229056159015916066959919311918535981581126271535126,17217954361706885076542649154698609309980407455815718,1151996151855320413661608535770578227734551773954725894,48657859513433346225477487972686621442840158284481046922] (by decide +kernel)

private theorem chunk_17_2_73216 : ∀ t : ℕ, 73216 ≤ t → t < 73728 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 73216 [15005622190676266779866808902872487344300103690,589454992248559009548754461225432028080961081636858902534,14219683937391733292788668380608479138915032698466315,18007946867453071679230745056942398304254586099595221018,2432674475586590441810027269346517789506911684536326,3743643588026818962317766635550561811779063424047114,142926824017718384102963187435065764882017444751742981,4403066105078779775218212877307378250792404281350,5240226255741877536295914812921773475430633444489262,23376918553383371602475776828997808768672789397760919565,2261792961047375354089682722407000808612488566315014,2550649342440338975261422194220073563031802228612300550151,3835359558181263694860821892107779218882229064120145934,590591653589137493819429125974995471866749716374174599174,12654688895152943448653910493596507529504855799899388967,3757548545474411011088821302816243066025111210432522] (by decide +kernel)

private theorem chunk_17_2_73728 : ∀ t : ℕ, 73728 ≤ t → t < 74240 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 73728 [2248525266498026445253316395230632379018551111415814,2356021456405612268150453783721306789195451053974726424634,7491199250637059743064282418260556733024814619432982,2250005327927826034136759839225604618172879712823302,1916780957007360342715395335353770059742813929030572042,1908729613941681512003499332837095492719040031909320764430341,2340598442423282105240929351019535540439873098889222,115462920855605363945110280071446282326947257555650,37139111746986483042062221171442712918215366802,1151618361175109195024768072012193890799549032734255110,2158332527165287605911573816759694383420938786149767374862,6520215891275236436227510367070985464993392244382767562,2302606543036383035001216157329475539875632758855686,2682994387862212386418236713360101251492847949197617174,503936543466436043561594239723280138560850429308071971919882,2248536687264441003616736375032590962011857813002246] (by decide +kernel)

private theorem chunk_17_2_74240 : ∀ t : ℕ, 74240 ≤ t → t < 74752 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 74240 [30682038213046407219987622987102577289153912736069639,252849778180475285256258082233519479303752231426062,589437035328858908380587739608193972460428869138127005702,981373704717939690620694779072583977747777833746190100490,2683739022952368702687184184831290272888969187375978614,4393075380751279254732761616127117579528498714630,4606094234260680418623314983481876683912794180307400729,30705965289577169077288544172202097506971748374945797,2250062412263747328762632172896099129878390302124038,3119425900650915662071730923072296042626924643901761278453775,3835530553871311028838192741522713949952629433310386202,4408809995202704924575833258674461881141458647046,12723107619716769232402484616807974735669823664039943,1922356585424496337483548845792019438388734953606092810,589440400617103929324036791061489584086767792147268659206,5371593621661147815672324502751512414266103844111943694] (by decide +kernel)

private theorem chunk_17_2_74752 : ∀ t : ℕ, 74752 ≤ t → t < 75264 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 74752 [1105457517583185646789047035580963767385639842483652299593822,589437036422844264815779881335219737818217018092430567430,14281332549697758312620266425014645259147163658,8437334452307025109615604384058016337524040362994178070,633113156230580705642786134235434029345341012180200338438,14176730668204474032271316080848741378366236961098713095,43295619138664302414628158794042672960860563604417550350,2267547636984830445605626476934381189285415932192774,325919190079653333141382198815435468945876909701202,1375223748298179931804766584267341924732279427707664603141,2248523846913523996037544842509059757867226929083398,2158331591796971935775310161619040769951484874697032616965,1921980979476875794742663480236738646832276646899226634,1151263935968274843704023991581685140441353864200860678,74344999300954226056367057731522812110398858977732613647382,9740181234299284137585810816400720883910056404326434] (by decide +kernel)

private theorem chunk_17_2_75264 : ∀ t : ℕ, 75264 ≤ t → t < 75776 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 75264 [301889843672617147522468365318271885496269901077707466221574,3743641578074836524911540841422034610729813180303370,17214299179661482650438112411174059747428391063656453,1151618352611620314004020979412356254690518764976379910,2302861101442609646220759341306580957288235823840377870,171377147067369163137428439702270782912485684141890038,1232808057300850613603279718636178986775205353080495110,1373694245729974716398815665602559354227127372113215762439,39668810336310394640836720333608575078845489725053190,4393075560420197049932313626755412832813637191686,62848987396940602980073092812248870016696506657813,1918239537075640043469807724173498013197419711506159626,1151248590201082869223382887558098418127067665902083078,8048222796309650436678977140312901025454403319146555438,2690107510266358153646966514161843025881416686702172486,590586779115616202972741707156534710648833369402546071558] (by decide +kernel)

private theorem chunk_17_2_75776 : ∀ t : ℕ, 75776 ≤ t → t < 76288 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 75776 [1916746979949834813876897242392473154356311137036859402,2158712093565872579618705108586227249278264843594675263514,2249985340929179078643556227110281580034935926828038,6081519613736706472267955594793828336085146017239411472470,16479188833858518075865532183600563844210423169554454,2254465471417523286479925131242401268947373930854406,72586214571893058103053414549355211713766438785282075,1963728787452414410544928675045233049435553986776031827973,1151620549145833682903279418655046343777827075870132230,9729954294477029895602486354891297921093033661573134,982904890023664593386067845286037573015960227434778859530,1151255911980360476062248220542972474565974194708895750,10234800196520507979583062167453619117014506289190,30800482807966690402899059283639233631392942559044749498562,4408786246214359915815004108036903929392109987846,502463336815401720269272364266459292445922571765450218167306] (by decide +kernel)

private theorem chunk_17_2_76288 : ∀ t : ℕ, 76288 ≤ t → t < 76800 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 76288 [5369350215226183265541512658992352874237074686049523726,4437320049927103211662961474939013770946155665414,15719185383189221557869823421308114871928243917711518,2706935970867650336779026742146824685770189343243114950,597483009052547521163070450489824120834060991641160791046,3732968713752169274355219358035566283228660718773933724699,37172562960525040548174495304186532225846614318,1152007840303071442956817468257990552327136013690746886,8984585648814808987391934883658706091646309124548666,7805621844422286483858009374757674617124658616330,1151257745993641538459618647078714872386198299058649094,4606094140133416329341233721436674440214078139708484634,1963768446625970115007333455928741736429517994433779341490,2276302361090174667925120975772202885965166128670726,981373892153202612882552189447534658239876267933977065482,393151080871903144017434768100151407909654260357158] (by decide +kernel)

private theorem chunk_17_2_76800 : ∀ t : ℕ, 76800 ≤ t → t < 77312 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 76800 [1153489072212155121388124315332298537223304232069770246,10234829479869182327642943972013315509066796120126,4225214058416338341988997478242531053945709011858888738,8945449037709663358455192867815647924656834566,7280481372987413480414381619066570611448834748219644010,62854565428011345292096178413713292672408357967886,1151618371165849166388688725790461087145862593858556934,11590456486620914002182566148243470247282199852956539431166,3851789727675277126721273541646434936271011779188746,2248525266504152844756627120216278785972875309362182,360506801585899625606667904773514954935103379449588680125597703,21708416714466939189245952845440565096014105586702382,2249990341827052496942928688228475382698141470959622,1916745517023736021690592630911212424778816093274807306,95036338372621537165566582285445864473697421629593686,589628596537267727681924043235420199774965982264892078086] (by decide +kernel)

private theorem chunk_17_2_77312 : ∀ t : ℕ, 77312 ≤ t → t < 77824 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 77312 [9729952149383947771469201862308340448391320739981334,1709333745785934487542215982360543840569506183028544503816197,1205123195733057723596653551787732973274432927617275910,45647829962952662748388115739971587407675373186460686,3835384403704767889398048251229346389443585622557070341,2249254606094959491113724934700690115185928268986374,5240234828984614449998878817375216811955480533412598,1935450198193605849387541647735664658007667574181992458,1151259937532470962196223612638747033989444813191460870,27266736286467912702908622289425236547689728147197728409607,1963704093785877251335056399463647501248459003590487316494,1151618356188099602200065954257912111271509284452575238,1916873033755565438404605276431095297953714360905931786,19995413859712061016243820251697922786988136614,2249254594944580310598199763189931819570940983961606,237209761851159710595705106002722861317944069412919610] (by decide +kernel)

private theorem chunk_17_2_77824 : ∀ t : ℕ, 77824 ≤ t → t < 78336 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 77824 [9222942599419871515491913531764993844897867923609475881022,589829136671104385725328053764540892677628793451410635782,24849827706590859922762841238063778059287091227674,2163692704257791218654638496905356110644135516625783757002,8628316761476065467783108842489416909791967238,129113874312407032200668156697066908085608270058068387878,3750946181592149866450566333605319460873359499204618,301792623460539136412086705956537994175581976178191428036614,82788742596941062211719427019557634136153806862,279207467192528820044071947645806101663375156516493317,1151244212474203275355905989722332722875873780584949766,7312109126846963748965250866129231279033767966730,124967891897491244460333283796320471082299008704583685,589628596537148617283901247704742987208837457891451483142,31408217648862047646204610272759157720466245706,1407543325941759650792258595879615338701516017054344834717710] (by decide +kernel)

private theorem chunk_17_2_78336 : ∀ t : ℕ, 78336 ≤ t → t < 78848 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 78336 [79472903847506164895842785484191893966666174137100768587958727686,30701533527076414005181177520859280254420117440534,10254779001934220676950798613773657769578185365562,2254371273158302034630489151767981038260309253445638,7258507058045319078967141847339358075875322439525562591510,1921981710293578570947876862416277917131084845518166026,4391667636687857092947504903836298410352363735046,9729950723530052973301384895545554246873519472258190,514776680667129237939015383031634532942601408918345543638325286,154567600536749457245380844222622028695028282616917393438418950,1916744423392055443418969628472758874638052156883724298,234218062290553947945321247528846939884265689594206882,4425902068162089414667928334843817810955866372102,3727609272703598956880013452132242084684794207977668147214,108434537389020824536499156821294217046564482153620446221,1175985966915940883737152127614773703742860823253496838] (by decide +kernel)

private theorem chunk_17_2_78848 : ∀ t : ℕ, 78848 ≤ t → t < 79360 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 78848 [5240221979582152516263099665970050247678268081715558,3835425325757584176600396576824091147698277642824325278,2252916907646435661660106488097827765306857329046534,4600107867917995156330320982135417242666480504261322834,1918239535285308005365140898173613522940904934387750922,2248542432494263031473999473056751192120409901275142,30707242485041890908753494033313341598982885050402,20764789553079478556531187430536819180809754646,1187162800684294280313888049873205114666828802323130374,7311808064064524632438215157500926626888526354442,29621032212013352933194090030404660608997213032655966181758,1151992494539016512672724735973214052635403735133068294,7667343784032131665956845722164908324212044362145671382,4319917484566884888037814728705864300718018022399444785246,2287990104990495818583996230663486713517819742402566,8233374482513679207324640295931496970447363526114362] (by decide +kernel)

private theorem chunk_17_2_79360 : ∀ t : ℕ, 79360 ≤ t → t < 79872 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 79360 [3742929358935974733485961391773899668377463774665663060014,1151618486772908232057428681504159306004731365082280966,274624289407267589280100334958419262717952322598610958,1931708734734545377225672966894662829877938743856338954,4391793078379598523466551382235693361808409647110,5240217704800057297359840383376843975078541531297970,9738743282249050365775220742871752441964013874583578,301889841802625802558254660151323128129499895862970595420166,7311803882795760929565269215233655136047939487754,14177455573374151045115921920489122503953344077689264142,2254369845806469652243138945003855511891402473629702,32178684379428174449939173598019283344154653870880006,1392847447018133472302114235573948048963231226128046757893,2385906420407807884297120284296333070181963537307654,2550651197091804843025832241652278567394766100665651440678,11892204845197170123308699031878975391273362020468004869] (by decide +kernel)

private theorem chunk_17_2_79872 : ∀ t : ℕ, 79872 ≤ t → t < 80384 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 79872 [301989453356569278293671411883109667058091019217017485088774,14180449830565707831980800194415811966111247620283346971,1920111718894231113921940452819143204986282692432631818,4391659274103812950501113175425653017504854849542,50137548007786622502829408325627825811869075482191958,4220724290419586236553374434663097201136910913842976886,1164725831116454883394784595241411872271722476619180038,1916755385019510127792119023448320414069009805463283722,32185876664363264922679578262965250285265181743126,2258754350711650054528467754009827083889780293928966,2683019957716901837129679269143285525323846182692195333,4985104262118578321669781663291686430302611269572631090,9151698263688847212378233332641753339898451974,316117004140232854346963501825637321888440826096658678196481840163,103829193013928779857212064590381222056516400164897822734,659934447210061759277776847798660432589888635302410497030] (by decide +kernel)

private theorem chunk_17_2_80384 : ∀ t : ℕ, 80384 ≤ t → t < 80896 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 80384 [16080817972439971722817391176279316688860415535130,3924864791411598391910711316659787582155669605718026,2248525266645712967859966325134485062288185809202182,33618826450982688433834682567668017309641240226838,1005417645390027481672916759272260515929756059738373831531062,4394519344473807641368620551764271061811926673414,3743652862251907205973689639692750248152859678891018,12724566149780955555222949316498146086517300229315086,1151618352611633248600278023196049968587938104671746054,4605345852651266967111032095643327096923239452107700258,8056496355646456060442452953185284746129710533422618629,589628615540237620626819950490113666288805126462073010182,2358320205929961086143997458474674228682550270155946994702,8045410964063018055494477885128529825025285004957817247770,4445958800875003612616831312592957821602502842374,703330592348140523313852892526439824336061693666244154107909] (by decide +kernel)

private theorem chunk_17_2_80896 : ∀ t : ℕ, 80896 ≤ t → t < 81408 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 80896 [1924225847778308356212896141434362241715404141559289866,2248540272109231651837500943596497340851924066396166,4120690071719118447426806814892341565923965923561751719941,50191849072310613417511608782250390065262064190623848462,1153504417976561545078137028517800201937456892166023174,3743819857200936451955679178530405660169192437996554,19995413865049742186817622892148046287884785918,1155733938726051408282911332399854473156085588344096774,12723112504978308283236840827519601953178066899482826,14260604371312623481749081165266350796134692551661590,2249991049903612361207170468861003473296146381698054,57086600697907257976753170119925584528444691621941882887,4988567655631309253579125116575245215711804172392207365,2249254603307366341398809080355576423244666767423494,978274046167183606157678664850943719255865993315817906787878969,1919736136155399612775517340914954640578856713640220682] (by decide +kernel)

private theorem chunk_17_2_81408 : ∀ t : ℕ, 81408 ≤ t → t < 81920 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 81408 [589486794526510790757517159974945594201004249522295020550,16080806805734057915305665180205819638985449838606,4984731579200623375566274121146231327764275920823656463,1160229519188334818849561141182855131120642933329504262,7311803883088191088652806455202858534339931551754,4122223314823771761016887224565216112811810237565721647150,589628596537148555353840011424313539415524322261253249030,26225920430953630648910929746646145367605990331078682,41763123666663112348485457936797484627865294283126872078,2302647926486558853598073467074605231791335990732806,75579445577636992908450024859649905686959445585754558,5247523782990773759416091535633464279410367505897506,2248523846913502601180784492031585297857953832929286,45311009938538647270722282194936391060898078271562,7327524507510858251253712883642196222513099315210,2248643728057200930307637531496395914364580926633990] (by decide +kernel)

private theorem chunk_17_2_81920 : ∀ t : ℕ, 81920 ≤ t → t < 82432 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 81920 [49236592359407500038193805089089363602306033607547673406582,33775820836107171890864858269580114919118061181050,303166411241458146341781566981599538853261924997754688382982,1916744428029913206773383617112389921017821120307411978,203155868015661071813264330541195584254548874631194,2252908344176619624354313413128045747005643857176582,4118075086891121907272770375085819716692495112728789162933262,8340061239182029456957944905390841184562268014123013,1154241745578377499312555000386951513091979567021713414,703334140761214608452289766547570211187501042726358414839853,12747950176675146936796502199585537549437267328636950,2420994599668520164233796377901406238063224424617990,4981736598758301480361840594008263892748193213358024738,3746561597315420154041074726867766212547197371684874,1151246398073033417340945031002601626580118149675377670,14219683994537393532500553282308925557798867367422146] (by decide +kernel)

private theorem chunk_17_2_82432 : ∀ t : ℕ, 82432 ≤ t → t < 82944 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 82432 [10246215374176715414382183655134371250330897750242,2248523846913492221776828669696784472206071224608774,3743643588132987060667799137768385729013137922866186,31974945343046843300974959158563453166498934038280954451973,8583012927603903533370030732749631734813943814,6517224095728388774205016768016523765459925019886905366,21733335746302274720774111832379996815397730136365570,1172199223307073850021041597933025427226955673411532806,8812974356931072684612259786462777477001759983266179077,5114929476467336655022112965641158595934151086057723909,302969388473984388628764147199802470222861649695399608347654,12723116082849353411584603074065067411276293600192526,7403137973040605613327858556836364505792102012938,1151272705011897026638598579455740496135992672250770438,2682991460938884858374429572114929825036714127141124122,7490955219158898414489653214401565691086543431670038] (by decide +kernel)

private theorem chunk_17_2_82944 : ∀ t : ℕ, 82944 ≤ t → t < 83456 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 82944 [2249254631183275228297058353353585493642015494121478,7311941879424751529758781996925750232402475751434,3727987528326326432786330688288107201507547138927470057486,4531518397425317312097575688009172428891546556422,7859212945842274854133172042846854765247671135773864242191,2690473616424755046288262827974751718434332865603836046,2252909771434543402741634658269775705922650967115782,4603101143139148091494556705945368118051057105982220650,16103639929519648598229553325083607064906988263429,2250045285467024546361930767330942324694570736038918,45647823526060479322928810546647224258861917802605026,503835782071971419629338766501472823595633991502950212573194,1151258089961725519425141660006494527982353376374437894,4605345851228200672790459769074425952606884142326483973,1005417837700438403051783965320966785464863634442758513498146,2254374127539429666512087374539141499434201178449926] (by decide +kernel)

private theorem chunk_17_2_83456 : ∀ t : ℕ, 83456 ≤ t → t < 83968 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 83456 [1916745517090638257260222969068512248619981848851790858,4319915239579063663396350526851377334552155064482065815557,301889841427020595560241838865899957865414867417225234516998,2682997676241941760949638584636360763145190102633826329,130135021572327774177174784102985658590099450895034,4631601354274852276713086021419583714574274217990,21702595017109382038500278266072477941602220289632278,7490936637167763309168836503121968033147399553685518,1154987850345496555810692113716680710553055578009131014,102517770245624509280493171774864720099401252559920135,7374623681338087301983909653321057760644238940170,1151244936446989791193743572184287738148523163026215942,32178615896627377450372376223352608675561677048008709,3340649279277416534879782678254254856366398228758239647749,4394519355363836540182121319365227964728766113798,502465347839918353399290903034451900477660942369340721773578] (by decide +kernel)

private theorem chunk_17_2_83968 : ∀ t : ℕ, 83968 ≤ t → t < 84480 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 83968 [9731410796527480361082557509989557230982185160284218,2274830868722966557837228930539987549508667086747654,2160245151785749030220035251717714348611498141008593963033,59194472214535720620151101921380329158721748217108518,1265739344371272522651858920291848180147119148761135110,410686257228801274796448437484450710791106280303630,8872835998960510703622905638923647334206846865857583115,4400454130339937171862609784323815423899302114310,1373721934978188296563702186790638257447698359420158240797,1920484420717903113673108243727764705988674176779556874,2248537427370422253890399351962663382460492199507974,106693908260360142121566316763081407155385062668295,27204415959217745792704469190987522702240319026497591310,4408878236788451834931241774670009806937351268358,1916745517026523614797572464526050561309543987696130058,5241677793133622827063510992970625180341062803134469] (by decide +kernel)

private theorem chunk_17_2_84480 : ∀ t : ℕ, 84480 ≤ t → t < 84992 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 84480 [589628596537149600702269412244118014900319190014448670726,135243860134264281310084391051278820632304448814138296366,27719586508450115566383529151488278620112421465888794,2250011031348858259092763435623751702261739731033094,4215492115270172668741090752352428526003047138793102343,514774817152555928270052496138088125623763236068470681395794949,4403075867093271961873654375760923331153348278278,35234616515223761002076140966632035001807943342499862,1919363430046152956127438921883475386250423382393755658,1151246770458883933122399111309233254635352519753095174,4981734774729133263309141759786498939557359947312278542,14282526895183851003434310695648144844139366546674693,2267524079731945201100928219514749266978032563791878,1916748074648465308416163062184886903055692252129015818,5369350215304268535526050881001285459913463672167471109,2276292370357803827736664158757030749849060978972678] (by decide +kernel)

private theorem chunk_17_2_84992 : ∀ t : ℕ, 84992 ≤ t → t < 85504 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 84992 [4121456326054876841942359287541925073413785157886493085719,8056456895102248126063747980751787267451560859944359950,2521826078251376634620406031692516915923493965563910,1205890672815564173150259874219508182633872518286990166203399,705588245154705417322428024729020735654405639756978452436997,589437035325296368737533379878990201948196475953792231430,98028038055880050582349313179361006353572631675985001,3762638110364941887579382754316417956192576975411210,1151252991118081221416380355530121438745329860232621062,72586213141857524346268031937748334139716412484667430,8247986634703081287653577068871647927985665622414341,2298291966291587724345603313299109717284276351805446,3743641515353990657938420562075264429064979470105610,40996127542452781375516573656530398022827698597397534742,1166958271301104626563583626381825098016018112976008198,8996278038235809374374590206661175533909482689026062] (by decide +kernel)

private theorem chunk_17_2_85504 : ∀ t : ℕ, 85504 ≤ t → t < 86016 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 85504 [6517971024754719623239759080969778436437430712909437010,589628598729403100002160206930342477137674664281715520518,2683060157575370014542464929460841569620812942060566562,3835362481180901441921185274054792304992234667135472645,2258798595388146040888908937799576532459601045517318,16080813706690791959335689709797857304511158167698,1918239594873592328366458442825136261017985698105399306,2248536684500757304081367773373502621792807754967046,2161777646608362268515682542977514001184373788625028077590,20084616824648909071204444709964645118779594778,589437035325290441692948308444905688394897113999939217414,3743657141208753741624381563851757388460496200416266,22798924189402092987427807060738997778302819872532785409300518,2249985340892440546068056937299093324249830058387462,286596860861037899656800774302599905410920607241668814,38949756528902923827857744161430770624439760833222702] (by decide +kernel)

private theorem chunk_17_2_86016 : ∀ t : ℕ, 86016 ≤ t → t < 86528 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 86016 [4408819697359965066284475267114107095869307238406,9729952147991512336801216476605069155397680184285410,1963705591094666042347930346420413415709157157357273225430,589629721532315289206718373007955554196591789474993727494,2159095781228381690649536257612173911611757967393423370254,3752410453404989859576297301634434219465741816567818,1151247128702580211279737410103884673779787739209669638,5240217714556471157857487312724173173717086047844626,3835359563885227274159887575470342269283646970743757018,1153499310571040650684901936341528686479606391466108934,7311863913928842604338042158368708573847542065162,4216234557745828548514156621052980401973155854326700046,2249254594944726445197135268127075087241109299031046,11111722048453049037908433367177218877790743978896266245,10259088480767449003588690342327845028449090541590,1198387133264920613624712001545460548618202247716680710] (by decide +kernel)

private theorem chunk_17_2_86528 : ∀ t : ℕ, 86528 ≤ t → t < 87040 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 86528 [89268993904003433334883851536558466704210471512609662981,14630763495596555734118771952249804009770969995338,1151994686857080649452064000362408741427821989847921670,27202923036006049547855380338659816326931455242779240474,3749484628391157975038419892197893178039761417279498,4391677447703887103522850459507991185437898061830,8233373057375737179520460107692549050670699486861358,14180448728371236966965971542147144854690362947771832378,4417372033115833147802350145793700436182495668230,257261228452291763921549761541696592875986379745233384939636746,18008694425895983541824024753832880811440039707831965701,589628596537149600703597341536183082158129088239090292742,1373696490596132841860755240048396834164941169238983325721,147447248772924830819761699641214212705736176318814213,4437329817162145866396534274085238500528025126918,2915027775392388298340828276978106635445087630828200619159557] (by decide +kernel)

private theorem chunk_17_2_87040 : ∀ t : ℕ, 87040 ≤ t → t < 87552 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 87040 [7490936637077961984623311998916156095939089353676814,8644372644926098348093922974754228278187976710,17212842677582671759561617548709178695341819952113702,1919362699324620344996684089701647086730197149411186698,2248525266498768142219861212583558721002801239975942,22605433503250337545243766826677733581913463053004848162,1963775929514367187144184169314846215146055919009388304389,2249990341827052522909418512884208792862399003633670,3743644298765750746310542311141019321879694470593546,145205824319905977412639991692090830501337670693426305029,2252908344162326474062676691644665038468278088906758,77463878285001734485803051969005113057417424484906,4219603319038338639867640790056280021982866078755198981,1156485150569034646099567342257714203893090064406059014,4600108099228293343016776039589747513379140191981619214,4988484350031016344422578873073244260367422279515117590] (by decide +kernel)

private theorem chunk_17_2_87552 : ∀ t : ℕ, 87552 ≤ t → t < 88064 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 87552 [8867625099291343602624928763500024812057741318,10234984169501639833208225935150213194239749138550,3755354865416783094988742983122912959945211383912458,2248528120991407369028085509851631073783565134081030,6514230324522285440184609262208156779160876031552845882,9732872298315668674909211288969360024975994370660366,655334530106670209987736113944103237019629277938457782278,14281022206862214225628120323651281155294005258,5241677830764766561660262220345576571154383820036218,304341833638017858009916997779135435391112476912922448114694,14219689461007580261387257062491250187055846534785046,152126747782968440871284032666859233161556187196964214789,2249998186119623905453445197877690908926556778813446,8435432764507425382552724404734618136977225077193375248391,2944503484807274703525458905049960207410590756830118418578,2249254661846810573701197941155521649490080380762118] (by decide +kernel)

private theorem chunk_17_2_88064 : ∀ t : ℕ, 88064 ≤ t → t < 88576 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 88064 [5755465797145979627362005627358966289456862117396228274,2041707193250207355239595990416494558760486497670928394,2248632310088603989608507322917059126800789773785094,2302861095739194065036439749629801244691633961900715022,75589597577937166310178716358564302338045326871500846,589437045562224865058393995548474697228245077808125061126,3743650269790277652873479628488482735516188818814986,11112464493545549807345176873920522758645229137724184602,2249254594944566940433789036008689196661798410946566,35171775506535690518606110931929173184846390406192294,19028806131302782454271032927249849902744378459562437515278,4400214402724569843730908299125703506908973918214,31235155637354824780381521300409601387249916746040604343409671,1375032560501949143743294051789006251033084950987543681566,4471576782057402113770548701325006430573992916998,4981750223258156047753070716389634214204648746879317037] (by decide +kernel)

private theorem chunk_17_2_88576 : ∀ t : ℕ, 88576 ≤ t → t < 89088 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 88576 [3770689214613601974759895191401967576449322431027210,2248712236009067421605453206650585829965654917133318,41761627751228719040372717243935227399846425173525809177,15715189135768094752818119493062666621466766598227366917,1151618356893360001124337291201978362648454527115601926,3743641518141583809055320377245915421918425394485258,24852668604298185824666663590169560508705341970437,2318675917844261938273576571847869505285706869835782,8233400163215580580847781202967816229911395477514254,2211799096710992611476545488523831585551310963760047265421758,1259007298175341489457175986247358175481664798678116358,2683022152110881717764865169725725339514033686104258582,4984357434799336946270401621817918420776642236074957162,4417365077745420383091175118553927938005188761606,106126442296067252597902723141997499520701724096234269198,3746561601521310205936807548687778161626008650782730] (by decide +kernel)

private theorem chunk_17_2_89088 : ∀ t : ℕ, 89088 ≤ t → t < 89600 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 89088 [301792623460539850218154267399045528905194442202562142688262,27688882929467575015747424453266193245285691108109338,2746595278951207392042898760811391057400918032941848581,4545793661934570980864535526969820322956752988166,1916749537587455357386522021159755978504507041384512522,28463482278340907194761004142239274951401782196050126,1151992494534833080589184720610990536133008209754477574,6514300462678368234682615398927444656193274109345441803,62897382766227744938721650570101085428958207418373,2363993179923452927983685867906650495990115399120902,43294124024986298103229125158934480301941021354591531015,24915505001799546033624078594365895445611711375866412931154,2252918334937693819076154891462512692799591391716358,483761659791060275724558617319004481481303287408654,528748029492211367714079139660642184220062523196701913651210,2248540966255991212066778605128171345814319440880646] (by decide +kernel)

private theorem chunk_17_2_89600 : ∀ t : ℕ, 89600 ≤ t → t < 90112 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 89600 [5240217743826193907537350817104028450111978833200153,11232517844407213089211362081598843434842157842700310,2254379842105969889441324429751895981640496074205190,3743858388707249785551835559538232388688253168932874,2749107310215071582391332245676036561980447693482441578510,1153492728461544156492217537394279333064632212762153990,4981739154238674931715428641260226335318870057591790686,1375223749576988464183658106953179665544714881810765455365,2266063286152118362966394899890813800339941573551110,2158334210077809427696018736950440926971877823952687474693,7490943776089161954317911880058334177053590301972514,589821653782544592042872577701473776368294461815534946310,15709205384816735752183327611257962330061223534927030294,3794791212609055033810089130892875705593165977229322,8577552076522237764371788000613032478170429446,171360339804805814636327522554449383657287296800024710] (by decide +kernel)

private theorem chunk_17_2_90112 : ∀ t : ℕ, 90112 ≤ t → t < 90624 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 90112 [1005441782194792369413431174218264440973468941725756897105994,589628603113905230197690939156870077902754530313197594630,1916823369813420631068418786163923144774959620954343434,9731410797930582196575202613622868727518108408879109,589628596537154129177680626093276892138671758118881536006,5240256227943427689701102498731212748593852658495493,7280478081400211089041644378101438042681449116101253478,2250721822298227555705078912278020621745551388449798,18034885638382339175444468696122881402957516404531783706,12726027655605793931519500123047985322687957470025742,1238875113161876516277225886211980049455386427794678790,352226191768232234179494813126748547439229197625378,983288048616324585224942388212937703861892642788556675082,2248525266500125283952844155204621578275910462747654,7493853934157575708608670803975272257135417723204619,2161012333455748432338876742132621995297147437231877659442] (by decide +kernel)

private theorem chunk_17_2_90624 : ∀ t : ℕ, 90624 ≤ t → t < 91136 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 90624 [2249995334406383810197672360568112295807659106379782,14281637346994103910667162750138735240320972810,8437334452589965814321970516604970825884755447358953494,2249254594944686718933870240976116484270887647852550,45310842263721859908334172180960947407501574297638,8822700646403250746604011801445309107988191784992774170,2267527642283473548230827966975590713329053187728390,2356787712957196050075256096643511952564656615768411301902,129462009433168444692950919196423975715766941799945221,4403392253501262961083843577859794938718165428230,360105263283931416292131289998712868956421214770937927383938073,3768486971456439736775709196841096178516321695176714,1151301935009801453897331516318633198448915334135412742,1305931880132205570829468179811174596191117221680023831873558,11113212780128700377411297743433650845601403783738300430,2258820004102143599346274605980716942219182889510918] (by decide +kernel)

private theorem chunk_17_2_91136 : ∀ t : ℕ, 91136 ≤ t → t < 91648 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 91136 [7311847114868952481871584625400691121483363146762,5241677766647076860704383768827149249787266549684229,1157978805250406273724706628822105843706069501203281926,68460218109141846565273406132421712951650551843815604882437,117493789651160749801742433417662071349162983653644622,589822776213304375648878240144818777602215472399023879174,27969171174672731641308958114257353048479359135015512069,35180540235574166356512241927858987463055575804287014,2293860419352083193545379390013327545067356247046150,19812678351854494955819890622863963945665952885249194108975,7331775593801973292427937095203685714838247446538,2248593774387963565566689586294101133738376777779206,3727604778770714406051679493779767098141049256126961429518,3835464786293435483186977254629718473118223772554369058,2252935461865082366828781044635169007135136130541574,981374269219911420401822531271484669560328197795913676810] (by decide +kernel)

private theorem chunk_17_2_91648 : ∀ t : ℕ, 91648 ≤ t → t < 92160 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 91648 [2158712101061053210165162928619980695027738462388730470405,4597171791281478599355745001425671007911131801606,6867688332001741548978132563021216406639418385968039843902,3114129311054886030994349651047423018728995806446677081987086,1151618412556025445223906689136565967646130728672991238,236931645855684668769374884260796830660752857366,2697956614441137880029760121383804923864448099427555333,4443031828370773432036335503458163814774119442438,23219611571337631971741088229535265117141041990871834,3749484603307583579808057277338145771092370304014346,589439278225950087645990744334806811634669666751753493510,1105064624131785886422905082401838990475839547489227688661017,12794718228387131396038510456205512904055530127890458,4393075549531156106023368507723061571453280331782,1916744423748170134648712408737730005376963032122422282,3727987540749089653033227360765544241135076766555342641157] (by decide +kernel)

private theorem chunk_17_2_92160 : ∀ t : ℕ, 92160 ≤ t → t < 92672 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 92160 [4403066105504465040868217342334081000547454834694,65797554736959073405361709198913385244560696850446,13039531494677623711686125970210559230705187961014589574,589628601653831193099009097998117699452206899156640409606,2682999139170828110909335394909279415884242326525065478,5369360445733460469878287712500789146540878324560828474,2298227740146928617616451373911173115652309279323142,8240681277787431613186082699235461359519872355149910,1918239637693466337060598047652085194467012252489750538,4391659273909824822943506842568228941474243292166,39661504263035926971428459508173780351518500967165002,1384418721365679268494026714914975572628806751771369150469,1155734669475137016636563565629056285597642758282029062,3743644410269476800608241502653990099309414657845258,30683498269999990207425303753346447642745368794372142,301987920487247852026920571651299447169995540124723800242182] (by decide +kernel)

private theorem chunk_17_2_92672 : ∀ t : ℕ, 92672 ≤ t → t < 93184 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 92672 [14176851242089582417471161225333660122672860343826417810,16107938375045387298504731288849444296203085813822,302380241311063944652174583473224658801090416771198968936454,1205890667196086295355799675833196280590171868932938615245855,586106405444548060425765989768085143088499919951894,301889883331197149902948691755430137388836941530343315511302,35171776937964784913638618634616466681515823379523598,3768484117620492987683027066973986565444929658558474,4391656486315257523400273665697627487993937836038,703330113347829322135020865511655099017888980634448040045575,4513774615810968080309710142052387151211038915714943554565,1151618354045834266614241702598064711240690067992225798,3743648589569868392571812261462573302586465618783242,1407542942817874458014460159898866679961862958248387373176846,302283309657155218250838124411052541574784597427684597847046,169863870592033272325204153786692621839906461092729878] (by decide +kernel)

private theorem chunk_17_2_93184 : ∀ t : ℕ, 93184 ≤ t → t < 93696 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 93184 [2697208215969575846937289976895394393341908836726872098,2276293797618213262476400490719194078317134093506566,287920157314888400782666976315394676508566901041210,165130512676805253758760341490023011913285135548033275930,1151995053588214073450227351576739033405763359550605318,7280479910054347041826747729619995642879385593425438766,3806483411066319802076622362264359979247273902086154,2248537420401519152515531510630519555467762078857222,103770905034698963414944964096979306508970428994565,16479194963031205928701268455837417548127855964702382085,1151618550999046201159512391897837467192090629018494982,981373704720078471464902396617293000520069967796368369674,50191100784090448768222673514470872529397950361837246469,1223828223023373393059770659477286421070031195401656326,10234808542966523250250434388595858761372160506658,3338351284437466535503157688009283319019467308564166481994] (by decide +kernel)

private theorem chunk_17_2_93696 : ∀ t : ℕ, 93696 ≤ t → t < 94208 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 93696 [4400222760060647612658258970925853903891405608966,8812978739296480740075447042396397441117146797628730402,4216982882638863949028985920974769810626650141614938126,2267528358687482035041643415571853970644845893822470,7658456034378349964343403313472443089094094389943437633541,3872250732467675227095267485344984799070123871705098,2248525266498026510156940594414229001515128283363334,15709203557935856141028958757279195330482902321779969029,1307699613177655347879186180219666894384276692429174100465669,2249989622627354557280907634706418629794863912069126,14281185452010832562716280147718477777031223306,4319915239578697085712184876512180777696824337249992710302,2271907865452420040577247319914299893314778821572614,31407831088093367496398463275867789889353369626,1132441233710521817754612054022962655622794795885884971169095693,2257294279107264898903777399084472272337220061371398] (by decide +kernel)

private theorem chunk_17_2_94208 : ∀ t : ℕ, 94208 ≤ t → t < 94720 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 94208 [6514239159535346228716680197311025278729315512121071630,32761115549300732762428972718171699544018439651993815356421,1151244312381547209290835934902585753056712783753664518,19989931421573180008380675559714429110979668062,995931108329189027949597522391055511388893744508774127626,1151255910553105981033279327249014427601333025759389702,2161777646598718589670616568869143486944368246485078292518,3835359558175548314815037632408231553909241151045507086,2279232515935634689361588471801346287309661219596294,981386611235506458623723000079908406597233750037504224266,10237651907199850693348497972364276145514022443034,1201379557863519291618561246745173264654574254364316678,19028041942971735551428690164304807014861943618220462189573,6086119719187913964973062381380847246963869795687796316165,4395065712754755053967053363950583400181486610438,11496337767535462255700304903831824155463784670557579326] (by decide +kernel)

private theorem chunk_17_2_94720 : ∀ t : ℕ, 94720 ≤ t → t < 95232 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 94720 [6084199421859216027557393360125542027432888648444913130250,1153492729531951342973970460310163412016013532257597446,4981735507987388304337513198405505935658100482056923722,1927976059200520507166376846082845995258805250509772810,4391684362246755696820710060089507674533849499654,2685984980993298819045481909690127479641421948527848462,3835586090929326435347017332889178350265481848357394454,4391648154836467621085691544366485475414671108102,3743815571276468805360756770069118720893869782743050,13143640142368325921512141575959116007668033786159798687782,8861772242554402823897645508961435970985363462,8054957421539354530306519394047252357852850315095715863,10487014993666168103598664097836693115336344014428174,2254381302107985557065580995092837694798578834257926,2158332527159925670488566719624166720209202768366745435163,10634426762938193493831604356517467774459151652869] (by decide +kernel)

private theorem chunk_17_2_95232 : ∀ t : ℕ, 95232 ≤ t → t < 95744 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 95232 [1151244209619744643105720822175684880704676602941815814,5495338573693410587637523940590181395334421692470523865110,3802098867142338781402790343536696017569613357258762,1151254803008904606655989769879789850625411389475280902,3833860058924274693068236158710835563087316571404814362,13963413289834662050862873884713973004197929664764807214011397,2266307345498052502389657868706796734710027162494982,14280858876643004762420079428516336073099589642,5369350215217115423021645670186830876507441137905055765,1151618352611622360878187036837356918047316611668421638,57086588274429716137827856364704087198601177342063081486,51666300829539051493683543526194218261201947748997226,4417606190948219145373024146257703207282132711430,5240341868380173688475067620217318653518193882049543,305617783176852071278084043802886062435611973694,1306153879491558920180779170938338843152034620845946886] (by decide +kernel)

private theorem chunk_17_2_95744 : ∀ t : ℕ, 95744 ≤ t → t < 96256 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 95744 [2109793317838961012171016376544439736409284292267755598553119,1918239543495118618521630643854993782763741192064604170,2248553136851790846041764741758884277420778440435718,12723106147867366805457644615581230590832967885658318,1375799930704578194799254772709849563104036920321310201861,2254371273043947220933379061921378868967200207677446,1916763516754179306627986973567901414327564873746122762,32185876664645061257785820849969762812628278712342,1151992494534484298808748518567273895603496500277025798,9729963567365506035537037306935085417204995307100218,21725956878462799672699782421949543707615782487726538,2249254603307366341292326429969461637856228167137286,2311445210339970007025279165059761950731056240199251982298117,1963705590378537888303385357184489123675089412222817933317,1169206060820363045751649653628693776660147868876712966,8233485802958144532604753403057634924934838448302094] (by decide +kernel)

private theorem chunk_17_2_96256 : ∀ t : ℕ, 96256 ≤ t → t < 96768 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 96256 [1920111718885868334566594234513859397384393786596005898,589438343551966553119218970017911634866062015226886237190,10234800490524522343471035395010754288220389783574,7490950909538531564504733414944895596697881046685910,1205882444406044769029752026659095317236106836551149574,981373704720800458090672991035067297877622972073805772810,9731410809109533197098917249074533801591275025078286,636561271242133062742555290970231371357449799323895236614,112256440168365630992264931929775004209474277220672363606,5246063699509442713742427974222650282368507800722114,2258755777981797401916593707330712959942675148904454,259658428533738615141349463065496533924877230724397082,21990486598759667516925190391322796737125363812931589,1152004186547928665271228694235012778098954644734048262,6081518864717830964026562991542945830346353435978938460698,7326066603594742120463605130214909747137263704074] (by decide +kernel)

private theorem chunk_17_2_96768 : ∀ t : ℕ, 96768 ≤ t → t < 97280 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 96768 [4391667636691852247201071425288845630205555914758,2751022182127306261849956810730850531855240914318264905739,1963708210105594564139652338724084255145268535385856677926,1153493456714282924435652896378309326352595786412337158,1916745517027917411349115290756762577680114259508345866,2158712093764961262639592952215021397690697891500608460805,589628596537156916770830447494247863324055653122884872198,5240234819228033107742881829047169041579994383398946,149062505011840501509979050214452546738429675269005514774,2450217494782878120484090943116105143140458556300294,6523210170943208399981982249035843121402773049533540359,62113091044240564515464010209760908814544655339231246,4403074467868995451770126048838048673584520390662,28469325703527229894357510881118968102197366772214789,982904889653826074552058737892986036489996469149593769994,1151244936446989683526279706040220355187611543115175942] (by decide +kernel)

private theorem chunk_17_2_97280 : ∀ t : ℕ, 97280 ≤ t → t < 97792 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 97280 [16080806819345134287498055341766268555094210590826,1005417262640466165119912955252127769162458974495224799172690,2250088102718141952234047994013337932629392169641990,3743650007756521587660188009484137927355892022499338,2310464125942340155754308844637097753104885774231458360072197,1155733938861040736361557706244313323141897660348250118,24849819341089143836166569380713207790850848082686,3729938877676493779322376466437902005250197485199600654718,1156111009363971867023446623038211152421512143295981574,42387894759978862930845405519165856649104075024398,14229928536659430002459086916301166907865308737836037,1163222674541594638432672273432463499309250123232470022,5240257684460848511568888495853649294728275286829118,2005789329368015842190140679894189369565858086655105034,2248554565493107488231530792684953283268994895329286,98028033795044087231206967748712772066537566879362094] (by decide +kernel)

private theorem chunk_17_2_97792 : ∀ t : ℕ, 97792 ≤ t → t < 98304 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 97792 [261618788004386266025616923718725951338805093996558,2261695908202913545016953424377443000524938094323718,981373919554930903178988913180489024565753466268575373322,5241677784774240883720808226328577643100774893361210,1153489072211111136084937040811557912949345253029361670,5102253470016793258018935170925755380919400657380898262021,4219227786245518662709265451085497679894514943881398285,589821657067000258287580424706454037550831091684070145030,4600107877883640666923690663162096570633673448303446054,237382213357680174055634633658955657558540177107851286,1273217845394989171015705684416132466810766896039737350,4512242869652569571237080905910153348549659153020312632327,3784560643985745582679171529501409961105039906838538,2248528121138374792903843251610688925803696672131078,2747574067143231027670384280068268247136491283921265944590,315037641333331874664521788429128558400070509161093146] (by decide +kernel)

private theorem chunk_17_2_98304 : ∀ t : ℕ, 98304 ≤ t → t < 98816 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 98304 [2385913571974634244611913888267422189083838396770310,1916746616801711046202459084211278219427992963723048970,2749107310298566269312920306883322441983812450100190386181,4403066105073475843977126501335248475640811251718,1207459943937978154537936804398345788103751247217202562118678,20482451159387262514737106745591831063107058276366,2318684481391661835400472934953668746436349975877638,4981893359788385649125311158774198266219557325540698119,2690473618945433772689938467413282533716364327857952773,1151244209619791025179620224085285788490427433262053382,16863065444373711148714936336898150810846198477455632418,982713702045645286258078558565140449500943917489030436874,1151247128699445543649059424071479798490384618074711046,457454301206165514072562033587829185004835398843062,1963713073251942243220811466498478897187127634541673452549,4711460322828220251240445879893552771482643343366] (by decide +kernel)

private theorem chunk_17_2_98816 : ∀ t : ℕ, 98816 ≤ t → t < 99328 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 98816 [1916744421251183904350918027811781833615261275913218058,5369350215220597184888585629569546758463044964697774085,653035598262373875375849341618162569688202961990460658694,17225993345482337359965289994016300982368097279192078,4989219850729999037925163149900919537034520134509679631,1153495648970916226471803105018323132138468891784393734,2683004616231416869170596204717783827398489454931884174,2159670277507717550387565985942736786796543601297786409989,4408833635300438037943026061611168434593187534854,6514233237894425777356891146243912158278146370406721562,7317503110066632546148848094134818854345021331466,2248530992212002780208963550490231808833294091913222,4222221966011728450221647572501325457681377443952220558,2686732171937003781999412896327349009503649892791228462,4485849258840919382998982122004777710950887204870,1916745517207717169595345191424122121600621182615305226] (by decide +kernel)

private theorem chunk_17_2_99328 : ∀ t : ℕ, 99328 ≤ t → t < 99840 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 99328 [16479168852292869381411987835921227362582277460596741,8583012927848002332949978586329606169661876230,2158331029120030994870586556251929511531209303511037143314,7445100899352770974398210981171396453552305929140049925,589628602386009265580919893557160774629868147475468007430,21963923124964381661475514937605004571902885627926,14631003228889194735593770964936719927807295100954,4779962636903694485687820130843983126108743686150,124966440410977782943884907060310835349958742343952398,3753869101471770360243575742954328622864387144685578,4392074625287729972583693970367101584329968478214,1373691630922641884321330458047939676135094379804901783698,3835359563885227332645920660110152595765637942515603490,2267793110346187298345849990084570074622872662321158,981377260365699922759678271892228538918679918951605005322,20482445584190375787732140649127884217917840037902] (by decide +kernel)

private theorem chunk_17_2_99840 : ∀ t : ℕ, 99840 ≤ t → t < 100352 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 99840 [2249254594944572278114959646079247478966245298019334,2358320207392650238154080557671497866965175190722867928102,2782513145321363228015933701186353004036954425922707469,4398798314932260384713440922712305401300374464518,12731875810991981607530353253606498345886473945192494,3835381480710020020484666027324110641142819307222210565,4394904032450444156018160851645989485241931196422,2111558752513872142796259242123351749116362788919771883672583,3772868629497385178677377291790764533507712209655818,8577470408437426348360352265506360979837958150,3818538104749433942911871776690661315531486158650987772910603,9735798156634938941081078843583925886250049974835222,2258777186671338494445919210009714835600574720780294,14281294353002071229303787561051533605089597450,6676127133660509240543623692308504699647951129332172201989,2249254594944691880076947559324506760985394060777478] (by decide +kernel)

private theorem chunk_17_2_100352 : ∀ t : ℕ, 100352 ≤ t → t < 100864 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 100352 [5240223401246556716534471984595560506891742709037082,18010939435848965755582300810211449878381654557615726597,1151618362602352117126907167004859658998304522921793542,4215493587476180285384015356401981836707043294905378821,4118465584507631219973303438405584356953678032685263894878222,4685978933856375233506700207402569595282906979334,3731436228444316014767526536647263818952186978183935961110,984442623400134432010206010278180909770664290291480008714,2248525266502991099495295557829732039015717236922374,14219683757592043596522577555964486084327891261205566,23218902920546614279161934277062247858252196958181434,4394536070032376833557320634689889535669003364358,1916791918269640316206865191012694775440079362971633674,19475247208943727332732552698598092168282767535118362,2552516179821287945780033731521298349133102322825222,45647816388428221469066070849369646121691960893774859] (by decide +kernel)

private theorem chunk_17_2_100864 : ∀ t : ℕ, 100864 ≤ t → t < 101376 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 100864 [1407544284125624425773807378005523053698528764151314722592773,1154238094653348557101494076253459069702504473516075014,4219228825655727950732939713629127254622903515669497870,14180076045813062230253010902395106159369078495857611781,4426286756020747869091324359034543138586077841414,1373692750431468891310048820031216087958024720877195634882,7366029541178418295933649070361050724072461178890,589447324479505655882662301384751806742344575871616031750,75579368497901528950317879457678362023278758182521861,4216982846231503613189839397514774097032880045663721486,2271913574434996173823204478588765216841671387392006,7311813650139860007881195416618570499732195706890,10237651961490838953187601894705964469181858453526,2283599878555170590745689671274491601129574589537286,30797607696821761979871394610303654747061080565240730497029,43464365111783894296944665809688691035333385693173794] (by decide +kernel)

private theorem chunk_17_2_101376 : ∀ t : ℕ, 101376 ≤ t → t < 101888 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 101376 [4394510981705991542371307286250591371279013545990,5751724374357539108867533934429685192141942054992227582,9735795311203032858243850779797278577008526659426350,1165467541056553272581637547909555127246747916300204038,2158329762727616198101703619852972134872959809715627370501,14470404816277967158427267193287111768170043402,4391726176148004083104743625567951472548833720326,135442475571335378396751362698769264948084170249219086,48670593210038571459844215432435272642518051175360632894,301791762836664599392033049962234371916569702571879781378054,3743914134995059820281947814209766876894468367202314,62851710848366170709453888619949136887280720418821,1151618352611618272838784695998190257209687792675764230,30682056749132083813483201708691529813396436150172998,12726027661174848505571017830743704531367009740396558,2260969446804778394658719619517289564828840780646406] (by decide +kernel)

private theorem chunk_17_2_101888 : ∀ t : ℕ, 101888 ≤ t → t < 102400 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 101888 [68695300548843480779924989879211216469014674991138,10271905897975589754284905119606299646339029407749,2287985810706638723183290196337504764264303945587718,37462038354771995013226659625336997583929032346125245774578713,2068645593575236642124342333289260014923827070548056074,1151247863016992699521707309362752414676964602551576582,647449514059182927246009975622575227920363952286725,410777589874067588164055964941845938243575348206230,590609227780768399700080755623185949304919390714195879942,1916744433738903977263621968001955923576072970904288266,2158712099960286684750324334220838864912806487747804011230,2261677353991075806361736136324504462671785694862342,2550652134640465938873572480284685357958291991682856605710,44162212820014976584938780466323521255814002183772182,1155769014766742503669640555645383628855286451212923910,5240229836418209263066227810855340710573675672254570] (by decide +kernel)

private theorem chunk_17_2_102400 : ∀ t : ℕ, 102400 ≤ t → t < 102912 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 102400 [261163785105862572130375267096985411443305211944244229,1151618356893361358266155099038864744897806387386522630,3727605713949254319084397371056042861383003197034732757071,1918239535285557769973733945187926484930699130048616458,1151255904844117251647271686168589479561009342228507654,8233373050390420754201205129639994780149025280649298,2744350412429294740787986163398997417437431153585821701,2248523846913492001104220965333336410660205563488262,1916750311858526440593125307905190919452394694855638026,2551030952027529675245582179553067220031902790435242776694,1151992494534484297489905116499427674450745239690827782,76242780711946836887014857584207606612797346440427903023,11968217547227341482555893504944766677130402899695887194734,2320184518707167892919848295170632292860203370559494,26206920901340939123645983572282787415656326739536922,3835366865873280411826175869866015858523954604332292101] (by decide +kernel)

private theorem chunk_17_2_102912 : ∀ t : ℕ, 102912 ≤ t → t < 103424 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 102912 [1151618367600505989570300241755870514683758353743685638,51216791927413948002416710232638694185232746162190,1920484402194685559678826772329737878302439290700830730,589483053080173469056350721227095740545412110117449533446,5240217702012296660302573711306041622247482674138139,3729329957589363512281483740105937495960058747382497548710,2473596521431855719628012183682892760627297264871430,981373892151775190444364971999996371418941161317442022410,2749107310252891556914638627426549837449257323914765277198,590586404972088915286117505427880768050376331857689062406,3731053086660341298004948042075638573781513934008845605899,5251908391005557528885725077120849589447922030745626,301889841801167157678506342491102579638202045194475301586950,54080429244713116034308331386498548023964553222238,7490963782645086484220880070542775327879619684603926,589822402085476449841016780272293859565727336237308602374] (by decide +kernel)

private theorem chunk_17_2_103424 : ∀ t : ℕ, 103424 ≤ t → t < 103936 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 103424 [8823450109869549957699067996877695344785879798212733050,1967626620392755133693326829297748131947722762489960458,8577454074868820372014804865543070975591987206,19003810053173230032827008663769336888312384071714,166876451347259288231078268792790830816883389275052174,589628611882915166805395801884549744583767105299569190918,3743643587999596372758732161208184136716163861199882,11878712262433820543836040998617121569513037416927074350,2274830869010166203447796650503110723719402747876358,2683002065028596801196245561693650457797095128989448214,1407548116486927688562288409696854539227998892101789547501573,4425938306867703237460957008781086499086063917062,3337201732294585867964460581047778918012206401780712487943,7490936637096993871070775764004217825589126896818190,2258769356322868594931074103148265606481899101042694,72586287365706528599872952608852822721412046909351943] (by decide +kernel)

private theorem chunk_17_2_103936 : ∀ t : ℕ, 103936 ≤ t → t < 104448 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 103936 [3749497440869587074122754361892236211071720909445130,1151244936527488091507996903090555605109039896649054214,24849816597052134313511351974674008430393533949993,8839163000504335462041931232406057425732628518198581253,2249995331618162587845080731148592502886189667198982,1916746611718883046892001420271815389616863927729162250,4319915239580502745428882248184235726383819146656082827302,2249254594944570925773891667687836963415312516003846,44151238711801540134427175203451058936091159727442949,4519142653046615889624166985112314531927197455950816483626,4400261786372720409624680818460771020048736267270,7280488687636730457518191826610902290815047112358967310,4221105011955374591394874076704303063499445424904738890,2384448489674160272851714314256949956702101452326918,2683123727187606881765243847985695683243775938636294190,3767039742366798674895417135492199023643220362926090] (by decide +kernel)

private theorem chunk_17_2_104448 : ∀ t : ℕ, 104448 ≤ t → t < 104960 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 104448 [1151323857534368902323755811245361323883418111708882950,32178615875720328900996878865536217973795203639685125,14178203861857693898155876319087970042425459228161349646,2249254603307343731426782375004235056482527960115206,1916789733885863211822008249788145929697855820995255306,2683739016879954005941968804570486320114888629378095138,1154237361052567416952464399331195174874786553925756934,4215492114556560742902505066331502059037822578920028165,8441841723351671247467704232888549635568606095286999434,4394761865089475011881673741597550927143669692422,2550653066346510894402057667552624790921889749905094749206,13933643826679180636162455823901683512686800206455111686622,1299407954735973235150472935134149301445651662802794502,73944034844444946809470596350222760742979046105273084166,3748755272357928654621912196013259369731696315340810,4391659274000131845944156822514972132354092554246] (by decide +kernel)

private theorem chunk_17_2_104960 : ∀ t : ℕ, 104960 ≤ t → t < 105472 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 104960 [1207263782824183460820382437249027661717762229554150241221646,5696478049475468390045867341684992464124558335404751722501,4617169984535597287387313192502246572440305018886,981385493551772325873988608220498195160371556207665625098,12724566176268521015452502489371349920714274685065350,589628596537148555693457764356025125217444688124748770310,41390216875286785768503984827783895784428086780054267271202,4983230618801138191705176623524674075150088251474188302,1157236366338340599010947108053761952932462230369466374,91567735130093387919294082407060366738709984589149908999,5251925405805209347132344135450431723620126087453058,590586779119366833842993909814644693670370215510329596934,27969170816439484405567750006327168158855871518350518298,3755349156402862616747378766510180295565318041901066,1151400586380773401700803125028014756553857797539793926,1962936350169228639099850959581703012584083804453303531974] (by decide +kernel)

private theorem chunk_17_2_105472 : ∀ t : ℕ, 105472 ≤ t → t < 105984 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 105472 [7490945200547758082256135308679670379751155162945558,589628598365452500925740919155804952968016721419442333702,14280858791572412660804160132031067445293766666,5369350215217111339633242366385045159930487400388630926,1155733938726051441513611071663691871239186840429848582,3335291160338517274767214292478167678770569991627252710414,200241428229877746401675689342667778596130335496658,2259002691819024238264317752778102924091986518841350,5240397533830503965707313341665340765101063260879054,1963766201759811345179211930709072675865218960944311310362,1151618359037019803943544424271357387118668916944947206,5755465984126564133128382072949623929228119695123556374,1918239683488387575348079829297230649037152547553417226,4391667636716004216037301033164967358742883489798,5689199072175178299247218613016542055643682091906478721722,2729384635721565751051723316459722873714539836330743846] (by decide +kernel)

private theorem chunk_17_2_105984 : ∀ t : ℕ, 105984 ≤ t → t < 106496 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 105984 [4597174578872008901926040898563212618189235038214,7311914008937771267638669873242638381543436860426,20307437739339518586412796101063370574575092528256653317,589820157201655960991408469502229148626805845916905387014,7280482465537509650828904177901537573968931655735330821,373986292848294856796319302568075614224247691350,2249254606094944846226492516142581958477985246885894,3015853720708259107587344514431185144933417279094077720637447,33981344512007656450015277576520897995732080924706,2561302316617585842596814192815762913140137965684742,21493476647473867531753682921337198253171082479364220942,7591534668437915903683366408297266902786596935690,4391670429721203186713758786312674359732772837382,2682991462004442335870904971480445778864651975371274722,4221106473455620164761203870063151933132184765651227653,4393076382542390323410525924631344762277156890630] (by decide +kernel)

private theorem chunk_17_2_106496 : ∀ t : ℕ, 106496 ≤ t → t < 107008 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 106496 [981375388547121099282589292552552813181749746589417630730,3339118093459141059859730136369902136488532178152193005582,2266061858931656221621703874813594634797384343885830,8444815886319179837033726284205507122820663655041882138,2688604355840713846623964503684716432880504342008830166,2261678781242179315902915208309547867902453333636102,23371698803139597256358323942640816135548206408410344522,12728950658879821030820590315911942665125063020256154,2250003895109823156711459647588437970168875770365958,4215490291251454338759091631092070834215132995644303394,7445955436573962304532645181761874425344327424010,2248535279530171498497669741539594920920856731334662,27688882847233603682026251429274622041291251855624214,1963708583518905041173961030243072420614109146910955673605,1151618354044440469987410532570331930712824183498221574,3743643587951959501132525790881161544730038442694666] (by decide +kernel)

private theorem chunk_17_2_107008 : ∀ t : ℕ, 107008 ≤ t → t < 107520 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 107008 [19028423007600432266907303800470066621016736462967750531098,2388827996585863684299306206331406694524630250574854,5240230537484964301931375023350371368909948404641797,69251366872674475648176526044805447509832648828908179822597,4403169246020003471263147512109365502294289836038,2355255217037395898806788466773463580237633565150058592294,3835359558176233132413855816230198722981434431515924494,591737086863244483202560331995077174931450429328777627654,9729989316363414946003944673200987925938762050182151,503934244724041038266297367515125096854721378663503473154058,1151244936461983735873120103534680272493947903257097222,2012105920958659810415393331600494001506633682439605081622533,35509263177600430328812436933532760326887256252194682320909,1151995417536021819461163748677770149760278274821335046,1916745517023736021624390803864665035611975230077069322,16083658461824423613502034661036985214542504008038] (by decide +kernel)

private theorem chunk_17_2_107520 : ∀ t : ℕ, 107520 ≤ t → t < 108032 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 107520 [1156482227564364830577031734162628863379586815248840710,77075947597591990796453417948031119160389512252647926,38746771318031524091110860666668052300562653483440805910,2275156281198951860276810280487736854664556678493190,8240681294550012170237858387070626258025958967629838,19043770154715854479155502776471770066585558981174,301791762834840044933136936507389938063168880915181317036038,2682995865062184628883488226304747945379208614236924130,3749484695306998266522107219645850617271126145898506,4391673211870167427897611412631790031053693388806,8233373062234975362626392185424835134011139862572058,50140469567107081875501655234902508663269174968064014,615106708500399304464647171124797231953424508924666587142,3743643588285433561038238345247076767324592868026378,2683739111435442676833868602658663210425809132919461893,4451592526633479809392496003234221331980398647302] (by decide +kernel)

private theorem chunk_17_2_108032 : ∀ t : ℕ, 108032 ≤ t → t < 108544 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 108032 [360305935192676875899462426588711361569380735605755310962145122,54151208898519984506171141752580677339763695425582,4394555583203021753986981116003185512925706364934,7287961353706004352401776308113572690740644516357236781,57855450671654589016199080433645005182232102743692024082,4528714078768159037192759324528765103699899987974,463300310564860347073795817476073938673136449895447,1919742689729404458712847528815036105367756838775298058,4391664849096038782641706531382563564711582066694,2685984981181461332726147657906696945557772854125145102,3342948022595505944911463373343593693346188674214597236854,590978508322472407740288816199842698479605717392696551430,3743644344761037798097710583371401946520130980689930,4512625244335885531938278720448634259850076815107841595397,1153489072210066470878726053850598926727877095425317894,19003854605662932497362607610561340257288135395333] (by decide +kernel)

private theorem chunk_17_2_108544 : ∀ t : ℕ, 108544 ≤ t → t < 109056 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 108544 [16086512943579931884935510114893596426356175935502,1180428202567078142869411765052609487579952090323904518,11877972384479057422707145731684896535450080147133701127,2685611200525096748361005516214805065360459883052275734,594418017993474525414442527660411586310336928981382652934,11111720225150741793853973611830608644733926871833549887,3755330623793511811095059218644082905795715783464970,2248528120998178459030423941521138655536363920857094,229726869187676206111644849422617344986156927633352750,1963705590363553878185051762149202806051559534283665184773,1155764630258709783035389654831449699808389211448420358,7311799929954825794890003735596675160125840656394,9731410803501687101646897374182269977783039626844165,4393075380751185691977260055973976624082717505542,4497776040345187569135140916855019633459254020573198,6481883324586003745985182620145720489057803561304621848634] (by decide +kernel)

private theorem chunk_17_2_109056 : ∀ t : ℕ, 109056 ≤ t → t < 109568 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 109056 [1151618369738768888616989624737820377169593654214416390,5240223399854056762651295866175476348606454133962778,149215665571511967384776749332247035722831207277271122,4393075527753090028345475758417770530925216618502,8812975450941841092983006953138154552157595887599630343,1918239548491526806858734009018809147453868693895780362,1151253344361758626292122787504117631985946939990571014,603681219081822804391778808027006246040764674392901198018682,5514978572835764543791241578797094046797302355466245,1156482958313455535855106978580875968283149520280233990,7311813641973083583291989517371017997703373707274,18008694427331242842270059661305444534572524001907709957,2249985340930540210708024099088973292940434852557830,76306594715330442893034368580174599634040811722993044580357,5105334918339857250232747901189260905490177735178645936154,590589023987308923801260235028567774394657781219926751238] (by decide +kernel)

private theorem chunk_17_2_109568 : ∀ t : ℕ, 109568 ≤ t → t < 110080 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 109568 [81565680638640555479268655560709491240477651379436606,8247986635333291535049750808885353829206993345189926,4403158095666044575715802270473785762498654267398,59925959570225351321546049808003035468668862474254,3761910214047600838740424315674950247196864892901386,589441897193888523637095638592052226809918829601005523974,5240217696437166203785381146200252057603735009905671,1911309474497756821634073176210937513441658009010683388105733,1151618356893359993148967933732204675705397182780680198,981373704717937599925811622305369494972478145534770591754,2749107310195089072749172639962916052713156180216917268494,1185665492261731141674454865796142961084752120463264774,2158332527159209259392672929964667524501998676069792660538,1384801845428587555783769861719395457777813441745316231189,4565775129760036941897102238247162352967237015558,52489102386154824145351821549471374938001110536527308822] (by decide +kernel)

private theorem chunk_17_2_110080 : ∀ t : ℕ, 110080 ≤ t → t < 110592 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 110080 [279644926412170154141966487247600395907189101828101,2249990339039483275826616405629975603232608568236038,6482648829183207110114960929314016899592409468506777594885,982715572761306943106539563546292595751265249259495102474,2248528848552645160865249815781759281405572589565958,5246064416024314884532455842556969079100470695356490,124985429916443617660734788929822528737477464739026990,2249254596349251218548128078070255215826379420477446,3743645734376222903652574800343428421637009456646154,7281225639839993034424619074287436545496544886075168910,1151618352611620991773351367827349257974840880356406278,1373697806314230691577300736237103762031715431923614496850,286604126983224214652240634310948961825321814645020677,4408777894325152127955656148707936297775655876614,3335287063748181944550163766554863547999699785389037332487,21705493716765502407143297870094558208270497398921230] (by decide +kernel)

private theorem chunk_17_2_110592 : ∀ t : ℕ, 110592 ≤ t → t < 111104 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 110592 [590588280443418115487275277698175036656953310848189773830,5751724355092498503481619171083738390569620170939066373,7351757292937059981120470325104557533194528757770,2248525266613041872941427694245847888488159542204422,268637888817606681721446263739636564748454329489305034,7491139306233966092749239596513542509473308375783446,1151995055015450875776289269005618146466867800319207430,3743665707481141360375971193476797824554720605263882,20205379582619887192692217187327832031623967959384778086494,4403066105084102223032645014953754053079281448966,35171772652040313091133870328169019441974305990642693,19466486762360839019246528561910346022828323839686677,589628597270753526748007505765775487778213192119263520774,2158331590156648114694763401800437064217872768326090894350,144432170704170577897766772979950151803585025867258530,1157982462561863178720998652122902118834607049761889286] (by decide +kernel)

private theorem chunk_17_2_111104 : ∀ t : ℕ, 111104 ≤ t → t < 111616 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 111104 [10234858763199378478037268231138665504773656029206,3904403769185864012568726501577380128684518760519690,1151247128698407329173365337603953953885556452040398854,201291893359642095086704632030715702755594309150453765,3835359558175559209167805158041906521518861511672469518,4393075647532477804606668596174647853052466309126,1916745517020949790268166205106896448909933469711230986,2683739016523127766979313285376636113331112840516343813,2249254594944676349917043659882999163303107400710150,2310269020103698576906441799646169485246067101446505683758085,9801562967109709683143502232750963954721757295810598,589822406086588693477011289824029658969262997985303737350,5689202437462174649475364136049109073160527660147180313607,1507585593407489795883569063127204437622908564856655498451078,4443045766048087917000587384519279354696477718534,7280478814281794919220803110187074368452096196746422298] (by decide +kernel)

private theorem chunk_17_2_111616 : ∀ t : ℕ, 111616 ≤ t → t < 112128 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 111616 [504329437010542846715797629951035022673914446763544166799370,589463971743700857974087801807747735241618386962928901126,5373090199439519087865430702317621985788997787050847246,8240679126475592884396269444271933006415963910839018,1151244213200371973448637234541304861296869533682771974,14280984068652559224242903581085745630685444106,10487012139095920595605770436357760500654115204896790,4437320049698927726214640002877793346419041540102,59117126803389885473853231375173853074792419284749317,80841759895944379758560914340823580319114229274843813902,2289450166846851883268331933941502501050400295360518,6522461865000223176470746764609201499930127372645338181,2685984041468130645256534473358915611445546573494229018,4497267240398506100148012871656813792455431322630,8233395889835281202491587555245395005352829130916869,3749497440926750405956721272504198798210559224322058] (by decide +kernel)

private theorem chunk_17_2_112128 : ∀ t : ℕ, 112128 ≤ t → t < 112640 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 112128 [589443767915984308555289647980364230648393192439343507462,3335285919392396952637287418031025031075523043528661806102,14226998397143603675534579110771972969187524105739154,2581759057787610458965872854713973532383945697536006,3743641447756218563677235029455269844781857901676554,8043494971770044170189881808354596454776250820587785558021,2249254594944588200303418748859667664287968927459334,27969175563457993160148393798330636925191844123962784782,27732751441069634018658236250913464600249329681188877,2258032179405142327070950195489329767168772401313798,2683005718792449422094270523589639686437961831437842910,21964034617801909690444826598679800633019720538158,2279220371786080045776096915577950043192485076375558,45647818533681913287954102841366832134051265161209918,3746561595844039215082871255239683791306089324091402,1151259551463362900838727501518166804317503477392616454] (by decide +kernel)

private theorem chunk_17_2_112640 : ∀ t : ℕ, 112640 ≤ t → t < 113152 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 112640 [4516457045142724940495072049714695840517822739639443663910,2688228749642900354660724912480196404419986028172948491,2252909771406696071778598553104028469074980415481862,502463336819603537476600039354818121534001861109666069625866,16083658456386562268462930621155000627054675761186,2249985340912845525031351180882339316749625919047686,39661509963663932988045434616006985677188715559042074,8827190379433131280368734004033520583116750938754258966,4486465316949626959127519032278824368651859146758,5752472641789924877943305505116673288433638209018153999,3835363942738988871991952793652324085124142339068008762,2258758632456765873084406803090794647118105888823302,33936157815497655495106627169812895536397600257373148030990,7323212102222487307736980702585251430054528817162,1151246764749915618248437742030646170742649004642817030,5240217697830906935590758305746663413789827992140242] (by decide +kernel)

private theorem chunk_17_2_113152 : ∀ t : ℕ, 113152 ≤ t → t < 113664 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 113152 [7491002290456064473206492146331983929232209554183173,2249254611670123648182511844545477181473811195766790,981373704717943872010398709026415161861211040282026145802,6514977869044721725748267938294189070316974264171894798,4417338582045724002347921157587893353558158891014,152101457958278557086203347655377936481933323618492640290,10511683496704336417183130016446674556703080454149,2254371273070497225456195240082451748924479659599878,3727608710034032086964529773684910559175403713138001458197,3835521785032996161976033219048075506899990839816100034,4394569521162137730893297490562304962496468940806,9729994968208528915478124751210856232615133400042521,3758279295926018126455250234702088818615638531512330,589441718524601703600506771212008843534476676284271310854,4512242496239614894638275207342717550593630591685847166206,22615908802678446488583958950900069273773884414264088581] (by decide +kernel)

private theorem chunk_17_2_113664 : ∀ t : ℕ, 113664 ≤ t → t < 114176 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 113664 [1151618358320607682544839205618131799056051474754709510,981373892882526019489092587625682748846422567731991690250,5105319204272849112831127797582060148221784782120497977349,2252908344162326442855653343506928999690177298397190,2682996573690659964033658002380852246361238577143101514,1107320457475226822821839200440447378971793345189461493819409,2276459358337621797832518165883347374172443128116230,103771088968217947283878662865609004098078661184246,37127962076235176623182056180733561469296187406,2472313422994390023429244922855295720787505536100358,54079856277288949901472127624158849652694190139946,14336599845437249093447135563459347888507721738,589437407464248180617665056918239334256985394594364535814,8837328222612321485626925873876413095266685337194408876058,62860274318114416091254544518195678975657957661154,589891992929243235720086745862556066229069279727356749830] (by decide +kernel)

private theorem chunk_17_2_114176 : ∀ t : ℕ, 114176 ≤ t → t < 114688 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 114176 [3743687116196532145116611731114571341464562266354698,2211796602671785242729496863492490240034410482716095519135749,1151618352611622352908011980443785734497152160120190982,21702573562398703812739225300254891180815271044618262,25675661898936149514956340853375132227380666398307003405,2249254764988323295339377087533765691477166120785926,14238684135380925158902541017601865968259188295587854,59127257408217072298234842247541451645960879024904226,589437041171301175812760176208062867616029171762581243910,5240221264634608251946744315345130250715364201605158,3824021333302331380474341998220439750031978024409098,8577960414988682305356105243317477138575452166,6081517929538221936886009470362095048078356213799425951769,3835359558175560562324382535985787188119613527556102158,2254386972768670666267479933397050434409184280717318,3743884097285073990685682552660267857688697503832074] (by decide +kernel)

private theorem chunk_17_2_114688 : ∀ t : ℕ, 114688 ≤ t → t < 115200 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 114688 [2683739018674457884585568150631956947101010072313010222,1151618352611620313887194299826941098787134125935835142,4981736961986218589792601694280206139380438747478771719,10010843043481220846626794916425940657234502344885699352922,4394519344508024877861961996907223800891560702982,395255488551963451947931424124065742550741587772253004337123960839,2159095965767223477384233997035557319749848751594055668741,4425913219127515277045999804429594962756311726086,169863763551942171293350237395620289509575864036108322,1940688200077895345752791415394569412142919357129824266,1151249320951901543984630244403124125768312293666371590,5368600466307891404132854156837141491042839234594494478,33643117465559361864948797926596013610438500554790,2543751451730848752197662649672236285239062228379654,981373704763252016935308000976038604018216638309656967178,4982482328178786603610159656718526416533467605733742597] (by decide +kernel)

private theorem chunk_17_2_115200 : ∀ t : ℕ, 115200 ≤ t → t < 115712 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 115200 [4836949403656168128420134577821788587744154585094,2158339819685756857039459482597787364769858395370631475205,57476054264748018121198656316441965359394072475092275697678,2437076142315825935138833954021501813038933814200326,4600107835073178869284044730456025180700034576263687190,1375994859948738010057585508571714912968104934001164163166,1155734669480013256308400634878653498933373686792607750,12723268829016012229620384702337534196348347066886190,3750946142577444602122795355969677598603730787244042,1151247135834295312833929691614554339668531607580481542,44151237285947517715684763941278792172997930934896698,23394989603996475739543233729414927711526881120490501,4537235764577241928471524305773730216133793949702,7311799704007334140421618408866614583729189922826,1407542942817691747312150318193231025368927147700432529266693,1151618352611621002407175344010208112375753545470712838] (by decide +kernel)

private theorem chunk_17_2_115712 : ∀ t : ℕ, 115712 ≤ t → t < 116224 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 115712 [16281813678838008443698386907088276228458797122938882518030,8437343967762516138585138766421521169641940993913657370,155120475696474621232183143815537194357737115377281433216228358,5240221983755382753512800151108930272141346059860102,27809925524149744109279219138493206452654061918590,2252921909981669790075751315427617003524047656478726,3315585330444063796572270773922467569158326377905550753015926,3746561592354138476011346764242830623119446347094026,1151293166018792359786415082018784910665194434928319494,4981734772237718143247609887988468377371603299055716363,2688977038393404592735630870483869909027591063089453078,2248523846913491977754088551894809147391278770563078,7312167663580850931130675547551376737977147349002,11112464491642326372091617492079710832394038121642072069,2249985340887664646133654661130815564484304312195078,73177789630215059167674755542112926127117810596727273010] (by decide +kernel)

private theorem chunk_17_2_116224 : ∀ t : ℕ, 116224 ≤ t → t < 116736 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 116224 [8044644342146524061987579357711215806011460012685713742861,1151618356905905247642343866780365200970656120073893894,8233374715277727820017519599740560280165510977447974,37167135014393298932516083236943994200954842940315801605,2345010065033296055107875987586242777126941403147270,60151576069930999853605647270913904153381590736046139406,1926100952595760626112975589755223741259457277651326986,2248532402779362882520512996745253765154418732324870,5240217959864686949571732090447490597039769866219531,12728952082640983289724829559304363409594173018347582,4460158805818043681489090202349115462605481191430,3743645763645950970233650321203111261796602428283914,1407542942818789304969230929649271110880058383322234379835406,2258754350711650061021375328869301338245723909683206,4989218043833024917399484969757279927123662973877359621,5247523879124581962465259081129195006147113551665354] (by decide +kernel)

private theorem chunk_17_2_116736 : ∀ t : ℕ, 116736 ≤ t → t < 117248 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 116736 [9530800043038510929122885693512181681995442182,4216983955572812729354345553298416065510477531216706354,14630830397444037520406435264505079209552987035806,2249995331634505446036775575972627913247388510562310,16475453519194017384846621012801115407054562556890851422,7381843548558934774555066123810314221293188159498,2248530982455073352550540363538612151918616878528518,5366355599797132551569376767532196089727452318272633935,8241425577693325060826319488338068036317515907864602,1155736132404360960485973908409929334745273840053528582,1916745517034886394243127223703164750575039609967949834,2211796602664476664107074148335037943914621251382082268043286,1154237361049424561036214612211933579142769152758933510,1373715197817093640075403559899670105856392107172661573718,28487371550210511906347133167584976203197649017378958,2410754802735096386875736030270983424337032205350918] (by decide +kernel)

private theorem chunk_17_2_117248 : ∀ t : ℕ, 117248 ≤ t → t < 117760 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 117248 [1305938968674380478630189708179918436462661239578261883756565,8814469471776353046240496972096050301370377269113001998,2254374586796039870015986546318940952914840357214214,8233376618067966006608107155946786370948222649641034,982714076183987128865692539181578094009226670006868121610,1151244936446989545286578292424264440507565906268870662,77075946177315966683613484938041862928470587159410710,514773736551633290704562520200420784045871021587258640555841541,2250205137028956507552480547799942267747315509897222,1916748073220520383118321978786023445559626592103196682,14573302926642951074945486985979816990148872455780833446,1160971960718643745361903357129975452298725299051313158,203153019095459289386631920452408617386278958442542,38226273330626625918585508540724763759183140898,2261678073182642867469507808395114907608269545572358,19478167413246138496757644536249547003937786341443598] (by decide +kernel)

private theorem chunk_17_2_117760 : ∀ t : ℕ, 117760 ≤ t → t < 118272 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 117760 [66624746535954771332030115209795403225959587623474181,2289490129774750799713736655272881702328331467240454,2682994383222960515541998955700977725473559185058703386,1922729270195412977743339342245820289561210877859862538,1151283666239337538541017356971317898904065700648727558,39661504266543557094919333152495312163809897633323370,1963704093785880390777853628894455237522425228365291067406,4400256211175802529491992753832457445948204787718,3743643588345323257540264449804195234863707492583434,2683739020806606625450856635878479702425295111427463626,1151618352611620313879405854829281335469403007154658310,5243141437731823442814479984548041578190584534809638,12813717750355029592727426996013913133048298651785238,1151997612643322331272772594800296860031725374424627206,8984585623756430102788957104573754119520068588034082,8445008804573034673053476747177603821873500203034173511706] (by decide +kernel)

private theorem chunk_17_2_118272 : ∀ t : ℕ, 118272 ≤ t → t < 118784 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 118272 [4702796483448777563283983639141039178181347653638,232720025979341572000210033217122100681242969789966394,1919736112605119521334344854406207506572622358776911882,1151281473991065659820170162639834446835330244212189190,16080807312074009562539207731256774837640267574286,18015429024731707690820720350793298598539715804608336901,2258765062035605300219044863492224601237769341118470,1916778768687501702486101654344171090681089349652592650,11878712264585492644887766731325755824897454684251363402,589628596537148552630916462087400499429484102167182727174,97924973685056371809897988653426781204220867569890,117621652996614518546460241219330406971974578250138523662,1155736861759639097586593313263874177117178970630009862,24849867040510201470991329779061439509019598273543,5558823640086658953400733621063010098771441899018278,2248523846913670095603597582516348934271339927398406] (by decide +kernel)

private theorem chunk_17_2_118784 : ∀ t : ℕ, 118784 ≤ t → t < 119296 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 118784 [3339117451097061865359953899594254146565141259509608529925,3750229618929126188077414208262293367055832882092042,4391673211875511596911714653988197704197170173958,7280478081746352788334593633564014724600037095088086057,4992211544580304628534990371724979155865818384450984142,4437699162364410637460316858657528189288085202950,1916744427316289360751415867306828658887973684643916810,2749107310302130207154957878975792156235107972025706094597,2252908344168595074943745622773219700577224016087046,4124546815840806872206639015398589740001648150935727164636174,4224094513554524742187170098463732072004067515319719982,1153492768424471380828695218021880175799842058906146822,5240226407665784619565141993325411893366842020871175,2944503484811199622415623476065163503369096866616144042006,1185673913732206341153106038334218530924199129283310598,8048222806298990524873934649569350541508751448154845189] (by decide +kernel)

private theorem chunk_17_2_119296 : ∀ t : ℕ, 119296 ≤ t → t < 119808 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 119296 [3746561704556095291689752472817600448493770365736970,2248528120993411880538319051482795967753253239687174,14320213957415214693956469056544560116532101006031505092613,20012139403226183411568318243921880806856857778,1164714135534905222784631635518310647819417701537818630,981373893619521211179641971429868296201335850394381728778,7281225639477602184501548779858672768476916873475135514,4394502618921220009390021272875565536056591837190,4988469954809388473006543591001194746788008266029131798,8437353451916115512192285244491783002563795251220196367,590970654578236093406475147919861177409608189770856413190,156384966710400962372562986150747109684244314712258,3835368327193724188010503873704271824559122224412366966,4485863196934301596586623187104070472402180518918,2550649138564251675860533272716321047514991706392949172238,988460934462600076538523073289050943811210944582076340234] (by decide +kernel)

private theorem chunk_17_2_119808 : ∀ t : ℕ, 119808 ≤ t → t < 120320 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 119808 [2248535986185343337063070866101934854001950807043078,2682991459149946954477810952508795716860596088628852770,1963705591094660503912118545184696352388331919504924743774,1157981728242526468244436697870297881251947649347627014,7311883421636373447898408141174219113645916331018,5369350215220621685219009007654785596281144218005542926,303067564250176031151984915720212227829034655992459541107718,311148389747497078294263553069885455530700335966,2749588439290068037138858836639000305692985470758164485,4400214397376902579358989854202977533923409299462,617416025439002330877558902128126504356342812615857674510675975,4218854299457591316311231571632541101576899136633968698,8583078261813129633125592002698405705121867782,8812976912421873215800604977395894205465879836448794790,3775076574151648524364716714812808484408222132738058,301794443860211257209851581902582649398892483895899704014854] (by decide +kernel)

private theorem chunk_17_2_120320 : ∀ t : ℕ, 120320 ≤ t → t < 120832 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 120320 [24849816561662885254225610227900699343643167709210,3137447324072156252926293684502185232694968301146008043188656133,4488709329412621838756379916025322621431686637574,3743735646108020544986223121780681428296669413279754,12651697189684043530211757952150276691009534393920276493,4425902068164733589306650002681166104949829940230,1373694810235874165950581575566878672781363090779181963291,349514410303891706195444135286614353960072273467430,2267528361475025974840454109135483287513242452813830,66599913858922526934031468776407434709403535913416726,1963704093917183693334797333748621144686963258695353374734,2364180856048508453398571711524243258678805591513094,27772840756962910252287510845706566866955852064914,7366029554773762224150227673379020443789763287050,1151244936454307646240443048228661722812329924549946374,1307108932303046081622471655608913003374320868725228307492869] (by decide +kernel)

private theorem chunk_17_2_120832 : ∀ t : ℕ, 120832 ≤ t → t < 121344 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 120832 [514774226758551526609675645045217092602439676360840991214671877,1151992862762994886079735759761978367426967358258817030,981373704716152843077669615975216047919926027486767396874,2613923432587319459054388253867181688158666978360120811984930,301889841427020777803397537699607552846954215287580779362310,37116821858917460575510453585253693101917259898,62282625174215918500392750364912977481578456361736298,1154240299394291282235872212488461107538063563680658438,54079857695565916899257905739454122000578303637518,252247146490108034015532761028214576318356961490901003,8594185078284995814050224679087939334462580742,2683044075349065509056320454617316406914301960704241669,502855367862355159318429770292986339870469717421543556913162,2248568839363830959181480847593064010558468965058566,247685801315561119955245019562485985451767641514469462,7281973927961190706156241632790189294917164450382354446] (by decide +kernel)

private theorem chunk_17_2_121344 : ∀ t : ℕ, 121344 ≤ t → t < 121856 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 121344 [2248523860851457728121125322603795931555914890356742,3743643587942428935214891367063836883552040548063242,2683739016879943776203313243857878786863205840002750469,661081199851919794264207231957892271318112786528979661830,30682044624500443552406667267257361306538374645151778,23204994449620302548414131087203140459692423046502405,2250008176853472847172582895318534191618219969697798,16080817882605447605837557739082663136637529135130,1005420136069618960054157914037255028291937689093173226248197,4460192251528575552888046451141106782848830945286,9205825630777805608452562055180400425678908858291988502,3750946114689914273454832958869898739054588892026890,2248592347141645245664365823577594835452283708266502,2684488403290189900673924430167159987550094027088997390,1005418797006729128887105304211180997321952975792950429620229,1151244213201765770023545279626063833718104303769495558] (by decide +kernel)

private theorem chunk_17_2_121856 : ∀ t : ℕ, 121856 ≤ t → t < 122368 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 121856 [14280956798210997656343127414930022455350147082,9971326570853730369064011580893727971704471533734861666,1155733938725018304702783928029331323505945654821246982,12723140329334572509130103000512323744441387708353918,115468624589696589821541163542533430392043943761934,1156111025063696446912165559986171156504570986671261702,11233836657578055795494422786704791069277207505438766,5253392616416940301893985029536384089594075029706826,2254371273133793728870193705979174973946620679317510,2747574069287674867397830609018824001311684079119686980635,503443654588105055896590288332119920520000100508424241944586,589442278645103812562274348317607727738530258296384795654,19003810006895194183412556343667661028285948848210,2160246085685390752925739539025745221698481024219848119301,1151618362602350759985124750008926259201735396238043142,981373159939454889024793307020758702018685405341892057098] (by decide +kernel)

private theorem chunk_17_2_122368 : ∀ t : ℕ, 122368 ≤ t → t < 122880 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 122368 [16476198884316123408816124749395703159590409035452520470,2249254594944596182166835133697678989459422393202694,65661802935625606213657656724191255782322362382,306062559779860262870981651064837850860824980848908350,2271912147193431213467221556767141937694807587194886,1373694994385258899423695403658462282128675593810312444442,4222227810588940760005944642075817127580769253036398626,8851781552262161836893775730406388649028519942,2158334210077452615772843545061833127087244069234700991495,7317503280346031182674764508424020974209496782858,589451624950392076025375116970984681932384707119377558534,559759415982664249275300982706967801591191398660118,2688603625081550096418465469896503923218897816568993986,1151244209619707937796337323473001989226270424729397254,1916746610292332592120133228340298637456371441140251658,2613923432587502280211673528000789151144960123210127609174570] (by decide +kernel)

private theorem chunk_17_2_122880 : ∀ t : ℕ, 122880 ≤ t → t < 123392 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 122880 [2249985341134713615947790413789778642165091045578758,98028043633853965951319051677856641607136191405185610,35179077314095713462951272584006879581211088141686842,1152366650013421930103471900785494527651914651855239174,151296637535922527426090746846250269364273731898,12755257684861796134474292124867436390776462840436882,589628664496976085380341545443621860732176474354198000646,2159095810093737669138306304902024276573821090488928708622,7754240905417033914136915016445876494971879561226,1151248598763196662018458390476342724913910543749755910,5240217717344094874715280311295885016552436510240791,5750986293194031830518279490588476655533314089230014490,4400236698023748622895006150654859883836238473222,981401205611380447658502041779174214894051341817637526538,8234833120597342651464676895559563977350980080506894,2254369845808504680174027060042768621479362997282822] (by decide +kernel)

private theorem chunk_17_2_123392 : ∀ t : ℕ, 123392 ≤ t → t < 123904 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 123392 [37859349396190545235794138863209752876220142910754754927627,5246807295555970755549373808689811198112936885229590,303067947748206914571329594263887018462615545769709784800262,4981738061687186364400481015556900324283000895772314653,41764246761814035454591849187119236815261079997266270254,8583029261261559429196661288327844103201089542,12723109647698052289410735581769663468744329742264358,3749484611664247251286507400972786791943341588092938,2248529548245879159205596189805310735726972753688582,8233373058053584312561159956110899864959781614667781,145302353577193912143369749795256378476085508276572133738,1151618401138038463713251193452464613483650135070091270,981373704714726292617225815040483166347533342619939661834,340537021927498824603671603606608563376602103159170,1151618352611743493425442918059630815987464339238967302,2683002075019330740541040261837416935797409057838479418] (by decide +kernel)

private theorem chunk_17_2_123904 : ∀ t : ℕ, 123904 ≤ t → t < 124416 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 123904 [9955020584671388070083624504774031886168203340027909,4411679767906392720282550204069874968799536493574,2160245154346980899264864624806449710536043155064842891271,7490936637079299228221055078327393323786009638344718,1254511723418016588736967608549623884531102055525260294,211767942785519871497008252164149067280091759308187674,1921980979120070677219998503671944953639998217188808714,1151244936447339345258246542459349201867601476539172870,57086583172042210857867763096390009354806485359875076101,7670344239036757731667062298713905097619304206814943266,4394589034302451799777196421745495898853556103174,7311805271026857160875913923951119711084445435914,7461531098353412464726938444014715587022731235201651841029,4400211610251641020073753903888145115214828812294,7280478811783426458270462528923618679416993112914922501,4218854299471507297298448704036257211654422995007445086] (by decide +kernel)

private theorem chunk_17_2_124416 : ∀ t : ℕ, 124416 ≤ t → t < 124928 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 124416 [154668033109615455928641320459218142600918747338671131200599046,68695002494157302858107836259013162336860778802190,21866258892683619298773882158716976856164428636231702,2305533823872669431048938810720010489252847334725638,703330592347774791960151828812016237287441757538354886355390,1922730729826942480752319661744610254583296765489846282,8577454074826805360559866066937349387382188038,17212839218168184673383403646459498944951052278967514,12726027651491773471732302152638811295701330500261902,605528425028528741103898519999447863113239676105488607238,3743650035632453097506073588881038344383659298646026,2683739019381798076750986041494785735854760471125039109,1151618352611620313905367338947869871878786766113616902,4219228827781265726314899313859169636559512292909136918,328525839944939347080169202303034213282227041765169234,2249991050027475142746108428667657985087721831421958] (by decide +kernel)

private theorem chunk_17_2_124928 : ∀ t : ℕ, 124928 ≤ t → t < 125440 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 124928 [96314858369426423127124765338543257549778018367371342276645,1953061645135652549180266338336324499271343027446320014038021,589628616998178102609257091161540395943336629783366744070,50137549681736312294518161779250311428969121499352095,3758253668871855750266748103300528687749360258127882,4391692725035572025259856822013307867034728589318,16475451330509673813614176995137285044457121529786259470,9741641308038930511809909889331595513889513616184325,2257327160161880742332767063044216897653582122199046,7311939696173085372623548747517067820546968795146,53132163422891904452231259684275270035349066549827589,2249254594944567093606546362786089254847574750943238,8987508615848037597057699939631650359993230157711386,2749108058479999317953388621946959869928220913200122566670,1153492364156546126864098668498916455018338983589509126,21702592154292734288906555633431127902636361715361830] (by decide +kernel)

private theorem chunk_17_2_125440 : ∀ t : ℕ, 125440 ≤ t → t < 125952 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 125440 [10249070337823835215741129117236309557199784384574,301791762086550133046031262618722334508819490644016211442694,2947564738101425925641219321726587305275125965726137985230,3764099621065835196869260329806285171664842167162890,301793293927340049645166134442567821105479258393114068397062,2356021456401329135102250462258452865341613200692724374539,37169760602072226536079251854628361137250387901827520586,1151618356893360009099705160688983403343058817171597318,3743641449154098526457329388858291516745574267344906,2749107310204363740204601574866276801394367781923250509850,592118900513668417782357826668883123654824822037795576838,4215493217107830600694905786973397431797516899144792078,27703499285983779018273914423224644476247027480533026,8600331939604895386296161863802324190033373190,5240236279956109100003964564068160283241724046751766,2748379973556289469698920510378140023321637174000894350341] (by decide +kernel)

private theorem chunk_17_2_125952 : ∀ t : ℕ, 125952 ≤ t → t < 126464 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 125952 [2388837987165907655924904709917865798750922097055750,9729977941589577746513497672204643259930538685798405,7317503119610480469420507142142877399418874632202,1151250424926601106720996925348651765744192621427865606,8246527277595326880006295749838639157511287263464453,10256211684541196444430443649915235292204968712298,2447289489171630393816431319658661267670607958386694,1916805098902082450743588733038724265254847638419815434,11966683557121399230516213182756876489236580275858546104325,8583012927583245899188711506463373855987931142,9203580785495962503279725717420137779010602887305783438,12741399109777188206612636062908086803681088069705733,1160603675389254678867616169336287653289727818607900678,54627282757612125048037659994562994735207623600175138,9941867049029822458098676154584051817486467125483722,590588652030148083931016155735203097473378421830450190342] (by decide +kernel)

private theorem chunk_17_2_126464 : ∀ t : ℕ, 126464 ≤ t → t < 126976 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 126464 [11877966532655499454188248212118270387326547958314313742,7391719991623905860362227423556450273464345958410,2248610901359588797653871053389666981013639277851654,10234800730083749996006252970252434957184652032026,8246584425807025190574506428912796267130909876033558,4393076562211480640784933543978596754260863494150,3743643587942428935100802695768096577259379793877002,2749107310191161005216972895575315248246535897085218134030,4460156012789697395639475751553350871247947312134,4121456400591460344456948937654627841483854379347189182475,10246215540195903153337722207275658736340096260182,1155734669485241015972952797105136736197284033154022406,8233384470475588100389263027932519572601107111750778,1005417263014610934697704145656290640853837253275601658189835,1151995421104494954540795833247024511965225212545419270,5751724364366805280701488140331833072222600715978156054] (by decide +kernel)

private theorem chunk_17_2_126976 : ∀ t : ℕ, 126976 ≤ t → t < 127488 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 126976 [1922729267958377989046500747205103489782445014285031434,589438905864725699615528201414228350695218972278792402950,59117014094029948588039536427461083016297126881659909,3835524707860555815248592258879644587501897554949314565,8600408162164677524084692003383735475723315206,1916813852925805660080977006776691296759055083137678346,97927750130583608421741814373456610410447046187222,2302599399831577142074578301409166056047261288256518,5240229836410042439912283930972456179266448999331878,82844489020741171462407982836368885561199434446,1164714136962486054254282840568375709940995228994467846,39462888832284660055414392771821215538006480467625781253,3835359558179786869557134667078730354631906479888668686,602464741996657262601312231429215225167624273168538035206,2944882870172371210658413285220881708442333619792839190590,983671885896671496802413068901210952163101743332915681290] (by decide +kernel)

private theorem chunk_17_2_127488 : ∀ t : ℕ, 127488 ≤ t → t < 128000 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 127488 [589437407460858644808730605640198981506032856700663400454,27202920138693233354667254533993717826751126421132816389,8265524654289801290050948754455729616309970313156613,2250003895104266983693516710072903281145893306247174,981377258355421439201577255376072866576772051446628662282,37122386225321545639923704567665371526222321686,1151618352611649590113680682768226928721333418481170438,2686733271215652204321929643540766496018370174136637586,1407622632593489655214172283398609194853935657149608936610270,2568596979577722937783838354851589540421211422533638,4600107835073877128040900085261233306692593668459812878,14630746769638950745037664578462461695594342651942,1151244216756064771737419606171460372839182586479699974,1373752614086597020903718659697119675932075514075696606166,983288013721730251433014436506675788135971420933323757578,2248720799429906722879239441543312579797210004625414] (by decide +kernel)

private theorem chunk_17_2_128000 : ∀ t : ℕ, 128000 ≤ t → t < 128512 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 128000 [14219683823100445388437821587292051631920646115694614,59931562052867878385453709226604590658529500600334,1151618521026844718137298687069323211051526272371927046,1916797035666242527687961696642250450718868761097559050,5241677766646813673561218355701555849841514924480730,5025346099109239407450352991271874190889917368326,21702640643040272966080394646682000621649083896970406,76308626107375867186428350301173868394246433931798779930,4394504023601948581620380488576205921624684271622,4985476829429730130553087184998656472960916244013288455,4513583428262731857764537598910630971596669808211942970373,4403194334363686903194204881939749611635210205190,6517972123388737170916135940482797223470904333577504789,14375626069640805748372332845563588796454279178,1151338472579313340391336819970151164061565486919341062,9729950748618389988792324100303911749560128019377166] (by decide +kernel)

private theorem chunk_17_2_128512 : ∀ t : ℕ, 128512 ≤ t → t < 129024 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 128512 [904961460743351675981879317407502492555443968058,1153497841219191513656122216618629056836697201522518022,7311833163291908698041609308103415922376570845194,4216234686565398879986522067616345221208323837177894917,1151618352611618272172872024103709402366428056732576774,2356021462255187982053239470074603277584970863287903286318,27970663730005413830848026496523985330233364287410149390,2261704471700648023180561360834046125214979865323526,234216614360325431211950969240316831503848235565328389,2688977072648046117296646900204855511675490549497862226,594034894087561745328920066646938516040080693590087461894,13414202059421975462393597488959634157555350679355168797,14303149684569379286035393652672198414310578186,589501386156534446154144377717757736555983507832028797958,16080806732232843158370358616056650516426255313090,16284489741318612666128572501650519811037179200621614470149] (by decide +kernel)

private theorem chunk_17_2_129024 : ∀ t : ℕ, 129024 ≤ t → t < 129536 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 129024 [2249254865341099876469168316747999937485620815865862,981373151170445073885056450358077737930633543867164539914,410689100606486475241222871268023110600957827749922,2249254594944798213126850002992209922386919231084550,66599915279185628310248839416646645176000558231914510,84566140635812601999687658966035893719304744206342218,1151618356905904848873945136395181030410630461111101446,1373695559270449396427757640601383858492195090936768768007,2749145472930127250740273958836763529166477909305441915909,2367001097467523748410579591059542691922807588162566,8043114093120108286409694303598753503459152930457902942237,982138642066080136532151009556242860700721832418421512202,1151247868012360308530251434623943415813367819597375494,23199149859166940577397188837744222049228354953948218,705291515612432835355067011724243049140489051528321352865818,4428759351132669289972176290361430694718168115206] (by decide +kernel)

private theorem chunk_17_2_129536 : ∀ t : ℕ, 129536 ≤ t → t < 130048 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 129536 [3743644309227392496976781312973229855053413468948490,3335668672056911341042936543974914111216237793517477305278,2249985340910143204515920446919808272672978092713990,252844359099211716415728238020134634047659053177890,4219230636104790603638177881106254241955139144154880038,2258029865702798736502765785977683543820537658619910,4981735503703554450935087773552913194996459485982133293,3835375634699123249360999747875377640014131279581681686,154567599482223415955699265881642250871142338467312392646776838,14219706592161263179313448061030532870848530754840590,1920490978560789732011260173058711703009192488511477770,2248528120993411851980700029004873279284358033783814,10234800572192251459734681167687222584304321182090,5755471640291178915552948158674949192414606401651872773,601315559234199582581761886831141273784816250444740306950,7312039442462736165867556008276536777355525384202] (by decide +kernel)

private theorem chunk_17_2_130048 : ∀ t : ℕ, 130048 ≤ t → t < 130560 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 130048 [42390687952828513320682026424968550966379105228814,591735776627738442181373155068619972731968071887093798918,12723133193096106329314724451628372078650111686630422,10428903082887868446268668251895075767262654765102,589628597267907048068227193149932498006484347615557212166,75579378488640822622789417692808713377356705057221653,2944502737248868366906423620459149623277959251435589736453,2250282208426117401734926724125941052995417822739462,8440326153290693099170220465536355482800986056608983066,7488772831830296148521225767744979094090939373578,2248542421343635308702476944757192134806807832967174,5246064415937202479236179772358119306817413551504446,27787089517497013653651998572087363550219346123458,589628597269326272939519093539671403158136038716895930374,981379507242493238204573149321750309903838712356300405770,17214299181063438690842500831721213396467616029088781] (by decide +kernel)

private theorem chunk_17_2_130560 : ∀ t : ℕ, 130560 ≤ t → t < 131072 → (2*t+1).Prime → orderCertificate (2*t+1) :=
  @compactChunks_sound 2 32 130560 [2279215373634282695383319305400194628243853965014022,10234808542966707584377484815819111131489316649174,32188844973873262117949078749329770182767255233763333,2252938316361827578987597167027420564600795343939590,1205890668504130771420499340008130559723871412595398156506133,4216982883342034326379275951367513721199903089716369422,2255837156081523161580181599896223913620155052099590,11511303819777282530760540714807735892928085711105566898,7451664590552716315084893279429264764272043366410,2248525266523217299880055969042212232842746786768902,1374458062478154596153296428155744374637132285166105942054,7491293448985171787903147462031770203985445367322710,8583029261121230507712715388802556129798268934,981373704716152843074346545985738042207780889156116306954,8437334452307359947464654577602572324971129584422492278,589628596537149600710243481548546546741118229140924807174] (by decide +kernel)

private theorem band_17_2_65536_66560 : ∀ t : ℕ, 65536 ≤ t → t < 66560 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 66048
  · exact chunk_17_2_65536 t h₁ h hp
  · exact chunk_17_2_66048 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_66560_67584 : ∀ t : ℕ, 66560 ≤ t → t < 67584 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 67072
  · exact chunk_17_2_66560 t h₁ h hp
  · exact chunk_17_2_67072 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_65536_67584 : ∀ t : ℕ, 65536 ≤ t → t < 67584 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 66560
  · exact band_17_2_65536_66560 t h₁ h hp
  · exact band_17_2_66560_67584 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_67584_68608 : ∀ t : ℕ, 67584 ≤ t → t < 68608 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 68096
  · exact chunk_17_2_67584 t h₁ h hp
  · exact chunk_17_2_68096 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_68608_69632 : ∀ t : ℕ, 68608 ≤ t → t < 69632 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 69120
  · exact chunk_17_2_68608 t h₁ h hp
  · exact chunk_17_2_69120 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_67584_69632 : ∀ t : ℕ, 67584 ≤ t → t < 69632 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 68608
  · exact band_17_2_67584_68608 t h₁ h hp
  · exact band_17_2_68608_69632 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_65536_69632 : ∀ t : ℕ, 65536 ≤ t → t < 69632 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 67584
  · exact band_17_2_65536_67584 t h₁ h hp
  · exact band_17_2_67584_69632 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_69632_70656 : ∀ t : ℕ, 69632 ≤ t → t < 70656 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 70144
  · exact chunk_17_2_69632 t h₁ h hp
  · exact chunk_17_2_70144 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_70656_71680 : ∀ t : ℕ, 70656 ≤ t → t < 71680 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 71168
  · exact chunk_17_2_70656 t h₁ h hp
  · exact chunk_17_2_71168 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_69632_71680 : ∀ t : ℕ, 69632 ≤ t → t < 71680 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 70656
  · exact band_17_2_69632_70656 t h₁ h hp
  · exact band_17_2_70656_71680 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_71680_72704 : ∀ t : ℕ, 71680 ≤ t → t < 72704 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 72192
  · exact chunk_17_2_71680 t h₁ h hp
  · exact chunk_17_2_72192 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_72704_73728 : ∀ t : ℕ, 72704 ≤ t → t < 73728 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 73216
  · exact chunk_17_2_72704 t h₁ h hp
  · exact chunk_17_2_73216 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_71680_73728 : ∀ t : ℕ, 71680 ≤ t → t < 73728 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 72704
  · exact band_17_2_71680_72704 t h₁ h hp
  · exact band_17_2_72704_73728 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_69632_73728 : ∀ t : ℕ, 69632 ≤ t → t < 73728 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 71680
  · exact band_17_2_69632_71680 t h₁ h hp
  · exact band_17_2_71680_73728 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_65536_73728 : ∀ t : ℕ, 65536 ≤ t → t < 73728 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 69632
  · exact band_17_2_65536_69632 t h₁ h hp
  · exact band_17_2_69632_73728 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_73728_74752 : ∀ t : ℕ, 73728 ≤ t → t < 74752 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 74240
  · exact chunk_17_2_73728 t h₁ h hp
  · exact chunk_17_2_74240 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_74752_75776 : ∀ t : ℕ, 74752 ≤ t → t < 75776 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 75264
  · exact chunk_17_2_74752 t h₁ h hp
  · exact chunk_17_2_75264 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_73728_75776 : ∀ t : ℕ, 73728 ≤ t → t < 75776 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 74752
  · exact band_17_2_73728_74752 t h₁ h hp
  · exact band_17_2_74752_75776 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_75776_76800 : ∀ t : ℕ, 75776 ≤ t → t < 76800 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 76288
  · exact chunk_17_2_75776 t h₁ h hp
  · exact chunk_17_2_76288 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_76800_77824 : ∀ t : ℕ, 76800 ≤ t → t < 77824 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 77312
  · exact chunk_17_2_76800 t h₁ h hp
  · exact chunk_17_2_77312 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_75776_77824 : ∀ t : ℕ, 75776 ≤ t → t < 77824 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 76800
  · exact band_17_2_75776_76800 t h₁ h hp
  · exact band_17_2_76800_77824 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_73728_77824 : ∀ t : ℕ, 73728 ≤ t → t < 77824 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 75776
  · exact band_17_2_73728_75776 t h₁ h hp
  · exact band_17_2_75776_77824 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_77824_78848 : ∀ t : ℕ, 77824 ≤ t → t < 78848 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 78336
  · exact chunk_17_2_77824 t h₁ h hp
  · exact chunk_17_2_78336 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_78848_79872 : ∀ t : ℕ, 78848 ≤ t → t < 79872 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 79360
  · exact chunk_17_2_78848 t h₁ h hp
  · exact chunk_17_2_79360 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_77824_79872 : ∀ t : ℕ, 77824 ≤ t → t < 79872 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 78848
  · exact band_17_2_77824_78848 t h₁ h hp
  · exact band_17_2_78848_79872 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_79872_80896 : ∀ t : ℕ, 79872 ≤ t → t < 80896 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 80384
  · exact chunk_17_2_79872 t h₁ h hp
  · exact chunk_17_2_80384 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_80896_81920 : ∀ t : ℕ, 80896 ≤ t → t < 81920 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 81408
  · exact chunk_17_2_80896 t h₁ h hp
  · exact chunk_17_2_81408 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_79872_81920 : ∀ t : ℕ, 79872 ≤ t → t < 81920 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 80896
  · exact band_17_2_79872_80896 t h₁ h hp
  · exact band_17_2_80896_81920 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_77824_81920 : ∀ t : ℕ, 77824 ≤ t → t < 81920 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 79872
  · exact band_17_2_77824_79872 t h₁ h hp
  · exact band_17_2_79872_81920 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_73728_81920 : ∀ t : ℕ, 73728 ≤ t → t < 81920 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 77824
  · exact band_17_2_73728_77824 t h₁ h hp
  · exact band_17_2_77824_81920 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_65536_81920 : ∀ t : ℕ, 65536 ≤ t → t < 81920 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 73728
  · exact band_17_2_65536_73728 t h₁ h hp
  · exact band_17_2_73728_81920 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_81920_82944 : ∀ t : ℕ, 81920 ≤ t → t < 82944 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 82432
  · exact chunk_17_2_81920 t h₁ h hp
  · exact chunk_17_2_82432 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_82944_83968 : ∀ t : ℕ, 82944 ≤ t → t < 83968 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 83456
  · exact chunk_17_2_82944 t h₁ h hp
  · exact chunk_17_2_83456 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_81920_83968 : ∀ t : ℕ, 81920 ≤ t → t < 83968 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 82944
  · exact band_17_2_81920_82944 t h₁ h hp
  · exact band_17_2_82944_83968 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_83968_84992 : ∀ t : ℕ, 83968 ≤ t → t < 84992 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 84480
  · exact chunk_17_2_83968 t h₁ h hp
  · exact chunk_17_2_84480 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_84992_86016 : ∀ t : ℕ, 84992 ≤ t → t < 86016 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 85504
  · exact chunk_17_2_84992 t h₁ h hp
  · exact chunk_17_2_85504 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_83968_86016 : ∀ t : ℕ, 83968 ≤ t → t < 86016 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 84992
  · exact band_17_2_83968_84992 t h₁ h hp
  · exact band_17_2_84992_86016 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_81920_86016 : ∀ t : ℕ, 81920 ≤ t → t < 86016 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 83968
  · exact band_17_2_81920_83968 t h₁ h hp
  · exact band_17_2_83968_86016 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_86016_87040 : ∀ t : ℕ, 86016 ≤ t → t < 87040 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 86528
  · exact chunk_17_2_86016 t h₁ h hp
  · exact chunk_17_2_86528 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_87040_88064 : ∀ t : ℕ, 87040 ≤ t → t < 88064 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 87552
  · exact chunk_17_2_87040 t h₁ h hp
  · exact chunk_17_2_87552 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_86016_88064 : ∀ t : ℕ, 86016 ≤ t → t < 88064 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 87040
  · exact band_17_2_86016_87040 t h₁ h hp
  · exact band_17_2_87040_88064 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_88064_89088 : ∀ t : ℕ, 88064 ≤ t → t < 89088 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 88576
  · exact chunk_17_2_88064 t h₁ h hp
  · exact chunk_17_2_88576 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_89088_90112 : ∀ t : ℕ, 89088 ≤ t → t < 90112 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 89600
  · exact chunk_17_2_89088 t h₁ h hp
  · exact chunk_17_2_89600 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_88064_90112 : ∀ t : ℕ, 88064 ≤ t → t < 90112 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 89088
  · exact band_17_2_88064_89088 t h₁ h hp
  · exact band_17_2_89088_90112 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_86016_90112 : ∀ t : ℕ, 86016 ≤ t → t < 90112 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 88064
  · exact band_17_2_86016_88064 t h₁ h hp
  · exact band_17_2_88064_90112 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_81920_90112 : ∀ t : ℕ, 81920 ≤ t → t < 90112 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 86016
  · exact band_17_2_81920_86016 t h₁ h hp
  · exact band_17_2_86016_90112 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_90112_91136 : ∀ t : ℕ, 90112 ≤ t → t < 91136 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 90624
  · exact chunk_17_2_90112 t h₁ h hp
  · exact chunk_17_2_90624 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_91136_92160 : ∀ t : ℕ, 91136 ≤ t → t < 92160 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 91648
  · exact chunk_17_2_91136 t h₁ h hp
  · exact chunk_17_2_91648 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_90112_92160 : ∀ t : ℕ, 90112 ≤ t → t < 92160 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 91136
  · exact band_17_2_90112_91136 t h₁ h hp
  · exact band_17_2_91136_92160 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_92160_93184 : ∀ t : ℕ, 92160 ≤ t → t < 93184 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 92672
  · exact chunk_17_2_92160 t h₁ h hp
  · exact chunk_17_2_92672 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_93184_94208 : ∀ t : ℕ, 93184 ≤ t → t < 94208 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 93696
  · exact chunk_17_2_93184 t h₁ h hp
  · exact chunk_17_2_93696 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_92160_94208 : ∀ t : ℕ, 92160 ≤ t → t < 94208 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 93184
  · exact band_17_2_92160_93184 t h₁ h hp
  · exact band_17_2_93184_94208 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_90112_94208 : ∀ t : ℕ, 90112 ≤ t → t < 94208 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 92160
  · exact band_17_2_90112_92160 t h₁ h hp
  · exact band_17_2_92160_94208 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_94208_95232 : ∀ t : ℕ, 94208 ≤ t → t < 95232 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 94720
  · exact chunk_17_2_94208 t h₁ h hp
  · exact chunk_17_2_94720 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_95232_96256 : ∀ t : ℕ, 95232 ≤ t → t < 96256 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 95744
  · exact chunk_17_2_95232 t h₁ h hp
  · exact chunk_17_2_95744 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_94208_96256 : ∀ t : ℕ, 94208 ≤ t → t < 96256 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 95232
  · exact band_17_2_94208_95232 t h₁ h hp
  · exact band_17_2_95232_96256 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_96256_97280 : ∀ t : ℕ, 96256 ≤ t → t < 97280 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 96768
  · exact chunk_17_2_96256 t h₁ h hp
  · exact chunk_17_2_96768 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_97280_98304 : ∀ t : ℕ, 97280 ≤ t → t < 98304 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 97792
  · exact chunk_17_2_97280 t h₁ h hp
  · exact chunk_17_2_97792 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_96256_98304 : ∀ t : ℕ, 96256 ≤ t → t < 98304 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 97280
  · exact band_17_2_96256_97280 t h₁ h hp
  · exact band_17_2_97280_98304 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_94208_98304 : ∀ t : ℕ, 94208 ≤ t → t < 98304 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 96256
  · exact band_17_2_94208_96256 t h₁ h hp
  · exact band_17_2_96256_98304 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_90112_98304 : ∀ t : ℕ, 90112 ≤ t → t < 98304 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 94208
  · exact band_17_2_90112_94208 t h₁ h hp
  · exact band_17_2_94208_98304 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_81920_98304 : ∀ t : ℕ, 81920 ≤ t → t < 98304 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 90112
  · exact band_17_2_81920_90112 t h₁ h hp
  · exact band_17_2_90112_98304 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_65536_98304 : ∀ t : ℕ, 65536 ≤ t → t < 98304 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 81920
  · exact band_17_2_65536_81920 t h₁ h hp
  · exact band_17_2_81920_98304 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_98304_99328 : ∀ t : ℕ, 98304 ≤ t → t < 99328 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 98816
  · exact chunk_17_2_98304 t h₁ h hp
  · exact chunk_17_2_98816 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_99328_100352 : ∀ t : ℕ, 99328 ≤ t → t < 100352 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 99840
  · exact chunk_17_2_99328 t h₁ h hp
  · exact chunk_17_2_99840 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_98304_100352 : ∀ t : ℕ, 98304 ≤ t → t < 100352 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 99328
  · exact band_17_2_98304_99328 t h₁ h hp
  · exact band_17_2_99328_100352 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_100352_101376 : ∀ t : ℕ, 100352 ≤ t → t < 101376 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 100864
  · exact chunk_17_2_100352 t h₁ h hp
  · exact chunk_17_2_100864 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_101376_102400 : ∀ t : ℕ, 101376 ≤ t → t < 102400 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 101888
  · exact chunk_17_2_101376 t h₁ h hp
  · exact chunk_17_2_101888 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_100352_102400 : ∀ t : ℕ, 100352 ≤ t → t < 102400 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 101376
  · exact band_17_2_100352_101376 t h₁ h hp
  · exact band_17_2_101376_102400 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_98304_102400 : ∀ t : ℕ, 98304 ≤ t → t < 102400 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 100352
  · exact band_17_2_98304_100352 t h₁ h hp
  · exact band_17_2_100352_102400 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_102400_103424 : ∀ t : ℕ, 102400 ≤ t → t < 103424 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 102912
  · exact chunk_17_2_102400 t h₁ h hp
  · exact chunk_17_2_102912 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_103424_104448 : ∀ t : ℕ, 103424 ≤ t → t < 104448 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 103936
  · exact chunk_17_2_103424 t h₁ h hp
  · exact chunk_17_2_103936 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_102400_104448 : ∀ t : ℕ, 102400 ≤ t → t < 104448 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 103424
  · exact band_17_2_102400_103424 t h₁ h hp
  · exact band_17_2_103424_104448 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_104448_105472 : ∀ t : ℕ, 104448 ≤ t → t < 105472 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 104960
  · exact chunk_17_2_104448 t h₁ h hp
  · exact chunk_17_2_104960 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_105472_106496 : ∀ t : ℕ, 105472 ≤ t → t < 106496 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 105984
  · exact chunk_17_2_105472 t h₁ h hp
  · exact chunk_17_2_105984 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_104448_106496 : ∀ t : ℕ, 104448 ≤ t → t < 106496 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 105472
  · exact band_17_2_104448_105472 t h₁ h hp
  · exact band_17_2_105472_106496 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_102400_106496 : ∀ t : ℕ, 102400 ≤ t → t < 106496 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 104448
  · exact band_17_2_102400_104448 t h₁ h hp
  · exact band_17_2_104448_106496 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_98304_106496 : ∀ t : ℕ, 98304 ≤ t → t < 106496 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 102400
  · exact band_17_2_98304_102400 t h₁ h hp
  · exact band_17_2_102400_106496 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_106496_107520 : ∀ t : ℕ, 106496 ≤ t → t < 107520 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 107008
  · exact chunk_17_2_106496 t h₁ h hp
  · exact chunk_17_2_107008 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_107520_108544 : ∀ t : ℕ, 107520 ≤ t → t < 108544 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 108032
  · exact chunk_17_2_107520 t h₁ h hp
  · exact chunk_17_2_108032 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_106496_108544 : ∀ t : ℕ, 106496 ≤ t → t < 108544 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 107520
  · exact band_17_2_106496_107520 t h₁ h hp
  · exact band_17_2_107520_108544 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_108544_109568 : ∀ t : ℕ, 108544 ≤ t → t < 109568 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 109056
  · exact chunk_17_2_108544 t h₁ h hp
  · exact chunk_17_2_109056 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_109568_110592 : ∀ t : ℕ, 109568 ≤ t → t < 110592 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 110080
  · exact chunk_17_2_109568 t h₁ h hp
  · exact chunk_17_2_110080 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_108544_110592 : ∀ t : ℕ, 108544 ≤ t → t < 110592 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 109568
  · exact band_17_2_108544_109568 t h₁ h hp
  · exact band_17_2_109568_110592 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_106496_110592 : ∀ t : ℕ, 106496 ≤ t → t < 110592 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 108544
  · exact band_17_2_106496_108544 t h₁ h hp
  · exact band_17_2_108544_110592 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_110592_111616 : ∀ t : ℕ, 110592 ≤ t → t < 111616 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 111104
  · exact chunk_17_2_110592 t h₁ h hp
  · exact chunk_17_2_111104 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_111616_112640 : ∀ t : ℕ, 111616 ≤ t → t < 112640 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 112128
  · exact chunk_17_2_111616 t h₁ h hp
  · exact chunk_17_2_112128 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_110592_112640 : ∀ t : ℕ, 110592 ≤ t → t < 112640 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 111616
  · exact band_17_2_110592_111616 t h₁ h hp
  · exact band_17_2_111616_112640 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_112640_113664 : ∀ t : ℕ, 112640 ≤ t → t < 113664 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 113152
  · exact chunk_17_2_112640 t h₁ h hp
  · exact chunk_17_2_113152 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_113664_114688 : ∀ t : ℕ, 113664 ≤ t → t < 114688 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 114176
  · exact chunk_17_2_113664 t h₁ h hp
  · exact chunk_17_2_114176 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_112640_114688 : ∀ t : ℕ, 112640 ≤ t → t < 114688 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 113664
  · exact band_17_2_112640_113664 t h₁ h hp
  · exact band_17_2_113664_114688 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_110592_114688 : ∀ t : ℕ, 110592 ≤ t → t < 114688 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 112640
  · exact band_17_2_110592_112640 t h₁ h hp
  · exact band_17_2_112640_114688 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_106496_114688 : ∀ t : ℕ, 106496 ≤ t → t < 114688 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 110592
  · exact band_17_2_106496_110592 t h₁ h hp
  · exact band_17_2_110592_114688 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_98304_114688 : ∀ t : ℕ, 98304 ≤ t → t < 114688 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 106496
  · exact band_17_2_98304_106496 t h₁ h hp
  · exact band_17_2_106496_114688 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_114688_115712 : ∀ t : ℕ, 114688 ≤ t → t < 115712 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 115200
  · exact chunk_17_2_114688 t h₁ h hp
  · exact chunk_17_2_115200 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_115712_116736 : ∀ t : ℕ, 115712 ≤ t → t < 116736 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 116224
  · exact chunk_17_2_115712 t h₁ h hp
  · exact chunk_17_2_116224 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_114688_116736 : ∀ t : ℕ, 114688 ≤ t → t < 116736 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 115712
  · exact band_17_2_114688_115712 t h₁ h hp
  · exact band_17_2_115712_116736 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_116736_117760 : ∀ t : ℕ, 116736 ≤ t → t < 117760 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 117248
  · exact chunk_17_2_116736 t h₁ h hp
  · exact chunk_17_2_117248 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_117760_118784 : ∀ t : ℕ, 117760 ≤ t → t < 118784 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 118272
  · exact chunk_17_2_117760 t h₁ h hp
  · exact chunk_17_2_118272 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_116736_118784 : ∀ t : ℕ, 116736 ≤ t → t < 118784 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 117760
  · exact band_17_2_116736_117760 t h₁ h hp
  · exact band_17_2_117760_118784 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_114688_118784 : ∀ t : ℕ, 114688 ≤ t → t < 118784 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 116736
  · exact band_17_2_114688_116736 t h₁ h hp
  · exact band_17_2_116736_118784 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_118784_119808 : ∀ t : ℕ, 118784 ≤ t → t < 119808 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 119296
  · exact chunk_17_2_118784 t h₁ h hp
  · exact chunk_17_2_119296 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_119808_120832 : ∀ t : ℕ, 119808 ≤ t → t < 120832 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 120320
  · exact chunk_17_2_119808 t h₁ h hp
  · exact chunk_17_2_120320 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_118784_120832 : ∀ t : ℕ, 118784 ≤ t → t < 120832 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 119808
  · exact band_17_2_118784_119808 t h₁ h hp
  · exact band_17_2_119808_120832 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_120832_121856 : ∀ t : ℕ, 120832 ≤ t → t < 121856 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 121344
  · exact chunk_17_2_120832 t h₁ h hp
  · exact chunk_17_2_121344 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_121856_122880 : ∀ t : ℕ, 121856 ≤ t → t < 122880 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 122368
  · exact chunk_17_2_121856 t h₁ h hp
  · exact chunk_17_2_122368 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_120832_122880 : ∀ t : ℕ, 120832 ≤ t → t < 122880 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 121856
  · exact band_17_2_120832_121856 t h₁ h hp
  · exact band_17_2_121856_122880 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_118784_122880 : ∀ t : ℕ, 118784 ≤ t → t < 122880 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 120832
  · exact band_17_2_118784_120832 t h₁ h hp
  · exact band_17_2_120832_122880 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_114688_122880 : ∀ t : ℕ, 114688 ≤ t → t < 122880 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 118784
  · exact band_17_2_114688_118784 t h₁ h hp
  · exact band_17_2_118784_122880 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_122880_123904 : ∀ t : ℕ, 122880 ≤ t → t < 123904 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 123392
  · exact chunk_17_2_122880 t h₁ h hp
  · exact chunk_17_2_123392 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_123904_124928 : ∀ t : ℕ, 123904 ≤ t → t < 124928 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 124416
  · exact chunk_17_2_123904 t h₁ h hp
  · exact chunk_17_2_124416 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_122880_124928 : ∀ t : ℕ, 122880 ≤ t → t < 124928 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 123904
  · exact band_17_2_122880_123904 t h₁ h hp
  · exact band_17_2_123904_124928 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_124928_125952 : ∀ t : ℕ, 124928 ≤ t → t < 125952 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 125440
  · exact chunk_17_2_124928 t h₁ h hp
  · exact chunk_17_2_125440 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_125952_126976 : ∀ t : ℕ, 125952 ≤ t → t < 126976 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 126464
  · exact chunk_17_2_125952 t h₁ h hp
  · exact chunk_17_2_126464 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_124928_126976 : ∀ t : ℕ, 124928 ≤ t → t < 126976 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 125952
  · exact band_17_2_124928_125952 t h₁ h hp
  · exact band_17_2_125952_126976 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_122880_126976 : ∀ t : ℕ, 122880 ≤ t → t < 126976 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 124928
  · exact band_17_2_122880_124928 t h₁ h hp
  · exact band_17_2_124928_126976 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_126976_128000 : ∀ t : ℕ, 126976 ≤ t → t < 128000 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 127488
  · exact chunk_17_2_126976 t h₁ h hp
  · exact chunk_17_2_127488 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_128000_129024 : ∀ t : ℕ, 128000 ≤ t → t < 129024 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 128512
  · exact chunk_17_2_128000 t h₁ h hp
  · exact chunk_17_2_128512 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_126976_129024 : ∀ t : ℕ, 126976 ≤ t → t < 129024 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 128000
  · exact band_17_2_126976_128000 t h₁ h hp
  · exact band_17_2_128000_129024 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_129024_130048 : ∀ t : ℕ, 129024 ≤ t → t < 130048 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 129536
  · exact chunk_17_2_129024 t h₁ h hp
  · exact chunk_17_2_129536 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_130048_131072 : ∀ t : ℕ, 130048 ≤ t → t < 131072 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 130560
  · exact chunk_17_2_130048 t h₁ h hp
  · exact chunk_17_2_130560 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_129024_131072 : ∀ t : ℕ, 129024 ≤ t → t < 131072 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 130048
  · exact band_17_2_129024_130048 t h₁ h hp
  · exact band_17_2_130048_131072 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_126976_131072 : ∀ t : ℕ, 126976 ≤ t → t < 131072 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 129024
  · exact band_17_2_126976_129024 t h₁ h hp
  · exact band_17_2_129024_131072 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_122880_131072 : ∀ t : ℕ, 122880 ≤ t → t < 131072 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 126976
  · exact band_17_2_122880_126976 t h₁ h hp
  · exact band_17_2_126976_131072 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_114688_131072 : ∀ t : ℕ, 114688 ≤ t → t < 131072 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 122880
  · exact band_17_2_114688_122880 t h₁ h hp
  · exact band_17_2_122880_131072 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_98304_131072 : ∀ t : ℕ, 98304 ≤ t → t < 131072 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 114688
  · exact band_17_2_98304_114688 t h₁ h hp
  · exact band_17_2_114688_131072 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_17_2_65536_131072 : ∀ t : ℕ, 65536 ≤ t → t < 131072 → (2*t+1).Prime → orderCertificate (2*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 98304
  · exact band_17_2_65536_98304 t h₁ h hp
  · exact band_17_2_98304_131072 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_17_2 : ∀ t : ℕ, 65536 ≤ t → t < 131072 → (2*t+1).Prime → orderCertificate (2*t+1) := band_17_2_65536_131072


end PrimitiveRootSums.Witness

open PrimitiveRootSums.Witness

theorem OMA.solution : OMA.R_oeis_a260947_R2_H1_R1_H1_R1.H1 := by
  intro p hp hsmall hlarge
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  have eq : p=2*k+1 := by omega
  change orderCertificate p
  rw [eq] at hp ⊢
  by_cases cut12 : k < 4096
  · exact leaf_12_2 k (by omega) cut12 hp
  by_cases cut13 : k < 8192
  · exact leaf_13_2 k (by omega) cut13 hp
  by_cases cut14 : k < 16384
  · exact leaf_14_2 k (by omega) cut14 hp
  by_cases cut15 : k < 32768
  · exact leaf_15_2 k (by omega) cut15 hp
  by_cases cut16 : k < 65536
  · exact leaf_16_2 k (by omega) cut16 hp
  exact leaf_17_2 k (by omega) (by omega) hp
