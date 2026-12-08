import OMAReductions.R_oeis_a260947_R2_H1_R1_H1_R1

-- uses note #1937577
-- uses note #50078


namespace PrimitiveRootSums

def rejectBound (q : ℕ) := min 4 (q-1)

noncomputable def momentFactor (q : ℕ) : ℝ :=
  1+Real.sqrt (((q-1 : ℕ) : ℝ)*rejectBound q/(q-rejectBound q : ℕ))

theorem ratio_bound {q : ℕ} (hq : 5 ≤ q) (u : ℝ) (hu : 0 ≤ u)
    (test : 4*((q:ℝ)-1) ≤ u^2*((q:ℝ)-4)) :
    1+Real.sqrt (((q-1 : ℕ) : ℝ)*(min 4 (q-1) : ℕ)/(q-min 4 (q-1) : ℕ)) ≤ 1+u := by
  rw [min_eq_left (by omega)]
  push_cast [Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_sub (show 4 ≤ q by omega)]
  apply add_le_add_right
  apply (Real.sqrt_le_iff).mpr
  refine ⟨hu, (div_le_iff₀ (by exact_mod_cast (show 0 < (q:ℤ)-4 by omega))).mpr ?_⟩
  linarith


end PrimitiveRootSums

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

namespace PrimitiveRootSums

/-- Rational coefficient used by the finite sieve on a dyadic band. The
integer U can be the ceiling of the square root at the lower endpoint. -/
theorem dyadic_coefficient {n L U : ℝ} {b : ℕ} (hL : 0 < L) (hLn : L ≤ n)
    (hU : 0 ≤ U) (hU2 : L+1 ≤ U^2) (hhi : n+1 ≤ (2:ℝ)^(b+1)) :
    3*Real.sqrt (n+1)*(1+Real.log (n+1))/(2*n) ≤
      (3/2)*(1+7/10*((b:ℝ)+1))*U/L := by
  have hn : 0 < n := hL.trans_le hLn
  have hs := Real.sq_sqrt (by positivity : 0 ≤ n+1)
  have hm : (n+1)*L^2 ≤ (L+1)*n^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hLn) (show 0 ≤ (L+1)*n+L by positivity)]
  have hu := mul_le_mul_of_nonneg_right hU2 (sq_nonneg n)
  have hr : Real.sqrt (n+1)*L ≤ U*n := by
    have hsq : (Real.sqrt (n+1)*L)^2 ≤ (U*n)^2 := by
      rw [mul_pow, hs, mul_pow]
      exact hm.trans hu
    nlinarith only [hsq, show 0 ≤ U*n by positivity, sq_nonneg (Real.sqrt (n+1)*L-U*n)]
  have hlog := Real.log_le_log (by positivity) hhi
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
  have hl2 : Real.log 2 ≤ (7:ℝ)/10 := le_trans Real.log_two_lt_d9.le (by norm_num)
  have hlog' := hlog.trans (mul_le_mul_of_nonneg_left hl2 (by positivity))
  have hratio : Real.sqrt (n+1)/n ≤ U/L := (div_le_div_iff₀ hn hL).mpr hr
  calc
    _ = (3/2)*(1+Real.log (n+1))*(Real.sqrt (n+1)/n) := by ring
    _ ≤ (3/2)*(1+7/10*((b:ℝ)+1))*(U/L) := by
      apply mul_le_mul _ hratio (by positivity) (by positivity)
      linarith
    _ = _ := by ring

end PrimitiveRootSums

namespace PrimitiveRootSums

/-- A rounded rational bound at the smallest possible future factor also
bounds every larger factor. Both integer comparisons can be kernel-reduced. -/
theorem future_factor {m q num den : ℕ} (hm : 5 ≤ m) (hmq : m ≤ q)
    (hd : 0 < den) (h2 : 2*den ≤ num)
    (htest : 4*(m-1)*den^2 ≤ num^2*(m-4)) :
    momentFactor q ≤ 1+(num:ℝ)/den ∧
      ((min 4 (q-1) : ℕ) : ℝ)/q ≤ 4/(m:ℝ) := by
  have hm' : (5:ℝ) ≤ m := by exact_mod_cast hm
  have hmq' : (m:ℝ) ≤ q := by exact_mod_cast hmq
  have hd' : (0:ℝ) < den := by exact_mod_cast hd
  have h2' : (2:ℝ)*den ≤ num := by exact_mod_cast h2
  have hu : (2:ℝ) ≤ (num:ℝ)/den := (le_div_iff₀ hd').mpr h2'
  have htest' : 4*((m:ℝ)-1)*(den:ℝ)^2 ≤ (num:ℝ)^2*((m:ℝ)-4) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (show 1 ≤ m by omega),
        Nat.cast_sub (show 4 ≤ m by omega), Nat.cast_ofNat, Nat.cast_one] using
        (Nat.cast_le (α := ℝ)).mpr htest
  have hbase : 4*((m:ℝ)-1) ≤ ((num:ℝ)/den)^2*((m:ℝ)-4) := by
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact htest'
  have hs : (4:ℝ) ≤ ((num:ℝ)/den)^2 := by nlinarith [sq_nonneg ((num:ℝ)/den-2)]
  constructor
  · apply ratio_bound (by omega) _ (by positivity)
    nlinarith only [hbase,mul_nonneg (sub_nonneg.mpr hmq') (sub_nonneg.mpr hs)]
  · rw [min_eq_left (by omega)]
    norm_cast
    apply div_le_div_of_nonneg_left (by norm_num) (by linarith) hmq'

/-- At the first unexamined prime 3, the worst possible prime is 5. -/
theorem first_unknown_factor {q : ℕ} (hq : q.Prime) (hodd : 2 < q) :
    momentFactor q ≤ 5 ∧ ((min 4 (q-1) : ℕ) : ℝ)/q ≤ 4/5 := by
  by_cases h : q=3
  · subst q; norm_num [momentFactor, rejectBound, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  · have h4 : q ≠ 4 := by intro he; subst q; norm_num at hq
    have hit := future_factor (m:=5) (q:=q) (num:=4) (den:=1)
      (by decide) (by omega) (by decide) (by decide) (by decide)
    norm_num at hit ⊢
    exact hit

open Finset

/-- An injective assignment of actual odd factors to bounding slots is enough.
Unused slots only enlarge the product or the omitted sum. -/
theorem envelope_succeeds (Q slots kept : Finset ℕ) (idx : ℕ → ℕ)
    (cost loss : ℕ → ℝ) {c e : ℝ}
    (hc : 0 ≤ c) (hce : c ≤ e)
    (hslot : ∀ q ∈ Q, idx q ∈ slots) (hinj : Set.InjOn idx (Q : Set ℕ))
    (hc1 : ∀ i ∈ slots, 1 ≤ cost i) (hl0 : ∀ i ∈ slots, 0 ≤ loss i)
    (hcq : ∀ q ∈ Q, idx q ∈ kept → momentFactor q ≤ cost (idx q))
    (hlq : ∀ q ∈ Q, idx q ∉ kept → (rejectBound q : ℝ)/q ≤ loss (idx q))
    (ok : e*(∏ i ∈ slots ∩ kept, cost i) < 1/2 - ∑ i ∈ slots \ kept, loss i) :
    ∃ J ⊆ Q, c*(∏ q ∈ J, momentFactor q) < 1/2 - ∑ q ∈ Q \ J, (rejectBound q : ℝ)/q := by
  classical
  let J := Q.filter (fun q => idx q ∈ kept)
  have hJ : J ⊆ Q := filter_subset _ _
  have ha : J.image idx ⊆ slots ∩ kept := by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    exact mem_inter.mpr ⟨hslot q (hJ hq),(mem_filter.mp hq).2⟩
  have omitted {q : ℕ} (hq : q ∈ Q \ J) : idx q ∉ kept := by
    intro hi
    exact (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨(mem_sdiff.mp hq).1,hi⟩)
  have hb : (Q \ J).image idx ⊆ slots \ kept := by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    exact mem_sdiff.mpr ⟨hslot q (mem_sdiff.mp hq).1,omitted hq⟩
  have jp : ∏ q ∈ J, momentFactor q ≤ ∏ i ∈ slots ∩ kept, cost i := calc
    _ ≤ ∏ q ∈ J, cost (idx q) := prod_le_prod (fun q _ => by unfold momentFactor; positivity)
      (fun q hq => hcq q (hJ hq) (mem_filter.mp hq).2)
    _ = ∏ i ∈ J.image idx, cost i := (prod_image (fun _ hx _ hy h => hinj (hJ hx) (hJ hy) h)).symm
    _ ≤ _ := prod_le_prod_of_subset_of_one_le ha
      (fun i hi => zero_le_one.trans (hc1 i (mem_inter.mp (ha hi)).1))
      (fun i hi _ => hc1 i (mem_inter.mp hi).1)
  have os : ∑ q ∈ Q \ J, (rejectBound q : ℝ)/q ≤ ∑ i ∈ slots \ kept, loss i := calc
    _ ≤ ∑ q ∈ Q \ J, loss (idx q) := sum_le_sum (fun q hq => hlq q (mem_sdiff.mp hq).1 (omitted hq))
    _ = ∑ i ∈ (Q \ J).image idx, loss i :=
      (sum_image (fun _ hx _ hy h => hinj (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 h)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hb (fun i hi _ => hl0 i (mem_sdiff.mp hi).1)
  refine ⟨J,hJ,lt_of_le_of_lt ?_ (lt_of_lt_of_le ok (by linarith))⟩
  exact mul_le_mul hce jp (prod_nonneg (fun q _ => by unfold momentFactor; positivity)) (hc.trans hce)

end PrimitiveRootSums

namespace PrimitiveRootSums

open Finset

/-- The final lower bound is a sentinel. Each earlier bound supplies one slot. -/
def slotSet (start : ℕ) : List ℕ → Finset ℕ
  | [] => ∅
  | next :: rest => insert start (slotSet next rest)

/-- A chain may advance its lower bound only over a verified prime gap.
The sentinel times the accumulated minimal product must exceed the band. -/
def slotPlanOK (d high start : ℕ) : List ℕ → Bool
  | [] => decide (high < d*start)
  | next :: rest => decide (start < next ∧ ((Ioo start next).filter Nat.Prime).card = 0) &&
      slotPlanOK (d*start) high next rest

theorem slotPlan_sound {high : ℕ} (rest : List ℕ) {start d : ℕ}
    (ok : slotPlanOK d high start rest = true) (S : Finset ℕ)
    (pr : ∀ q ∈ S, q.Prime) (lower : ∀ q ∈ S, start ≤ q)
    (bound : d * ∏ q ∈ S, q ≤ high) :
    ∃ idx : ℕ → ℕ, (∀ q ∈ S, idx q ∈ slotSet start rest ∧ start ≤ idx q ∧ idx q ≤ q) ∧
      Set.InjOn idx (S : Set ℕ) := by
  classical
  induction rest generalizing start d S with
  | nil =>
    have hstop : high < d*start := of_decide_eq_true ok
    have empty : S = ∅ := by
      by_contra h
      obtain ⟨q,hq⟩ := nonempty_iff_ne_empty.mpr h
      have hdvd : q ∣ ∏ t ∈ S, t := dvd_prod_of_mem id hq
      have hp : 0 < ∏ t ∈ S, t := prod_pos (fun t ht => (pr t ht).pos)
      have hmul := Nat.mul_le_mul_left d ((lower q hq).trans (Nat.le_of_dvd hp hdvd))
      omega
    subst S
    exact ⟨id, by simp, fun _ _ _ _ h => h⟩
  | cons next rest ih =>
    simp only [slotPlanOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases hem : S.Nonempty
    · let x := S.min' hem
      have hx : x ∈ S := min'_mem S hem
      have hlow := lower x hx
      let T := S.erase x
      have hmem {q : ℕ} (hq : q ∈ T) := (mem_erase.mp hq).2
      have hhigh : ∀ q ∈ T, next ≤ q := by
        intro q hq
        have hxq : x < q := lt_of_le_of_ne (min'_le S q (hmem hq)) (Ne.symm (mem_erase.mp hq).1)
        by_contra! he
        have hf : q ∈ (Ioo start next).filter Nat.Prime :=
          mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, he⟩,pr q (hmem hq)⟩
        exact (card_pos.mpr ⟨q,hf⟩).ne' ok.1.2
      have hfactor : x * (∏ q ∈ T, q) = ∏ q ∈ S, q := mul_prod_erase S id hx
      have hbound : d*start*(∏ q ∈ T, q) ≤ high := by
        rw [Nat.mul_assoc]
        exact (Nat.mul_le_mul_left d (Nat.mul_le_mul_right _ hlow)).trans
          (by rwa [hfactor])
      obtain ⟨ix,hs,hi⟩ := ih ok.2 T (fun q hq => pr q (hmem hq)) hhigh hbound
      let idx (q : ℕ) := if q=x then start else ix q
      refine ⟨idx, ?_, ?_⟩
      · intro q hq
        by_cases he : q=x
        · subst q; simpa [idx,slotSet] using hlow
        · have ht : q ∈ T := mem_erase.mpr ⟨he,hq⟩
          obtain ⟨ha,hb,hc⟩ := hs q ht
          exact by simpa [idx,he,slotSet,ha] using And.intro (ok.1.1.le.trans hb) hc
      · intro a ha b hb eq
        by_cases ax : a=x <;> by_cases bx : b=x
        · exact ax.trans bx.symm
        · have := (hs b (mem_erase.mpr ⟨bx,hb⟩)).2.1
          simp [idx,ax,bx] at eq
          omega
        · have := (hs a (mem_erase.mpr ⟨ax,ha⟩)).2.1
          simp [idx,ax,bx] at eq
          omega
        · exact hi (mem_erase.mpr ⟨ax,ha⟩) (mem_erase.mpr ⟨bx,hb⟩)
            (by simpa [idx,ax,bx] using eq)
    · have empty := not_nonempty_iff_eq_empty.mp hem
      subst S
      exact ⟨id, by simp, fun _ _ _ _ h => h⟩

end PrimitiveRootSums

namespace PrimitiveRootSums

open Finset

def knownFactors (N start : ℕ) : Finset ℕ := N.primeFactors.filter (· < start)

/-- A branch advances to the next prime by testing a single divisor. -/
theorem next_known {N start next : ℕ} (hN : N ≠ 0) (hs : start.Prime) (hlt : start < next)
    (gap : ((Ioo start next).filter Nat.Prime).card = 0) :
    knownFactors N next = if start ∣ N then insert start (knownFactors N start) else knownFactors N start := by
  classical
  have skip {q : ℕ} (hq : q ∈ N.primeFactors) (bound : q < next) : q ≤ start := by
    by_contra! he
    have mem : q ∈ (Ioo start next).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_Ioo.mpr ⟨he,bound⟩,Nat.prime_of_mem_primeFactors hq⟩
    exact (card_pos.mpr ⟨q,mem⟩).ne' gap
  split_ifs with hd
  · ext q
    simp only [knownFactors,mem_filter,mem_insert]
    constructor
    · rintro ⟨hm,hn⟩
      rcases lt_or_eq_of_le (skip hm hn) with h | h
      · exact Or.inr ⟨hm,h⟩
      · exact Or.inl h
    · rintro (rfl | ⟨hm,h⟩)
      · exact ⟨Nat.mem_primeFactors.mpr ⟨hs,hd,hN⟩,hlt⟩
      · exact ⟨hm,h.trans hlt⟩
  · ext q
    simp only [knownFactors,mem_filter]
    constructor
    · rintro ⟨hm,hn⟩
      have hne : q ≠ start := by rintro rfl; exact hd (Nat.dvd_of_mem_primeFactors hm)
      exact ⟨hm,lt_of_le_of_ne (skip hm hn) hne⟩
    · exact fun ⟨hm,h⟩ => ⟨hm,h.trans hlt⟩

/-- Fixed factors retain their value. Every other factor has a distinct future
slot above the known prefix and at most its actual value. -/
theorem branch_slots {N high start d : ℕ} {fixed : Finset ℕ} (rest : List ℕ)
    (hN : 0 < N) (hhi : N ≤ high) (hfixed : fixed = knownFactors N start)
    (hd : d = ∏ q ∈ fixed, q) (ok : slotPlanOK d high start rest = true) :
    ∃ idx : ℕ → ℕ, Set.InjOn idx ((N.primeFactors.erase 2) : Set ℕ) ∧
      ∀ q ∈ N.primeFactors.erase 2,
        (q ∈ fixed ∧ idx q = q) ∨ (idx q ∈ slotSet start rest ∧ start ≤ idx q ∧ idx q ≤ q) := by
  classical
  let S := N.primeFactors \ fixed
  have hf {q : ℕ} : q ∈ fixed ↔ q ∈ N.primeFactors ∧ q < start := by
    rw [hfixed]; exact mem_filter
  have hsub : fixed ⊆ N.primeFactors := fun q hq => (hf.mp hq).1
  have hbound : d*(∏ q ∈ S, q) ≤ high := by
    rw [hd,mul_comm,prod_sdiff hsub]
    exact (Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)).trans hhi
  have low {q : ℕ} (hq : q ∈ S) : start ≤ q := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hq
    exact le_of_not_gt (fun h => hn (hf.mpr ⟨hm,h⟩))
  obtain ⟨ix,hix,inj⟩ := slotPlan_sound rest ok S
    (fun _ hq => Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1) (fun _ hq => low hq) hbound
  let idx (q : ℕ) := if q ∈ fixed then q else ix q
  have hs {q : ℕ} (hq : q ∈ N.primeFactors.erase 2) (hn : q ∉ fixed) : q ∈ S :=
    mem_sdiff.mpr ⟨(mem_erase.mp hq).2,hn⟩
  refine ⟨idx, ?_, ?_⟩
  · intro a ha b hb eq
    by_cases af : a ∈ fixed <;> by_cases bf : b ∈ fixed
    · simpa [idx,af,bf] using eq
    · have := (hf.mp af).2
      have := (hix b (hs hb bf)).2.1
      simp [idx,af,bf] at eq
      omega
    · have := (hf.mp bf).2
      have := (hix a (hs ha af)).2.1
      simp [idx,af,bf] at eq
      omega
    · exact inj (hs ha af) (hs hb bf) (by simpa [idx,af,bf] using eq)
  · intro q hq
    by_cases h : q ∈ fixed
    · exact Or.inl ⟨h,by simp [idx,h]⟩
    · exact Or.inr (by simpa [idx,h] using hix q (hs hq h))

end PrimitiveRootSums

namespace PrimitiveRootSums

open Finset

def rootNum (i : ℕ) : ℕ :=
  let z := 4*(i-1)*1024^2
  let a := (z/(i-4)).sqrt
  if a^2*(i-4) < z then a+1 else a

def costRat (start i : ℕ) : ℚ :=
  if i=3 then (if start=3 then 5 else 3) else 1+(rootNum i : ℚ)/1024

def lossRat (start i : ℕ) : ℚ :=
  if i=3 then (if start=3 then 4/5 else 2/3) else 4/(i:ℚ)

def factorOK (i : ℕ) : Bool :=
  decide (i=3 ∨ (5 ≤ i ∧ 2*1024 ≤ rootNum i ∧ 4*(i-1)*1024^2 ≤ (rootNum i)^2*(i-4)))

theorem rat_major {q i start : ℕ} (prime : q.Prime) (odd : 2 < q) (ok : factorOK i = true)
    (h : i=q ∨ (start ≤ i ∧ i ≤ q)) (hs : 3 ≤ start) :
    momentFactor q ≤ (costRat start i : ℝ) ∧ (rejectBound q : ℝ)/q ≤ (lossRat start i : ℝ) := by
  rcases of_decide_eq_true ok with rfl | ⟨h5,h2,ht⟩
  · by_cases he : start=3
    · simpa [costRat,lossRat,he,rejectBound] using first_unknown_factor prime odd
    · have eq : q=3 := by rcases h with h | ⟨h,_⟩ <;> omega
      subst q
      norm_num [momentFactor,rejectBound,costRat,lossRat,he,← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  · have hi : i ≤ q := by rcases h with rfl | ⟨_,h⟩ <;> omega
    simpa [costRat,lossRat,show i ≠ 3 by omega,rejectBound] using
      future_factor (m:=i) (q:=q) h5 hi (by decide : 0 < 1024) h2 ht

def oddsInPlan (fixed : Finset ℕ) (start : ℕ) (rest : List ℕ) : Finset ℕ :=
  fixed.erase 2 ∪ slotSet start rest

def bandError (b U : ℕ) : ℚ := (3/2)*(1+7/10*((b:ℚ)+1))*U/(2^b : ℚ)

def pruneOK (fixed kept : Finset ℕ) (start b U : ℕ) (rest : List ℕ) : Bool :=
  let slots := oddsInPlan fixed start rest
  decide (2^b+1 ≤ U^2 ∧ (∀ i ∈ slots, factorOK i = true) ∧
    bandError b U * (∏ i ∈ slots ∩ kept, costRat start i) <
      1/2 - ∑ i ∈ slots \ kept, lossRat start i)

def sieveWins (N : ℕ) : Prop :=
  ∃ J ⊆ N.primeFactors.erase 2,
    3*Real.sqrt ((N:ℝ)+1)*(1+Real.log ((N:ℝ)+1))/(2*(N:ℝ)) *
      (∏ q ∈ J, momentFactor q) < 1/2 - ∑ q ∈ N.primeFactors.erase 2 \ J, (rejectBound q : ℝ)/q

theorem pruning_sound {N start b U : ℕ} {fixed kept : Finset ℕ} {rest : List ℕ}
    (hs : 3 ≤ start) (hlo : 2^b ≤ N) (hhi : N < 2^(b+1))
    (hfix : fixed = knownFactors N start)
    (plan : slotPlanOK (∏ q ∈ fixed, q) (2^(b+1)-1) start rest = true)
    (ok : pruneOK fixed kept start b U rest = true) : sieveWins N := by
  classical
  let slots := oddsInPlan fixed start rest
  obtain ⟨hsq,hf,hwin⟩ := of_decide_eq_true ok
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hlo
  obtain ⟨ix,hinj,hm⟩ := branch_slots rest hn (by omega : N ≤ 2^(b+1)-1) hfix rfl plan
  have hslot {q : ℕ} (hq : q ∈ N.primeFactors.erase 2) : ix q ∈ slots := by
    rcases hm q hq with ⟨h,r⟩ | ⟨h,_⟩
    · exact mem_union_left _ (r.symm ▸ mem_erase.mpr ⟨(mem_erase.mp hq).1,h⟩)
    · exact mem_union_right _ h
  have major {q : ℕ} (hq : q ∈ N.primeFactors.erase 2) := by
    have prime := Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2
    have odd : 2 < q := by have := prime.two_le; have := (mem_erase.mp hq).1; omega
    apply rat_major prime odd (hf (ix q) (hslot hq)) _ hs
    rcases hm q hq with ⟨_,r⟩ | ⟨_,h⟩
    · exact Or.inl r
    · exact Or.inr h
  have bound := dyadic_coefficient (b:=b) (L:=(2:ℝ)^b) (U:=(U:ℝ)) (n:=(N:ℝ))
    (by positivity) (by exact_mod_cast hlo) (by positivity) (by exact_mod_cast hsq)
    (by exact_mod_cast (show N+1 ≤ 2^(b+1) by omega))
  have eqe : (bandError b U : ℝ) = (3/2)*(1+7/10*((b:ℝ)+1))*U/(2^b : ℝ) := by
    unfold bandError; push_cast; ring
  have pos : 0 ≤ Real.log ((N:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  apply envelope_succeeds (N.primeFactors.erase 2) slots kept ix
    (fun i => (costRat start i : ℝ)) (fun i => (lossRat start i : ℝ))
    (e:=(bandError b U : ℝ)) (by positivity) (by rwa [eqe]) (fun _ hq => hslot hq) hinj
  · intro i _
    unfold costRat
    split_ifs <;> push_cast <;> norm_num <;> positivity
  · intro i _
    unfold lossRat
    split_ifs <;> push_cast <;> positivity
  · exact fun _ hq _ => (major hq).1
  · exact fun _ hq _ => (major hq).2
  · have hh := (Rat.cast_lt (K := ℝ)).mpr hwin
    push_cast at hh
    exact hh

end PrimitiveRootSums

namespace PrimitiveRootSums

open Finset

inductive CoverTree
  | residual (divisor : ℕ)
  | impossible
  | prune (nextBounds kept : List ℕ)
  | split (next : ℕ) (divides skips : CoverTree)

namespace CoverTree

def leaves : CoverTree → List ℕ
  | residual d => [d]
  | impossible | prune .. => []
  | split _ a b => a.leaves ++ b.leaves

def checked (b U start : ℕ) (fixed : Finset ℕ) : CoverTree → Bool
  | residual d => decide (d = ∏ q ∈ fixed, q)
  | impossible => decide (2^(b+1) ≤ ∏ q ∈ fixed, q)
  | prune rest kept => slotPlanOK (∏ q ∈ fixed, q) (2^(b+1)-1) start rest &&
      pruneOK fixed kept.toFinset start b U rest
  | split next yes no => decide (start.Prime ∧ start < next ∧ ((Ioo start next).filter Nat.Prime).card = 0) &&
      yes.checked b U next (insert start fixed) && no.checked b U next fixed

theorem sound (t : CoverTree) {b N U start : ℕ} {fixed : Finset ℕ}
    (hs : 3 ≤ start) (hlo : 2^b ≤ N) (hhi : N < 2^(b+1))
    (hf : fixed = knownFactors N start) (ok : t.checked b U start fixed = true) :
    sieveWins N ∨ ∃ d ∈ t.leaves, d ∣ N := by
  classical
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hlo
  have hsub : fixed ⊆ N.primeFactors := by rw [hf]; exact filter_subset _ _
  have hdvd : (∏ q ∈ fixed, q) ∣ N :=
    (prod_dvd_prod_of_subset fixed N.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd N)
  induction t generalizing start fixed with
  | residual d =>
    have he : d = ∏ q ∈ fixed, q := of_decide_eq_true ok
    exact Or.inr ⟨d,by simp [leaves], he ▸ hdvd⟩
  | impossible =>
    have he : 2^(b+1) ≤ ∏ q ∈ fixed, q := of_decide_eq_true ok
    have := Nat.le_of_dvd hn hdvd
    omega
  | prune rest kept =>
    simp only [checked,Bool.and_eq_true] at ok
    exact Or.inl (pruning_sound hs hlo hhi hf ok.1 ok.2)
  | split next yes no ihy ihn =>
    simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hp,hl,hg⟩,hy⟩,hn'⟩ := ok
    have step := next_known hn.ne' hp hl hg (N:=N)
    rw [← hf] at step
    by_cases div : start ∣ N
    · rw [if_pos div] at step
      have sub' : insert start fixed ⊆ N.primeFactors := by
        rw [← step]; exact filter_subset _ _
      have dvd' := (prod_dvd_prod_of_subset _ _ id sub').trans (Nat.prod_primeFactors_dvd N)
      rcases ihy (hs.trans hl.le) step.symm hy sub' dvd' with w | ⟨d,hm,hd⟩
      · exact Or.inl w
      · exact Or.inr ⟨d,List.mem_append_left _ hm,hd⟩
    · rw [if_neg div] at step
      rcases ihn (hs.trans hl.le) step.symm hn' hsub hdvd with w | ⟨d,hm,hd⟩
      · exact Or.inl w
      · exact Or.inr ⟨d,List.mem_append_right _ hm,hd⟩

theorem band_sound (t : CoverTree) {N b U : ℕ} (even : 2 ∣ N)
    (hlo : 2^b ≤ N) (hhi : N < 2^(b+1)) (ok : t.checked b U 3 {2} = true) :
    sieveWins N ∨ ∃ d ∈ t.leaves, d ∣ N := by
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hlo
  apply sound t (le_refl _) hlo hhi _ ok
  ext q
  simp only [knownFactors,mem_singleton,mem_filter]
  constructor
  · rintro rfl
    exact ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,hn.ne'⟩,by decide⟩
  · rintro ⟨hq,hl⟩
    have := (Nat.prime_of_mem_primeFactors hq).two_le
    omega

end CoverTree
end PrimitiveRootSums

namespace PrimitiveRootSums.Witness

/-- For every emitted divisor the witness table spans every cofactor in the band. -/
def rangeCases (b : ℕ) : List ℕ → Prop
  | [] => True
  | d :: ds => (∀ k : ℕ, (2^b+d-1)/d ≤ k → k < (2^(b+1)-1)/d+1 →
      (d*k+1).Prime → orderCertificate (d*k+1)) ∧ rangeCases b ds

theorem range_append {b : ℕ} (a c : List ℕ) (ha : rangeCases b a) (hc : rangeCases b c) :
    rangeCases b (a++c) := by
  induction a with
  | nil => exact hc
  | cons x a ih => exact ⟨ha.1,ih ha.2⟩

theorem residual_sound {N b d : ℕ} {ds : List ℕ} (cert : rangeCases b ds)
    (hm : d ∈ ds) (hd : d ∣ N) (hlo : 2^b ≤ N) (hhi : N < 2^(b+1))
    (prime : (N+1).Prime) : orderCertificate (N+1) := by
  induction ds with
  | nil => simp at hm
  | cons x xs ih =>
    rcases List.mem_cons.mp hm with rfl | h
    · obtain ⟨k,hk⟩ := hd
      have hn : 0 < N := lt_of_lt_of_le (by positivity) hlo
      have hx : 0 < d := by
        by_contra! h
        have he : d=0 := Nat.eq_zero_of_le_zero h
        rw [he,Nat.zero_mul] at hk
        omega
      have l : (2^b+d-1)/d ≤ k := by
        apply Nat.le_of_lt_succ
        rw [Nat.div_lt_iff_lt_mul hx,Nat.succ_mul,Nat.mul_comm k d,← hk]
        omega
      have u : k ≤ (2^(b+1)-1)/d := by
        apply (Nat.le_div_iff_mul_le hx).mpr
        rw [Nat.mul_comm k d,← hk]
        omega
      rw [hk] at prime ⊢
      exact cert.1 k l (Nat.lt_succ_of_le u) prime
    · exact ih cert.2 h

theorem finish_band {N b : ℕ} {ds : List ℕ} (cover : sieveWins N ∨ ∃ d ∈ ds, d ∣ N)
    (cert : rangeCases b ds) (hlo : 2^b ≤ N) (hhi : N < 2^(b+1)) (hp : (N+1).Prime) :
    sieveWins N ∨ orderCertificate (N+1) := by
  rcases cover with h | ⟨d,hm,hd⟩
  · exact Or.inl h
  · exact Or.inr (residual_sound cert hm hd hlo hhi hp)

end PrimitiveRootSums.Witness

namespace PrimitiveRootSums

set_option maxRecDepth 64000 in
private def tree_42 : CoverTree := (.split 5 (.split 7 (.split 11 (.split 13 (.split 17 (.split 19 (.split 23 (.split 29 (.split 31 (.residual 6469693230) (.split 37 (.residual 6915878970) (.split 41 (.residual 8254436190) (.split 43 (.residual 9146807670) (.prune [47, 53] [3, 5, 7, 11, 13, 17, 19]))))) (.split 31 (.split 37 (.residual 8720021310) (.prune [41, 43] [3, 5, 7, 11, 13, 17, 19])) (.prune [37, 41, 43] [3, 5, 7, 11, 13, 17, 19]))) (.split 29 (.split 31 (.split 37 (.residual 10555815270) (.prune [41, 43] [3, 5, 7, 11, 13, 17, 23])) (.prune [37, 41, 43] [3, 5, 7, 11, 13, 17, 23])) (.prune [31, 37, 41, 43] [3, 5, 7, 11, 13, 17, 29]))) (.split 23 (.split 29 (.split 31 (.split 37 (.residual 11797675890) (.prune [41, 43] [3, 5, 7, 11, 13, 19, 23])) (.prune [37, 41, 43] [3, 5, 7, 11, 13, 19, 23])) (.prune [31, 37, 41, 43] [3, 5, 7, 11, 13, 19, 29])) (.prune [29, 31, 37, 41, 43] [3, 5, 7, 11, 13, 23, 29]))) (.split 19 (.split 23 (.split 29 (.split 31 (.split 37 (.residual 15427730010) (.prune [41, 43] [3, 5, 7, 11, 17, 19, 23])) (.prune [37, 41, 43] [3, 5, 7, 11, 17, 19, 23])) (.prune [31, 37, 41, 43] [3, 5, 7, 11, 17, 19, 29])) (.prune [29, 31, 37, 41, 43] [3, 5, 7, 11, 17, 23, 29])) (.prune [23, 29, 31, 37, 41, 43] [3, 5, 7, 11, 19, 23, 29]))) (.split 17 (.split 19 (.split 23 (.split 29 (.split 31 (.split 37 (.residual 18232771830) (.prune [41, 43] [3, 5, 7, 13, 17, 19, 23])) (.prune [37, 41, 43] [3, 5, 7, 13, 17, 19, 23])) (.prune [31, 37, 41, 43] [3, 5, 7, 13, 17, 19, 29])) (.prune [29, 31, 37, 41, 43] [3, 5, 7, 13, 17, 23, 29])) (.prune [23, 29, 31, 37, 41, 43] [3, 5, 7, 13, 19, 23, 29])) (.prune [19, 23, 29, 31, 37, 41, 43] [3, 5, 7, 17, 19, 23, 29]))) (.prune [13, 17, 19, 23, 29, 31, 37, 41] [3, 5, 11, 13, 17, 19, 23])) (.prune [11, 13, 17, 19, 23, 29, 31, 37, 41] [3, 7, 11, 13, 17, 19, 23])) (.split 7 (.split 11 (.split 13 (.split 17 (.split 19 (.split 23 (.split 29 (.split 31 (.residual 2156564410) (.prune [37, 41, 43] [5, 7, 11, 13, 17, 19, 23])) (.prune [31, 37, 41, 43] [5, 7, 11, 13, 17, 19, 29])) (.prune [29, 31, 37, 41, 43] [5, 7, 11, 13, 17, 23, 29])) (.prune [23, 29, 31, 37, 41, 43] [5, 7, 11, 13, 19, 23, 29])) (.prune [19, 23, 29, 31, 37, 41, 43] [5, 7, 11, 17, 19, 23, 29])) (.prune [17, 19, 23, 29, 31, 37, 41] [5, 7, 13, 17, 19, 23])) (.prune [13, 17, 19, 23, 29, 31, 37, 41] [5, 11, 13, 17, 19, 23])) (.prune [11, 13, 17, 19, 23, 29, 31, 37, 41] [7, 11, 13, 17, 19, 23])))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem check_42 : tree_42.checked 42 2097153 3 {2} = true := by decide +kernel

set_option maxRecDepth 64000 in
theorem cover_42 {N : ℕ} (even : 2 ∣ N) (lo : 2^42 ≤ N) (hi : N < 2^(42+1)) :
    sieveWins N ∨ ∃ d ∈ ([6469693230, 6915878970, 8254436190, 9146807670, 8720021310, 10555815270, 11797675890, 15427730010, 18232771830, 2156564410] : List ℕ), d ∣ N := by
  have hit := CoverTree.band_sound tree_42 even lo hi check_42
  have eq : tree_42.leaves = [6469693230, 6915878970, 8254436190, 9146807670, 8720021310, 10555815270, 11797675890, 15427730010, 18232771830, 2156564410] := by decide +kernel
  rwa [eq] at hit

end PrimitiveRootSums

namespace PrimitiveRootSums.Witness

private theorem chunk_42_2156564410_2040 : ∀ t : ℕ, 2040 ≤ t → t < 2552 → (2156564410*t+1).Prime → orderCertificate (2156564410*t+1) :=
  @compactChunks_sound 2156564410 32 2040 [12620955123543720189503570695859013252588787235435904511727167066707472385704192126858877850840023581854460331163742,5519824202640908320716084120006715951908932891358520954613817047976566105879143312120652343050360214136736648194425218,7257044744252264851870565334830136285387653482302528026325155778977036191923983041674057269055519179651434938374,65344946982854879839453382654827963594876270899008001172233565715292632657081365301282335766345632702597673978429546,509194967887679010975433238509708996400704424016198208273728348671144822547973964705691076099070064560400582671,7214724498569540006096703722545428418398208382657470877086929380195314823136759112023435544957826939998416404486,2380945028431290972808989763627945999782035124533385525849138734630063532773143447315569766391267674404724822624624975934,914739025467930170443159259186315740643464664097827403651138843911553021247262862205239202267074044158807759654298,15130446960692071740670537659261649067085130204403840769206665668640293581551554644670677922457517457581412100197056518,859148431999206250016698874257533614518688677301764927282497553245949098985873269444530466998568852357182115964539258,58795181529425140800860248109349437589895642892303643325560547035895733509385517832695547320626484291306863435186390,118206313918420561859798302524627716749015976579598921720621214351134613758771400238502637744146643073153377106919430,474825885751328043403204406587754722514384969149397998613536056168850126750368177092585396363966853565398,442963314373292625699087353026839467035734225768285662630234547935431369918194447324493432863638337004582966657086,56365470228077766393777397563876959060550321215145911508491567045546605734365163931442864217813823705401262086,50569194659206928646819154664380443574153546495753646827388528227057524591453742114261263989791337602936302823538762] (by decide +kernel)

private theorem chunk_42_2156564410_2552 : ∀ t : ℕ, 2552 ≤ t → t < 3064 → (2156564410*t+1).Prime → orderCertificate (2156564410*t+1) :=
  @compactChunks_sound 2156564410 32 2552 [225638051251237174260506874833832990195534337404149147105596044679733961266278635191573034084443095897344861776411687,15130588098707141795165396150109607772655176634033487075097136371755483541789941778492739994348864750857039412977467398,5161662813489083985368883894998491118738981010121231958853263521211532079439025093400176195115231032708251449819144522,2047929152056517174226234916428132339031511662041594352989217407667199426321027931461918386681899551059853768566,933720948296921270171238046455765543995894003442339026372326579505258285121862650139311759870758162753161397272582,186607901571584891354793803845546505364223076629677117833726483224198727126022698196724558401308508934663768991640584526,7702264769296114591185094799953264609347205692983801062745167141915525538435800391455346236166476888069960453621739946118,118206043854950444569780009904664660644985975476070557664066000202307709789513776862646505349056881509373764196892678,51766838646379257938538701516174612379141172535784814493529837257231600359837914709174040862526077048029325482262610,96077315333210441126688646536328006140571801134734440383859177618656863702528967798206199253913916434385373994418334,7301634944351315683884548760814507264607318816530830152226055647226231799750051705393713098140044940346598096902,3209724364152864412691115546118677249754853557227895590661145934644716260303045016970059549077397777729878583561810970,1156225090191241298866725427417419455613966710419510515035195337333683409779391137567237460699057161756006170031191,15130378871771174956953467968670103913578196272554405567230593059622818503881860615616318366649012214636679451289583622,690953580885434211831681475080026728400697508491807491628701348100647512428100680292333350176201774748659568295377109438,103429826812852900361633602175585035168707381260846412655123621749849434236294934123751646915022446937850396151534] (by decide +kernel)

private theorem chunk_42_2156564410_3064 : ∀ t : ℕ, 3064 ≤ t → t < 3576 → (2156564410*t+1).Prime → orderCertificate (2156564410*t+1) :=
  @compactChunks_sound 2156564410 32 3064 [118207388376645304172221331949888751823127052339998777544780688950545449818865028628310907123714936347430851457318918,40689834218851184082507603442408675597250626813963498980636136652658516230244165472324491036987674685590216427745361,4890466191316428181889115667372472327274653186509309986960177865854966163861151662525915453518644274197767729862153138,118282774245009621460956971345130803651469618183668536386994863727838734219439184268603744190499169321082829689323526,4452426701953983446777039266269666171231561056878770213792624119025502894785702779150950313952787988433319419006944094,3789518729090430769567435868643832041974068050528924397811434092235712456166335046958557484423130057837686297680945994,931506990319921858393072589896510910864039427230849970604405078923969718706726740759439018475394857386015465668614,55101243054031401619137463147224327485903711206018639888674163171387693045117042120068464218893383638272249416442893,4273578532409610751340911457080047198483482876914053644793402053569532977829061190523683661410773561066775778191999062,923485286256603134190115630451883439019356227600468256101648628255031627115721380396759136267788193234988358959110,161128809628310130623533237718053396517211281019852591202980261531552323810197147945783115389097052396634303501090,872581700477684130826817666406102323627225139860404770999037033172545174007222505250777095671968811937217326184946640330,118230459284948987865061715864247781432270998062873425722126284180132997556426761367449936181106248302982067520536582,582438561367816224691748160317455900376568352891897318455721152294922282800391042840358025779564180457912272202,69084583197852994082829985992276358961563199328441731841762959213353812780348569109979249825325786062100993017966667,923484662425114921029260409255089373985667014411416606715129976709513396501807828932338664845099944709782843162630] (by decide +kernel)

private theorem chunk_42_2156564410_3576 : ∀ t : ℕ, 3576 ≤ t → t < 4056 → (2156564410*t+1).Prime → orderCertificate (2156564410*t+1) :=
  @compactChunks_sound 2156564410 32 3576 [29065443961496285385670680701550556731991037811457745853616927462383819967711286712597236056964491049826897831313648066,237043215625553655171561806096631914517530315889801419157976908813359430186262305816696422212510644051628150740999871738,923486258910810620385818088913666568061230209202493252586788102175045735781843715824391948044075107635311281176582,4373314859640138861890938317535089410962621959560591699930562752955934296678714783890205513681201568936874706324161290,100780875372422151197850304617089665189940991497086636979949554048381340730872506768554334233639744050295298127979983405130,56365050835868385638831207950665599313976825897986396853568877332226257793585168776205632626578933374127177734,18006716833513689247736661365018102062648726042626567698907920829659800048492034357971499341604591346024777252998217894,307651301247945174306471983659227665293303827147145448519027387507575677360351261631602478591421539031212165501311221022,118278658424133922748428033581399284980038849406430543585431616227127966472518677382996649465660727495759312195682310,7872314738310658578449065451440726081612911382553740659792211601804235669550160147863134462300772191459450354731,1457875286697893651019750165744601779456149966930758481288182021735701684254130030377027243331834736454434209253857818,15130373460703428127722743763715981838796332009541327100775186404023405060420949028254770409396487152993190616961646598,214036776931183870887120846105834194384206842954359363560285937642767221399395217162524215497204300059531726048279,8684295110295635266915258669992611628545451934290776666601113472181130534564064233863786883517760573076887734210003762,118207826379854786964015167925091979432087597476439567976274070762082462934775708364958489316909564284972735221727238] (by decide +kernel)

private theorem chunk_42_2156564410_4056 : ∀ t : ℕ, 4056 ≤ t → t < 4079 → (2156564410*t+1).Prime → orderCertificate (2156564410*t+1) :=
  @compactChunk_sound 2156564410 23 4056 13347977442303408951773296368028333368814373981746408175187558974284639253 (by decide +kernel)

private theorem band_42_2156564410_2040_3064 : ∀ t : ℕ, 2040 ≤ t → t < 3064 → (2156564410*t+1).Prime → orderCertificate (2156564410*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2552
  · exact chunk_42_2156564410_2040 t h₁ h hp
  · exact chunk_42_2156564410_2552 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_42_2156564410_3576_4079 : ∀ t : ℕ, 3576 ≤ t → t < 4079 → (2156564410*t+1).Prime → orderCertificate (2156564410*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 4056
  · exact chunk_42_2156564410_3576 t h₁ h hp
  · exact chunk_42_2156564410_4056 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_42_2156564410_3064_4079 : ∀ t : ℕ, 3064 ≤ t → t < 4079 → (2156564410*t+1).Prime → orderCertificate (2156564410*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 3576
  · exact chunk_42_2156564410_3064 t h₁ h hp
  · exact band_42_2156564410_3576_4079 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_42_2156564410_2040_4079 : ∀ t : ℕ, 2040 ≤ t → t < 4079 → (2156564410*t+1).Prime → orderCertificate (2156564410*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 3064
  · exact band_42_2156564410_2040_3064 t h₁ h hp
  · exact band_42_2156564410_3064_4079 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_42_2156564410 : ∀ t : ℕ, 2040 ≤ t → t < 4079 → (2156564410*t+1).Prime → orderCertificate (2156564410*t+1) := band_42_2156564410_2040_4079

private theorem chunk_42_6469693230_680 : ∀ t : ℕ, 680 ≤ t → t < 1192 → (6469693230*t+1).Prime → orderCertificate (6469693230*t+1) :=
  @compactChunks_sound 6469693230 32 680 [173350625309243864042143484983721670141952665968426751980346277713909456872157794209669509505186411261808943900729,6906590694021908943029806888679482810280833193799254687489574311427185750618206403861093223106527524832770225,313676909222439893214547051715860228687524740594307411944937624703529651141964867207224404933722899603594302141235282,19822903317904298037938921196996715509008022657284767178794002204669512819101474370822567930429640028779917277038379870,6839430492010650862916032407787924392222403499359621770308268324476362506444003640536826357639294999,6967017333965279281384393880691214193574823748708379944949398549704034001169301917828979924240587787062499516350610,327565383863046035490123755474990563932141682784487521733300215978234455679779239035867745341482983042119593100402,216873251486146602778879961077114475411986033268492613187404181034191419447411056935822585035404446000016334493476616746,355992084805765230444843868953360446786891297597111549927008624064243316114345163956990915663710034689277070151002,16586587386787736939072180454408256522187746217015356553306275284506773987104438837350607963273760787149099866,91924880596513739839174713096227151801485319165749996893159804327731812116525346487506346236540676805454033155939893462,5150985191675860623956727489507989904014367743041357554832065923301334707716457441977186929119941283208056149441431732346,4206084799517342959519530088949994377386347148034862173595106525472182275425008806593727778017996565543510604498605602,51433466845128328334392426217804270207759938482700551681338802744540437995250297574012130774325828222755106342340774,100109090116220843238396347824271308694773881483174331768060127153831754127596127314113921674633469683246319806709822,35633272599154864624444550461845285570917115800580641659641956676772436081043878914803121662636210461343818] (by decide +kernel)

private theorem chunk_42_6469693230_1192 : ∀ t : ℕ, 1192 ≤ t → t < 1352 → (6469693230*t+1).Prime → orderCertificate (6469693230*t+1) :=
  @compactChunks_sound 6469693230 32 1192 [116667177771386755982654314855979851360985462067174900501284057665025948958107521939319483246567446949725489460150358,1935199096901333383460419482230831238621242692637789482502573999152934741647079763460901525067907113878548381922,4874776918996911551594058647462258491402634251060681474683108489333641373897782121411400802371747251656196174299871052198,12620955417111423284251906217568311196717701642342528474311814489069436877577616617153852897570682254627938066510434,451947666109403741162945818662732179560325169781355557852486793303770734252238938623928650508139875118906082026] (by decide +kernel)

private theorem chunk_42_6469693230_1352 : ∀ t : ℕ, 1352 ≤ t → t < 1360 → (6469693230*t+1).Prime → orderCertificate (6469693230*t+1) :=
  @compactChunk_sound 6469693230 8 1352 35676832721232865578081 (by decide +kernel)

private theorem band_42_6469693230_1192_1360 : ∀ t : ℕ, 1192 ≤ t → t < 1360 → (6469693230*t+1).Prime → orderCertificate (6469693230*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 1352
  · exact chunk_42_6469693230_1192 t h₁ h hp
  · exact chunk_42_6469693230_1352 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_42_6469693230_680_1360 : ∀ t : ℕ, 680 ≤ t → t < 1360 → (6469693230*t+1).Prime → orderCertificate (6469693230*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 1192
  · exact chunk_42_6469693230_680 t h₁ h hp
  · exact band_42_6469693230_1192_1360 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_42_6469693230 : ∀ t : ℕ, 680 ≤ t → t < 1360 → (6469693230*t+1).Prime → orderCertificate (6469693230*t+1) := band_42_6469693230_680_1360

private theorem chunk_42_6915878970_636 : ∀ t : ℕ, 636 ≤ t → t < 1148 → (6915878970*t+1).Prime → orderCertificate (6915878970*t+1) :=
  @compactChunks_sound 6915878970 32 636 [115956249260380626414868538478545280234646545340830721992928230749935970661712223413984891193586692201771200513363045,210738446045073098261562823182107804350864999588788970745726101355600493698104286288649859706650303374611722568466578,509390456476416403824746245076569184491969350383385367499263191208593422646371714001341693160576453448318122576643852666,170748938308070873996833344201961871514492912273359254034415094750431985995675266165406053159910091939688472379550,221328457777687093065208622336977831933999387342749944200168363341699820404049812109390028427154314589949829390421002,19087752192472615954286248655619617785393809851826476055095665885245159200742832423691624649870756995300295127859286,996259192399149245763774710891768424620324671176512464399580129652864503295734720319462714324288758067060801702,190025245025899836223947684978148866031154590697540893295570049160725173090669773514897975281029930352436492550714,1291243145309227585426255514260884558602836275576548949645467691413339874445285687784159258882283403986742774257120444474,315042959904035609616750320122005676001189461591328375508164308136628017190064016285943797502314538070281426043214,10577855647870520606552611900409870003073905425537226642950081782756394908911426778002563679707029926624479937134,34658777710888968145797311045529762278032084074537133096751634587167039962507232125740205521648763759420064478,15246369890242020565401621458237304358103944462845898663813240308845305801252577382885125534125057409687816771751857109010,8517759472795696546138762863682117833683048284393849225993149658011184358928958760414006039112494380470432758663830086,718163128834604091283939444191207760118108417275159543050056222462134198844694390239881300709404223978905074701173094,1523420028975049296008054476326736065946342842841214325204083476363562085301177680524489822469122098782212918030183463] (by decide +kernel)

private theorem chunk_42_6915878970_1148 : ∀ t : ℕ, 1148 ≤ t → t < 1244 → (6915878970*t+1).Prime → orderCertificate (6915878970*t+1) :=
  @compactChunks_sound 6915878970 32 1148 [210246642681685714707547286214046263766643892730627534465500787897172949568863152137076018123157033263534319099529237,233276053752085576850899262520533359955596201868593034680807068509939425787033456342870044576249875515719829946450,5341299791212103542214469442447940081404799973098074561133594050105406502611391472078508600160980451593661415729189] (by decide +kernel)

private theorem chunk_42_6915878970_1244 : ∀ t : ℕ, 1244 ≤ t → t < 1272 → (6915878970*t+1).Prime → orderCertificate (6915878970*t+1) :=
  @compactChunk_sound 6915878970 28 1244 127625226932762750466675216230210710491910838271918552863283573292646626443567643669504320927170694 (by decide +kernel)

private theorem band_42_6915878970_1148_1272 : ∀ t : ℕ, 1148 ≤ t → t < 1272 → (6915878970*t+1).Prime → orderCertificate (6915878970*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 1244
  · exact chunk_42_6915878970_1148 t h₁ h hp
  · exact chunk_42_6915878970_1244 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_42_6915878970_636_1272 : ∀ t : ℕ, 636 ≤ t → t < 1272 → (6915878970*t+1).Prime → orderCertificate (6915878970*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 1148
  · exact chunk_42_6915878970_636 t h₁ h hp
  · exact band_42_6915878970_1148_1272 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_42_6915878970 : ∀ t : ℕ, 636 ≤ t → t < 1272 → (6915878970*t+1).Prime → orderCertificate (6915878970*t+1) := band_42_6915878970_636_1272

private theorem chunk_42_8254436190_533 : ∀ t : ℕ, 533 ≤ t → t < 1045 → (8254436190*t+1).Prime → orderCertificate (8254436190*t+1) :=
  @compactChunks_sound 8254436190 32 533 [565359686297062847716905072724761204215811025773617122325076863320780504244829588950195186298920527562516918027163795518,582438568654653257669282381525034610247348304868857927106311786431257388726777030831536702176218953252547330154,4377683391368478991981459301762946548104375835662490440844267315916537765337935922560316001328022093298823908445,888416734731405754128295534884721765362103563878621708804463049274384048205162259761692810921466933644846129880639009758,49337113585099865527465516977551321587792997443334482856825657709301949786297666660213833113797180190670909,35604412840076347787909983194175563213103252539603019351871995678525024465603270320505531224959510160647865036177550,14518549780705965277130558189522002428594184638696426721192539960865952931382228904587764104553596858143556892462,34506816778049644273479533202436453981217565578042876576581415226841825705050982462415160571312566685249065619292294,110676252881295436497764039904645966134109245517605498896020151164210419913498448893312725957627415786663247045722230,205268127481055537264568485615315333071365714688505148987087300120029526671565366734892347380624600070360182,33322991172566494906186440582205439088801086293489735837047904855438581276021039242079619857399660721213878,233328751971488421625306403828431477223224427009872018223104974253893801619136125258906997403814855942649060285453,101427702542231740681205006722578815731150743242588402223052352298747524953107591688121540995244476423049669246,603631811339550611421606951043892176424014282208134672359213571474135260881673212936550124208724422855567215689814,31090646032673211366970360341007478691840920885380161717225744159750128575556049689293836095398312327595584269583318,5054066200117317299967557687421852426241361696762341873287852267994624027056930952647249595549246428332674779270] (by decide +kernel)

private theorem chunk_42_8254436190_1045 : ∀ t : ℕ, 1045 ≤ t → t < 1066 → (8254436190*t+1).Prime → orderCertificate (8254436190*t+1) :=
  @compactChunk_sound 8254436190 21 1045 404141615884489051915078617434104534871159068796538587412593107759907336145927 (by decide +kernel)

private theorem band_42_8254436190_533_1066 : ∀ t : ℕ, 533 ≤ t → t < 1066 → (8254436190*t+1).Prime → orderCertificate (8254436190*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 1045
  · exact chunk_42_8254436190_533 t h₁ h hp
  · exact chunk_42_8254436190_1045 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_42_8254436190 : ∀ t : ℕ, 533 ≤ t → t < 1066 → (8254436190*t+1).Prime → orderCertificate (8254436190*t+1) := band_42_8254436190_533_1066

private theorem chunk_42_8720021310_505 : ∀ t : ℕ, 505 ≤ t → t < 985 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) :=
  @compactChunks_sound 8720021310 32 505 [316025896989351651836002544936247971994738917282823321414810133604161709163480390644205871963244475428758360646,30781613712909822062941266512935907384103803194828493853492633996465415637461626438835479601259052888581906367462,11003954780434910754748022072607356516916915048457346912111927704671087744038504491402557160754369186360632425270215194,613501551425836320285611795636615177118605838943732127539215690928904606020899853886677025442148395643088165136526202,7779547552597656781937132229613465045877950970769140127492524908870023680970184991709674797069634639700691022,221790619718126065559113718811725892086305120157569011562278989446269149562553856081567444959710283124039586937,103411038364682799217665942869008998704935008488226096930524168612005213253021942756523256182625151869218132616370,95734562622939167743495329162263494872577821534474365788137704360448780719707511471747950969364917411214362348094278,257353312400478264177541239435423867203961916830033076947346558184883975351170488942315394551409504289464791335046,539137308930571599066209148699321175988839637306438265818837129641402665117700320283109299029085658625908714567,558004323513809734027839583524520182152778684185634645230069020280738480078355980564337340349198055344453832969223,26414483204519070399060069141349553185213391027420961000289381250208713954494840179773620528974572581292890,30986183010262045784100775909318266766294918671012816845420816736159660041236032458273341863415783955683057270,14991385988289882086258380525177093736010758981344970515464182386198079709376593278377193494448156231064001189736651805,84978612669910602394315577105895575099637691063080483061666527126189793934831455368425574078964899358109701616382746] (by decide +kernel)

private theorem chunk_42_8720021310_985 : ∀ t : ℕ, 985 ≤ t → t < 1009 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) :=
  @compactChunk_sound 8720021310 24 985 4387130866191890397013257907933219287842937126796968861006319222612787540996915286 (by decide +kernel)

private theorem band_42_8720021310_505_1009 : ∀ t : ℕ, 505 ≤ t → t < 1009 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 985
  · exact chunk_42_8720021310_505 t h₁ h hp
  · exact chunk_42_8720021310_985 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_42_8720021310 : ∀ t : ℕ, 505 ≤ t → t < 1009 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) := band_42_8720021310_505_1009

private theorem chunk_42_9146807670_481 : ∀ t : ℕ, 481 ≤ t → t < 961 → (9146807670*t+1).Prime → orderCertificate (9146807670*t+1) :=
  @compactChunks_sound 9146807670 32 481 [867016162433017974758094073432670788638369980205994653491841124388055232079249949976051921074604084430079430492222,582438589387049122951190017337002369138108576923265274982616051090901000722775720861288661938063609534437630598,85875780929898215707827936648917596316267534989693054818582697227081492018487276883096202867115203888799102795922,568300334188291178118228146598459524626149987629342704354729725671947768347106040534170660371212027272363780361898,189987701817836806210796624168040458568094410819402601048898578350496987080841172290174346239671905913112023270842,6186115177744273854563855211800951277663900779307295422936733181264008932997282399547513046626300386120692848834844154,3250578494243330121917605088793568944194125502498191318017254610475802713669204233740295386837992752234675306798,1897622706180293018864712432588178542513157508000184503008257283271505290472642075841628511436243282178669090909,9375382331154530342809622593643403302222728527639486564880056768628381737489609090175121975305298629776773319737,34523651122969035197401579357751868811470812506548936554524915545289494897743799678209936282154716443990370377798230,1302421012121307046829921635755005803617175833548112165499540181040813486965416372094273231248947972027076638280795106,32560194409291670741863564812841673293128591548404613717960588199210254339551586483954096656076632539442976440359,61802956774669996202564098455369054064472892932559450750048648041319879606866819322382572149902965551126,146260251435065568774325406481927742124476312803008813722813614445964521883185172790508543183681912073103896278969876554,1089901841567951977883045375523781171961164726992618746593986955422120515025573552905460284963764708642312156972186546] (by decide +kernel)

private theorem chunk_42_9146807670_961 : ∀ t : ℕ, 961 ≤ t → t < 962 → (9146807670*t+1).Prime → orderCertificate (9146807670*t+1) :=
  @compactChunk_sound 9146807670 1 961 478 (by decide +kernel)

private theorem band_42_9146807670_481_962 : ∀ t : ℕ, 481 ≤ t → t < 962 → (9146807670*t+1).Prime → orderCertificate (9146807670*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 961
  · exact chunk_42_9146807670_481 t h₁ h hp
  · exact chunk_42_9146807670_961 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_42_9146807670 : ∀ t : ℕ, 481 ≤ t → t < 962 → (9146807670*t+1).Prime → orderCertificate (9146807670*t+1) := band_42_9146807670_481_962

private theorem chunk_42_10555815270_417 : ∀ t : ℕ, 417 ≤ t → t < 833 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) :=
  @compactChunks_sound 10555815270 32 417 [4011924584644718924590894449283522003330924549055876450881418396549226439861307945541941073304356238216610961833328846,5848735794760073445710397528914399876465492029494100286132925700075136827524453627896437477052432896752039831273546,160378524633776602887499421513644750213361863570051580676322731457386497985487052117751005337745991264152390113165430,2955734889918620011827147671358947131847699501022596980829414593956905656006317032166293747768515922920397061750878,6566931589543222206390403179502494033945348783212532049428263431680695426022463961373622946867066672037913,883052042759355998055967726488180395987726750273534700007623699669331848942017931447025297750165839480960858922,452921134192977025637628174025385547663039674702512714734045843184198088284414895318131293906632745249264135128842,695168609820448819582345734742601044462984631180004922666022506590271207787769865961711881925812899733076705402,55716899602681744048793378063664497104018197511221809964004800418429910617297198956161933706242326877162162754683074,1579103667697583001604492651767482953125898542726195278255949453438272536677888123896941125434693888634792232130530,1777226728912754378701121580066390969596128990061334401751687906730836776124633319265261006185226575560169704390738,264633627959327214835677700506522196917249366838682116462323649242129477420193021468439443436098131771013387559895198,1371548897176632882394418758078579467063436546659872422902797886298516204765155014350642362139410771280954767439] (by decide +kernel)

private theorem chunk_42_10555815270_833 : ∀ t : ℕ, 833 ≤ t → t < 834 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) :=
  @compactChunk_sound 10555815270 1 833 3760318 (by decide +kernel)

private theorem band_42_10555815270_417_834 : ∀ t : ℕ, 417 ≤ t → t < 834 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 833
  · exact chunk_42_10555815270_417 t h₁ h hp
  · exact chunk_42_10555815270_833 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_42_10555815270 : ∀ t : ℕ, 417 ≤ t → t < 834 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) := band_42_10555815270_417_834

private theorem chunk_42_11797675890_373 : ∀ t : ℕ, 373 ≤ t → t < 725 → (11797675890*t+1).Prime → orderCertificate (11797675890*t+1) :=
  @compactChunks_sound 11797675890 32 373 [84679051410128130166045414318932338153324795830170178092948620854648626913186512554116242007584152484496497720114,6027179002078610318792379494561175150563469018219886375712420414007094227354864380754808124652940299544340517,127556404765849388743373531006978716515167620773402040905699722873951037921801105406849207563699183271460710699962,56682469839173177378882618932254754883388776276951108619070851413458719063416039904877490850863418584396070920389590,4085938177843855551710284995051929332212318557692357106062250286761184542627740810656087354945491248002616512942990,20061469890686123374435127569213512801776724636635787994651253205553137386391857627622511268889129283378537844388659402,485058410480110689950831252044300963895780976538144211656875110395641755768290109328750522644284767700144141736968246030,129595664450289094738714272544117179759294813526047560301554724485977084577601250756632733942080937642248773518329378,2876346477583630648462377954018527196011002296760562576715737752429756146540829640663290867046900151539007751570063722,119362328282610950506849289808720439868462462160738447081782744513501399766227164260942476221849307610317523518026,106816376251017249298348947496513765219197555889110164755736824841501952498524623085757994593147490428053277189227374] (by decide +kernel)

private theorem chunk_42_11797675890_725 : ∀ t : ℕ, 725 ≤ t → t < 746 → (11797675890*t+1).Prime → orderCertificate (11797675890*t+1) :=
  @compactChunk_sound 11797675890 21 725 6629097127384795797254296468477048071033169156841147217669779245762997980758090 (by decide +kernel)

private theorem band_42_11797675890_373_746 : ∀ t : ℕ, 373 ≤ t → t < 746 → (11797675890*t+1).Prime → orderCertificate (11797675890*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 725
  · exact chunk_42_11797675890_373 t h₁ h hp
  · exact chunk_42_11797675890_725 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_42_11797675890 : ∀ t : ℕ, 373 ≤ t → t < 746 → (11797675890*t+1).Prime → orderCertificate (11797675890*t+1) := band_42_11797675890_373_746

private theorem chunk_42_15427730010_286 : ∀ t : ℕ, 286 ≤ t → t < 542 → (15427730010*t+1).Prime → orderCertificate (15427730010*t+1) :=
  @compactChunks_sound 15427730010 32 286 [14207039773334030852526904028508431819351694872905985702893174774379873892011448581979779749477050929725143388820343342,2751798781704989972690944774765746569967140301024363791822748440912333991016041862682122363656011584493930060684724638,49351709109175457855541934785328732512013102749427905672201619106792376273563016918308299450892877844971614,186864047254255637177491445345811945263588054825314460242379661794108350300706432194654387646718658386279929912476546,512226126936845560648987045709984630403671114488760020650962704378111008593873109693605507598025150877290338644408818,1277296931951785734840904188653240708645129661583029137089782968079010404306381860418974935772817373269940925699720646,12183065319766464091191081091081459905460924047928748146590753456063045402322737597091203663317953199512486706,38198349941896184462862536002260049819518966333192018848039065077475346578812659988069153271388627441699358427316778] (by decide +kernel)

private theorem chunk_42_15427730010_542 : ∀ t : ℕ, 542 ≤ t → t < 571 → (15427730010*t+1).Prime → orderCertificate (15427730010*t+1) :=
  @compactChunk_sound 15427730010 29 542 10439809610343169888847676264949333099598569967188694327318237925283527556811358787135379501 (by decide +kernel)

private theorem band_42_15427730010_286_571 : ∀ t : ℕ, 286 ≤ t → t < 571 → (15427730010*t+1).Prime → orderCertificate (15427730010*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 542
  · exact chunk_42_15427730010_286 t h₁ h hp
  · exact chunk_42_15427730010_542 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_42_15427730010 : ∀ t : ℕ, 286 ≤ t → t < 571 → (15427730010*t+1).Prime → orderCertificate (15427730010*t+1) := band_42_15427730010_286_571

private theorem chunk_42_18232771830_242 : ∀ t : ℕ, 242 ≤ t → t < 466 → (18232771830*t+1).Prime → orderCertificate (18232771830*t+1) :=
  @compactChunks_sound 18232771830 32 242 [1672162333773280849340910209787532091175446737987975022619020516108483172741945882948480005576534545954429206614,1511128503316867250624677134908611927941916518590793359432080797359634449418666649270913407503057895894553270834694134,288804981338099100264353119360530588815234488605387493963285713580826684596893656203671753123478855922189481279934,208048294406783083377485162317466959927225463786458786101938648803327625090213893707106393341403033146304233594,30080133455882549156183090454267510293366272147873000249234586612228334534882189742951511338479554803328939460962,115802496235275938564263824712824967625924564092001804892923141075326687786669271118479228621944344275898838741753530214,374626887346485703097614103088047553626242696606540647682320104474679561560863350218580304375247094904956174961999894] (by decide +kernel)

private theorem chunk_42_18232771830_466 : ∀ t : ℕ, 466 ≤ t → t < 483 → (18232771830*t+1).Prime → orderCertificate (18232771830*t+1) :=
  @compactChunk_sound 18232771830 17 466 1373451238031100830674201212703381268065614213981917980743 (by decide +kernel)

private theorem band_42_18232771830_242_483 : ∀ t : ℕ, 242 ≤ t → t < 483 → (18232771830*t+1).Prime → orderCertificate (18232771830*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 466
  · exact chunk_42_18232771830_242 t h₁ h hp
  · exact chunk_42_18232771830_466 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_42_18232771830 : ∀ t : ℕ, 242 ≤ t → t < 483 → (18232771830*t+1).Prime → orderCertificate (18232771830*t+1) := band_42_18232771830_242_483

private theorem cases_42_0_10 : rangeCases 42 [6469693230,6915878970,8254436190,9146807670,8720021310,10555815270,11797675890,15427730010,18232771830,2156564410] :=
  ⟨leaf_42_6469693230, leaf_42_6915878970, leaf_42_8254436190, leaf_42_9146807670, leaf_42_8720021310, leaf_42_10555815270, leaf_42_11797675890, leaf_42_15427730010, leaf_42_18232771830, leaf_42_2156564410, True.intro⟩

theorem cases_42 : rangeCases 42 [6469693230,6915878970,8254436190,9146807670,8720021310,10555815270,11797675890,15427730010,18232771830,2156564410] := cases_42_0_10

end PrimitiveRootSums.Witness

namespace PrimitiveRootSums.Witness
theorem complete_42 {N : ℕ} (even : 2 ∣ N) (lo : 2^42 ≤ N) (hi : N < 2^(42+1)) (hp : (N+1).Prime) :
    sieveWins N ∨ orderCertificate (N+1) :=
  finish_band (cover_42 even lo hi) cases_42 lo hi hp
end PrimitiveRootSums.Witness

namespace PrimitiveRootSums

set_option maxRecDepth 64000 in
private def tree_43 : CoverTree := (.split 5 (.split 7 (.split 11 (.split 13 (.split 17 (.split 19 (.split 23 (.split 29 (.split 31 (.residual 6469693230) (.split 37 (.residual 6915878970) (.split 41 (.residual 8254436190) (.prune [43, 47] [3, 5, 7, 11, 13, 17, 19])))) (.split 31 (.split 37 (.residual 8720021310) (.prune [41, 43] [3, 5, 7, 11, 13, 17, 19])) (.prune [37, 41, 43] [3, 5, 7, 11, 13, 17, 19]))) (.split 29 (.split 31 (.split 37 (.residual 10555815270) (.prune [41, 43] [3, 5, 7, 11, 13, 17, 23])) (.prune [37, 41, 43] [3, 5, 7, 11, 13, 17, 23])) (.prune [31, 37, 41, 43] [3, 5, 7, 11, 13, 17, 29]))) (.prune [23, 29, 31, 37, 41] [3, 5, 7, 11, 13, 19, 23])) (.prune [19, 23, 29, 31, 37, 41] [3, 5, 7, 11, 17, 19, 23])) (.prune [17, 19, 23, 29, 31, 37, 41] [3, 5, 7, 13, 17, 19, 23])) (.prune [13, 17, 19, 23, 29, 31, 37, 41] [3, 5, 11, 13, 17, 19, 23])) (.prune [11, 13, 17, 19, 23, 29, 31, 37, 41] [3, 7, 11, 13, 17, 19, 23])) (.prune [7, 11, 13, 17, 19, 23, 29, 31, 37, 41] [5, 7, 11, 13, 17, 19, 23]))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem check_43 : tree_43.checked 43 2965821 3 {2} = true := by decide +kernel

set_option maxRecDepth 64000 in
theorem cover_43 {N : ℕ} (even : 2 ∣ N) (lo : 2^43 ≤ N) (hi : N < 2^(43+1)) :
    sieveWins N ∨ ∃ d ∈ ([6469693230, 6915878970, 8254436190, 8720021310, 10555815270] : List ℕ), d ∣ N := by
  have hit := CoverTree.band_sound tree_43 even lo hi check_43
  have eq : tree_43.leaves = [6469693230, 6915878970, 8254436190, 8720021310, 10555815270] := by decide +kernel
  rwa [eq] at hit

end PrimitiveRootSums

namespace PrimitiveRootSums.Witness

private theorem chunk_43_6469693230_1360 : ∀ t : ℕ, 1360 ≤ t → t < 1872 → (6469693230*t+1).Prime → orderCertificate (6469693230*t+1) :=
  @compactChunks_sound 6469693230 32 1360 [7909891496333458446494503282918207988686208998282989744763781648346404540554595777134810033112489702498149901325,126941845466306647000375299237891857468122153157496937176040437563608652209725758469411518124974188167332881982568094,948662418199267872836944934682258406966067626510517291602840371173308220635305512315887982567350497206544571713382776978,52550988939375072010063300216483647200719090808637472343127104839344543883186142638461316857042883394042568114250,11990370501904216032436189625597121282574919437618709054265460775578832893453933178869342834019124296801960542370758622,62822205708838150312814551533357164132968080711628852131143061668359111911318272726981516770123453287183315120423034,48068090754843104463681327959432596816546174739489565953934772359514857109712729066065971789552118219050776991406127,61665579441205532446274408540296763161972242243546309318316957273298481703777268539311237820213998070799459084664966,1615482436651359992434293270481144099879476024220588480856841918664739187380391395867552852045013001212362595384688758,5431004969890084814365913212606786037120000422458278675899526522915147569688855700844604885053557575488396317,3082829099763360318930980276602314466318881778375158323030041824761935175210690650378054986739217660287263965698,119745160084648788779643388765580314424806171947046247576909890684776101009903262671464924220138123489748106639101011,178924321046055015988693750689622691540764354308020937509024587097730263307970995515445732744951741516123149,735066307945640726986799561392468375599139500468813788069465945279842961101005046207096995734672839345700958,1334651761435715632247009329768683263178289451392316249085130892408734893054790579312155006515411507954984157750,883052055077957536813271340761674761606951894048573867372324360053379276045151489190972574867785118693919293786] (by decide +kernel)

private theorem chunk_43_6469693230_1872 : ∀ t : ℕ, 1872 ≤ t → t < 2384 → (6469693230*t+1).Prime → orderCertificate (6469693230*t+1) :=
  @compactChunks_sound 6469693230 32 1872 [271754560663919325084449890028493537611044837035224908455738509514852723159974138148263479360413307862746616823870,35653515644027128272374589636016907961666740995140637309345985744704579657613776263059867126978067883380558,1694286294040342739442267237948776062471326267053442773025113612980748956470484572749806645501524781858891385534436062,279200153424461899874838230119484679568347591407738636370993058483223249991143286583321049604505738332015766467314542,199607338328599172485709562930770494392235029666106325009441246940379137074310573375866077708327320827813869651434,12719706678417369497805138737739308708999688526533988775629773412845891361114269104521663573814299869118771264527,11028822791782032283351719191758081271077593181751087760026597397933700334224961248962932424166715207399305623178,260829079989930979131042799401748671875197496799942930373968942162958917992379058497859752293351469104989279325520174,3085913285152700543137662747544853198568154264325525763109912234253617714714086697047351295639083406533815435490,6767985983628464089748992526156626443746484392835240949322448461618673149194435992930091264167433404373889187946,73961730932073164143325588592696282356754166027598822709767262922994174758363917468201978004222597168289096108455999,20624487898232092548409016035189493839287544047665661050045086131729577179682611970347779071658440312917508025745494,468387461577243308885147438203275891099008263558557659799545569650815450792729500857710630781627661339232043550,158846172915641843512957672643309047844594983055590542867772949553288882682297557980780401933612639742964973699346,756967517275937208937254594744825701618922706850447878729271272284855542982193117915624278607454700469861224697303142,2840101517784384898273127081330013730597936188303892505592812856260532937345500738344049566901805778005031] (by decide +kernel)

private theorem chunk_43_6469693230_2384 : ∀ t : ℕ, 2384 ≤ t → t < 2704 → (6469693230*t+1).Prime → orderCertificate (6469693230*t+1) :=
  @compactChunks_sound 6469693230 32 2384 [81419349425831413376857014855928151702493775040783676851277030193273597309133925033953001582867085951106367558254674,1372484741200979622037322148986535683346273719184619721586567644391758688303931038099333563712134034256481583153,16314972541397472675678894333660409601511803137518666971409660496405732949087098713406448379846052903528491426784782,143456240177691988056322650574219472412027648670360621675383131722986782068955873250406759007912252395867605174698639562,223558061855204971648476006420545674465041856139914672737499004353704736181530047683114019612968887472157677665,154276773512234358406363130928248122657349970128935463042550943662335572182559827329248647263504462038339458526,12269227503806983333784663351835353521660639920281671075869920550155587738402556387514645782411056043401262717005,636088667319312612461946271505997829464387991877518616846782399530685169541532508860951209658655747690713587413007,43420369283040166576708764344647282716532390783183743388372658638344413071896634252691474057754475180074012246090,74533347449190917489052710984247355839017937273167465745280408497153016665268432395642233724821690374492598586391] (by decide +kernel)

private theorem chunk_43_6469693230_2704 : ∀ t : ℕ, 2704 ≤ t → t < 2720 → (6469693230*t+1).Prime → orderCertificate (6469693230*t+1) :=
  @compactChunk_sound 6469693230 16 2704 123568180459684672647192874409574170117357276506066507530802 (by decide +kernel)

private theorem band_43_6469693230_1360_2384 : ∀ t : ℕ, 1360 ≤ t → t < 2384 → (6469693230*t+1).Prime → orderCertificate (6469693230*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 1872
  · exact chunk_43_6469693230_1360 t h₁ h hp
  · exact chunk_43_6469693230_1872 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_43_6469693230_2384_2720 : ∀ t : ℕ, 2384 ≤ t → t < 2720 → (6469693230*t+1).Prime → orderCertificate (6469693230*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2704
  · exact chunk_43_6469693230_2384 t h₁ h hp
  · exact chunk_43_6469693230_2704 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_43_6469693230_1360_2720 : ∀ t : ℕ, 1360 ≤ t → t < 2720 → (6469693230*t+1).Prime → orderCertificate (6469693230*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2384
  · exact band_43_6469693230_1360_2384 t h₁ h hp
  · exact band_43_6469693230_2384_2720 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_43_6469693230 : ∀ t : ℕ, 1360 ≤ t → t < 2720 → (6469693230*t+1).Prime → orderCertificate (6469693230*t+1) := band_43_6469693230_1360_2720

private theorem chunk_43_6915878970_1272 : ∀ t : ℕ, 1272 ≤ t → t < 1784 → (6915878970*t+1).Prime → orderCertificate (6915878970*t+1) :=
  @compactChunks_sound 6915878970 32 1272 [565264848405436063162176215289703809748650521210525613143037469501056858307692674566256008680316969297208983615,4207703318923326308180160116205036234785668974283195785276588237108587008677747609474167449373313676635518522662907951,214036779654713438965126816300512324698900181240380077837540057436256391441784116675907425384205739587673713017034,103411045245179001746183497052736839320796481704352530875940118486442966700684004641132350576921244939900141179942,2175804955878825684892776902922649725926548011333769161258075612996353723306180574744722420926653756569839639,14398187240529649248054091880099839281645828283736897224543246522131076115996255050101361716796392789711955067751449,127460106026689558799268110984953932507863818336002193775401860212730907711857871224517198546114950777543524883706,222050006296135037181592780139668737220906988352018345079866573823300300473580944741234679990862011728245223183995642546,25965922165035818275837342162813818028505304766677302761067982325245533108536605102992504845686009404152570337171671167,12620955242806173434563925497422717858551912998078334926552711604413726917055473309183021069892996226324122075924614,2049086542672063832935215603811647074524943812693505788192994471845937165588043202793612565740436694769306960206,7604589108207984889942033166378373995399807650539940927430330297859131919832928485696132329716020553096081536968575110,15933659159722753348402338739700354825982307706420705738250260759458981252818366019890801230955228207370856891888116432982,193928479061206883666396254053974565275271677946654187794772267862202796656750158467371008596150187868977208905938266766962,32937615651095677927720911358507347200107638658845470176623728265772698605688878051246062631181007954517663456174290,513541565015118164811550146103285902713687985524343305706359257053166503234675404771449196683261216554903012879894294] (by decide +kernel)

private theorem chunk_43_6915878970_1784 : ∀ t : ℕ, 1784 ≤ t → t < 2296 → (6915878970*t+1).Prime → orderCertificate (6915878970*t+1) :=
  @compactChunks_sound 6915878970 32 1784 [19188777048762307693737044226821970537932286708601103694501038690872719521772522639882769199346139512104629774485357826,7274344166830824046564989929426698270763893072111299620208678644961619806022625159232039125016893725060217085437010570641502,4256737602364708569714547736552482840519457908656001398272136263212644494242563102675017796832091837680321818,1851899011213998676162261123308865950678588985397812352185215990300629609018667524949172064112623297654867126156001354,3979643426478997800742567696620205812337302815738661036330758258801936150916684684688458715253491153515616483500097838,587333804636844414052875146658436048333562243744619802627796547936540653293572984532973591313280721807450210051830,119745159671818975838191188738138048894405530504012709664649050457804198282276278505034128492572305578560826913615887,513177258793930884580993690936547292299468219013326207102444134726987492735777646478555187487774247904098863751889590,1555986731531831050480581275134233215108904573868388139187593995748744389203609999484940171530960393591207785136270,11389642934475969573598130988742470733135014170112310325153984980692322716069778520093728009932601089185581743284990,539516596349248757909630723697365728215443239888611533957925043995795991512304160262548620002236413312975045164039,5317100418890413402193631292218980595218319376033853555335312186015775820879545189980635510139773446512543083653,6422527837286705465458216453435112972252083774233696630534560204239638274254888628266017600362182546582778982139166778,1072646066733454011024154962080025173606137190493406952625674672177812796625560955887401304081158007652630867724732465774,950881228427454683544879909370061515107159030974803542006929075305523311113154687351850467901989956193531324092384670,929158409154917457256665537679825849560260865698516828301322597476701337993181594695144858222835979169130469443101524230] (by decide +kernel)

private theorem chunk_43_6915878970_2296 : ∀ t : ℕ, 2296 ≤ t → t < 2520 → (6915878970*t+1).Prime → orderCertificate (6915878970*t+1) :=
  @compactChunks_sound 6915878970 32 2296 [16586582071768476694246879541486572112420393905774518906929478467196752533269936346480249492780771582919851031,45062701255800663506408964714526329871975494305668221214177638192874774158996963297921541802805255922327224402,146727562792140617639218758543993645094611006916337120339284465307990072091715876157396549344143698629561808887831,48077710383187548538397938346549423893792606231391493680704095961730469069353851798257162871062771467049119963414742,1385482972299839097747835075821705853480591320033958642861697011738554603071149085920998921214570226032118192649739515724230,28350253329286224045885839918258851746625872727248978887371632847123922590670562358562619798644113931308964919689301,367087501699272256231329338366873052712622339937826903866955397094697368071031798518295597385771914396723190905700518] (by decide +kernel)

private theorem chunk_43_6915878970_2520 : ∀ t : ℕ, 2520 ≤ t → t < 2544 → (6915878970*t+1).Prime → orderCertificate (6915878970*t+1) :=
  @compactChunk_sound 6915878970 24 2520 333851574976931070089259850223150403602405936659560128173996941014408926742761189671274 (by decide +kernel)

private theorem band_43_6915878970_1272_2296 : ∀ t : ℕ, 1272 ≤ t → t < 2296 → (6915878970*t+1).Prime → orderCertificate (6915878970*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 1784
  · exact chunk_43_6915878970_1272 t h₁ h hp
  · exact chunk_43_6915878970_1784 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_43_6915878970_2296_2544 : ∀ t : ℕ, 2296 ≤ t → t < 2544 → (6915878970*t+1).Prime → orderCertificate (6915878970*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2520
  · exact chunk_43_6915878970_2296 t h₁ h hp
  · exact chunk_43_6915878970_2520 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_43_6915878970_1272_2544 : ∀ t : ℕ, 1272 ≤ t → t < 2544 → (6915878970*t+1).Prime → orderCertificate (6915878970*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2296
  · exact band_43_6915878970_1272_2296 t h₁ h hp
  · exact band_43_6915878970_2296_2544 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_43_6915878970 : ∀ t : ℕ, 1272 ≤ t → t < 2544 → (6915878970*t+1).Prime → orderCertificate (6915878970*t+1) := band_43_6915878970_1272_2544

private theorem chunk_43_8254436190_1066 : ∀ t : ℕ, 1066 ≤ t → t < 1578 → (8254436190*t+1).Prime → orderCertificate (8254436190*t+1) :=
  @compactChunks_sound 8254436190 32 1066 [143755757225268839258521424201751667492577119625898543290296642478527827478709100241358003533393494950766309604853606,1016140814042999292636958411326545512157499428395549596287770375859874373154325034340069439045173356663171752112727055,54195795329479119389293909629812291006905177725694027271739394398057907532997326805248447851681026497413512206105266,21852658056713889870319643469320081092257815702426375170110155545696356218222757168139864156384609054358788638090,315108708166407600275634414561643812433837479048291391051651040817183250673962862849419728120861976706462542465962,270610823759958268739576033221373807190772263975596146554858663225684299189574333803844098051118484507505698557990535710,8928817567534875102087971065928653680053198866927853380909107930792212755992472757950369514938338970254725002320903,242381443213782032734073326231074882576835394211830007821887076857017112971590262050301806815569194793195226072749220454,34052876137648435604293891032299391732208239799249590194921896964973628110665157038372998691298920084471042582201237662,1576010508315140618943288825736619140637453084761361843770934632424452267285921742917854491024015380036801211792454450,133289599274307589344310750347661456142025096289416304724587770366748973840739168682380117595877671956700215740727810,129320643099305795623600106897840706696971666984354061275774085921787921334381729310497529203062385534687945206,3112758525346505613917318242998074676461772939952906664541798575857427940023481452882549556560704051334089792134446726,16004433392723550373823202783632989123733297987686189768477332815073440548198490153419927183792843057939901166,21855804958802354881641429435261247167583740041334057999516092541569564988768902558062535235653902623880564353008014,8420479254972497505610802183207067249919477186476624194521807900566227937306464622371748349760348499664972021906] (by decide +kernel)

private theorem chunk_43_8254436190_1578 : ∀ t : ℕ, 1578 ≤ t → t < 2090 → (8254436190*t+1).Prime → orderCertificate (8254436190*t+1) :=
  @compactChunks_sound 8254436190 32 1578 [632490984983354128234262260871820189593138193083919293591543439634538314089101010658692429562095171939240914190394,2179068849728685797379786752309861299441824937098917938535696025088128776571376791607725510724593556261094435411331795358,39577798113766186107502705070919946233538890262210810161863966415010331514414222253867302875974741922751241253,1762863141383764257376474203403926579520207689405702744849720436230052063399496073132375777531763748442231678173510,8523608210833179846060202593741993450316799142030336417975914597580659494269626741935692957320688086828713558692332674,10677943972204074266271065739821395344371848641305825170642315760040204494455293541604479991249224803044200730299733190,6151496043983323201492934083200963469115442155766965653120301483522656365877785729259021342899373290879566354269090282,172591802005176426481937123033946454406682200402929075760701063689921084961791161685916833078220777013399034271647310,65294587328635550710216721045142843023385558205944240094126495796845429606191871540867479175789293764467096081662014,582438572581323664987262057541675041877378895145761750786792455454951506508532567776768621904974483677529525279,62145217415652873084453402383757902935194163656380182275171800984062114218521870174009624530990276709011069031417402,6723275135575414271019508826771763464822614289425487667042877199619593411663677515731967196227473570232917568874668814,18132872537492501307916835755298760423358950937554569632333752091268054060319210606917363295101292363069542237208710,23045074515607629442888951404961162835585665801319340038750911525118486262163677432456594772121906269059547530,2010353462379122260859719644303827135429570798492120890398107168598248219583346596381468167443008145356372353071,18777518848727607005529513828379724747684917343998663187904670613018211153657904347732778102936460360422589519104686] (by decide +kernel)

private theorem chunk_43_8254436190_2090 : ∀ t : ℕ, 2090 ≤ t → t < 2122 → (8254436190*t+1).Prime → orderCertificate (8254436190*t+1) :=
  @compactChunks_sound 8254436190 32 2090 [2631688748497873946317119868573922667624796631570431248857497808269070352813202357004324099415299082657403834250] (by decide +kernel)

private theorem chunk_43_8254436190_2122 : ∀ t : ℕ, 2122 ≤ t → t < 2132 → (8254436190*t+1).Prime → orderCertificate (8254436190*t+1) :=
  @compactChunk_sound 8254436190 10 2122 23149485685960497263110174872986 (by decide +kernel)

private theorem band_43_8254436190_1066_2090 : ∀ t : ℕ, 1066 ≤ t → t < 2090 → (8254436190*t+1).Prime → orderCertificate (8254436190*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 1578
  · exact chunk_43_8254436190_1066 t h₁ h hp
  · exact chunk_43_8254436190_1578 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_43_8254436190_2090_2132 : ∀ t : ℕ, 2090 ≤ t → t < 2132 → (8254436190*t+1).Prime → orderCertificate (8254436190*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2122
  · exact chunk_43_8254436190_2090 t h₁ h hp
  · exact chunk_43_8254436190_2122 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_43_8254436190_1066_2132 : ∀ t : ℕ, 1066 ≤ t → t < 2132 → (8254436190*t+1).Prime → orderCertificate (8254436190*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2090
  · exact band_43_8254436190_1066_2090 t h₁ h hp
  · exact band_43_8254436190_2090_2132 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_43_8254436190 : ∀ t : ℕ, 1066 ≤ t → t < 2132 → (8254436190*t+1).Prime → orderCertificate (8254436190*t+1) := band_43_8254436190_1066_2132

private theorem chunk_43_8720021310_1009 : ∀ t : ℕ, 1009 ≤ t → t < 1521 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) :=
  @compactChunks_sound 8720021310 32 1009 [11601664842312977774442640361532179265402770137183004239577190789539833745208601509719446183924126117587887111,432921498464712647970767336334245729235658021111685036160258395514377397900505032978053923558618179865529024678,7120781694150098350277713154562125046779430769633250503492781918695527472432683169608268488482019092953997246850,528863542792169619277140087370143896478136141568466571649811969412465945279978124276622876568198592902070,76474418229967320621229975156232283366887301832572298174863195951461056265128406738136670223968592525006995658,3787636057584124618436479079711294507921884886969643301324327912579624750731686714900888827868399804537358909726353523134,4441864347318397376520788792895667321528908778266045306125716091458926241297758686295304006247518660479254152615950,30230440717037361508229267090789853270719297075376619046924845445412040244141810277372942976223888587497358231530,963342818245990996873709693713293432304511561552286852849367100314380955627311507972149763740492874756283959070,35901807878966523045336244156732648789436932851422407302717961218278852131351825289520932465314295486583239566865406623878,762355747655877765614073121511809269639163352162630177142513640722369412434100384285093510976712574069476209721430,8944259211825452893440852791316162582162843490272112523599508882003661071609239979868362115218936110643233913338593582,98601230538550993814889740826566807742953499785945134745166098958604929508050690349243635158417548532955704459310,6305244486213631474503734257863231436463215550151848498699852916783680736074253547981197909888713539899577682626613834,847399246276261992288184622576947058666787435273784070723869731592152288732599155310443938372830169227402866192983921018,574773250130883624567926442547763889163304585070306410479737335337849377421647037839255851071144074476092376744054] (by decide +kernel)

private theorem chunk_43_8720021310_1521 : ∀ t : ℕ, 1521 ≤ t → t < 2001 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) :=
  @compactChunks_sound 8720021310 32 1521 [78291788055444020194801759673056248220526060996665972571905986736876082322245449091009216575465595773645924000140700846,147449696581489885562186651515195125762038846363673358410117913923508957389802578100677175453286409048414349659472354,68645683005131912068994120943393779455622152526924887643908423101976367652653885283988183629886693994277959291109498,15705879110822291233182828002195840056373207733652945389252574939410632375112681150299144471109268826390265962,5416850840410456886489958993624713280634112933284720449330979409238814652773467275766270740676675595005912623102,173350647405442331233385297994328262031729579885245493452326304884929031566730613443235884736419566366333136303182,3980841077511807954530200469185698138996097969877317893916797130032130398438137130829728903664823016482382481327129270,478604811912853382565504058405440420162416921860454638519250475404112355355857140473067767748068607197479044193750,432159722040641943418901671796494688206030320087580870306556210081029256742794204879945716220997792521735475430,73809855387571659058889174532743462670873979701785210827983060054197478944638753965290200245662660525139808024601,1560441683128965257469211823728235845509329962721323549774357902267088803806438256939721115712706843656467255402,385434027073778644135597338215978948330698521245792894932270517163686960249494801495297205533289097842966507118599,995784764347339224841671269955667308222733241335843465257083148270019583299206034066529564336482567545459572882,1258818866641978191389512607195024314095608243289606061530135492551968659285777005528675785583400545215521488990,254573899598028060852345132482091250713408676218487842636651251112615617993278358899820015207125823120024418991997002] (by decide +kernel)

private theorem chunk_43_8720021310_2001 : ∀ t : ℕ, 2001 ≤ t → t < 2018 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) :=
  @compactChunk_sound 8720021310 17 2001 276393355776733204036270091920833658029171670540227841768816846 (by decide +kernel)

private theorem band_43_8720021310_1521_2018 : ∀ t : ℕ, 1521 ≤ t → t < 2018 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2001
  · exact chunk_43_8720021310_1521 t h₁ h hp
  · exact chunk_43_8720021310_2001 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_43_8720021310_1009_2018 : ∀ t : ℕ, 1009 ≤ t → t < 2018 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 1521
  · exact chunk_43_8720021310_1009 t h₁ h hp
  · exact band_43_8720021310_1521_2018 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_43_8720021310 : ∀ t : ℕ, 1009 ≤ t → t < 2018 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) := band_43_8720021310_1009_2018

private theorem chunk_43_10555815270_834 : ∀ t : ℕ, 834 ≤ t → t < 1346 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) :=
  @compactChunks_sound 10555815270 32 834 [538990525338259945473937016777479387276240558033502462171022643046193012126387353146522478651509613449603283157110,5848739317573880483668250150563763598786403990801176600998371830959433143586607529408829838366144854630633182331074,1691994389500456978751097565176094426347231142458511740462878573248781819024746600413562743011586654081400411862062542,95239632195662210803717245711293476900689794392454306831168355718303555361332708475080967018276268597653583,363141108060059243796722928161065247652981685959125699452957654037588319461499092766832447305771117753433047730223,47831207376200681992048988436318059990805534246678333646735294250705302093754239201930113391537812408141119771117378,34784992163684953822027675575516171988551957251172512856283091955586163134188054529852415723830723218702647217356906,1175125434229182926823472361384419146459773103841050549504335440591147732634544864755037029267448367990399992488601323538,151347831025449382164143200332852510593840069252007694861313654233546341621788754087393527809184031371815917846,161258110271148770193308588228845388510049723101655365645908530963848495581118337754767615151849870038228621328530,189930779429474990257655667342021333397070487775861102633557237124939379230771628180944624189716269428012602836576510,3364232582135070273751676614936528173146777478965147647610832836635444347703568624610080489033261106400132601846,1568518476657932322978929307981855929212858922167109748859144861721837458858216075266422509376832743554681042813898524206,10002010737408355722286009169576519283905610165892344392471512881777685425674599909174522672503918878612346275627130,13063768206356744874377618256069167962750253160493207858368078515590138441266914533611206160341605050587545826,127483228436476947257244056047186320964457285865434750802249278998233893008912544428063356445614384962024830402598] (by decide +kernel)

private theorem chunk_43_10555815270_1346 : ∀ t : ℕ, 1346 ≤ t → t < 1666 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) :=
  @compactChunks_sound 10555815270 32 1346 [34485172638705564289057512463447116620208077010700896340285512432964266172403953136551686342168326710924597492973710,183495142952314069050351284235979899967304664150528147898965661017516508692780413547791981713875148062496271281772588130,3787363932748223414296545220325582241315136521565539560643552385720450096021243522600027121841851205365287105930985546,1105267228008562491867589329608052429139711579232857181503075056784832946371526450075498478590835177647565640659918401559,45694474988293694953301734418830413506200406635799757367246625388548232604588575906013267851484159425790890475602,21946918025023284718628479413319452527449646385958267483174870613667015132399997592784332420852938413449571034449010910,216868650296673555378057540678129674659970757540398729152457608735021177796189852779747208025647636718952743719874214102,84229029642886281740159198211964509298419190380007021933885433654921508833867049570023013587076801076064262555054,11389642741822123154390856965057544218583680680621569105586041771305328426082574565907542063964001438080527742534026,5761400748074115334637119373230679189534318639157936439920259083065649693980296110910804227408831295767484467865597248074] (by decide +kernel)

private theorem chunk_43_10555815270_1666 : ∀ t : ℕ, 1666 ≤ t → t < 1667 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) :=
  @compactChunk_sound 10555815270 1 1666 0 (by decide +kernel)

private theorem band_43_10555815270_1346_1667 : ∀ t : ℕ, 1346 ≤ t → t < 1667 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 1666
  · exact chunk_43_10555815270_1346 t h₁ h hp
  · exact chunk_43_10555815270_1666 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_43_10555815270_834_1667 : ∀ t : ℕ, 834 ≤ t → t < 1667 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 1346
  · exact chunk_43_10555815270_834 t h₁ h hp
  · exact band_43_10555815270_1346_1667 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_43_10555815270 : ∀ t : ℕ, 834 ≤ t → t < 1667 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) := band_43_10555815270_834_1667

private theorem cases_43_0_5 : rangeCases 43 [6469693230,6915878970,8254436190,8720021310,10555815270] :=
  ⟨leaf_43_6469693230, leaf_43_6915878970, leaf_43_8254436190, leaf_43_8720021310, leaf_43_10555815270, True.intro⟩

theorem cases_43 : rangeCases 43 [6469693230,6915878970,8254436190,8720021310,10555815270] := cases_43_0_5

end PrimitiveRootSums.Witness

namespace PrimitiveRootSums.Witness
theorem complete_43 {N : ℕ} (even : 2 ∣ N) (lo : 2^43 ≤ N) (hi : N < 2^(43+1)) (hp : (N+1).Prime) :
    sieveWins N ∨ orderCertificate (N+1) :=
  finish_band (cover_43 even lo hi) cases_43 lo hi hp
end PrimitiveRootSums.Witness

namespace PrimitiveRootSums

set_option maxRecDepth 64000 in
private def tree_44 : CoverTree := (.split 5 (.split 7 (.split 11 (.split 13 (.split 17 (.split 19 (.split 23 (.split 29 (.split 31 (.residual 6469693230) (.split 37 (.residual 6915878970) (.split 41 (.residual 8254436190) (.split 43 (.residual 9146807670) (.prune [47, 53, 59] [3, 5, 7, 11, 13, 17, 19, 23]))))) (.split 31 (.split 37 (.residual 8720021310) (.split 41 (.residual 10407767370) (.prune [43, 47, 53] [3, 5, 7, 11, 13, 17, 19]))) (.split 37 (.split 41 (.residual 11125544430) (.prune [43, 47, 53] [3, 5, 7, 11, 13, 17, 19])) (.prune [41, 43, 47, 53] [3, 5, 7, 11, 13, 17, 19])))) (.split 29 (.split 31 (.split 37 (.residual 10555815270) (.split 41 (.residual 12598876290) (.prune [43, 47, 53] [3, 5, 7, 11, 13, 17, 23]))) (.split 37 (.split 41 (.residual 13467764310) (.prune [43, 47, 53] [3, 5, 7, 11, 13, 17, 23])) (.prune [41, 43, 47] [3, 5, 7, 11, 13, 17]))) (.split 31 (.split 37 (.split 41 (.residual 16981094130) (.prune [43, 47] [3, 5, 7, 11, 13, 17])) (.prune [41, 43, 47] [3, 5, 7, 11, 13, 17])) (.prune [37, 41, 43, 47] [3, 5, 7, 11, 13, 17])))) (.split 23 (.split 29 (.split 31 (.split 37 (.residual 11797675890) (.split 41 (.residual 14081097030) (.prune [43, 47, 53] [3, 5, 7, 11, 13, 19, 23]))) (.split 37 (.split 41 (.residual 15052207170) (.prune [43, 47, 53] [3, 5, 7, 11, 13, 19, 23])) (.prune [41, 43, 47] [3, 5, 7, 11, 13, 19]))) (.split 31 (.split 37 (.split 41 (.residual 18978869910) (.prune [43, 47] [3, 5, 7, 11, 13, 19])) (.prune [41, 43, 47] [3, 5, 7, 11, 13, 19])) (.prune [37, 41, 43, 47] [3, 5, 7, 11, 13, 19]))) (.prune [29, 31, 37, 41, 43] [3, 5, 7, 11, 13, 23]))) (.split 19 (.split 23 (.split 29 (.split 31 (.split 37 (.residual 15427730010) (.split 41 (.residual 18413742270) (.prune [43, 47] [3, 5, 7, 11, 17, 19, 23]))) (.split 37 (.split 41 (.residual 19683655530) (.prune [43, 47] [3, 5, 7, 11, 17, 19, 23])) (.prune [41, 43, 47] [3, 5, 7, 11, 17, 19]))) (.prune [31, 37, 41, 43] [3, 5, 7, 11, 17, 19])) (.prune [29, 31, 37, 41, 43] [3, 5, 7, 11, 17, 23])) (.prune [23, 29, 31, 37, 41, 43] [3, 5, 7, 11, 19, 23]))) (.split 17 (.split 19 (.split 23 (.split 29 (.split 31 (.split 37 (.residual 18232771830) (.prune [41, 43] [3, 5, 7, 13, 17, 19, 23])) (.prune [37, 41, 43] [3, 5, 7, 13, 17, 19, 23])) (.prune [31, 37, 41, 43] [3, 5, 7, 13, 17, 19])) (.prune [29, 31, 37, 41, 43] [3, 5, 7, 13, 17, 23])) (.prune [23, 29, 31, 37, 41, 43] [3, 5, 7, 13, 19, 23])) (.prune [19, 23, 29, 31, 37, 41, 43] [3, 5, 7, 17, 19, 23]))) (.prune [13, 17, 19, 23, 29, 31, 37, 41] [3, 5, 11, 13, 17, 19, 23])) (.prune [11, 13, 17, 19, 23, 29, 31, 37, 41] [3, 7, 11, 13, 17, 19, 23])) (.prune [7, 11, 13, 17, 19, 23, 29, 31, 37, 41] [5, 7, 11, 13, 17, 19, 23]))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem check_44 : tree_44.checked 44 4194305 3 {2} = true := by decide +kernel

set_option maxRecDepth 64000 in
theorem cover_44 {N : ℕ} (even : 2 ∣ N) (lo : 2^44 ≤ N) (hi : N < 2^(44+1)) :
    sieveWins N ∨ ∃ d ∈ ([6469693230, 6915878970, 8254436190, 9146807670, 8720021310, 10407767370, 11125544430, 10555815270, 12598876290, 13467764310, 16981094130, 11797675890, 14081097030, 15052207170, 18978869910, 15427730010, 18413742270, 19683655530, 18232771830] : List ℕ), d ∣ N := by
  have hit := CoverTree.band_sound tree_44 even lo hi check_44
  have eq : tree_44.leaves = [6469693230, 6915878970, 8254436190, 9146807670, 8720021310, 10407767370, 11125544430, 10555815270, 12598876290, 13467764310, 16981094130, 11797675890, 14081097030, 15052207170, 18978869910, 15427730010, 18413742270, 19683655530, 18232771830] := by decide +kernel
  rwa [eq] at hit

end PrimitiveRootSums

namespace PrimitiveRootSums.Witness

private theorem chunk_44_6469693230_2720 : ∀ t : ℕ, 2720 ≤ t → t < 3232 → (6469693230*t+1).Prime → orderCertificate (6469693230*t+1) :=
  @compactChunks_sound 6469693230 32 2720 [107432033102405516689325376050852570123867334683142202005394335911519059985418676227801873840993510424379872868566478,18497346856241515832640172981259725825799851943273527087390280597276974653915395162679771595243971701995459053803490,3626061970386174719815690149629151691040214676930646509562653133798422803245820382531739128793003958226156079777116602,1171190034946415609233457468134207658907713656692781079931279425254160180289549323973062246079224078904190249734586,391999941045229121804284407459409814536421341735499523868894481727271132403783433019710762892169367817398988660847,31996375064858919832074219595367812727751882828285065821513072724061756316800374842336950478673346207625866757835833,298574915700115351585709518081440015969787772373398272320711751108408815353682271356109158719912211915688281899094,10426964653905084312051889850746740442038831465049420416083206355134646929552708314246706111122609447232340390,7604589161047141735098186664874644337778160827437561719783548832556785144078702345001395635716578149716871125610306605,28389183047706035690449797651833439598077153454848880579656399591077232319442049866402591788240046988529053466730,5653937848635913590500018935165920767081856216065418411612933169383971687345994396324480505699176023114692698308690,327602941532313317035501002525418865115970186628396065739611756246607232238349633477547718125639755384692265713882,3364728981240636552320597420366267233385681048003187677752787443425321661448403106724542975013063627286776994895,523000377708172515403768501773305960689401213805282114609590641505543305598497246516156891121204259035188470919208746,952484525993452665302609338164529979165665600093619854537082866547234727219795205793862035393868215184000061318183,4776754944680355151536672447757645189221509126454619994364804372478128468088702383093501750619053797137441415891978470] (by decide +kernel)

private theorem chunk_44_6469693230_3232 : ∀ t : ℕ, 3232 ≤ t → t < 3744 → (6469693230*t+1).Prime → orderCertificate (6469693230*t+1) :=
  @compactChunks_sound 6469693230 32 3232 [86603128198568083391265453484353264300766706370243613138524200691201024603447263311735220513996604898137502845501514,29741943309963070275785607047178422253556619875012123099741467763549035394104212565668313519251420697845438642205,267303267829276105625282498933418018721599151893526514838125207829692495773862786677187235883909008747335660116297992130,1559432377710115757321231820067837780482523513229569100400362636511866526063700487098644295646718071158373668947,5599171198176738316811648155660483534757308848983910892090381199653853547659234957535570182533134370547996649586750,1221467899633842732700633474769109185714855120874730450688920414443241980480258125416912358869817817586037989553734018,5434536299242489097720512266292235465167419682841359444328544646456311128156334518933489904975291149490101295,6467623837558964740536268756844371682040690215585649714753912552068819968880872990839811627815379122031201956080386326,7578885873238328355518643707373655309298626859440446043865796989061818987227896244409825456198141203960932651599424638,49335477074449362062250062389179223520318734447578959153115999319723099173091194701247117702676161443705695038865614,24094923310275785007281615478360361839025139862118428485928156537433600383661264923472969227188542269508081761,1617878289450267456728337666406832563144340059294090979889538982102346116051207649286325075591155414764797894898745522,384982494353465717528876863117959383613244923747023810596474710050641582466523143665517622750596498885285817986150,64438137195870896901903053354577572542082510997224636448817018014444922068389926217367264171845657394824610318,2123953109651061104460745225428208693551641323657979539787205930605595406823596352509190535026147579367188857194,3626061968945857623829294072599454014860301070111288055387356896941826545305543261804528624821576591601786594355323210] (by decide +kernel)

private theorem chunk_44_6469693230_3744 : ∀ t : ℕ, 3744 ≤ t → t < 4256 → (6469693230*t+1).Prime → orderCertificate (6469693230*t+1) :=
  @compactChunks_sound 6469693230 32 3744 [13465596215636864343795891466932268903608562688118533418047248740674523219466621783209920981321035278783773513294044816638,266024693988713598597394010128916463611038509908521463494242635332341154104630278732952947417514668824507409014915428545314,2403522514803909891812670768287906888642916575755052402267504966734931988741067706983187353158203891855089165083346298,1065398839726161394254971100748180231588708578663036866342595710918879325634576061831546669691724736728670149057466422,392578121411220815262449633875017165454453174282098449556877205161129785190793834539813720909838429803737202628685,423554957746936915466309403111440063233361171782058352481626323259269168481858475392512018296288959559427961131486,231178973234476182932975334639802630489444476663662249097162349606323815901459912847691957524315930712590105215762658,143599287699881127138528978529436068047251702595209663486178083039951106030897597598701712965205244456829408247950,49343841585269289251230769626363111410093157761283457141716360036665234008956496303586682998665075963393782,67766689097093180175599405611275202995324262776698979428287235420994583486797298036649152635640991062886128673620062,1108512279088734467560816955118728691997529434384898980816788139245317941416468651388085591826155613718154633293,885127574981573827402309724452407335236415510891040580796526486332253606867020186371720906390350453725512859850,666161040243631162981283306686835349417823698129042164275380259596215286852406863462175085635040556534037531866802,220267892429079547626275064166501416553195191989752672827134599161265284686317656089870492187253925719616756415204798,747790974625868009410420717037982868967638666611279631303349132438304802441851529074644853606326280365746158107929877026,7120781130847998005954388810388270402077371482028085704786751195381891220013063708782317105710832517389324649310] (by decide +kernel)

private theorem chunk_44_6469693230_4256 : ∀ t : ℕ, 4256 ≤ t → t < 4768 → (6469693230*t+1).Prime → orderCertificate (6469693230*t+1) :=
  @compactChunks_sound 6469693230 32 4256 [1368392438468656026772260872792023254810414396151604168868409459830041342611514349984909906286077086393509726977118,423856508403316183489670302532106961402230615919619492773026672928966578041653456833869519448123991611667357106262,115576477647588694095315159311804780155628588168048595757748622772755900331939610575881663762781561156157724166498,1108662409702309222876141339170693044932573998406917442457886760128408136485851201503182348753697355215624418099262,74655506023844702447696265941616608144871455459866501598872164174977957812001744980200549872655292078999862251170,3000247490104266634860827641960597775044324114180856521418580957086520098510174571665363797285052961384113833584361546,67403172134288024887661796621600580686063988244312827185460340500665388073408818093207782105904389819919585247350,158980024579934983006104954256662292513980553536672494023461325732791923843542065958102174701408842065139298987933970,63714148209649942558400759123899001906304861124337137619777999380806716130020169466923448247931382230444905857326,224870120804992643359466076701135649632982211527705534672492754877339186893097978330900576306849343231660782704022222013738,321954955469912522841161476126039653018984902945645232502623138917625418988675856681587067143687585880807699096656696478,1457874272127500762396746111320293002572897534739438093597840077516732824762070479190815348354573114952530651483472218,6307861194278107061637652223395911202171372556450764726500780960450131992018969744507447145183494154815488024687678130,14825175629203355194446628693447598525937254787779535841257336005542766154164011418830862104622060034445565981,34533270754033568882718876651601913625788845753256479518267476492690719698768920294935291277683207379562579955286122,26567888529752425996030003404679934315216392034304409548146647994053507872217522176492667533306800829009756614] (by decide +kernel)

private theorem chunk_44_6469693230_4768 : ∀ t : ℕ, 4768 ≤ t → t < 5280 → (6469693230*t+1).Prime → orderCertificate (6469693230*t+1) :=
  @compactChunks_sound 6469693230 32 4768 [980127077884971615151979842904691279242490882550317148328889780917535015531125693232440621058154908596489724462643544530,1672603370869610254660261892322196309911812345606409536080476436971800794778235748119829178011382047999585681542,236719865521495154419926371470124268210682848525649055575948085583851362436830418528099478050897917472511497322104490,199738996364331877704033480129055750073486784392025983211732606308555036195137195686581363247354453878493572649030,98601218209807324968206183379066718859280192075737271216533249573151443172633118735301034408275556308714455564446,19988746784417954141488468712751962581908098401284739428322842272768462653734893511057173165494020579245350367264914,711166814901594629263236807218602642351037457823451629102821663701191369241577666384409910120232173452796813358225438098,60816916512105250083684385843611757985078137020659704335362006998496340641682053032285452064338947979402938,24341015449740713978743398375190440152262890282429318877807864838003995887735738444892318967304960312577405371818466,494292678168726116260388386307933703850649871990282605435777161481355393050774926401326984848107955767236621,6519704521916682048355868908705617884849918947166133030810651328889489384944335720966023645656491930316813525665849,83100830760910678334928208026499996139739778778299781499609610162822050957478300706973051478489063576561298440386,3494773252995951580058394007683538371054558400606507052921167435713734541406762771863686199820979615035118875932922730,90428283629241156860129028877989859286910621267386016086291167009529445559545881033737046918954677389054590320806,21855802821203868073471028136142657610599660950045674362405219104441646257420969112718049087279096539918167189751126,10126542225071212411573589911888784452848558078187383888097530892744181423867416518093737163094193100662877354964549894] (by decide +kernel)

private theorem chunk_44_6469693230_5280 : ∀ t : ℕ, 5280 ≤ t → t < 5408 → (6469693230*t+1).Prime → orderCertificate (6469693230*t+1) :=
  @compactChunks_sound 6469693230 32 5280 [4732299150264867086805174608498024764610577483131426840312268536333894511420472017678717398273643807347769646989675856086,59147500087179239486084320340052677590379369410817296582816136311393678957085557277668866736255645796970750631012366,247912368332982525593370772165876111381313541974028519660579562716198492823143293390742219924889827886892425674814,1221481437807560257561957836842919144895730367374281200497050233540143326106623210283065015307364094003763624993096302] (by decide +kernel)

private theorem chunk_44_6469693230_5408 : ∀ t : ℕ, 5408 ≤ t → t < 5439 → (6469693230*t+1).Prime → orderCertificate (6469693230*t+1) :=
  @compactChunk_sound 6469693230 31 5408 60535444698765935074814897643565238531608187628558895819636131131132586214106071090994622336552440246319 (by decide +kernel)

private theorem band_44_6469693230_3232_4256 : ∀ t : ℕ, 3232 ≤ t → t < 4256 → (6469693230*t+1).Prime → orderCertificate (6469693230*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 3744
  · exact chunk_44_6469693230_3232 t h₁ h hp
  · exact chunk_44_6469693230_3744 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_6469693230_2720_4256 : ∀ t : ℕ, 2720 ≤ t → t < 4256 → (6469693230*t+1).Prime → orderCertificate (6469693230*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 3232
  · exact chunk_44_6469693230_2720 t h₁ h hp
  · exact band_44_6469693230_3232_4256 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_6469693230_4256_5280 : ∀ t : ℕ, 4256 ≤ t → t < 5280 → (6469693230*t+1).Prime → orderCertificate (6469693230*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 4768
  · exact chunk_44_6469693230_4256 t h₁ h hp
  · exact chunk_44_6469693230_4768 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_6469693230_5280_5439 : ∀ t : ℕ, 5280 ≤ t → t < 5439 → (6469693230*t+1).Prime → orderCertificate (6469693230*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 5408
  · exact chunk_44_6469693230_5280 t h₁ h hp
  · exact chunk_44_6469693230_5408 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_6469693230_4256_5439 : ∀ t : ℕ, 4256 ≤ t → t < 5439 → (6469693230*t+1).Prime → orderCertificate (6469693230*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 5280
  · exact band_44_6469693230_4256_5280 t h₁ h hp
  · exact band_44_6469693230_5280_5439 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_6469693230_2720_5439 : ∀ t : ℕ, 2720 ≤ t → t < 5439 → (6469693230*t+1).Prime → orderCertificate (6469693230*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 4256
  · exact band_44_6469693230_2720_4256 t h₁ h hp
  · exact band_44_6469693230_4256_5439 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_44_6469693230 : ∀ t : ℕ, 2720 ≤ t → t < 5439 → (6469693230*t+1).Prime → orderCertificate (6469693230*t+1) := band_44_6469693230_2720_5439

private theorem chunk_44_6915878970_2544 : ∀ t : ℕ, 2544 ≤ t → t < 3056 → (6915878970*t+1).Prime → orderCertificate (6915878970*t+1) :=
  @compactChunks_sound 6915878970 32 2544 [546018862329270413536204994684757322749048874247433853870532328275601756989708755171988659111143373723876197718,15705879443132566248231764716560914828435502507650265801696044175504511515936735966625256763979150199248390002,404382374994802553794236363306556213574722970584555968250511906105939586968847922510429684049776753648406991208590,28670808243809353565664099917924524960662770737685747160106216923997636037593327003862834054909531376609501397133600514,50938469176540487002095850448190394415275582133662323275064436053304983022708675238963032632957183787705355295,302902922800958023003468707179417065426502483927737568756270238873096647495773311963669351717115750824847585727198790110,2088306363049911342818151779873563681396192003154125270302840436731636179739501488419480653676276870941496085030371722,1368519527104451536198225289302372796130667971172002315311777268422344949232006572001530379699054638298442183475274,18168325554443091694762497993180957615294634857051120156754742416571640926916110568827273422628881554167933516770,14181740146813054035541107976454200416813731678488882366772279395206551948424611712724938322741523552317348617676807,968915033414125586101602823373743189928098240571508946569235392883481022737534961218357795401478002850824951854876590138,6620776429500194475525500160354017974705875919359320699964146759399712767115916659380186802522523113607731141983330,12312665194558103839549783164265034782936787055884872248951758353406203452020683542255276207779657681372584973789299022,695168686531706097231296548120813856491031033419561947886625808770944200860908130587952725481494219035865315786,73935276990780455062011994370283915306411205463585666211049443859663885117436419272138587948218746683344692881400738,3074026383328322908004107863864563828322462270322425377934109923976426347720386375340612492996270884311952597319034086770] (by decide +kernel)

private theorem chunk_44_6915878970_3056 : ∀ t : ℕ, 3056 ≤ t → t < 3568 → (6915878970*t+1).Prime → orderCertificate (6915878970*t+1) :=
  @compactChunks_sound 6915878970 32 3056 [760843249300580430828564734064058307031600676172577557510603124653464898670415603887835610640068987528116519848991,49313619009738213946652314191868760290057430047025263926220203595893362836892644923142814039188546548401050,2876346476409359234589471857384905637120855367281968548277821616951854940862639363483826310576282193234573443295346822,574772942300377524846143126762377967641703377795863991664912369730200300472915450966803340399937229695350072148134,27104511160493058787997123070429706958126034498740261672210625753749272170725794413552438617479524449227669518680810,160994134972887627330030095528247538461461379316814125541635448283470601575406661730541590816606275424146444373758997,904707268205022561468322760222802151870552571243609425170015186507672233612654407998405860365314938339907051248943318,12302214374916427840813174405031848499926615456070710198894835896356642599236717042073156006751061334031857426943181602,465171702074811486670282776618145936113890937980774258105488100536425018803619336223134302396538598898853216338,13042068327115572918332306680114673840033248138514274728306003748025210859820098727398592649122978703398828494871855298,3734844744158115387845058382070560861322394534327191406066734454368402570315496638576521121075258714776287584452694,1324159043877793252339694931157521349602460109517620590424140609995076318203151828383362702426327564830197024573987234,5833805825557376934502278553102550512547457004285997909133688143496419853111496747885441113651553917343163182690813266,146260267217272150566155289027787146513566552729930070951897590825795113015436780849319604731756095701502589677342818422,8135828645571631289692957628710228325857641947332226162558357597808898540619424686776452032853223713815090170282,133139318001820333532762554908750186743212060274440455441820349412187122894269481068053757680925751196239528562] (by decide +kernel)

private theorem chunk_44_6915878970_3568 : ∀ t : ℕ, 3568 ≤ t → t < 4080 → (6915878970*t+1).Prime → orderCertificate (6915878970*t+1) :=
  @compactChunks_sound 6915878970 32 3568 [64951745355527645181398807217753764555479519326166108918945933185927312127209568796458196425220968637277467930788394,2632204212712585902917944911691627569910450486109673362316545946718943037712976450031431530648336201261900700386,25335490124607188729388486841697487036357702725522007252797270368339719422692742317292082895461490786854919299456306010,886406610726775811811515455696075365986767847634412537525881566579579673881227586110936096644083426022541736634513,11071963829844331517071739091305721399641419737757096630857292607137431079829499183526814627894399542568592614629572702,1935199802404320591994584136031500995028498833216515571619363197260199405078733430542842645695905660831938953247,113030750274597198532348802026543866133453532587041426282269660751336048204838133258411198149650345131769923109066,3104828115315216820511630199990405413088895750502782210627300860606716864099573772014157671600629294642915019063354,146699507484899644775329414809965158780145772031757120731485086382407286305551846347919498957759994409596233452382,6018140471161277224016993123653010242291532387865122765455688685663486526282895551034445011632199203067829253,3701306112549671705696594649853084033337593596129952117237710797195702489743301225748884594664804018773469168118,56926567918698181217430921304564840691947814480547780845511301360174068391426230382039193542038284232794316812058970,25549753562174394211663391415693479262612304473179273424744810889262903746865431218713590657600916482276739447259210,2281168767756409260182249559017497353608384284187743497376619598172942949998728773806700100258266054327400995879,23422597665551697466988293605626107747438039889377745286251381910935825020226291527494286079566741782654194138269719,258922122704018052793112592658307375745242821323438463023596846919537013581912314717075896483540843226825133931914] (by decide +kernel)

private theorem chunk_44_6915878970_4080 : ∀ t : ℕ, 4080 ≤ t → t < 4592 → (6915878970*t+1).Prime → orderCertificate (6915878970*t+1) :=
  @compactChunks_sound 6915878970 32 4080 [2783543589112331893803489509405282115978361904875570735717471915454086398723650698245282974163232541711755413266,221486353904353739743430995151391536442811617321238070132285119377942893639626936914494617683184846804615990160046,186607906832319806419997456949574743615784704986995625959070507724382661364900372636368013837542090282944807925184462954,446092306924915010664893886656884622086608298581630729860143545155267584019232487103820366901373397434791423483022,15999446439198537011399352360269702013824863023705862134278541254592574180703216106716601951124637080245764254,3786132636521777667514831514046438925103992384277274191588335190075382285477793948373080654882857535946216977937203654,3613893314622215575327546494290612087997072281813950916926389441173146689946056723323342520926022135284158777062,14980362139990809998334682169057779608948162365969171088108484246571419471362418851571860943290027937456956429640834,24318427346239755109722979551405269638860523481240378099030802624925882306680676208278661347787800282972365831274774,7516583359688183145388002537311923957115170481901104264892826320408370789633700928674417326666896779003925,69742358562443997618833103909050826000427520481103620585151180255827894448724977381922397779490711902298296025954,127460104522624899258648984562397871249583830203108044027810628005465035182044957770949109097230226533688295982002,103523919977047801662585788783108163984546516054012123036690722740278380672381382501255196065151194792826182303866,707058101499191297611329275190929279543523549430201819918048115933745729747800881855200192244407231333869290454,3784905864203133218373521568519972246714496208212956762461318680467867718903619988409634941370204395160363029747467834,14786424254286601003918886138428275715597033062551647314121533261798052568454235240557232856061845442563331354639] (by decide +kernel)

private theorem chunk_44_6915878970_4592 : ∀ t : ℕ, 4592 ≤ t → t < 5072 → (6915878970*t+1).Prime → orderCertificate (6915878970*t+1) :=
  @compactChunks_sound 6915878970 32 4592 [5163782098977731994813788651883759410117724874841522823077040880058158109198997975398575358365989712825550501947906986,38224803925978586882701337321519469201127583770412591348674725614903279462260182956854776468165940109033340139470930,1210882757066499348840442797711047821739214737446243031228464883716264472323597793958989226434438999278036856950080394102,409769801905114242568595644577485382777392728981060634615610225201062314818518289118592146621393604352313571711910510,46880066396586355830531166392040701175815549982239119839955850723138476961023832453442893617912680128381513222848570,539622788229669621364059000914816039844614694763467206796534480181142558667280149404566634029430113043627500522963030,5768020606529893663029787017372807712668013884713443064244856492085132619571230090482772875903857684282660094646,50492378782896526151529802475514353349776701284373936352047165734591548825993775705055413896084694350622886742501426,73706662540779697450020736622153951832080728722883247626251004703821946533487314250095254557358543006935986209150,8832975526403091599821675840700861850214880615792281140119317724872141074767416228376830152871067137715470369554432142,67142615437983084758417230802595290877370586500733774074193917303962398161274370539556994640463211183765296387195362,394545759763949805001459077820065538589435903049138368885390958663972584178703731848369419979259351424062871044542,18166706425905251604688584503263995775265934029812249376427242525528836343474647803982906960266096206324454810221607,16599782066462439496038890175292670200054727511075998797244686488900212516544698999636918741013939837086992054,9450535361200986328823204491418613910391559572561395753416389103383928254109067345591494256045339384432365448282] (by decide +kernel)

private theorem chunk_44_6915878970_5072 : ∀ t : ℕ, 5072 ≤ t → t < 5088 → (6915878970*t+1).Prime → orderCertificate (6915878970*t+1) :=
  @compactChunk_sound 6915878970 16 5072 60334577584986417283807379613040390736145812591653 (by decide +kernel)

private theorem band_44_6915878970_3056_4080 : ∀ t : ℕ, 3056 ≤ t → t < 4080 → (6915878970*t+1).Prime → orderCertificate (6915878970*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 3568
  · exact chunk_44_6915878970_3056 t h₁ h hp
  · exact chunk_44_6915878970_3568 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_6915878970_2544_4080 : ∀ t : ℕ, 2544 ≤ t → t < 4080 → (6915878970*t+1).Prime → orderCertificate (6915878970*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 3056
  · exact chunk_44_6915878970_2544 t h₁ h hp
  · exact band_44_6915878970_3056_4080 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_6915878970_4592_5088 : ∀ t : ℕ, 4592 ≤ t → t < 5088 → (6915878970*t+1).Prime → orderCertificate (6915878970*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 5072
  · exact chunk_44_6915878970_4592 t h₁ h hp
  · exact chunk_44_6915878970_5072 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_6915878970_4080_5088 : ∀ t : ℕ, 4080 ≤ t → t < 5088 → (6915878970*t+1).Prime → orderCertificate (6915878970*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 4592
  · exact chunk_44_6915878970_4080 t h₁ h hp
  · exact band_44_6915878970_4592_5088 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_6915878970_2544_5088 : ∀ t : ℕ, 2544 ≤ t → t < 5088 → (6915878970*t+1).Prime → orderCertificate (6915878970*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 4080
  · exact band_44_6915878970_2544_4080 t h₁ h hp
  · exact band_44_6915878970_4080_5088 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_44_6915878970 : ∀ t : ℕ, 2544 ≤ t → t < 5088 → (6915878970*t+1).Prime → orderCertificate (6915878970*t+1) := band_44_6915878970_2544_5088

private theorem chunk_44_8254436190_2132 : ∀ t : ℕ, 2132 ≤ t → t < 2644 → (8254436190*t+1).Prime → orderCertificate (8254436190*t+1) :=
  @compactChunks_sound 8254436190 32 2132 [6816561632353122709542275830979226746039753447516374494625004468463076019370742148017862806813942309571748235778739098,55557987361699999754055940306711004040447283165593762104698555370875030059471615130039822402217179581920431138978,540334569787845603105317511720926401077404037257195899746851626465146259262187094998335648935455116916831334457357,52084663955228008938908896366802149430642314740387668475477921578024099726468418709900439363842286954473730398265,5367446322845184541230316890344489015276996406205856109536819118756488377209564011061789972566596401000533475033350250,8672872995466440201018842556686121277774478656873432501345283884720660710238923403579522973771332901671012022,7569033187388669866569370939581230930211743288523460008138725447673219951914821962406613926439506580373149706268704854,24699259972114542998792576386390696241670586237782050035508374964238118302436452067382151367911805707928732366,46498301695966812927074101557826434525773819446484011943674312504190019304255030466784309435342210350777218554134922,219429772524748707952249977072571845146603294486690585156146923446341685408057925377371710560650218885660968800426657222,18212365292319824991602791317784224062442646181464270297688359795790816158516504543050274717261073423331589935378471,234257261656417034042015892888611470826151262326083152128962687337226873102123366669845228727723097301228081433805014,18478107588021233525493002008569558336599536192623275952027147645802875731615678468576034141219291474435954110890046,9542673655496207327032291322688652268828304030868513149347878435487237299880844706106791420081252048405141576142994,157390090917971657189376528068034918357438812173679070976479884101159505228492505036504571415605991367310500167978,49337881966573006905642552424137798295381897538590772997770465709784024574499946628401159340653631752065623934370454] (by decide +kernel)

private theorem chunk_44_8254436190_2644 : ∀ t : ℕ, 2644 ≤ t → t < 3156 → (8254436190*t+1).Prime → orderCertificate (8254436190*t+1) :=
  @compactChunks_sound 8254436190 32 2644 [6764321407085947614973016587107544409777792673738994496555557026558397948514827595817272806104626942960107257938,34485280743802072631184594902953028538497793494735098827929573641724221416355067032028690680017325175619494837485686,260152020243597956563633504106523555042032871443539762236845597216156611135580646839579049541768088387750,824785880842901895492979129196440855319175550161799136301524177084497624359451811410796159221898829504772186702469923514,888771675225630584993735052751874303818797811861750793783278719824502729669612971889377981918969784323904258439538279014,213305629838843413534499390062984905300646642206381544002513673650681693307597782617368249707220842287509880708750,37341113327323470797258420150718884401598602058706686348094332430048611306159580139389462829483203923737067107910546,28183112222088594564528949241463319912827228441641007846034318445999141464165270649676228560992650460230831531101558,8248081622653502318199998303153883794040072658547313960366081373103877071282571154158637762803138981888060817542,7153510701051185694256429943717281643303689792558653290458017453623195873428996129569008947406544822035797161898160778,145741158953083253795596082171644286822624225397918831827024437256470370261950210937422225825901592288587834982542,596443867174226394744610944517275741050694124886589897658899329175013823742997646908039454481476321805202213364231609359,40332911051587682346819053162184191088767296539585981155495379431035254636847251972798256228996382540125402099089466,481479430069207476128964984989315488385033619967782678700449736307303848980151201425680852619307390487204309500062,13508190614359091068931157994700514377222690315901590793857217630921168761084520578982539170338224298772138794,247705485906362804405058844712537921684492262220537626176673120769324279630948343601438338816204694716090807222826] (by decide +kernel)

private theorem chunk_44_8254436190_3156 : ∀ t : ℕ, 3156 ≤ t → t < 3668 → (8254436190*t+1).Prime → orderCertificate (8254436190*t+1) :=
  @compactChunks_sound 8254436190 32 3156 [146699365433853154526021408599604414547241404182635147570336559820930290906535802282568544820929915455464305329342,98601222295099993871623276330114700903405589076310505051212643160804026537944904073126143443399604811946580288543,105956847184302003887429412793098418591386604429506123857042807107261178882767856402250640039443432503043558477762,27973931055496879349195742650158222270541985145374117715010262196845580068567831896675875410473351103301292130558,214036928877532741102779611945231279108928944768127082700525949271747762977610562510849940481711114296965530135559,2632653322399592248110898420646945316535186229362009128919637867154614916784880420648332548524410861848654512894,249092297748880526264031985153237641258777304093452011626973746395733848014130290019569382510994642229484585054,52310716736623319621244672929626257843586473581481986368391429320622582993090762509320473434470421506453149650,103411064238214205019116223174666118978349778013028097641522862221522674143316985543571821077778743763519585447975,33553746431033237251375973603647858881854893619483314194813892174701364592311169168050153363855255942198418590400658,5004054903782092869149021998268047517379664094532573038158961027054617977997544121737394464986429300550039997692026658,3270366541896117813382936697075279925821122019355201908385317842668019176419619226091220967194242679181798911432982590,74552172049355398207424084144059182754902281809322533294953863398156718967862244472517961430990292678563344679366,414235940788004336903404883957911098584411956161242589729894136423807464937614112097301860518586139329541918762061,63555436012985500397106440802064060749827074105448925611627051817741608922665384201280512931621167569439529557035059914,69742373827284782358889296416991977837922829699770746092211588047405434430124139542585064521641287235049877405898] (by decide +kernel)

private theorem chunk_44_8254436190_3668 : ∀ t : ℕ, 3668 ≤ t → t < 4180 → (8254436190*t+1).Prime → orderCertificate (8254436190*t+1) :=
  @compactChunks_sound 8254436190 32 3668 [1786846369939227082535651909218806316999660159934295363473336119127187971540744325646103100254489310002762208005127,15764538135910097251874135239498940079467062106145791618819890320272808255434372977610338793827678817446942212182,153606259114061218337814862302036318084887657454536314939763608385942938407239191857341473250005899243013876574323226,3400689671346686718996180328292223612742448724797313265808907872608654724566973035771571728292028662955217264474,639218746581059798468825506562453970925867911183895082234141437629563500493325267328988796600645255870899427944882503802,3108765710025774285351702614173065969790880027457462906796663449879022452823818271810957122738318095232039,2332616528894027613884361603913687976455799427948482344882553096892656400718634158697614712729146741032091695187,7319434947997840787196751638263318394033346688333297051408415849617769024109136430281256462178446139124435602156552538,314292565936218364220468872268249860081091226350868997183068499986516351549851659142076720714753453378548993328419258,8085805299319496369356123989735724353179108640309882102946649294147129317663134128550296798348359304488631931553024311354,233276229419745168663033035227858734436431036675040393912074376726681879840608539961615836618790410891011650797625,26349014246530206199936343043612907985868781981848708486757535779505772120896228833925898180490434776827198240296327265,439265522643242929189581838766181930946293424307594385702712249068595372597031966810663633295874519425128479,401619661412410869467283797929669071618680930199992500293007145663821129472078880841357104453247013904088801239346,53678730179082819244835354068149697956280304367226508076520291804110239393683339763145318870094231016553213619378,244253190024335495700785307437598712316057506701573929981925687904570174739422991251371210246050081494324141659416166674] (by decide +kernel)

private theorem chunk_44_8254436190_4180 : ∀ t : ℕ, 4180 ≤ t → t < 4244 → (8254436190*t+1).Prime → orderCertificate (8254436190*t+1) :=
  @compactChunks_sound 8254436190 32 4180 [1108512272370091817268530697275019214507288466114650253822821092703211312606177858168738135471335090156512215674,1333972205773400211342496102774135659157488883590988084957667105718766861461908060172240404325228992459849072834] (by decide +kernel)

private theorem chunk_44_8254436190_4244 : ∀ t : ℕ, 4244 ≤ t → t < 4263 → (8254436190*t+1).Prime → orderCertificate (8254436190*t+1) :=
  @compactChunk_sound 8254436190 19 4244 3015951264510387461392228718213294655303346486368803399665790 (by decide +kernel)

private theorem band_44_8254436190_2644_3668 : ∀ t : ℕ, 2644 ≤ t → t < 3668 → (8254436190*t+1).Prime → orderCertificate (8254436190*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 3156
  · exact chunk_44_8254436190_2644 t h₁ h hp
  · exact chunk_44_8254436190_3156 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_8254436190_2132_3668 : ∀ t : ℕ, 2132 ≤ t → t < 3668 → (8254436190*t+1).Prime → orderCertificate (8254436190*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2644
  · exact chunk_44_8254436190_2132 t h₁ h hp
  · exact band_44_8254436190_2644_3668 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_8254436190_4180_4263 : ∀ t : ℕ, 4180 ≤ t → t < 4263 → (8254436190*t+1).Prime → orderCertificate (8254436190*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 4244
  · exact chunk_44_8254436190_4180 t h₁ h hp
  · exact chunk_44_8254436190_4244 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_8254436190_3668_4263 : ∀ t : ℕ, 3668 ≤ t → t < 4263 → (8254436190*t+1).Prime → orderCertificate (8254436190*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 4180
  · exact chunk_44_8254436190_3668 t h₁ h hp
  · exact band_44_8254436190_4180_4263 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_8254436190_2132_4263 : ∀ t : ℕ, 2132 ≤ t → t < 4263 → (8254436190*t+1).Prime → orderCertificate (8254436190*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 3668
  · exact band_44_8254436190_2132_3668 t h₁ h hp
  · exact band_44_8254436190_3668_4263 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_44_8254436190 : ∀ t : ℕ, 2132 ≤ t → t < 4263 → (8254436190*t+1).Prime → orderCertificate (8254436190*t+1) := band_44_8254436190_2132_4263

private theorem chunk_44_8720021310_2018 : ∀ t : ℕ, 2018 ≤ t → t < 2530 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) :=
  @compactChunks_sound 8720021310 32 2018 [50046710574775979139156681164682794356177429746102671934314374090587954467365429634893717135004569989816147375031506,36819635649851661164983811740678835649327475543063643472347203845367667100138838311953341121214405939438165533936058514,446655553202336668990186068379879473537826040412449348365198470664264258907953646371082862941925623490910005231662,190156995377821208138304989965597908716984157825357818021807966925832619772649133625181130457582639272502145057094,1859650118256717056000283895225194569613235608062416399544626776438132159203203731671679388931578153526670310464553066,1252956865771272732881161470503825535861553825820501100329400606103802204782502331346947082549942217567734121864590,37550114516170356233393817923588305970274796728169230110342378111344124821682143584320335597169577942908281444347417542,9622035346606986516766851050572012852135859920019690477302160121292964215632487265017205127309654535644038089932882,1144812977271745259524251474536441973354525919494007332882025893016581903280630557328683644623731205462486759864533078,57909289999590524538756519899811244490421791241595224312036326686194107789392200171019694348796339832041769764204146,2639934467413908938878150249761530720614671452974515424413516448845389684104591977380074173862598898686514571232936010,2702345826361134334478656159320968476593236471464494057819074241979001359539315924161344184772715048878095795756906,18193168010231351720041313564129694296504267877901589613231689429991081615161090492267438644736068771849197706023138,127532978970829961246947704112101442614904822950464182504770860279252871166078016516856654997081355525338371913278,55341314330124622479930181208471407056761717753986698019624031132576641336364701039012675409661990554180880696030,42807961022679648760929751751307757755234121506626902721659997557847715390859567005160065866794141393324438791915094] (by decide +kernel)

private theorem chunk_44_8720021310_2530 : ∀ t : ℕ, 2530 ≤ t → t < 3042 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) :=
  @compactChunks_sound 8720021310 32 2530 [5439749403034231913535183090008786356351581861999396296812438362067216225396054436907086188000358456189059370,53353232190120527176041989121837593975911498830436010122775150710854998374090207255376804124866347542161601466265154,5844863089754307917462399752805023942063766037773783904553912489204733287980338229657733367210419367781718818910,24512919176709113587078374572998914217432789148746852642893022237050888482056356051500883500121679438408581754,1851894406896267982739151689212831723470371715837292840518478463580849922617432495201096290786126788408528373225136199,308520399209650070287552122898333727231921947477117760683568667792483402416926383324331876505919232921865241,242896128681253797868753947069645319562823594797167158868278174643156985741636846431440174034621656205172978745522,5262570184387106766878560550200350702333470151461699186084859963771180589803414509184264868709123276822443208711,98718856806699477471081573588054832130939934104386893843496231766793950069921326151285310432445550762183029162102,1858390005115663118314633072236750270474726685557877182806884852046946265555049325199874998788969404159967075896393774,115576477701332448047393743731298975009512439180869172154921953649098421542051520425683065479224546254819671238757,317986503237341765244324972589737895605785926302173430631000389808034382786596384471474174352324401277374241717648405,782807050901744376411895860793489302333488205267115821325694997510077655054400549271482533150287443179550787743398074,6464244901164693271893794478847262438031592495933004346408277653319683533727286166832613261464065481117153652491979799,2998092495521084376543342652626988612622418271299529608866444746935934398296812752930043489482371914217689450914256358,110510314561279085394731458176210984054188850624004260633642800574759433252725362988864194475681806899262147279192858] (by decide +kernel)

private theorem chunk_44_8720021310_3042 : ∀ t : ℕ, 3042 ≤ t → t < 3554 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) :=
  @compactChunks_sound 8720021310 32 3042 [636472591065744564416402851927171210843772962202651386000082617430260168269501176444045392425010266637930,2377635260306522891704889663713061600454773923266596735729508663895679097314151333048420372455825415924442933995490025477,34485172600002795485229599018556249340363363695139253168858148853757853729695289978537604736529411288079927571662598,55101246127599969950826135694943233292151516432271972531489093661323575233175368740253159460732369873116175953559826,6895321046282941978986055403535428486206827878643705749441191204667471770813717595677958492225773159247928885370,3376170762628611683232628808425234136116758025884553224287812866260268235080406163238081970267033819942147142,4302380143583811341419938055703555973067797446543066755220156241078793947150582954486934041045981878938775032243253,2715141827112582229975658450910032154209352760710824581907865361873564405655595890151586355665351886173529266229822,10274397496117825554828770672265945562264769931627532089791934373889544394354313635637799294409183306096205104999827162,13959737140284442372771984171249547665206455682841335186279724508198907430150553735364800152232963589981183462489,216868645186243298319050405492254761551695336458579552640651502537553488091416675830693257295348977903020423796806910230,118368441461720002687770710452577124275076936569831513982918278092407562529714479282214506731878258437855276007886450,1894843246979652469462064684273370403201120134477291726959115805126820431024408713028631094401164914507032913417931666,137053416682033087582526870083089875327782680356773283791850538181052569708949327588502232750612223628431307811416983996866,847120117939363763837497095243042618170153092445889990209956843312782309683486173689288758402509197387561678405930,269568517587628580976199278202083147772676525418977881792013620992258469721389076009005382355346806117544778309339971658] (by decide +kernel)

private theorem chunk_44_8720021310_3554 : ∀ t : ℕ, 3554 ≤ t → t < 4034 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) :=
  @compactChunks_sound 8720021310 32 3554 [148769989348585243345064014247493141066409344861886390875950612214078636144491305066767297941134574619394489542770734,23425115302376175213343239927669065291566568704958367970361082988212128378847256069312619182349040711393190279643482,31706301966681892325093653482884681638503884563143528503100311961923550867927366727545395494806457334977557934693457,597290743935879323187064707920004466434776465306573776194016499465482299849508815423102629427993672402953465495638,11029338089843104932788578310056832423320141498869563924732492543355025090597957652109106100585346120266930981722,11389666961171237951536350879079370880452296007987034577624481360714058566800371537950677080422531748831810004452422,46482055070100036128582628359577421473350161684218827155840201717705392214015881697961248048011763301479537103077738,113777863546076242559233518910057690220344051689407991099035737600124304630010103278703711668428197107168869475937786266606,4432527478240508817756460557157449408684645388911210230966355594982550778718262464049400793105915782519264187010063,241964443369660758047727054719769358557932863137675418823692526759444165910299995615171724512486465449492586,5601796977015090956029715577639304502427060364915285848464879026983908031738877912470989545724541722701154857064082822,11873028857853901816052522095022641845744643901176089850161241568152815439753193949518752967057339204347431309280418,55312876235418229446382175533332480702435468898380610730584069214363902460088699280256253605006405067724326209557,122706307518300193999151628863657639756090124393179918723039008797145333912977009778313451607450103454893738,24412217099398957326815333267674685784648035478740281493752790576200890763034751385204511970628303652345042314479858] (by decide +kernel)

private theorem chunk_44_8720021310_4034 : ∀ t : ℕ, 4034 ≤ t → t < 4035 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) :=
  @compactChunk_sound 8720021310 1 4034 0 (by decide +kernel)

private theorem band_44_8720021310_2018_3042 : ∀ t : ℕ, 2018 ≤ t → t < 3042 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2530
  · exact chunk_44_8720021310_2018 t h₁ h hp
  · exact chunk_44_8720021310_2530 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_8720021310_3554_4035 : ∀ t : ℕ, 3554 ≤ t → t < 4035 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 4034
  · exact chunk_44_8720021310_3554 t h₁ h hp
  · exact chunk_44_8720021310_4034 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_8720021310_3042_4035 : ∀ t : ℕ, 3042 ≤ t → t < 4035 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 3554
  · exact chunk_44_8720021310_3042 t h₁ h hp
  · exact band_44_8720021310_3554_4035 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_8720021310_2018_4035 : ∀ t : ℕ, 2018 ≤ t → t < 4035 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 3042
  · exact band_44_8720021310_2018_3042 t h₁ h hp
  · exact band_44_8720021310_3042_4035 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_44_8720021310 : ∀ t : ℕ, 2018 ≤ t → t < 4035 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) := band_44_8720021310_2018_4035

private theorem chunk_44_9146807670_1924 : ∀ t : ℕ, 1924 ≤ t → t < 2436 → (9146807670*t+1).Prime → orderCertificate (9146807670*t+1) :=
  @compactChunks_sound 9146807670 32 1924 [423405220336436937471968011227319762840320074739886359943391249770458211460659167545410316490155149316135306921258,103411030480781319552790983959487893689662873704138020710460285021626987336040008713525694982890620245005299613974,796024427676308912208772204790795150516773592014490733652089998035073908840277862403364675155381996948025013431130,4559498298879561098205404269104580525162061201086550612337412716645778437533487976813978060447142506107434137438287,3510051630730515172458613324448473261659514502943045249263461292143627971427163437184242890603053078936387437182583082,54241942647824764801882831203851249166625822341679903268322249129109247088436673637037647372953163765542132122574,4294818692434008066851721743660182356535313505177729929176375997460238984384923713725898385665655491428267711540730298,29859333146382023524663025336152393896317613433106188511360246359393760377276510782179080069502488452696686916010090,2461989470492109012427901861673320569457212596131463298116350936065937045837085044451542314808263147753152978566,3882384235919029258057790093656416788255492957730869653911642322626409439676736497911274830560456219305281684758332086,2403523289801723714829717739164410343304940635604879076912868153877064268236496603346113042950877446272711715083780182,142541367835915156495152921353516524471907664400347421657705668060537325096883097076652127377787050375621014972277026,565162676240246908747668540484968645213452546423462274179441258773548617577359061473942148531062001927633452032782764002,7416350555886516389862775205818623822225983482484686960279571899524832098301177126638530806393365962767776120997675070,4555692295658968064860145508021581328386219428112219318742587537030092239537523108215953304512917373601185986,4256733809780608274223467202112625714429295771863382362881565636543474769308011601500965336070550434218007577] (by decide +kernel)

private theorem chunk_44_9146807670_2436 : ∀ t : ℕ, 2436 ≤ t → t < 2948 → (9146807670*t+1).Prime → orderCertificate (9146807670*t+1) :=
  @compactChunks_sound 9146807670 32 2436 [127460104166434673010124561388980662032614741586499315258845068956656841962805925618360010065285953807740106181534,131732569754452583787044096723367758030923643501346801749887446561547983726959532390244847146552522840236783777338173161638,71511130090992890965544603037971819858084493531201487316482482140506792093213170023874168997992678758191627220549810,732210596462297516996719482667374308139143771621602018073800390984457528201436139407558240148919307273425695801478,4040879404164853388179891660861702590598951277594645155646742315085767660173561836234629639514234281370551190503364667,857415460408686252360574019449694116443381329944862013921345232685816105038039198886098590486226233065555818972650,600123184831060540932791999137502541848437530389659531594093967369773094052745316706580238201399031004133227929536238,34784595324214212904514471547428903305647745077635519684019245646743469795822744524900335971435464848232778978821862,1673661821068548895500125522130118963189515743102482146294015543501289387735452847912257781722421455904564445695705246,1898925992076395912458724477596904265511041511425463246359726638082844536048366125811411682153136880048437985338,761561979747040747080555014671691563481079316266313698222540909354847762376233063924243464768736117154279041609414738738,473776097810011960012937913640023432502073492296972892640014418586945889755616466223694242486608817857092521047550,3112758845906501170368109829354254047844000809223105216697815366646449060276832178829605378882958152270142179767222346,1894836321756042456617622470685011223063431965349336405752546619118947813928249448532362044402536498873746824979023174,424005878780646801452934869814176160815899501605127316122898913150849808371753657458429464553725888929541948178554,358444020490761961888160372124164818413587405206806763394904079390025683408593204817797531107479876767292296528098] (by decide +kernel)

private theorem chunk_44_9146807670_2948 : ∀ t : ℕ, 2948 ≤ t → t < 3460 → (9146807670*t+1).Prime → orderCertificate (9146807670*t+1) :=
  @compactChunks_sound 9146807670 32 2948 [5004259667338787468222753227272779851367634851360902870142500076997485658687734687957296325268758952361783150216479858,1954354388819180466292802063644891470716787435357200381837076286839508706645590041046500884642664645919793741918,89089591150787732145971553826728214266983463950172461307207290499740971921605089480735584074281700423698023973070,237042471456980202037151617212558043748856749619309570505778203575825506729390044501064423268010515512756119517395944170,38604168798396666578037539047462650704285198891722251573180760952239126098473773112388670425132056746548789790,93693998945136228224125374684825695613018111728612297858934256352052802343732477289845626330840638932234757260443862,21855800527651436623876762722215430087651009219865025214293248732946121945094516091158501257770573457355726114923778,1258826588721892417694030394740583011127481564108673101161447642320095486169120079101463960079531704338287165586,27412189061692130048196774004995805465718134338644743216590548840599572387559869957787604222869529767939826846769,770493918213276568517153409823580998753344511008231676952954383231392138809184320113313412198730840069035777146749146,25549743259778657936991872514639428110085101641754865007796175464218208661095067598621514030822151222799832769891354,1354451985006808842831885401074107605448736864004105753491835572594197312116508964830109452759227426176837384350,8927017492569846989722273745960097872908320089703572090570567436284455153364322690039435628659874086057238559981630,4559338484175314447768859675050666283608481707142838853816958678530281877186934124218723610633516620971032599,59109021567294720031131731579291435250484301638039722206651559233995397440444736931591154376418246782966044025740337,6338083425818287425323584722177980697173863144139157893663107956587386881500425705936992336099810071365551398] (by decide +kernel)

private theorem chunk_44_9146807670_3460 : ∀ t : ℕ, 3460 ≤ t → t < 3844 → (9146807670*t+1).Prime → orderCertificate (9146807670*t+1) :=
  @compactChunks_sound 9146807670 32 3460 [12081343630456341162390972198148099513885526619722712507770396359556075862085216257256657367126697781680691741006,1077840132954741139210486879725544036464270130030888664008957747696980988843793200317306684908340062611609040716494,172989126347994580478269212492453044822442932160533493244187957683924541342848901701943170774502205611313506,709891653296215513183782447499920889985423869880386077413433591357836410409680579900632583646469278808468567,3400689676951820545356786517372926140067408552292443142183324760540627833625360145673475398962904291760106647590,4416872553957106658349394596490656148442250982019440313629368449489391091394655845579871003608684393960467535235121238,268781841780415673498033665251679876740999596915713941375246195873033423838433545153687005957381870370955460666,139885068699777061495904968540757628603729245593846303326085877597263028042482057781647149456652102503798740586,13063769991153356374341964318729900866047783959306158257470399621950415246934252794372014018394588768787097639,222207614743658281869903195369725198008996056233204590049966169870968014193306618977474858151526695430288702292724219722,377570547665421805686384217028494659931061499018513884119665971899991956650080156475891079918634603764350035439623,176801592384510787597461453869054307193299410612024557573131868270207943830506682747989285995218404967804444507898970] (by decide +kernel)

private theorem chunk_44_9146807670_3844 : ∀ t : ℕ, 3844 ≤ t → t < 3847 → (9146807670*t+1).Prime → orderCertificate (9146807670*t+1) :=
  @compactChunk_sound 9146807670 3 3844 106 (by decide +kernel)

private theorem band_44_9146807670_1924_2948 : ∀ t : ℕ, 1924 ≤ t → t < 2948 → (9146807670*t+1).Prime → orderCertificate (9146807670*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2436
  · exact chunk_44_9146807670_1924 t h₁ h hp
  · exact chunk_44_9146807670_2436 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_9146807670_3460_3847 : ∀ t : ℕ, 3460 ≤ t → t < 3847 → (9146807670*t+1).Prime → orderCertificate (9146807670*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 3844
  · exact chunk_44_9146807670_3460 t h₁ h hp
  · exact chunk_44_9146807670_3844 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_9146807670_2948_3847 : ∀ t : ℕ, 2948 ≤ t → t < 3847 → (9146807670*t+1).Prime → orderCertificate (9146807670*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 3460
  · exact chunk_44_9146807670_2948 t h₁ h hp
  · exact band_44_9146807670_3460_3847 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_9146807670_1924_3847 : ∀ t : ℕ, 1924 ≤ t → t < 3847 → (9146807670*t+1).Prime → orderCertificate (9146807670*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2948
  · exact band_44_9146807670_1924_2948 t h₁ h hp
  · exact band_44_9146807670_2948_3847 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_44_9146807670 : ∀ t : ℕ, 1924 ≤ t → t < 3847 → (9146807670*t+1).Prime → orderCertificate (9146807670*t+1) := band_44_9146807670_1924_3847

private theorem chunk_44_10407767370_1691 : ∀ t : ℕ, 1691 ≤ t → t < 2203 → (10407767370*t+1).Prime → orderCertificate (10407767370*t+1) :=
  @compactChunks_sound 10407767370 32 1691 [38573100002003243718535532433215622496178246235991602984598473873623492951895549891376149621571614753835089661274,127460107101760050398330021705395456625667813293861721939924228446496471890927609983182439285479839623137179385670,906246178332404198961206863362048774327337526887728408897094483113983490143973810424923792418279759603304643315105878,41933171451874302644537992982138074686811696566815894619331313814010651094390714883687997474715375584743663950927885,14467924916267144940610403076906649600947549056889398503789642672632443802289812350724802182003521047863840250089574,970097093592971278743057230655541241015500454896772703332350257367149989805692563584990922274341813957776436585411168834,23925777756673817139958013933308022648927317173928120569021574740809474781930431943642364337781134818524790978,20624487834114579006799514676767495752059425446179936297041472332630739652439666595556215920525005075970474414964798,74622644860699992152839133162439690027502925071033880331165117121797527086406978575194622285948962385331612345678,88662931552154657702430707048684044725537691918309325159648007946647792191258520700270628774726281580748741275549778,23190524033815501005353220051015307590814412259438100156916519119733861893033402601680718531757040810520144377878611,13884583764223197111494005488473781234568557533564092898479196712131106130209829295330290888995536113254291916166,1272193813345625802264719496033940480586107249396782672238884908096492096338531042641653188384097511172630164577475541850,19228738116562676086708937911053480892124871829577391555590080958786413681880942033125232299280190269653254190,2183822325497207271771071827444569380752645123994419820148400986748563464921998521853869016519420075775278485876024283802,5955903996361368718210109759989424186245475125356660282602924250871381292115654702790168251214013720644384059455] (by decide +kernel)

private theorem chunk_44_10407767370_2203 : ∀ t : ℕ, 2203 ≤ t → t < 2715 → (10407767370*t+1).Prime → orderCertificate (10407767370*t+1) :=
  @compactChunks_sound 10407767370 32 2203 [18167955217553530247288458737301240374471545041800074548579052224359552074996572959261656999939593881542550978822370,119590042918697432069367989705688480389410267296793025888766941599774085325465651357272395379371893315438635800070702,560343800058656282643848734381638252365393649242899876534680843550253437266320075788628807853867103683635016892594,3918985770934447979899765205156579433052305551666682864031592188558507132505226068992714918970676630026054533434,2387571281655612483154204926636331388543857899062042844160614334610606259842380610554183380740971788135545462797,1146088952014071655630526318600049540520206725768219615154844133214467736199961334259252033932282550672632580110,1333972242729188181502063382921303469220416148292986613475055010279334294186384095732726134630954757407524257950,42788154740457123189487913014696298090318527330039036837482642877178912205253126597257390360814098298777169433602730,7938600013027766462096106730951061734536059901298744163676693723590995097415205035078084089847398814806354255952634,7080048864750541109198232199247432824564479163525143749110797006628421404366733418809068674171504510056787534152026,770321987595978886614156652003576456909266251978727874865149110145671350466499414277326606939857258500172284122,1897622552749903876090333377408859425529586890019887687647307024170900640255997848172997636376480140545598615634,188323758450228533878440070231751643854583193913685656640256246642542980080522564388373745424429997482349428854,196586380760077267727237718046471588713211350576732525914418977968884917328703506372837534053173147487075567065200500673702,47831634656753932956024887293797698443019657920302176837122667794964343618454274344769076632438843318794658666970838207462,3176882948719532694725526792670191562065163586252676284302152172519569595219930047416473662324289267817519850287207] (by decide +kernel)

private theorem chunk_44_10407767370_2715 : ∀ t : ℕ, 2715 ≤ t → t < 3227 → (10407767370*t+1).Prime → orderCertificate (10407767370*t+1) :=
  @compactChunks_sound 10407767370 32 2715 [19976990096947645818247140154245334829127544955469961836678018364644639148284900706029766840304437377574697043,48106569833266060125161243470385571852094802845623236515004215744317800809065694716243455125396853573940483470704665,135147106330835143024710129993990179208801272462843464494096840555893959853599244412166141690358684556964773349051399,14793789159746560610675460510812268974376295484070204384636303197302706825740220993756981710431853560466710264361071,103411035139450370465979890484682460737915110167479163259597704888183177293972428199301358002044756541621906964526,10599455575751417590098177206686839223885741722845409834853191141009454061905438328099756105756323569124475439371258382,3964339886177382794132676069400400849521636722865525776445225506208217210351236815411745958976623534604778733630,74552170975259088139283357486194287459609074973391343258208326416828231928111809141102145672637319351116727583342,14190724884821863465053491250165311787075086055876885440841221082934208562943409927006855578038742211050709031925613882,14145320242706825424685171575397018126757966093810173626234333859670295445494556077673433485168411963406115997891952762,43164484147878746793075186728529471292302440762504455382730006417003053200907878434697420032887769181409954290991310,336051315333488465221766775138247401296214084672020399066258916796697342496186555194295186695455275677162559,2926772556462685742704136706045525809875504077679426497254043207468383050965771615759264195182920323533176861378714,3310665258726332527733913809300396613998974169491665354000160425548480643050140105776632464260583569791909974,2996861182689837139901621818259072277452341664038229371449459454992914723056848142946946902612888344833693802855137906,510208399887289063039995706473352967740368502379464979068080881656370661629194107823226067102177509656576322438850] (by decide +kernel)

private theorem chunk_44_10407767370_3227 : ∀ t : ℕ, 3227 ≤ t → t < 3355 → (10407767370*t+1).Prime → orderCertificate (10407767370*t+1) :=
  @compactChunks_sound 10407767370 32 3227 [432131885356173829798461129874544483604153706597461257495652754660043503367310727548459865365612977819874240258,419372402649384941448810799432979687929832693811418456469090958535261549408800097398817279478529346657476149342,88699004742502197530025018674194231621467996357948919749006028071135323817518778869725494007942823178215819283791954,14467925329096888026742727016374638667491780796403684130145982300482126437372527550374718516675330165382215036398623] (by decide +kernel)

private theorem chunk_44_10407767370_3355 : ∀ t : ℕ, 3355 ≤ t → t < 3381 → (10407767370*t+1).Prime → orderCertificate (10407767370*t+1) :=
  @compactChunk_sound 10407767370 26 3355 80773250779790798869168069089288159552098825761149811051764263946287112576918132403278495759 (by decide +kernel)

private theorem band_44_10407767370_1691_2715 : ∀ t : ℕ, 1691 ≤ t → t < 2715 → (10407767370*t+1).Prime → orderCertificate (10407767370*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2203
  · exact chunk_44_10407767370_1691 t h₁ h hp
  · exact chunk_44_10407767370_2203 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_10407767370_3227_3381 : ∀ t : ℕ, 3227 ≤ t → t < 3381 → (10407767370*t+1).Prime → orderCertificate (10407767370*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 3355
  · exact chunk_44_10407767370_3227 t h₁ h hp
  · exact chunk_44_10407767370_3355 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_10407767370_2715_3381 : ∀ t : ℕ, 2715 ≤ t → t < 3381 → (10407767370*t+1).Prime → orderCertificate (10407767370*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 3227
  · exact chunk_44_10407767370_2715 t h₁ h hp
  · exact band_44_10407767370_3227_3381 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_10407767370_1691_3381 : ∀ t : ℕ, 1691 ≤ t → t < 3381 → (10407767370*t+1).Prime → orderCertificate (10407767370*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2715
  · exact band_44_10407767370_1691_2715 t h₁ h hp
  · exact band_44_10407767370_2715_3381 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_44_10407767370 : ∀ t : ℕ, 1691 ≤ t → t < 3381 → (10407767370*t+1).Prime → orderCertificate (10407767370*t+1) := band_44_10407767370_1691_3381

private theorem chunk_44_10555815270_1667 : ∀ t : ℕ, 1667 ≤ t → t < 2179 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) :=
  @compactChunks_sound 10555815270 32 1667 [105880867115467243409641305229447318601655458173371608047012432602753539777920878437776008281959724269514418068391566,3159230126170993232979480464080456486026742108876653824023466170382192831789698126204826342661791129326946122809,4265815811222846211193148464144355399712390339894700052635839066441146397111826909690949586282311410976955565974,1296168402074322090711333843048514764733093205932392176496694948243102664115804344553711761721908762912704249845052896586,180894610487012671589255416225587287141527922649052443342418238882462265390903640123527729415136489970996602961116791766,3850257076547337692181303755366294119485094290972749304354125825856049152230229092985610934702962306400886009626710,168364797267821977955497135653024110161332408734012961787985684800933910214221070145466779367579244289207947066194526414,81860800311934443303989780114736343953766183919214673669677557836807059584203073028495663575244517563541777083562,50952777427398328632588465329304598088444659571666983643147043678255731467679631191120080411531393180150557378084902,490723275602504959181407825028021339872628057871326823377801220014231406719127107112136232541389274323804776080453,883052027641094315927153338122317586548455779346241720751569606981417466635183769895933778403847438828780397930,1615482346232472025414309976995873965673565465566139060342468458404493298096707191035768218666165764297210872830426318,3979606736372498224054899908976190817011418980887709283018010974972310309735682566952034074506076281765258729711764074,45693246174737016845813078207445568275643043858053928576099933550991932645324281598751157734670514351716045983914,22471900675626585003522586806534024437664167533065469898169679709973174124505153775918366550499732930729163930731130,1184388813468193962820490609118221649910691247117269254155318619154680569710384267568489580296136041569214735173118] (by decide +kernel)

private theorem chunk_44_10555815270_2179 : ∀ t : ℕ, 2179 ≤ t → t < 2691 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) :=
  @compactChunks_sound 10555815270 32 2179 [4167937396232973157511360441002772343929160688123924154772715363388397684782445417205611114393137433553895660979194,4137034453605191991261418893251625921506579057336455987054465353840174774785039918832903567004058652580989895002,998678631631685790897562643114721164374244856813889762707296406235474691887225562422235644857281925863189440210495604682,12118329421068566694072852696646404045687792579791139350579580993182570586637361571054065349035869012937381702009374,133135735530109008174443503353788333720830374495880609045878641972009981206100706070476712349264475319248617986,1108512392755784688548898036967566337909171358852471944508600833377828284799990163521502980650212732067216695423,6168147688746189914088800643220129111114557286110859187623737182079765487067882659541750636626469995982249594579106923158,5261256010299136588119531048714996485151328887901290164784435897319461946250832618380941619048603986344269579334,28991133034253190702583706284238554780247749865045510276700774372662887820801558436548254311406326559067978336970,136894548812429431219345598586933497848967855363133010311999105583469212100866192105325397110477862270865563611139684698538,115893791531834714299845236448353981073726630256346840938776370587631646069356770680602536738533339088534012900148174,4304787383026941111359417318510889811352522833996960818837424303729742451949951618349548432869733804620854802119235993638,146699454232731673934381766523946664173597429045340458682986483385507165845959498338312452762957103370400111267186,21855800500129454873965201354222600798809796023877069728191871092903029040457228842186819711228742954803637151334474,2047929210849819025841201615719668052957836154124581519707615504212157382645264535713829755485485540785650663558,4214973408571760648618165717432245180974363829859719811426249139155418933523573833947904951518907039191912154734] (by decide +kernel)

private theorem chunk_44_10555815270_2691 : ∀ t : ℕ, 2691 ≤ t → t < 3203 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) :=
  @compactChunks_sound 10555815270 32 2691 [5848735785587423729299533594095060402094747330911355899112343573693476937879138543901564361525727117959984333270138,26736744957681759190089314923461649011796090001274080975359530929863903325275843076346275658006448882335633899626,60642271996871885566050292706851585068121753038657211018771691099712435141871756695808677343438807066774905801449509,1457874577475021427933454996897460771119899324319522487995098008806216174568973574960330938755836176008893460161495122,3071428095492550808173393038032155005386089258019039248197904687692131621932052732600515718043978954167793600884188906974,64501084223935351171157322796278495454987578282372017423550822583472525173861781422646796727046127888395331201830753658,40274987657603388748643091281046192228824862790652113340220244190729488541551443480537876603686828658936701943556018,385236720304723153459554211252174311516782155461339001947701133609407005634363831414138247259961801310386,1257444535725541672361779058050994752026170856776878439354742213668159211921480141782498995097214218674985343284131398330,4137618287549081563038122060758468100578792759064788547869060833911986428026813616343730877684511565237903689862,127460104378230451355182909679405176485078943872087925421381693664214905177412981730970257069356952329862914312319,8661425104353831372171969522805787213696515930664867942808159710868164106881999481582204329734254714594288208186,22916109614179773811708069935781829957114688830563524997401443879609994687591883697302840521526478008222838863,520371277247537608972411946462115618156389419083674572751853132648751503235064757092799698442342683138612428538158,4527990120037390791310218847481656922084351666213110495831836822630695602676378275616682618713349374715153612838,31463387433615908429494884174163956870917749980417857664341021909351726500019175074366596758980876095091667866001487] (by decide +kernel)

private theorem chunk_44_10555815270_3203 : ∀ t : ℕ, 3203 ≤ t → t < 3331 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) :=
  @compactChunks_sound 10555815270 32 3203 [837500303968756157658633197159557609083547189148116120739066218798094923002838705744575238322601320240363195072598,1517497039439211602608988396777193735911589438042596408692108216878975902662665786172904181334533606071788451667122,20624559088429113598795874317043477239394283803824958625275001166855107660430946138508044790833850057080648095526959,356978509257443058283670628437942273001099702952338856892085714844480557445503811721935820754427939356942532862] (by decide +kernel)

private theorem chunk_44_10555815270_3331 : ∀ t : ℕ, 3331 ≤ t → t < 3334 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) :=
  @compactChunk_sound 10555815270 3 3331 6308513030 (by decide +kernel)

private theorem band_44_10555815270_1667_2691 : ∀ t : ℕ, 1667 ≤ t → t < 2691 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2179
  · exact chunk_44_10555815270_1667 t h₁ h hp
  · exact chunk_44_10555815270_2179 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_10555815270_3203_3334 : ∀ t : ℕ, 3203 ≤ t → t < 3334 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 3331
  · exact chunk_44_10555815270_3203 t h₁ h hp
  · exact chunk_44_10555815270_3331 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_10555815270_2691_3334 : ∀ t : ℕ, 2691 ≤ t → t < 3334 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 3203
  · exact chunk_44_10555815270_2691 t h₁ h hp
  · exact band_44_10555815270_3203_3334 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_10555815270_1667_3334 : ∀ t : ℕ, 1667 ≤ t → t < 3334 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2691
  · exact band_44_10555815270_1667_2691 t h₁ h hp
  · exact band_44_10555815270_2691_3334 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_44_10555815270 : ∀ t : ℕ, 1667 ≤ t → t < 3334 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) := band_44_10555815270_1667_3334

private theorem chunk_44_11125544430_1582 : ∀ t : ℕ, 1582 ≤ t → t < 2094 → (11125544430*t+1).Prime → orderCertificate (11125544430*t+1) :=
  @compactChunks_sound 11125544430 32 1582 [902808782299985611925306486783768888917860739968043051748743956952724674851980330431555414876309289556909091342115668126,770321975268892285343619821889753413852881719301732078439361906660099729824640582009638258722501843523058539690,183881490290714520980559910495250205027058908758874233536466966929927845797254988243186563452048379938436359913618,6462505784859869981018342762962320122910220601698307076350367191863792935879090301141802609098389668715068475,24318440831841097082630008125388623641503826526342573213879867152426817993228953798667567252986479997480741906678298,141988345989938716748161500633013577531769336614971498312173345419975606139835837445033805307223146487968277516614,3461537757028575883345714848561951402616831453047128820598971039748941050666411104173335859441206110809269210038,651729990526709539883783063084339917707123066264706875740595257982414018348683244975637173184798139434844744613078,2088323554381635987652175949589424347671139099416715160535897821843741786735290970728201565644430757863842756727668782,7576113090226144074367155850720643000598646140906288434126010223966059440451054409866061861247317401607998212786882134,8927017134372118349363180947581844910383212422537256515803607746668591101673675836565726084906232068963268460297538,20610809748149077359752634780940053889433566032638136562851300827267662500242110521916996807860735551421452147522,7569971168920996001906644557639997730686287957744637573044090030024064853934877582627109558673015734107424780132593721,186851701566793405272892921535528840953691893299704424644459907867608262782480607759729196181975574262185778177114498,5991105826433199625351393247155475294525866164022969806565714147518135913223094734121600285716769279222227545063759903,307665994934727456316621200688177766608254862843542627253756685036820195806667231650900604165769069563019719054872019270] (by decide +kernel)

private theorem chunk_44_11125544430_2094 : ∀ t : ℕ, 2094 ≤ t → t < 2606 → (11125544430*t+1).Prime → orderCertificate (11125544430*t+1) :=
  @compactChunks_sound 11125544430 32 2094 [1897622809755344303467178765561593023182670610222727226246223654251396461233059337439746231414854663924932022406,341708050003133835732209000585139414309198515590099403681624573717893677398680141864239541138767051538578273491954434166,10728142532949181150334245766601899085333543501833635177102742078397729749872073253784092213879735311849163328606,15103616417232207674302998636712355748230479212134251331336966321794505336331126147930669741090257967277607687713772068902,55312878743932462441716255436325245440856596032549176854824962762737952472314771345289403709158224189646201421882,828011567176311089978705266702169415009975707437695657370999211279088969350235839959812296775888050194153660744686,6939216608763014860954686841731532646037617910484134459647342479831565982340371912768291066345578620804751841190507551,90209004589687625726224780917379920204872329206163400083027520777010193267412916027721206569041616913786299373060490,52064693734194430413301498489856417487194292470303661584155690936578782069525406884132700749118619135447461265550,103411048472371257595174167334062535377799786933346273474150835134201292008004078353008594470253321506673827774546,5741362115550125232079838704363695712279400368193377382125023471917571866839797704907063016768935149713845211103326,435288397910918696353809665087447229458094266951626902975715141601026552196172987852304008963633864786541741615109,113030718237288313505435882065388223366342438432636285470718083676442130546004414161334274012506184148506484568906,35157937322178708983184880532816779229397625022408529307194699742047787419164448640772065558463300229626366365725474197430,24113751978167073516419623163153479362650097392114396913398834344046716422271855076728414618981964355430086935598817386519,314292565266516717358928478470997974663281540281791456099949145514140157574222840484102132122549009709581608710832174] (by decide +kernel)

private theorem chunk_44_11125544430_2606 : ∀ t : ℕ, 2606 ≤ t → t < 3118 → (11125544430*t+1).Prime → orderCertificate (11125544430*t+1) :=
  @compactChunks_sound 11125544430 32 2606 [843156450548982722843000387463194086517720295451660291241395638289110101718322599543467726305602365479628773656298500970,10715225584379090154905370899636580309053002846839435694988450768401202791214758612916079109829908508866249102,28222712247123499680301929813872009280877698873028706420091392144482108028420722328309016049923514849929723990,19017932381865297133823024298501640521198582244869303053874925927169660277093195227322989390283370352886701485889421434,423630111380039513261042337313208401866340330511018507111534466078318637803550135624186102777210912255185135427278,3786132658970542111803242107741084436063766744284421380444308463468888839207679667066383249029426294337294738289688102,35152985403875896266260651162629335652003449549641531150706447100455809597403305694352865860818203009558429189714,1142662495729572693381023401295789799385840389003798975240899412953270455228079602661003787584604917312384546329591942,257405012320732746038561832075037717626938638590856062587540223353171265491161984075553312592931706169162553745646,9788474174142809251467986663976430808006221397681285083496346918994153180122183461046972014377452196008551218480677126,98603279133327549672565624717540106347050455473253927772341359767547541412498804175857398341792652670797565954069,7085764047496492531094875687029325705600929242140482542889879349475080962305066793726541910519838240552742698356502,13873970134570262624608640223651103378212520912011709053681203418559050138199503424373438650215611682347401228591305722,1012466263476176733087360452693263240435116998366240013451473832867948869180350381175580462450315643321105145412150,17642267808508160546756014247052349067576700939569852100456367822962538199466191604667339929453793713881875474,14379249982121789754590806249428537984998484556047180729795856694764855552038171735468926360940081244320872568635304968746] (by decide +kernel)

private theorem chunk_44_11125544430_3118 : ∀ t : ℕ, 3118 ≤ t → t < 3150 → (11125544430*t+1).Prime → orderCertificate (11125544430*t+1) :=
  @compactChunks_sound 11125544430 32 3118 [2574516826523349687382496785783166849864939929469365738130104723319907302749369764412994486148443196087687185162] (by decide +kernel)

private theorem chunk_44_11125544430_3150 : ∀ t : ℕ, 3150 ≤ t → t < 3163 → (11125544430*t+1).Prime → orderCertificate (11125544430*t+1) :=
  @compactChunk_sound 11125544430 13 3150 27633650468289637299686333828502108606824506 (by decide +kernel)

private theorem band_44_11125544430_1582_2606 : ∀ t : ℕ, 1582 ≤ t → t < 2606 → (11125544430*t+1).Prime → orderCertificate (11125544430*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2094
  · exact chunk_44_11125544430_1582 t h₁ h hp
  · exact chunk_44_11125544430_2094 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_11125544430_3118_3163 : ∀ t : ℕ, 3118 ≤ t → t < 3163 → (11125544430*t+1).Prime → orderCertificate (11125544430*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 3150
  · exact chunk_44_11125544430_3118 t h₁ h hp
  · exact chunk_44_11125544430_3150 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_11125544430_2606_3163 : ∀ t : ℕ, 2606 ≤ t → t < 3163 → (11125544430*t+1).Prime → orderCertificate (11125544430*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 3118
  · exact chunk_44_11125544430_2606 t h₁ h hp
  · exact band_44_11125544430_3118_3163 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_11125544430_1582_3163 : ∀ t : ℕ, 1582 ≤ t → t < 3163 → (11125544430*t+1).Prime → orderCertificate (11125544430*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2606
  · exact band_44_11125544430_1582_2606 t h₁ h hp
  · exact band_44_11125544430_2606_3163 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_44_11125544430 : ∀ t : ℕ, 1582 ≤ t → t < 3163 → (11125544430*t+1).Prime → orderCertificate (11125544430*t+1) := band_44_11125544430_1582_3163

private theorem chunk_44_11797675890_1492 : ∀ t : ℕ, 1492 ≤ t → t < 2004 → (11797675890*t+1).Prime → orderCertificate (11797675890*t+1) :=
  @compactChunks_sound 11797675890 32 1492 [25393617789582609111087524500155054442394029109163981652754235665158010667772737985363821489973648329766076510,42803032436593318272388181225511853468649118985968558570145721596665787502489606664602985003135780697647803770157042,883052034360313164830628784951296225187460256379380648875695161517999527058276304388990566242324144164276610330,20901297942947715025581674960124216028021124318272886156207153743194323567673922723581042004564295998909162,298901157265752080683372260847268314648838892984052879571823358396012954820286480195415372762522205553820493370360686,599957110190447844420436571347189334395399321169797089961350932494000022682016957007352139230310694305042604643844358,2837497489915163994452666985101691566459539347655037089916439513835204738721719447697416383932274350994560647374,6018140589426358519386943660395699532171469925743281345326108621145587006575606877712154225526247915931042126,2325033592834696483061634260846723583213049582301079078076028575524271611094842654933467962989524955725963203587359114682,1813140238612245463230344235281365537583904039331667376523060807717564313820570870025551521708192394888955841182,5233236405920197317970826937248633578883302539851108138415527297562798111554456624543165731844348577371050783816510,3681317129329654475416535405887138901930715146545020037378316431959856233723524855926036107511782351476090669193232490,7578883547795864906168540858051815579299977467065130847598420583039790091237061600171736795358081797980088428060999714,105881695182306642307548539548884765834050554384485702163372123294467187347539945819299812584050366012180555366474,15710755154183371351621506575637753157159571310952873749813308680723065674287789306960802099513182686858445338,529671505805305060805759472345978681167073530242329663733045178112483565952001155050696541434663059828438290399378] (by decide +kernel)

private theorem chunk_44_11797675890_2004 : ∀ t : ℕ, 2004 ≤ t → t < 2516 → (11797675890*t+1).Prime → orderCertificate (11797675890*t+1) :=
  @compactChunks_sound 11797675890 32 2004 [7604587221150968678876064874052834523573082932465474562349715850262295559402759939896055128621302714451528896835837190,4823975466313175760919302464545859420670840936008580477075888764076449731233252024642619890680171994660714521649217958,26518916161384087922313150101943609990730589417364708005056639927309882257714827853466593334106380777438136448903255,11389643136303895900224635182518964820888364468990459796781719821744014989410455812973860990321187717339738043056246,995815821207870739848208951354357261510055462124361982280490948830748942141312374447251182391184351127330112517,869021980299296045181678234721484647668792921413248973860735037032565086149849763105598154162184589436933,22004602062944000566194432470601529755020832945068707395346769388493032945150809611583929441068167377189338976387606809678,21855802371684843330302791224610599029695194202928749659081962172390169453704066539511001458773580935836979290969634,807899288761227079987689608182387270854724746519322761273495585906093637390854464202062181810389230155626748933,464490550070268879816118183901079581568205736521562156444731534621560392715856930528249833634213375773794167947549212830,13959737116767122705059739851105056538660072085336836862468238890161276027082737476784842203750427269882381901855,319401822893653945628975638276188148742060637333068763448527934771140495600473556164412007819153118976668598598,90193655391482891706545944810106089573250517153196057485560609015822155197255167503750651339521839015099033238634690,190117074739620810173937366913226957054258539979914732563987561741089097919432243264543201174819453107178192240674,1575469516790853245638606360623205962104033480251279218374530375943783288910857712651449148211944236066683992071395633370,4294820848431034075502866169198459414264287876605875243973679425449182964355729766199536328620482303040846489540624466] (by decide +kernel)

private theorem chunk_44_11797675890_2516 : ∀ t : ℕ, 2516 ≤ t → t < 2964 → (11797675890*t+1).Prime → orderCertificate (11797675890*t+1) :=
  @compactChunks_sound 11797675890 32 2516 [587028330347432672630343892250282369257389855000616714686100770535182070620695771194856147745746337385516208449728575,48096949649612149059661238387582927509566456664591134433523621770169951670887274671535726975822602548980781705855062,16586582124349084350703773516989953167125851381274390854368785018838816714807842452462344663883443138994372774,282894336120761344951216025463716408617949336758491514606637646340342334571817275845391790375289280747521725343727830,34494792355274147708354830728829642294686474249901807791669728926124818492087932164844435443892839541236852603993226,72419043849116688452192811943474371520719481682800883251514835388625666014092185610117300654898668999089116565117970,1796711792149722546102917210756624096511025015142650451416375810898824280636651544841070193983211187230710073614594475498,92527617784740521589558028543930834954412708793153726958351548769737774291139360800721378405055226371388695823571993,3588573117152642185095981931126680477476486821122666551962119463757546354267814094138489023709248630837423942703,10511011827656859255766502876314658365554334406744784503919175083016384220431644630761610513483788798853441209463997110,77740158605363070398227290407943229877666313440695319071827696760976504412343606123255558091641274684890818947158376674,68971547651335252252444741592274434017742107796222959638676656034197354510900434084947844194841218277608168785712766,41038554646820642041535180923396842460465322329082326138603980245660639044184286376783528566178353862955766918159,2461272691980347309045980857968297975064230470997093115365829356173680685046666472989197578184530022759618277974] (by decide +kernel)

private theorem chunk_44_11797675890_2964 : ∀ t : ℕ, 2964 ≤ t → t < 2983 → (11797675890*t+1).Prime → orderCertificate (11797675890*t+1) :=
  @compactChunk_sound 11797675890 19 2964 20226130642980112842206404274354449038515208529544548432497199808546 (by decide +kernel)

private theorem band_44_11797675890_1492_2516 : ∀ t : ℕ, 1492 ≤ t → t < 2516 → (11797675890*t+1).Prime → orderCertificate (11797675890*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2004
  · exact chunk_44_11797675890_1492 t h₁ h hp
  · exact chunk_44_11797675890_2004 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_11797675890_2516_2983 : ∀ t : ℕ, 2516 ≤ t → t < 2983 → (11797675890*t+1).Prime → orderCertificate (11797675890*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2964
  · exact chunk_44_11797675890_2516 t h₁ h hp
  · exact chunk_44_11797675890_2964 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_11797675890_1492_2983 : ∀ t : ℕ, 1492 ≤ t → t < 2983 → (11797675890*t+1).Prime → orderCertificate (11797675890*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2516
  · exact band_44_11797675890_1492_2516 t h₁ h hp
  · exact band_44_11797675890_2516_2983 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_44_11797675890 : ∀ t : ℕ, 1492 ≤ t → t < 2983 → (11797675890*t+1).Prime → orderCertificate (11797675890*t+1) := band_44_11797675890_1492_2983

private theorem chunk_44_12598876290_1397 : ∀ t : ℕ, 1397 ≤ t → t < 1909 → (12598876290*t+1).Prime → orderCertificate (12598876290*t+1) :=
  @compactChunks_sound 12598876290 32 1397 [7121460526626042686994065372441121258240183240202087108769367811279524171716899820718991097188324339918638678150,372166666561672980842353453338746287441214251423207794054038604517554248135882764704783454243474835079765560410505410,357859265641654372883119743468737265877206023406478041375291984916226298150197533576144668672677188230616973398,199750787240099672901200958827188335194213772682575656288610775425124793280088275860440630066029973464428302041150,582438689593216181032288905358488674694598409061775176826062113071488748831060299843291176465150922043412185306,665216684420994156745553749916741938963791482814734330380960451083152220713005439535409152288845069968950803105317742,96089285803115285027048914149519507028195596492945956286752624888118128117298255988387543340648866796205811491185671,14349872118995060619574217137271208742695663713366943058344089456192978453268788204799811176733020581151763934281302218,3786132618935230270397651572026145556188632249232410886231061911213285297174862446989950008241452046742982834443579439,130603193147498115198326196590052305369527011264852756778000948283610219811503372602075122922966434182720214874386356918,587689997595948822588509355213069221809582651606649442944160278620228492958884493018354584396420644557780912204018,336575509731492035275644809538236368158668782477171775244579353446372951556840846914890087747254903227258241226,125901723259272683746453814850809709197589345024878466284227857912146016430815754801481702875246973789201052794355794,1523246600560671034252515867606705316294513988455864725364916746147011967272084471194987248476149718496310257669,222268736477958033181452421631050062849330816048191729885465984023203939281017949135849660488022578701061839795972473418,62150219029943830041880774460291414640314852210919190541202695005573798247003296724341707678776116468240268401671] (by decide +kernel)

private theorem chunk_44_12598876290_1909 : ∀ t : ℕ, 1909 ≤ t → t < 2421 → (12598876290*t+1).Prime → orderCertificate (12598876290*t+1) :=
  @compactChunks_sound 12598876290 32 1909 [5523822658014388617136959581751065744860506315890074593788107903389627597449431164909167854050555047624282373730861094,85284202611534302368710234833747260163730483104275230061866116504433862713015402123332465044396651647898630974624914,2256293774708061726530424264193465241400205821385488687051160978946426715167218130394518783782053768516585774818,67829317574067022756350147587731350753412383333835515233218450286899463648305241497999268499840477473782857914646862,1146088800271365381427616309629792277734902612007420632915534660042604733325462836312426392188674808601563365738,2796218142367273410794957093740647602879460265099791974784850316910013971045695843086925365964587929966744822,15127633409941802976892781715511445594987765689510078469691166814543512657707680729002127585143639418393854098,60642153955085104663764763404883429776423387983002171030947374079961355786468117287293773316069908693000737641202010,423931551999714692298013509665170160935282682586130381344092245132192077899916751996051537393333767864643347284062,2090504642355463052747807593044008487726901029434925171417666306262937339947187836266526692630204956584351579517229826,14467950787105970936634655925413891788904135100664785636666977662047924030535825209544189529356658567596825531926922,141889549361746389508787343782754030817803253192183439676104759236094888239352747946440862823847281506469330111022,71723964601615231501367295638478253472521595742258547211140379508454990978826415567839829383905445484456626918261038,770321980323657516939760179938356532195153597959525000778012890188824636739906719365241725729335517074209106310,187464952744657263484119005035372180428025022449488129640706367467229917663902913282718275655139885885724797763060686,1118539407258087130665166569985170027396891369955926240953309735663364562429806310612581894004774006456106456105400434] (by decide +kernel)

private theorem chunk_44_12598876290_2421 : ∀ t : ℕ, 2421 ≤ t → t < 2773 → (12598876290*t+1).Prime → orderCertificate (12598876290*t+1) :=
  @compactChunks_sound 12598876290 32 2421 [38732172735143576802930601311661455482205976839298075173067077441233059982478310492772204634799807713798298011781101666,315162871429715439859387536842959836508288548435292316354012029296818097217928950496819722859492355349266674069854,1126493404854384504856181050509263709917685543049797454615519930831562367796362682225884817508577350974740440809534,582438575366219987145063996622725263251413764892424327922688995936557492019162866629596244055902515422677696550,807898673404486396448122557328329137318160331261262511539718127856936177977509234348420942689190024381574721575,42412358871823415028518557009151736215202749118958997584660045225051784490072873328392211084351107159068544105377882931246,365987483880810225008174594213575502756160801547975739481766295647521487067553150002297657503645964258857279553790,14784169506249189090546388466686021717070663597482340731312663423412877739172782606358808364132703327927643886583926,357309112806001055294013556131136144079474039469315404162492488190163909169361039000949952494032328755121225850,8518375128977064962495287171817125860303766330455616611176501994953220258078506964541349851659634856247282526754777834,87450937666882240334969948685304973031537696098087221456812100479661951630963265944990035326821369506753119552274590] (by decide +kernel)

private theorem chunk_44_12598876290_2773 : ∀ t : ℕ, 2773 ≤ t → t < 2793 → (12598876290*t+1).Prime → orderCertificate (12598876290*t+1) :=
  @compactChunk_sound 12598876290 20 2773 484416323213028962370710467172253726388713459505677984884890008559812834 (by decide +kernel)

private theorem band_44_12598876290_1397_2421 : ∀ t : ℕ, 1397 ≤ t → t < 2421 → (12598876290*t+1).Prime → orderCertificate (12598876290*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 1909
  · exact chunk_44_12598876290_1397 t h₁ h hp
  · exact chunk_44_12598876290_1909 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_12598876290_2421_2793 : ∀ t : ℕ, 2421 ≤ t → t < 2793 → (12598876290*t+1).Prime → orderCertificate (12598876290*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2773
  · exact chunk_44_12598876290_2421 t h₁ h hp
  · exact chunk_44_12598876290_2773 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_12598876290_1397_2793 : ∀ t : ℕ, 1397 ≤ t → t < 2793 → (12598876290*t+1).Prime → orderCertificate (12598876290*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2421
  · exact band_44_12598876290_1397_2421 t h₁ h hp
  · exact band_44_12598876290_2421_2793 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_44_12598876290 : ∀ t : ℕ, 1397 ≤ t → t < 2793 → (12598876290*t+1).Prime → orderCertificate (12598876290*t+1) := band_44_12598876290_1397_2793

private theorem chunk_44_13467764310_1307 : ∀ t : ℕ, 1307 ≤ t → t < 1819 → (13467764310*t+1).Prime → orderCertificate (13467764310*t+1) :=
  @compactChunks_sound 13467764310 32 1307 [1851903282038684243015618552682451902335860793700139488285805607105225570534150268219020518468235297548845062920686166,1897638343505018921566998292728117772356116795490664281315951543957744654859234866321894317514505260657329307734,489493758911491094630181715374625934681766940729408742555972737154411094104409110754976490369741138999539853691066,28335823854775793236981337091938504228531070268895658059300266929532877710014796241901905166474399118058541971960786,11405294633823814677042909203595180211553341940541899910973773989391598110549331879081445334571958384551228615890,61796059349579245921952678617674061541256490245118410050517981413321145632804235673593390179583586553756127362,313676911093934735428181756161646805629637444715421227344529633247141407174238328719129440545548975653686064189538342,103738094571967763561246123515004799830288519993919702801954523040643761060096139160654885669829883779242207298504801,8045565491125380423450409881439217551075034243337351542863143511628451558826197582400489100751397760818686968874402214,242226142968586449683192798390214360421245526702578257268561888698143449993278571414808793385526467337025011840455772038,76832205053963393763279323430834191738626758786333496098426955894502027543617764824314892394403231826970338,5848736336025694323813052599202499309953333775604487190750522557865864056938861036172891473169296328095437753944418,2081841936955651813721907582250151647744441773230469540128514859563055488946957220261523066901423287462539910428236878,66839597070968681454418614174370165710179080559727773586052378605765024202523220603483402178915376289090534977315082,1353963108088399258247930882869320515053580946651464558504419398634080039778115491257740961554343515778116043745317,897030542990260147793728691945758245634123083649621683956069847565517380878891422459357250764763207356057770788218] (by decide +kernel)

private theorem chunk_44_13467764310_1819 : ∀ t : ℕ, 1819 ≤ t → t < 2331 → (13467764310*t+1).Prime → orderCertificate (13467764310*t+1) :=
  @compactChunks_sound 13467764310 32 1819 [4256734373982933687613125643569135039079455582168997724397701228432305205936527492730933453984844864612796463,1546355590541824947461726387628141062454826626143172344086234328237438026500049455777173709021564926841238761504890,80290799677690224528382866186066669579802957796845437609155776499237852998189138917912331053423532119796219986,2397673723457720187318407335004056219517616761198026453123256773728404743236311178974889325742457439197846649272533578,868552274855390211934964728341139066246294746532473135564345859946011805709454116265753866734411149251918484945479139534,5205179614842947656770589816532047021065728606860356581897733431403003048427616435096477062421810416342567759274142801,52052355656336051534638614818900603474752556164569844411163414979490478190434495990174388282440306930649282836552491170,5677161345833236215268620776218950297067529586297042707602518367672610872707267791681116675989187169986930599941,3638836839656053954232182451962033561908995200702898554233149790379662855319108759696657967793118694099078426159743778,529370892347990795291977574007702950668731337232762810701519814263170639841137111453180642262847764896763032371238,576814904296720596868790833964945310186028471288957747343152318764118579449544629561246347765934615074701370,1509281534423195035908950890291457622866352594736241870651880412821043647056974392432981760612649922256307626960778170,1464570008988642012827492854328195181735486662222069810775874135949365064941295042074635035466707526548143736881258,141889552157141365234990955581693509752712285793518367584770579233631673509162595921487565436604550228855723393698,45693260365758453731969826129073567820392407972541883010316071940916032381831535204991478953676936731504518585490,452263542268680761112150031678551438586879772311735932364851317256581466022626629376658668260317779200557300319122] (by decide +kernel)

private theorem chunk_44_13467764310_2331 : ∀ t : ℕ, 2331 ≤ t → t < 2587 → (13467764310*t+1).Prime → orderCertificate (13467764310*t+1) :=
  @compactChunks_sound 13467764310 32 2331 [207561626508273578466555347182953206461210876252021099402510078887221717574343946780627413028599809108898847,39211744565162528894609219574284526797001232493224893907429227149681721825089113543281781308098766002656643122638,1112183192128795154360206242911536956799902283173738693871798901285847871039225788817818561099005523997152300907890318,1615482316875689250481073472538245095680065302323746721079891843690900664147661138514896757216026564370201637919129746,394470606378343518398323444016718100140388395761829406153796863464446691728599983620423539508669576774935519457305,2090991787626427928261497394378255555447390892288465936245137198558230995676727767762310865988476374770943397509213798,38229613743768293495165722294552732161232722006050434043110164431280656431111977660846667815213003085396421887690150,787705206911035506443226710082067644554996833291760040900642626574571942939918526802190725438421323776803878411498948766] (by decide +kernel)

private theorem chunk_44_13467764310_2587 : ∀ t : ℕ, 2587 ≤ t → t < 2613 → (13467764310*t+1).Prime → orderCertificate (13467764310*t+1) :=
  @compactChunk_sound 13467764310 26 2587 27912281426906908313233603554997097094579443765253540605193339250661481742985466316091439 (by decide +kernel)

private theorem band_44_13467764310_1307_2331 : ∀ t : ℕ, 1307 ≤ t → t < 2331 → (13467764310*t+1).Prime → orderCertificate (13467764310*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 1819
  · exact chunk_44_13467764310_1307 t h₁ h hp
  · exact chunk_44_13467764310_1819 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_13467764310_2331_2613 : ∀ t : ℕ, 2331 ≤ t → t < 2613 → (13467764310*t+1).Prime → orderCertificate (13467764310*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2587
  · exact chunk_44_13467764310_2331 t h₁ h hp
  · exact chunk_44_13467764310_2587 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_13467764310_1307_2613 : ∀ t : ℕ, 1307 ≤ t → t < 2613 → (13467764310*t+1).Prime → orderCertificate (13467764310*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2331
  · exact band_44_13467764310_1307_2331 t h₁ h hp
  · exact band_44_13467764310_2331_2613 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_44_13467764310 : ∀ t : ℕ, 1307 ≤ t → t < 2613 → (13467764310*t+1).Prime → orderCertificate (13467764310*t+1) := band_44_13467764310_1307_2613

private theorem chunk_44_14081097030_1250 : ∀ t : ℕ, 1250 ≤ t → t < 1762 → (14081097030*t+1).Prime → orderCertificate (14081097030*t+1) :=
  @compactChunks_sound 14081097030 32 1250 [834503270586159515559258033317000028111634066726260865533622589864587923607513408040795145492111022651192574476322,4560628601235879141914864093528756703649030512363134502737127081447856062194366961068586855748533150259645503,6641134187058144097160470879478861891420920920224124640598830807468750945698723345996393073940608217837961436223438,3885072922616636389166934187878644105373751985746858539193663938984975745194366266263474066066574646823961811063144830,1894836623837282850028081838839256183725966953197825626057266129176467434548963660322342599276782261795039399578183162,74297309593546170848309042927338196234715750809456954751686400587399685850655552743008556599290492828630389689946718,247707387216696320682350132102246646597785549571918004740731631770590317725149123281244804401865283760942493990998,13772662145729993748782780906317419223537845665672702709281476376552467822506050499859448973454546624337375002678,1099070992288984617391682896466696672283782519683711254421514757072274703097082574683158220833230373927811993834462,8682151762336392883001429192133256567900751878587703165350561731452176322417315966973135791037889044909311192515740186,21855800592001877735183258312373666911129458846614041784398719206744201300270908016761959696013571267966221122797662,20314254543037382569865921574298957803212303270697565818821446483638617163418211078094053680265928326220216279237234,1853095240204262764283802251329534203860542702762071718956705257503461930731893563830045920394238009397495260756584453,20225502753773026154501258926102373719856696987001892453361519551675182628369993609558662431505781101986903118322,398433087935548966409213848346548080203885173083090898159684404734673021399955714545782170769101331724430841660681420290,669834132973087275144176021403258206222632219392509300646263993572088256280081208236525752924272362953027014398852602] (by decide +kernel)

private theorem chunk_44_14081097030_1762 : ∀ t : ℕ, 1762 ≤ t → t < 2274 → (14081097030*t+1).Prime → orderCertificate (14081097030*t+1) :=
  @compactChunks_sound 14081097030 32 1762 [161129149852640245006556009400855143981151035525576383003513576147871406902838075564098481691729988270606147125706,23925779620211881761405250199451097279525205162014274632255808172347466949790006664422333470782870826495508514,7008112483877598083985096534608906996907708976963668588107347424777778143459550276068516389503750611266051245270,547010664336449622305972970708422524818492854655960703767019095530659354531608590084872400797260355867952276668765850,13886282878400626976385595295182609165829052438009298064812940432516818385100350262519802882207381891434408891411071874,4807968263383231643771100560947119239795021584441010188841561766922501466217010843757628274160021957756224053405859929,3007173426416483828657026967866668316756073400994101121737755132140778855410977522442670777254626649889251302309888758,11906906817033236907690719974455872037767031832998149652834167427601966375248838406626307826587661971492347318370410,738334833226930941233044788583696850526921601307727165856206792976466483693157054145546792803022285526316710102106,132673943560494558383617935559052092774739709370794717842901033679567772471104765184279492573624501486885706234069074,135633181553924374082020951343690421730261429705872873158069506993448864272057292247830602480826587000475974492031047,100851483768427931419474096715807963239299266836658887969462672373555476763545433247126690614380905979715772564650596505458,23726305107910208754058787489519683995388432704312420994219980381748317783650089140628092407458878654377222996270,18777618569921939682618543743454467342460308809651481361741678011589657086173069879125758440826951453736433915838517,2876347044756663635928900879505410960660420047011053962481249124296763818670050783500840388631842117574738965920006181,6745014302485907012295848161536838864475503402779395390373764781624084206149017873315894604312880038889121644606] (by decide +kernel)

private theorem chunk_44_14081097030_2274 : ∀ t : ℕ, 2274 ≤ t → t < 2498 → (14081097030*t+1).Prime → orderCertificate (14081097030*t+1) :=
  @compactChunks_sound 14081097030 32 2274 [2495326588392208999493594982595902615844316023889096684994905390009292304679935331774455140915390474258296506,7131785181995044050827652038245058820988892093488525951871953699149769445509679089661037735640977524282800928655969166,24238867645142350787772027955263709010198549035429865451575255664900730481722112805376447220489187111388307259426,98440083035147067277493930706495663742194992936663629782878947641672045376767805168107273035383199267598694046573886,3701303910320402346729751338258533345154868434600055476959291664222105786733463568435734123071958928779042110487,214036779224682450583684713107491542397545358837854446166916897057079013370616125315559937765065655364722626659622,141971818769725811880517317751706636820104079026630740767318855786428774661761801469118435197908091037541316216917] (by decide +kernel)

private theorem chunk_44_14081097030_2498 : ∀ t : ℕ, 2498 ≤ t → t < 2499 → (14081097030*t+1).Prime → orderCertificate (14081097030*t+1) :=
  @compactChunk_sound 14081097030 1 2498 0 (by decide +kernel)

private theorem band_44_14081097030_1250_2274 : ∀ t : ℕ, 1250 ≤ t → t < 2274 → (14081097030*t+1).Prime → orderCertificate (14081097030*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 1762
  · exact chunk_44_14081097030_1250 t h₁ h hp
  · exact chunk_44_14081097030_1762 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_14081097030_2274_2499 : ∀ t : ℕ, 2274 ≤ t → t < 2499 → (14081097030*t+1).Prime → orderCertificate (14081097030*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2498
  · exact chunk_44_14081097030_2274 t h₁ h hp
  · exact chunk_44_14081097030_2498 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_14081097030_1250_2499 : ∀ t : ℕ, 1250 ≤ t → t < 2499 → (14081097030*t+1).Prime → orderCertificate (14081097030*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2274
  · exact band_44_14081097030_1250_2274 t h₁ h hp
  · exact band_44_14081097030_2274_2499 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_44_14081097030 : ∀ t : ℕ, 1250 ≤ t → t < 2499 → (14081097030*t+1).Prime → orderCertificate (14081097030*t+1) := band_44_14081097030_1250_2499

private theorem chunk_44_15052207170_1169 : ∀ t : ℕ, 1169 ≤ t → t < 1681 → (15052207170*t+1).Prime → orderCertificate (15052207170*t+1) :=
  @compactChunks_sound 15052207170 32 1169 [1113425033792930737927543183053197685702993599241011758477374741331773410973784516852774442973232015164625398173532218,6149023949111809210138226297226962494616177959538216431195877078960478928989018295572068900242874013641871325696884770,11048058227314171275909974415030968893549287284577806935002081234573282410148638032805769420703003998081673886777,262377959378646893045788573930587354260916523512609838936049740358354538134159262180669861613152861444952827917563330766,42548282938350843270089101949849091506472162758052966883811550165968555945919104078259550173879650672999113132383303,1541545777268772652913077243831823392725650491076898175573721396394473970925000808516827247219395295683176524939482,67810853281074462706866047190637970530319259127002530018087784873609347454845518171916061938416971393110193164162957398,227485054932803869543918032505537311675909112047141788360922174577834899085099491132777415701234387260581839470854322,3786132619293016076500699535730445701995988199000972289916176260892671907661266871749095312053822459198282089080291450,4217323496402710027855595031005275627263696558206436529019913363618263044608431375781473569439734509354965611424252418,4578174509163311631748395946623898651950603304991198686168792742154837263660540282752859789483026142552401805385407854,98601587248067267563204706859644892471254315933561163065576360639166875350288329391982979863080052611400138228058,6939220698061873138374640932295595117682637366787872917471699657747523214486531071999559208549682844633571048319699950,1180809664005234567285980546796619400452025643297185681142486653655792478335560784954417891885953122362347533478006,3821994798914977231027815066279857558779984510018227921769969028289310728131710768913307693459693979904820898131083542,4280515747167694451936309795285593315624319856220385445021284874917040376961496598317159217971465664206778000196130308242] (by decide +kernel)

private theorem chunk_44_15052207170_1681 : ∀ t : ℕ, 1681 ≤ t → t < 2193 → (15052207170*t+1).Prime → orderCertificate (15052207170*t+1) :=
  @compactChunks_sound 15052207170 32 1681 [40906926681151811590704601320599157285495143432227185278187680262372534477167121358171101444300863629751109025898,1014423634421551460459887709448930093228508068090457162431324019982503068133610375700553882387562947270401851534,5653945047140098906661984230049067812178290455833572501541221790164168996517993528611573443618574232482875399208994,1142658485593111819640850292987612888087112943999482411494102734616012911014866195681010749374868774332700813618618405,1559432354192796815381196379074562048841634715919932332748738910894065736354340648927257964219282624795546541127,3512654384551775336312925114626522459546398085606467606051918133516241408714771661401249220207679204970094982443565250,480089742749461719477856182043058906886846439240517675801749892397944799054233138588586673373213334536456652092726052434,1224099424293286366658055264025903473536252962726203239098122312381422427579209385961588142961339473798433885233205,153606276617786691190941214144237300225772076033142333226968142889104299642071752771770852396701269011951605158813735,127460105597316667512461549570045879664675541965083465367843260485502165320738286645309928027637863534121195698210,230993254417726474212186612348199483941616845294414338318101822913518911506726684973102049433295655921423799550154,19063822521445870938019424723235027055865055896148473907686350865964185367352067979173270292563776562679758421563250,401619575621227464093505346410439254455466937021347997436676447166750849599271709725905567120187812413597605167730,20884612194904746955547088093583280420876565734007474908528311053179767464249116642881560506183394304592990531747898,5091640335971788032609341751307765603937909726794361820560929939248382125064017921837637936132500191632963928278,3062977202777741351779835239344442725977277558403004345580281045416199294435857518781569418007456948095717212254] (by decide +kernel)

private theorem chunk_44_15052207170_2193 : ∀ t : ℕ, 2193 ≤ t → t < 2321 → (15052207170*t+1).Prime → orderCertificate (15052207170*t+1) :=
  @compactChunks_sound 15052207170 32 2193 [327339865191776334378065111517046328739060218707913164919291734725186401825802429049136872396827646272247366157706,2495543926606460581746881182078412640186933516285218759512549592612198564018988155158278744438081690852193375,446069651126197825321834035588572132330866811579423392359504644593997586293619276116974879883731495727123294293773462,358331235008629392128163086188399524512267791205807927068735934833841514811580648911414298346218910493290767843362] (by decide +kernel)

private theorem chunk_44_15052207170_2321 : ∀ t : ℕ, 2321 ≤ t → t < 2338 → (15052207170*t+1).Prime → orderCertificate (15052207170*t+1) :=
  @compactChunk_sound 15052207170 17 2321 254487179176752203041108308445445956170637826396070652987 (by decide +kernel)

private theorem band_44_15052207170_1169_2193 : ∀ t : ℕ, 1169 ≤ t → t < 2193 → (15052207170*t+1).Prime → orderCertificate (15052207170*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 1681
  · exact chunk_44_15052207170_1169 t h₁ h hp
  · exact chunk_44_15052207170_1681 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_15052207170_2193_2338 : ∀ t : ℕ, 2193 ≤ t → t < 2338 → (15052207170*t+1).Prime → orderCertificate (15052207170*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2321
  · exact chunk_44_15052207170_2193 t h₁ h hp
  · exact chunk_44_15052207170_2321 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_15052207170_1169_2338 : ∀ t : ℕ, 1169 ≤ t → t < 2338 → (15052207170*t+1).Prime → orderCertificate (15052207170*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2193
  · exact band_44_15052207170_1169_2193 t h₁ h hp
  · exact band_44_15052207170_2193_2338 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_44_15052207170 : ∀ t : ℕ, 1169 ≤ t → t < 2338 → (15052207170*t+1).Prime → orderCertificate (15052207170*t+1) := band_44_15052207170_1169_2338

private theorem chunk_44_15427730010_1141 : ∀ t : ℕ, 1141 ≤ t → t < 1653 → (15427730010*t+1).Prime → orderCertificate (15427730010*t+1) :=
  @compactChunks_sound 15427730010 32 1141 [53873712334588031047842260077144271714651496503581278131386134833559700530422017967530673999039223492010574042,11389651723162663723580258959253050633115432844439693889306825704841230054522376085940675870107138934189636110516250,507435507435938590858939588573207778465849662292009594005508075671408659219948372217829392329690868775787792695430,18487727251340726310212869496634198742545909568049505385863533218047352547786985845525396542324983109169897811229703,69951714776646823500763787710246589758327247875887355777518005026617315815914705298080660299728581093765127,2010352454493986628921648028921689986379681543199660780064924668545122343981793494344286713969091022793698481062,32349047118358057503687688308289951465710193539994688499300621598109428684221655787502458638704287049577097545503474838,37332432934128482029902207905101659690773474113105333999296939069429579315623619138262108519511339911866153485042,6781300746290595308407971384526833371828113686287142572589224139707740276460732949303078627781656979612066003252965423,244248868446840565654677248819958655090226714872859016134754000075955884439231323256100007737539803160105713962,18243479105793356819356853637885118165582035517192581994016608877542770633916712530869656670060250936332934710822,28199178081234532537327078717788384011085090408816132523836778794138175930734132445901644725519358353503435783,8746648959983917226944658480789825679568554006738824692382277565070772394982619728484200559086935872894482721543002,66617143107206969519064809754350932419384357765372369580643292372841639104620825541622971211087453669364337679008142,19391755150163287201335549306940934628952547525382146255803460975472839138663586642995374398383467790362,271754564749149107332442772422562726419277100284020368302227262881895689594804928665752289634045985281260604954590] (by decide +kernel)

private theorem chunk_44_15427730010_1653 : ∀ t : ℕ, 1653 ≤ t → t < 2165 → (15427730010*t+1).Prime → orderCertificate (15427730010*t+1) :=
  @compactChunks_sound 15427730010 32 1653 [18161866602558945961627968655773447415653712575558681683756196470767448331491932073117038947395014830927945888958134,63446027241512040803791171051098280396768397472469213881900074097151908303068525157740377701144475796217048072938,29859332880336939354830387178785296551499989218761543402471384749025580011173315743228684984556494591127817207939154,13068646980648447063311109170836104203683114061201745039235559459893625732960108227829716932967547148460622030,10421658212108175480300594512141716228102741690976829773053101086139857763995378035367448168473826613649383918,807898747309232001773767914788036241184444899625281138858084639393717922927395121749604700615588470134054859986,1908192985461868960320761708048843998065798645129504812162998256757942447298986054591496601561529723385812886,11568150440879505951262390565521678619568582359127314042726411342765439780726236449936332587782563889093488184131810,5876942527757163748731637434004984219071972689717618020958850509734613856350625772641825759789925953281454802705842298,14976950531461088607396770100650644207229822836012218477891818771713453793914487693829808496381643710434552879450685634,25549746599149061636483515802818262951243891447665442899258777044259751692824214258956407030143245797952584385822934,310448406934709281446121207326350992939782303091375018620951753520486433069722690344784369101806773340403867899872149530,175558290375895481024049522610954925664627508276188913185175050623751742320896844601824240009669328269494529818742,34523745114591781186720346425931803050589346675684646927134097282225123014076863128252012367570314457956535004872709,56571735715911510438275609583426335328143549809525793721101904236848890413447437019028321953682080608800724746326,413587743000442715645813970308585933872487953718930764449520609613514573182173797862313659068540389852298442965906] (by decide +kernel)

private theorem chunk_44_15427730010_2165 : ∀ t : ℕ, 2165 ≤ t → t < 2261 → (15427730010*t+1).Prime → orderCertificate (15427730010*t+1) :=
  @compactChunks_sound 15427730010 32 2165 [14331915606633733353750973359950467837000472377841841006847487716475061170031546665128929451435521550158804706918474,430539022767355891694906962939863197279815613633338899590406538854031119242553214955139850988881819921402594067634,6377276300001690493526196811054358288618131128559145895238548232864022464558087375711293626049679546962110919265485386] (by decide +kernel)

private theorem chunk_44_15427730010_2261 : ∀ t : ℕ, 2261 ≤ t → t < 2281 → (15427730010*t+1).Prime → orderCertificate (15427730010*t+1) :=
  @compactChunk_sound 15427730010 20 2261 702376922275306498937778468802527685820960182764755706035994901474759798558 (by decide +kernel)

private theorem band_44_15427730010_1141_2165 : ∀ t : ℕ, 1141 ≤ t → t < 2165 → (15427730010*t+1).Prime → orderCertificate (15427730010*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 1653
  · exact chunk_44_15427730010_1141 t h₁ h hp
  · exact chunk_44_15427730010_1653 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_15427730010_2165_2281 : ∀ t : ℕ, 2165 ≤ t → t < 2281 → (15427730010*t+1).Prime → orderCertificate (15427730010*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2261
  · exact chunk_44_15427730010_2165 t h₁ h hp
  · exact chunk_44_15427730010_2261 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_15427730010_1141_2281 : ∀ t : ℕ, 1141 ≤ t → t < 2281 → (15427730010*t+1).Prime → orderCertificate (15427730010*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2165
  · exact band_44_15427730010_1141_2165 t h₁ h hp
  · exact band_44_15427730010_2165_2281 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_44_15427730010 : ∀ t : ℕ, 1141 ≤ t → t < 2281 → (15427730010*t+1).Prime → orderCertificate (15427730010*t+1) := band_44_15427730010_1141_2281

private theorem chunk_44_16981094130_1036 : ∀ t : ℕ, 1036 ≤ t → t < 1548 → (16981094130*t+1).Prime → orderCertificate (16981094130*t+1) :=
  @compactChunks_sound 16981094130 32 1036 [5848736262633752968136796336444321651467328249525235560548909453075027909046766663620984129197624429768252367831242,84956574094826775475263051708090623407836225201944686914933702895837646324161396429656305847568475985337666993590894738,112185332403210113607860697034098974021439323786134102919685536066734905372348904723540849516937658880900322351400981,674116268839760649471537084594000729396138237861827506288197742122148685997019698326835610026146249386616474838146,875621222519021516881253082635198129091741779480716224486881996316477583262987292223671709717316575508772577944679,29588781144734771412080839294945760459384659559107302043670532191756176983109187551377494092696326502628789426607694,85060379527255540638364806423058781963455802237290470531801650699643597206365563638428228312724944101747520274694478,546050294500883838805987307678537622951916621540523492031847169647165196345608083601796108313794330335797292565226,3626149821434491837644299749538087999156525484373321867824627257099499822360322764072141968244161942002745789519,27396708869532856894944392460679986219971335750230862445983519501110913530800712529805234657529616652043970737602682,12183071290939424731551866398623908241724446275923270045328311523883812894479831078007714985010037272031051861,7080068047456666053307507946081882265489644407597679499042326086392846853637993043899191290141233392296971049369706,770322005505446087807797677363190223920388524618757261387709827759659559297866715343936120830305662310637634674,34200661429559034481198577545178681526069447538668447760762626804195114574728157959004140610673749787535260725,1535675281141210374066713099271228770613402079783009998780585729221088594852285993451793014883582592605168622303421923366,100263909323561393801499156638429240130997538957080741542292030355887566326239231920275979922891994450655978554] (by decide +kernel)

private theorem chunk_44_16981094130_1548 : ∀ t : ℕ, 1548 ≤ t → t < 2060 → (16981094130*t+1).Prime → orderCertificate (16981094130*t+1) :=
  @compactChunks_sound 16981094130 32 1548 [1853587909834559868491987677587479552744543437061911704780328167192591619158587311665627052024689487537087817581595494,217680542082247921700700872188697586990460168609198881865089644313703721665266954022237774388447366297981813214,14829690114754826139506271433515569587158760815740854321015825032010703300903320690332031024465857061675083402,2788894419844714707156158872587220668908649882022277046407817812136319826275489596849535928505032611631815506,127461941685948655537704325900430510971846940009692831137362024306351945495567179784208871910381829609190583217183,66605140958032842689411523462248085196292290654178950024749177805953192747109021682341146312404950325457900663734658,187465091494334094805629696368537261877802062899873172853992926876183520323407294651529839399250767875168868746919982,31132280823570464332690983626030972775147798414917088908003352346849751292654229367745635364718414574382847392791,23925777612316584284334714663590733475517399102014690084986120558039849781787217510980912409100743246467833390,101074659267353993880391649307010373722025845892517308388378009549437931120927130978925492850269387887526015917891398,1625640584293012335050387150024475105197711560286027497205036482358810903637447778051005026387860434540013090213408922,6620714529011788628851812622752398648881306172601706463147961907922217839583654888777592901666311188041496539431046,119745178964729374285486671809975423606647986857533346405181600186290216383302122743126218605863149861896184668365402,903184125248266399884079313408793325940835117621926627635302846647331209776786919365011589872286477575212077495636600978,7018983862470715608300290557849624791529070470886228329393560501464865436344141376010272859746875338914178484367469012058386,73570933724637149106316422164238975864883002486373082116480867610497624078219383141413517709921408907679429646352730] (by decide +kernel)

private theorem chunk_44_16981094130_2060 : ∀ t : ℕ, 2060 ≤ t → t < 2072 → (16981094130*t+1).Prime → orderCertificate (16981094130*t+1) :=
  @compactChunk_sound 16981094130 12 2060 27633650455308895127961840487609414329566386 (by decide +kernel)

private theorem band_44_16981094130_1548_2072 : ∀ t : ℕ, 1548 ≤ t → t < 2072 → (16981094130*t+1).Prime → orderCertificate (16981094130*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 2060
  · exact chunk_44_16981094130_1548 t h₁ h hp
  · exact chunk_44_16981094130_2060 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_16981094130_1036_2072 : ∀ t : ℕ, 1036 ≤ t → t < 2072 → (16981094130*t+1).Prime → orderCertificate (16981094130*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 1548
  · exact chunk_44_16981094130_1036 t h₁ h hp
  · exact band_44_16981094130_1548_2072 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_44_16981094130 : ∀ t : ℕ, 1036 ≤ t → t < 2072 → (16981094130*t+1).Prime → orderCertificate (16981094130*t+1) := band_44_16981094130_1036_2072

private theorem chunk_44_18232771830_965 : ∀ t : ℕ, 965 ≤ t → t < 1477 → (18232771830*t+1).Prime → orderCertificate (18232771830*t+1) :=
  @compactChunks_sound 18232771830 32 965 [83817633631689915876463430002753697525433056282160254301326851835623885470698229868101598782444513920665327741,15425482060148160156701237127832474029892882207557111075871024751538689064072521051740741185617475705480879824911,574773003152927759157988154606767813949767405978722179176717318674934973075742281551779699358163345983086826356758,12490437108584423725551831947130576237282802493168693326217961019421646645673296374630949097545994914949793240980652150,675779045287442295466513115281991076271687708469175182755985733855879586288219827012949390969100346567261827460127,60009663133011809756290718355204924793121161406776270881150707017863071995128763702365835578620828650598361054878735,26226654339776300623704361220660337994374157327422843087089630525243143522691675132479381304497376391935664862746687517,273512546800911762557470704453718239176745932654393634323837897113278264055538907745559372555838010769168529602117718,12620955160507135243610635939824946806715381196823672878787190001508347875310314152791879524019569416949720789553818,1252995392032694886123179113268982352016193901653384255311880802222842937005797574262800084524277393390764477705303,206673735897460589839528106535039758428218430852278259054479247315806466328071459068749624061065046413962906106,40325769656511155666804405986773102102176033735092545667324619557939108837559033197032737898227820095079360733179979,807368651569038624194912532075652800163331167460460178843519090054522480651537074063796676178276887085981330544554673614,2335221715908334400582706686353372854637942453989422448789410061575175445474698299075486750495630475962752457244694,3460912173654187131877774674086882484901581467642721031062988612715223632570444000741295442483733064674795746194631458,7685129360725468852546388094414945479984975673439200344565537070523206305304079442991653795023119523990671982734] (by decide +kernel)

private theorem chunk_44_18232771830_1477 : ∀ t : ℕ, 1477 ≤ t → t < 1925 → (18232771830*t+1).Prime → orderCertificate (18232771830*t+1) :=
  @compactChunks_sound 18232771830 32 1477 [13656183262207802387571091001656370575010156997246300216944235408506273309318034643706873269746869645192681459131364965092506,194782250758458142991874783379888027741280053332507554969228504279481808961481807481534103364117294540555086961,269490564554962498115150093417008447064400235495840750389802245782454321215456150564244394475788199481254043752505,1371548871435442026756731398980518105289526677386613158108952062903201237046235006617161106463790229866219086250,982280021645433716641600579779901592512661552556132480510880752268324958511777546413127565584954984391488373477423151,206672229109188568673282357920057424876884630238464370627937870986277197479255346609368533947876674567350012953,646920148870056500631128206776242622608044993700320797880971548296287002240195570730970994442492277348198011371654,1715526410736098433406784693917125709411066313725854424808993827799011626002390470371089776423681737081610720721764426,586994733424339309490470274229419893595429463800373328610038754727929548056973609992637896596476861235458260074518,40693618062575821578429864445793333069125181415491782412034048604741983678589699398733925510757043742963981481307794,14801003854968867036587835921350343333217314526461183599516927486961278097326207577527904276770818140141361007952038,23682643468123216528314368082533267818235169303643453709039839063573825297635765005721630399382430956491040107463181006,9849201283018024406593314053690997259312169126773116435361809309326816759347379723027883149166588338737546555524332388458,1457879496460504682038205885101221711945743132968077187492849946367530178796672675624914612128155781590077973513372534] (by decide +kernel)

private theorem chunk_44_18232771830_1925 : ∀ t : ℕ, 1925 ≤ t → t < 1930 → (18232771830*t+1).Prime → orderCertificate (18232771830*t+1) :=
  @compactChunk_sound 18232771830 5 1925 129302915532348981370 (by decide +kernel)

private theorem band_44_18232771830_1477_1930 : ∀ t : ℕ, 1477 ≤ t → t < 1930 → (18232771830*t+1).Prime → orderCertificate (18232771830*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 1925
  · exact chunk_44_18232771830_1477 t h₁ h hp
  · exact chunk_44_18232771830_1925 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_18232771830_965_1930 : ∀ t : ℕ, 965 ≤ t → t < 1930 → (18232771830*t+1).Prime → orderCertificate (18232771830*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 1477
  · exact chunk_44_18232771830_965 t h₁ h hp
  · exact band_44_18232771830_1477_1930 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_44_18232771830 : ∀ t : ℕ, 965 ≤ t → t < 1930 → (18232771830*t+1).Prime → orderCertificate (18232771830*t+1) := band_44_18232771830_965_1930

private theorem chunk_44_18413742270_956 : ∀ t : ℕ, 956 ≤ t → t < 1468 → (18413742270*t+1).Prime → orderCertificate (18413742270*t+1) :=
  @compactChunks_sound 18413742270 32 956 [15023115374144953191339815329754849851660233603633644224933544600298018673004330455421340260009291515166862,42180888382840489691709719951923114759683444781370102646645851415981462346058491997701407283314212086516671064310374,350158727193762618522193097005788097081118468711121347717378815290999348266131367464939514612883306389303692623990,16314893910853315164293462663231326969103859700876597013340666057681309273195887323992522421403713832329358269828330,98601227312128223850357038736493910548694280099751646648133443741449464730844328783122924145419276619057136140766,2611671987047134799312737143207964297596774033265255781642770088972919421209852473530991018688242720098534555674,3833854609712881876065592140164614537970130020871579191287842406543181762234198481122180812994962353333239577924507533398,80958820528294695842257159386570442575613513947791600740056831814045658793089162045561664333721637067918912477256799,25549738718651367791598640510341461879331644709283638676838861548369721106835569683256834331710143727477885990076670,491437232534249716106493505723113509439891025430452464422611303420476316899176535109793822990069481851695845605510,67085924238825889251279937907974474892935121893843745746893964608580190914072458028599987600181781870554981521653029970,36842882531938785040847357087184117296214926322348607569577476768854026316310971740941359798355076122383780102,2632351428896442997146162402933434222429259797136915248627102676113541114394395253372469013931520294616715800647,31263800761189034109079834495805276991240661244093185876802053819329829771968225011847509151332831380835230121202,135136790554779729731136203529358205988662280791505840810144374999603424911315383410190920686471732580534761154484263,2386119608742492384702974722500177660791804250852216005275433417791305929633996571021794749016142945175124050554] (by decide +kernel)

private theorem chunk_44_18413742270_1468 : ∀ t : ℕ, 1468 ≤ t → t < 1884 → (18413742270*t+1).Prime → orderCertificate (18413742270*t+1) :=
  @compactChunks_sound 18413742270 32 1468 [175558284568796717083602559118610876653773438220773150193770541776793123316163641214547036002046475146151270113389,686205638965563128329055458320090166361303344963055124360340882885278393351918278979568162099590956272248638328138655002,73570934045726954932148661411811820957051173738570072830982534081039298119642959656723792754241746662513895029080090,50569194801262283199148855934914664114160410426514165036010215301471435891484275417197877157472573859756470360469366,66370020354863967416042678947958427019942365605640061463067062507691627363004440742228676090672579421094020438346839,3628524789941042380418952264020814802166867037507878704862141836651420554469768636328622405773396851385231408669659514,481272740236001828620412755551968019823125702528278467709257213106981563256496846320744276451820935140020155624473,7101903789309244198231504835241270761555967056717570803606067202467355122813692520521252487054192601960350254312211402,11855442999557556136914672911537620133697876196214689305385505518158122169409510831218922727055280296598194618954,49297052587358761473531201057840454372480163932672037112737893923640138986881266037004658455742020853988843742834702,1917225278873857621133978727571027303832314664751397715023063554522690661609619672886572516007810898373641390,55717640521992835021505558191358988628129313987925897280305460415978379679325914349828054093767587718883963100463166,74552139653687569097143594125541771295010367204680243850822140719122983968889748295041630028270911725636178411602] (by decide +kernel)

private theorem chunk_44_18413742270_1884 : ∀ t : ℕ, 1884 ≤ t → t < 1911 → (18413742270*t+1).Prime → orderCertificate (18413742270*t+1) :=
  @compactChunk_sound 18413742270 27 1884 803674359879617085954034174483187711792432871872530351363699904685907079347025520313237682 (by decide +kernel)

private theorem band_44_18413742270_1468_1911 : ∀ t : ℕ, 1468 ≤ t → t < 1911 → (18413742270*t+1).Prime → orderCertificate (18413742270*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 1884
  · exact chunk_44_18413742270_1468 t h₁ h hp
  · exact chunk_44_18413742270_1884 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_18413742270_956_1911 : ∀ t : ℕ, 956 ≤ t → t < 1911 → (18413742270*t+1).Prime → orderCertificate (18413742270*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 1468
  · exact chunk_44_18413742270_956 t h₁ h hp
  · exact band_44_18413742270_1468_1911 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_44_18413742270 : ∀ t : ℕ, 956 ≤ t → t < 1911 → (18413742270*t+1).Prime → orderCertificate (18413742270*t+1) := band_44_18413742270_956_1911

private theorem chunk_44_18978869910_927 : ∀ t : ℕ, 927 ≤ t → t < 1439 → (18978869910*t+1).Prime → orderCertificate (18978869910*t+1) :=
  @compactChunks_sound 18978869910 32 927 [1508032985251267294021604798679058559339210759718716053675620148076682575182002805278437349856801104765779805961487124986,1090903819231098633867091895645158184277122478053425945025868514035064782003054727681778208729501614287759260959622824270,36998301047550773235226693478606259158528677529736101373068857527018443070079091732380648090361528011424765891375193,247705483899532488043312266668569182938144015421540953574488103441103180483979899210950899187335811886981234820838,319401902404574370833525031627569272457551829646919028825631691850603209876296876348231216736338132361436725390,12620955307023564356659450754780092365704981146307486784397608827544731180961570553541478946685149518325643296637274,61257806788263952546368450053527591784300281574619848888871565353426839757422087876987369331683008886037783062249506,2500488252911331594679029529594597303656509941042565289266714115315950882988800646141369681581297072361647028289142830,5949705053453844060688510166438873662139684729432938572767421392146693168438078164507968847328297004903163421335224522,16754991283189969314538468085082343313396436651030681591898386478554366532667466004530599196642791712214102789068510,5413658619055872515630174153247752243859803079010203179149685426336168909782964522890215182418983897479881464742870,886134475640444778569392895580370316930928195844835127734405312794485686984725213481872890659547088444109924421,654914584652188870113907000280325730286337782568323435656486839907497500155209848004608067961185486385685752473950,385236318472036484533237942289606088624365549623312180196175293964878188912333475464417678176733944010650,8786647645419935924868605217488427218514820101309251071257008975628171634203876491086247733981031545955123270555320982,39366183668327704680225285482165355744743917034071063300656727173465654610497651953068745631794324604656287910] (by decide +kernel)

private theorem chunk_44_18978869910_1439 : ∀ t : ℕ, 1439 ≤ t → t < 1823 → (18978869910*t+1).Prime → orderCertificate (18978869910*t+1) :=
  @compactChunks_sound 18978869910 32 1439 [9783875694954947768278266157794818019767072520790119231327135377412616399049810481501583574226081893433388222258350406,1257766700692890523904250867024743434716464526810780581329999859205950429452409960357356930162135396325957625966794,113426264760880991833930984839616221730504166681730353879965756936004312086062215858790370240089423278953488509312007,55323929106951495032901346586587264526706015810314536728373535682715069261949932496560789591118061342600753840694,30971405347632834577025256955274608291280657760790029077127933400551803784803138574022669953308665113397494630,5233079713987184500730483117342639643408722173377335344694019321755621073622103575928932776886719154083574509996286,86327765838116329182983666236713852089567496445775924965227616684061471213644560472888491383720495994365130905223254,262134930388541415438197379962704596911823769111855193631553602370768164653503293665463670970961008236056622923810,759412105346639794250321800902182348633067118893533552283584428705912917204444998178286941194762933645194842771292714,18786849050485905757532024310359583171163555756808131050261297363777843418392255923074952912625560818553629712580726,242896035506446488131155390424076377969048439699676527895555013633849961703126078297929821752703327380293722606617,4835841931283710109459096510111653363089920590672731737225508388685022303113845564645519320050235396233101838] (by decide +kernel)

private theorem chunk_44_18978869910_1823 : ∀ t : ℕ, 1823 ≤ t → t < 1854 → (18978869910*t+1).Prime → orderCertificate (18978869910*t+1) :=
  @compactChunk_sound 18978869910 31 1823 3124763789301028187966168103150857183108179788738256754935092755135834450963601218009820166950616613815440246942204010 (by decide +kernel)

private theorem band_44_18978869910_1439_1854 : ∀ t : ℕ, 1439 ≤ t → t < 1854 → (18978869910*t+1).Prime → orderCertificate (18978869910*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 1823
  · exact chunk_44_18978869910_1439 t h₁ h hp
  · exact chunk_44_18978869910_1823 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_18978869910_927_1854 : ∀ t : ℕ, 927 ≤ t → t < 1854 → (18978869910*t+1).Prime → orderCertificate (18978869910*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 1439
  · exact chunk_44_18978869910_927 t h₁ h hp
  · exact band_44_18978869910_1439_1854 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_44_18978869910 : ∀ t : ℕ, 927 ≤ t → t < 1854 → (18978869910*t+1).Prime → orderCertificate (18978869910*t+1) := band_44_18978869910_927_1854

private theorem chunk_44_19683655530_894 : ∀ t : ℕ, 894 ≤ t → t < 1406 → (19683655530*t+1).Prime → orderCertificate (19683655530*t+1) :=
  @compactChunks_sound 19683655530 32 894 [245057012304134732075679027772354080231863076482591382269915104199154088747240373825696207678737969675610619998,49985760316531252444146269134034190336304304724919969500994922934280862478858161687032975834200567566002558484901903,14467924751135259353267461155986434416898128359545650615224752450023640872793816444884656088293533555603007794333106,10278451537370154615358686946569491492602817335959645930706850539836257369932039650230844771336091733458985943354,3211933339135561324356925747048185269993457658670435564215171584476141381825059452048001059126615987417393807281777583126,69742322222339804596035999800625544905754093383437285755714328356477804657457119780569408253673931327438980120602,404343879407523749712609421541540323055817598766823930693347294216712088138597878307573864375626819206525913946151,3506778576725951852272004214010335187862455557279738379518020097395812905666254674133604757154269490972623890432457753,32585645164806064794653015145490789370757165199568357697028964104419445967600329754517166728087041516776816531553153031,2876038624223079694235039626187529890909696425043455478966150126487423327091403123134148558352666298266481771231051898,242977924453488928065821183525552941859763248531342200478432068957925332157493715903280360104438363585380494606418,213659227318502086118621410422241292538040996263336201116573558878817391263943603101313213284597917484505516989260825,791547174501074750145476817374079673430338917405090765339731401960780489396039071912564923637911820271118607528797179014,1908355563856112394452783356522832419785504450307157023446489568408485059117633066278469074875580720609015474,759412741893737843331561008828141614487232289299472247903078707649772029206274345596320420875220303634644218125746382,13237886141849070008294842986927257917075735773543694875372343411092535002318135956983700913687319992896225470840890] (by decide +kernel)

private theorem chunk_44_19683655530_1406 : ∀ t : ℕ, 1406 ≤ t → t < 1758 → (19683655530*t+1).Prime → orderCertificate (19683655530*t+1) :=
  @compactChunks_sound 19683655530 32 1406 [2639945290671995540872036444807992710404416996973475090359999110648882706904376135181188677108780963056935820154896530,297563974618788859584564708298624473557976530358869535388355076072644130268261077541139222048340588255097615403326641110,12963892530310683319311576981805794296884442914709756974437117263861268317983605827334982537931993642976255491109290010,2408139803136186627239446033703940639707825937060733854170469188912311577349928076902083687327355512093611759790761958,46538497569883302043208550925111843788641644057424928564351012128199940305706723200129217953269792581664921616449632594394,965657016126347887197643145892631446738807776362002407956835679805676486078284597271406738063512620279799004820145422,159398154033452632245721247468926978176019648286010792429011275543814539132507912129546905410061089724436126,51423846038341979202361292672801454491635996618230617843639991962639440845392336558334457508896744766061820407486130,280431466466710065116782252653142842649658851287301577912636578952829284751227895663318841308751469197933094490865750,553746810350355870013029161024330700654274578701543761774819138407302440542818413205493319479928981900978128620094926,512226141028171661738714749921209091405260733867809038661221621385548002085748311610365976689832461293850756193977998] (by decide +kernel)

private theorem chunk_44_19683655530_1758 : ∀ t : ℕ, 1758 ≤ t → t < 1788 → (19683655530*t+1).Prime → orderCertificate (19683655530*t+1) :=
  @compactChunk_sound 19683655530 30 1758 70274535192154343884368812492559469868754217516251860955674739793169347170904958988973835790488368658529 (by decide +kernel)

private theorem band_44_19683655530_1406_1788 : ∀ t : ℕ, 1406 ≤ t → t < 1788 → (19683655530*t+1).Prime → orderCertificate (19683655530*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 1758
  · exact chunk_44_19683655530_1406 t h₁ h hp
  · exact chunk_44_19683655530_1758 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_44_19683655530_894_1788 : ∀ t : ℕ, 894 ≤ t → t < 1788 → (19683655530*t+1).Prime → orderCertificate (19683655530*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 1406
  · exact chunk_44_19683655530_894 t h₁ h hp
  · exact band_44_19683655530_1406_1788 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_44_19683655530 : ∀ t : ℕ, 894 ≤ t → t < 1788 → (19683655530*t+1).Prime → orderCertificate (19683655530*t+1) := band_44_19683655530_894_1788

private theorem cases_44_0_9 : rangeCases 44 [6469693230,6915878970,8254436190,9146807670,8720021310,10407767370,11125544430,10555815270,12598876290] :=
  ⟨leaf_44_6469693230, leaf_44_6915878970, leaf_44_8254436190, leaf_44_9146807670, leaf_44_8720021310, leaf_44_10407767370, leaf_44_11125544430, leaf_44_10555815270, leaf_44_12598876290, True.intro⟩

private theorem cases_44_9_10 : rangeCases 44 [13467764310,16981094130,11797675890,14081097030,15052207170,18978869910,15427730010,18413742270,19683655530,18232771830] :=
  ⟨leaf_44_13467764310, leaf_44_16981094130, leaf_44_11797675890, leaf_44_14081097030, leaf_44_15052207170, leaf_44_18978869910, leaf_44_15427730010, leaf_44_18413742270, leaf_44_19683655530, leaf_44_18232771830, True.intro⟩

private theorem cases_44_0_19 : rangeCases 44 [6469693230,6915878970,8254436190,9146807670,8720021310,10407767370,11125544430,10555815270,12598876290,13467764310,16981094130,11797675890,14081097030,15052207170,18978869910,15427730010,18413742270,19683655530,18232771830] :=
  range_append [6469693230,6915878970,8254436190,9146807670,8720021310,10407767370,11125544430,10555815270,12598876290] [13467764310,16981094130,11797675890,14081097030,15052207170,18978869910,15427730010,18413742270,19683655530,18232771830] cases_44_0_9 cases_44_9_10

theorem cases_44 : rangeCases 44 [6469693230,6915878970,8254436190,9146807670,8720021310,10407767370,11125544430,10555815270,12598876290,13467764310,16981094130,11797675890,14081097030,15052207170,18978869910,15427730010,18413742270,19683655530,18232771830] := cases_44_0_19

end PrimitiveRootSums.Witness

namespace PrimitiveRootSums.Witness
theorem complete_44 {N : ℕ} (even : 2 ∣ N) (lo : 2^44 ≤ N) (hi : N < 2^(44+1)) (hp : (N+1).Prime) :
    sieveWins N ∨ orderCertificate (N+1) :=
  finish_band (cover_44 even lo hi) cases_44 lo hi hp
end PrimitiveRootSums.Witness

namespace PrimitiveRootSums

set_option maxRecDepth 64000 in
private def tree_45 : CoverTree := (.split 5 (.split 7 (.split 11 (.split 13 (.split 17 (.split 19 (.split 23 (.split 29 (.split 31 (.split 37 (.residual 200560490130) (.split 41 (.residual 239378649510) (.split 43 (.residual 265257422430) (.prune [47, 53] [3, 5, 7, 11, 13, 17, 19, 23])))) (.split 37 (.split 41 (.residual 255887521890) (.prune [43, 47] [3, 5, 7, 11, 13, 17, 19, 23])) (.prune [41, 43, 47] [3, 5, 7, 11, 13, 17, 19, 23]))) (.split 31 (.split 37 (.residual 8720021310) (.prune [41, 43, 47] [3, 5, 7, 11, 13, 17, 19])) (.prune [37, 41, 43, 47] [3, 5, 7, 11, 13, 17, 19]))) (.split 29 (.split 31 (.split 37 (.residual 10555815270) (.prune [41, 43, 47] [3, 5, 7, 11, 13, 17, 23])) (.prune [37, 41, 43, 47] [3, 5, 7, 11, 13, 17, 23])) (.prune [31, 37, 41, 43, 47] [3, 5, 7, 11, 13, 17, 29]))) (.split 23 (.split 29 (.split 31 (.split 37 (.residual 11797675890) (.prune [41, 43, 47] [3, 5, 7, 11, 13, 19, 23])) (.prune [37, 41, 43, 47] [3, 5, 7, 11, 13, 19, 23])) (.prune [31, 37, 41, 43, 47] [3, 5, 7, 11, 13, 19, 29])) (.prune [29, 31, 37, 41, 43, 47] [3, 5, 7, 11, 13, 23, 29]))) (.prune [19, 23, 29, 31, 37, 41, 43] [3, 5, 7, 11, 17, 19, 23, 29])) (.prune [17, 19, 23, 29, 31, 37, 41, 43] [3, 5, 7, 13, 17, 19, 23, 29])) (.prune [13, 17, 19, 23, 29, 31, 37, 41, 43] [3, 5, 11, 13, 17, 19, 23, 29])) (.prune [11, 13, 17, 19, 23, 29, 31, 37, 41, 43] [3, 7, 11, 13, 17, 19, 23, 29])) (.prune [7, 11, 13, 17, 19, 23, 29, 31, 37, 41] [5, 7, 11, 13, 17, 19, 23]))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem check_45 : tree_45.checked 45 5931642 3 {2} = true := by decide +kernel

set_option maxRecDepth 64000 in
theorem cover_45 {N : ℕ} (even : 2 ∣ N) (lo : 2^45 ≤ N) (hi : N < 2^(45+1)) :
    sieveWins N ∨ ∃ d ∈ ([200560490130, 239378649510, 265257422430, 255887521890, 8720021310, 10555815270, 11797675890] : List ℕ), d ∣ N := by
  have hit := CoverTree.band_sound tree_45 even lo hi check_45
  have eq : tree_45.leaves = [200560490130, 239378649510, 265257422430, 255887521890, 8720021310, 10555815270, 11797675890] := by decide +kernel
  rwa [eq] at hit

end PrimitiveRootSums

namespace PrimitiveRootSums.Witness

private theorem chunk_45_8720021310_4035 : ∀ t : ℕ, 4035 ≤ t → t < 4547 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) :=
  @compactChunks_sound 8720021310 32 4035 [124134568290158781859554735223136664856176089326756514816863351901977611847273232441853331836991718037790513491015,1253003498091338571853034428845737859026861349743993067741168549031839847753138536732387368559679872375230771500582699150,1615483549861286894715229425129902285836063807611246644856456421694481672224417195897654155255962842674810023219036254,996062307921274956313633314150233343482070401168028146482854148904596475523892470650426167418757776735646331013,53915475568279712423552530738029833734466823799050126251333288645666899211407759678995177577513349634064782,111281806098783362240563993648326215368336855205385215756761469398565296723931089603652886303445694568988838,2105908938017370126507133923473409237166330547413528899359117766840164327738480157038689088957825808827304405029,108663345429354035076182557935516778804800450400948768657960900812511360646033303534661036279264896280985533813883758,2325096672936458148554997225725922380611775665294047169851005147237738340091461353223782409305402778903011367866859566,11682540923469935700185067668376980376882712184254585595251598103271589924927139029869634737823970722321148560936030646,2799462765105675537482387083138958412934049247583002756115735194063446687066073823217945574391985610567899415306,113337327836852132693801210955084259694672060028331982987526022598419643563758817788852345126823001817158833741496466,4230232494368987614648293463826865239168737848683608793055620795710072215834534346274240238478678918534059127734466,63397828001116909415202309577588973178009872073335153763302723743264763063812263497705680706330839377029123891533991818,2403522403226897195794220964644139706807618456134491724496780206542497664955087773988509093274989662686701504883073254,86499718273840588142329217090216492135579016348164344435984945298312527608599930881873004911420276779382654921343134] (by decide +kernel)

private theorem chunk_45_8720021310_4547 : ∀ t : ℕ, 4547 ≤ t → t < 5059 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) :=
  @compactChunks_sound 8720021310 32 4547 [19895811923605334421430505122056341181117793424118603773741118553620544492745785571991603794850176594737353298280834,1534412679973748816795772974970390234533544640999562753287501555668941826123177866399885171840210164292022999146033053958,827201108318392803259320865733499201870939637447401436982147286446247427866895701867772820309589398101668412423,24318511902776223328557500439739321158988659660788825616254190909096295961064943495566738273360310307176114208899286,432131846709291705428365585111835672386954433013789372096165036551216563184962024943348341939524271932746760310,4190314553503442335538657438369863295628487741524220762017555726770846172796943936080275815802974338715668709450,13239086173886478880971760417490469831206390324484109856706877225437804631414001514171887389393092856363371743675290,71723967399683519501168900207796682663755570776847462194656566320910001448287423095206359328505031274727173343318942,3400689681978094995782241612239013254253355440811341085629323575841561015383741119542627346132608025013516262582,4491130264212374716509282452250033222004527123506858383788383798004858144129416484168550795067286375865388686393,976471907222321205557565432607155042214446527957895718642289252555246172337524251386609239658398095050199276793542738002,11389643521611738302296210759723305736244371010959053907694959227491965050101610922994047900656315736744763691405634,32122631528014986029392814291336713405704897714641430760186304596665704874852375858382661189631414562800541894814,212994366251829803462265247816666974209003040705692004692039859823644557056309707221798037042409377447480980587,25549739113139036139497646396051658015975293528531629886145635501380257883296138642173301270549386935884823444586830,2574517256554594367799047949944631563536181595935353680294121154869819732928408351228659399765719920282815168558] (by decide +kernel)

private theorem chunk_45_8720021310_5059 : ∀ t : ℕ, 5059 ≤ t → t < 5571 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) :=
  @compactChunks_sound 8720021310 32 5059 [1445349512999883401902969095277535507973766140139970789950291917413821666830109948964347212418065577265622369174702,549736792180623196641942397125857361005175066591585375422318103333704320231382451607739514726749392634975750103293231310,23813279666942406664321952237667465267010850096994731009882791901145452157328311475425276046430040139474016423186006138,4752422700300820703455837045165121159173244399240464134777974533223669785152902227767879895967307397138627954834,6331670828094576311819162342122636687338585594219859526684662101728967234487622209552870040818239406322647874613,538840869719076982690688883460080439191760057197841712423159524547810784702104686101322445671857204488882789330967,257343902091740795773512696802667341243274881137614975614617090976797395432187633842119001972096881706320304036871,4877022949460286458396412167256711806895390406058978594938743992925437460304497615886356009539459453081846212418433192062,358085450274487028258074991303668929446689053096411692038206725198305707730278860977915975811609961535411264146053792562,298781587426121862528330923129860847722783862664947307430462057633728443897569704345310724853782193056495392908054,1371548899976314844697679040773084431930997632141730305201919202618963003675454092113085157442401609627545370826,7080211877244272179065126634727122133318086534857997928604917638218441957895282226665408323111555519154349672497690,187450944248656654724108730641531663291106032237360136057885775784283401054024194789544256674062368865800206426,5317100436236672229620151027359861377572224971342187649913897524222787468595039484422883493527924878961972857270,19188777932988583213708526137274544797884006805561960258822110694514481943067147618560109411530474938559155413792588302,17457591282109828210112272904778378453945675455640739562415330722374308358141330576079536636952628451603545834689396842] (by decide +kernel)

private theorem chunk_45_8720021310_5571 : ∀ t : ℕ, 5571 ≤ t → t < 6083 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) :=
  @compactChunks_sound 8720021310 32 5571 [8528604486673126051929379132664705238616238315744032690743745334316672854020947589712827026300255044313246435310798110898,2123086007587205430515313556114297726247167899065037521648819684686932974456104102405271040228134908184575869022,219148380120354199143226780566614628453528005415751793529344029460059693985950844005470488032989519184076482565,113030824097249558419989538577572172049926947662762776489228066499589207743753858359929273074547178756318279269433,674986225484301005155651855443362191812335400375135720385011916323676836990973703266713521467022667285491498423583565893,107219242890243084802623241078543052812070281943639360733186210641276020945172676644075563514467893965234069410227090,14696948338850521141947503907103654298732599826876381499375645832202624169343612073174287241807931059747694063592144942,5006829110901226908113080559770645758245883735412986371192445891139889701983887750910603735343397230193732667689670106,995782061535371701900257956225912195510696329391331354864431951723948409827040242989985089773071921190345444415,40325490913863359006487947658547066353360376807068034514601132694330153619533937226412954691849537759139863380099298,719201982171945068834917647042448516298200270046714154643202579642432017880602408774971574721683494072461742214535740129354,3985143304322938729837589573786368784979591294923081174678481550531759503711896186929487406610335549525856151990379,31090646482248239707093294037920509990110464739017086051657690879140073004398948191514366811042901946490915807363242,786084934046690538670934884908509913870095511820664070952190902113943681848148492033305167277707700886202537146843270,2333941598208006067602789273813667136872034595481476087769829294003557457752905655790998584906588049909754102218,115474659207105195363385026382346509858109648094860126332348264820645109556075168737562779505123472579027905403095619478] (by decide +kernel)

private theorem chunk_45_8720021310_6083 : ∀ t : ℕ, 6083 ≤ t → t < 6595 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) :=
  @compactChunks_sound 8720021310 32 6083 [5433587850249979948001748721047284243874718139249217363287182085468625076140078576108106930480856061501867039,103411031985889788431519965675508069945689502646705322124502989040170586455238938637635246565741402438302733538162,7080048231525496462805760278029118794094728917321027453116658877602353407676604848304081102511314660316573050340542,1109595904799620754945280850864796258326388870430689465489060087724883576774942940129016189699737856940840058962,35254024616952047379444851041025047772260207802445474870521010491942877019187167859010907403624732609933738202,356199234154818319908997291384777472225629184539763029245209937549591172979635664964037358339042581563497481549462,164582182658904213132236564939988019692409543544665336399858496944561695053609547409050711761011121940089784557635637434,1373202243644120338866740674852121010606042517638455629918803790843132251380930042977310605685715383071724069762542,53654142799197309457099367094545997456529239589174111994220447496540334074748462414908695703250248897763575793415356558,2332036713204606038570314367642686937851619336549701631324557945547111716986957694152982725935281437298568236057,784654014355237739073148933518545403571657030256548376601926792204881805455926606955218842049879494954699876747706454,146699387506253327797525463328355779064979863931158862116566290103075930583021423830441480403451466491688467343397,230993254313578323192175118253731481888022090991820701260642721647282437791097366034895310033709462917945096169495,6760235897080447287608901701229339995898629529523969893620607123288944235488950893333367905928245300664778148833919022,957037792335993054784453990753309496437998337495020283619159358054885592515394679139669652499146910886232993408370238,377570494771609707396635569661785579878303776109894474709903090832683818952561448423790796602373423659997139566710] (by decide +kernel)

private theorem chunk_45_8720021310_6595 : ∀ t : ℕ, 6595 ≤ t → t < 7107 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) :=
  @compactChunks_sound 8720021310 32 6595 [803871266117829390348097733641263299882380959486067337183150517449303796384941677362908883807775246610596678,20624547061323274134598034951554924737720468760047367704714124864363027810412495523674913777388530434769369956352394,935605382900176272859591117721261283233163911491721519471845106163304866720963914553923638220758330447547155376165,138902220517827735891671304711305467088523440004667149947691377665576493631276951153886402681967068913578717217150,98601634049773463122204361154805224508746551158604431754049788661649286810098117017720454358087877771320010735762,666159410353255544164501820247654789744180930478061095543875272218695023351332024516545443105756493560964562612255,13071082146403956399186174133573555658612124720519335897708456676928406860280752746332197495737346896204662414,2686283310126183196317655744137577944787772292197594583443751759605101464121060697897715222752026372903840515115029,29830726468525562804413702180708073217739939945160745537438870907496509618267550486407448410092451309843119163377189030,3376033613340114645624589937462055003042689054617437744101344643988236365529854506685111085527847392076942399,1935199249747228514163025909421122966642426956372319220955729730385039934883243759310893075247563312608659390282,20402963987616471168713007710393686202773443936566624463294379572220614722817090459660256061026104730311463750,86322956160373381668437704101197358192279556451217906895871503817588789677771832079895810856478529026628546711257710,5520139857919613051774349886825440122629040009145624764514060147971382943961788121530414807168643176059180628031047758,3589253214244379488639644572470779243481577542404130220426626164792549200942594508453313514212133175963464761502,29569689575352843730859854814008173024620428530360489141145071861239570397881107980990921322642986447434881930625098] (by decide +kernel)

private theorem chunk_45_8720021310_7107 : ∀ t : ℕ, 7107 ≤ t → t < 7619 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) :=
  @compactChunks_sound 8720021310 32 7107 [339534475715619383265447955213431905015764230746089977163451620933817882574971779029630518322782873470768110890909790,231087196080722004276429042869483709110683122411077026508401518940028169845547940074037958732724284172602224252015,6898844123427982042762675681165483525818903642504460176530070085405068025428134678779833377961646374131900439,237951566550319185747109108790246389059418455395099575973742999824436347314151006824953673483039871627170386104287798,834502940394030101403783111212957687611122722463060337516488921467866314611019366423692273215851999599946979344430,5431004825465280804117833418333458083736168479560668916231076329340934378075491981242057339597042636208211046,29859332926681640347627772623422989384718008391364509197466172200665334785245060213342462711398070381047691120549754,23917017807595165792783918840083374656562409289460558966803237214696495796444929305367889455937246143861851239848345926,6818895017442067477927993392960087315501437063546354346411880138410389680270479333225603678633878392816633169655635314,32937703088662249014078696503771118697808799077421160739513372828195256710174170926499098414474080790126629694220034,8684294515013482494246008113044345938478559183046228916884790449444437831269463111950684551176135715983240500335381535,14499188055497317596159208018204751129941396834454412001400482928242237277071459432164402213767590493806769725330274,807898658833018392542455644574226566533966739705563222259406453950423300961315733785626067345910504748226707538,2088306553281866584332057222958970706861457188634709573874674986283315375899508421970373598805952693391915743988154562,74934551337618693759418052473569307956812791173513003910520108589134251214532844818129127348811861239648395886333458,170774308416451888197630532813105803119351111781040466802160506328800747259570798082390998803573867038172512268302] (by decide +kernel)

private theorem chunk_45_8720021310_7619 : ∀ t : ℕ, 7619 ≤ t → t < 8067 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) :=
  @compactChunks_sound 8720021310 32 7619 [3382062045209672113383628289915103604160873051885928078543570682120295542186989084700589033087077277256243982,3270383639296267482953246675555118315071826809829717304719439556052727722632188853006715658399969691876745299286295142,142321307279920239985703788319245645869332386621685972342434131054115079766166533782619965109259538149074251602098873568674,83712700491823496984943609940232398698235829408830924101480201998375061237878572894429212480753480153182822,9424663808101223903350597094940731573945926045262002326282845488561721380350845891012067957167251709215575411524038,7762195256504991525330509223925747000242474046795902681222141071559144482180641492095472407736734238230969850456440918,171470619740804952402738559715065187467211988298371732792643462004011426346486371573624036622498231212042605658374422,949292834317752208524045143795388186882831383408388892137911119263149672807925667068839757059004044958942655731143280610,4216954993602513945584555567847285713927741395049948635843297276089073854782295313352488948912844935361161867287,23055997350794237888677543604418342409580922670404102806688922634483299952384999991050830552506086590718850801600446,252726938437589670083862714544114173018743752515010091359277573891209321374445847723758909461139141886748530474751390,401622400208115756035814954380347157488453531490932975390477076583759318984343631526524715625891927342333128867886,1408846128261228984790635110570495598901652025166463269659101102475176781391609364507453369547068844316052374792721965077,12620955215570329737099622576376743756075105878082421744861408462183560432784829113677516254886557206645577610889522] (by decide +kernel)

private theorem chunk_45_8720021310_8067 : ∀ t : ℕ, 8067 ≤ t → t < 8070 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) :=
  @compactChunk_sound 8720021310 3 8067 6057178955990 (by decide +kernel)

private theorem band_45_8720021310_4035_5059 : ∀ t : ℕ, 4035 ≤ t → t < 5059 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 4547
  · exact chunk_45_8720021310_4035 t h₁ h hp
  · exact chunk_45_8720021310_4547 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_45_8720021310_5059_6083 : ∀ t : ℕ, 5059 ≤ t → t < 6083 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 5571
  · exact chunk_45_8720021310_5059 t h₁ h hp
  · exact chunk_45_8720021310_5571 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_45_8720021310_4035_6083 : ∀ t : ℕ, 4035 ≤ t → t < 6083 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 5059
  · exact band_45_8720021310_4035_5059 t h₁ h hp
  · exact band_45_8720021310_5059_6083 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_45_8720021310_6083_7107 : ∀ t : ℕ, 6083 ≤ t → t < 7107 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 6595
  · exact chunk_45_8720021310_6083 t h₁ h hp
  · exact chunk_45_8720021310_6595 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_45_8720021310_7619_8070 : ∀ t : ℕ, 7619 ≤ t → t < 8070 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 8067
  · exact chunk_45_8720021310_7619 t h₁ h hp
  · exact chunk_45_8720021310_8067 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_45_8720021310_7107_8070 : ∀ t : ℕ, 7107 ≤ t → t < 8070 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 7619
  · exact chunk_45_8720021310_7107 t h₁ h hp
  · exact band_45_8720021310_7619_8070 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_45_8720021310_6083_8070 : ∀ t : ℕ, 6083 ≤ t → t < 8070 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 7107
  · exact band_45_8720021310_6083_7107 t h₁ h hp
  · exact band_45_8720021310_7107_8070 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_45_8720021310_4035_8070 : ∀ t : ℕ, 4035 ≤ t → t < 8070 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 6083
  · exact band_45_8720021310_4035_6083 t h₁ h hp
  · exact band_45_8720021310_6083_8070 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_45_8720021310 : ∀ t : ℕ, 4035 ≤ t → t < 8070 → (8720021310*t+1).Prime → orderCertificate (8720021310*t+1) := band_45_8720021310_4035_8070

private theorem chunk_45_10555815270_3334 : ∀ t : ℕ, 3334 ≤ t → t < 3846 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) :=
  @compactChunks_sound 10555815270 32 3334 [3363113024166928475256337163429819535963317661999571314527927267666647944549566554031647745087127733774558691402,12309897917245300816465522234307180054698181316849375752305609840415890683872302966051953138642934192980502016570687526,184165419466633531226207071812425292400329101968337371636687562075270841893735329777191118947005801604951222373061214,13236611791559711652105201424225387410322752841756855407465079096868612607187558858016441961699973886343884107153526,8317171201862925045200301103469365963194860842999566303306211390500376466678606690014084342663115005660817798991973182,98601226022035241650972122093483910065297302739682516927379245298834982767514112511607818932019380785138483855562,45693284232478472302588278169295506505776426869970919930599189814157966206740957822279023812913640617425332343954,315043028494959252942442748476514033373243540159107108921234552553305272954066902991056244137363666658539403784231,2700711242690285139513680943778313484251073020401025273775553237276549605154489854745055363365520430332686522949653,189929984099275222990020136472692609349477366970208676126250818101878757240782736933037800090204055337739862990127946,411155367963236498185229621526350819385565589953344380132058016608177529283809186370794586183214419730177761285,7527086227153953773662819797080682363022748341201028389805727661920299051386198380819036483974953052102802365716941887,1056485992155080866227335443613279375971796976983411654110842654622224473760986521481524301192687303211355134161674305622,2546662478785121455178284758361556285480636471287615599705464390765984081899557936187536108450246713549756234035363986,146699374893097374946135536480026207599255843819088140979270807740380081834725412506506944858704165320066009661546,5668383685327389304480943004157394684203916345948629824777599747324950758696496433977545496385412853558343383384602] (by decide +kernel)

private theorem chunk_45_10555815270_3846 : ∀ t : ℕ, 3846 ≤ t → t < 4358 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) :=
  @compactChunks_sound 10555815270 32 3846 [550724178813609987612603391946141671263673836311684285587238236774933313983548979837983780383134852806677934189713,187195732269847539228701146773818040283867013182403817861006739147122432863174883394793931360466042687866544982629399,6818397610801447988739590951011136062153064748783633483425258251220332759267608260697908857709204983870434814570395018,539122041158387396825388502130175200434462508471015829233906464223441335732790047620231229056108801026267361051178,33304237909819832928660937510250327725729193239123746684652249841314820931297237781566182028089670186212803196552740902,2799462873186503748706985375841034165612034471878342586311637664405920827361022239177481331933031897185783973935,4942105338522820804978718621209324893186464580676583224422745199384541848363355547011437757336747461338432799766,267303213117633513029148478515494266110785989158737590055556739255288962336535750441099759861663898538841313520591638858,276386763944774818308582713159025341174970281610358042190040567732697615328602737029562545861622754089154538,748645192128890844173725656211966863647746623561729599288671732189008216883920586316068200140303552219729128533792406,336923737114730291925931041461824770111047648035388431618479419230877291439689704176662584068674038231803393258754,10011379941544000152014988609070421855227389634620509420408363973939540427828431451162745159688577248176214600847827416170,596633152039019639456533987680915956661530662054803371512902769224266742701189692366063728263589754612854444564533,11049348595702101556824805024173712033002468721484079564649418350380511993024413397977630910140044703118598047778472018,65683144435661149093694957354430638984292457163161243518981564337706490386410131880931714516780643555488493810911040426,13042064062162152240921880348427983592534510289072351521391268022307417124990707589785754367618163764976319029951087714] (by decide +kernel)

private theorem chunk_45_10555815270_4358 : ∀ t : ℕ, 4358 ≤ t → t < 4870 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) :=
  @compactChunks_sound 10555815270 32 4358 [297669883626203207952367721009064288616569472484623227581062835543866030760468787233511460530075282356242727743520962,72582516421173122185242382794065136590000488893843271416176459634299797256491792389833699050495199077455770255625118,17511178872507119295445106054639556365545604633376873885159396836037784857044976634944635955940119657312577126522,4264973241368071314299560719559924915088001711300072278715999577142796251797366633105371287483518976430028908581,102192919748041452491698077484929160992147320211624004760759445437228311245772582029805103187361418546052117,64446029835344516883950648423012107982371587603267295935514044576827871051656079061705266151424611546031980618,18914319664149935956421722016838348676463871299913177255542551620948897568625980726012423601613011305505736565448720663971830,21855800582695849197674082182963413213057401679985595625625799311756229317397510764532781706378763108068246140485670,4217223481954239499245226831849111151353388871246022653814789828233264240865133916297084083946336186292499460856480226,16214338112136792761224278254771472619434741887112190812844251029844329305080376303463636784017103315765736542154,5318601502245849807381434424114488455800457228525689838162037108081722545529263107590466873766285823480055202834,5440048951917670807043618700561662292826927555897234476363107650283090146904725397896672975139388989254928194,2788894463590079703277963919562433467478960909412467895902233458860381524661421541500967507888368413336141918,5525053977863743999258294029967444121662375311609506322527901688562248939293819934115221213031805713716290470754164767,98613931861024340436272159925064430314600630421148452260835308699264989607836448336578738021006701213415632864834,336456730403154805274395209719560975758330773234882038105776444553795503997906232963365150397051229842961296623928062] (by decide +kernel)

private theorem chunk_45_10555815270_4870 : ∀ t : ℕ, 4870 ≤ t → t < 5382 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) :=
  @compactChunks_sound 10555815270 32 4870 [968599817389213613820410705256736618521199969031889847272107389946795539237747118959743627086141539190416438965812855262,1515184447306847067915579579931253454267029983370074853534471310263395435567919217907968580174592393460661994835090080306,1108512104402599877566015339517525757314281193642270749458537042610703255549398557695416585197913478794036909658,298745334029946237325527605877720219418894820669281777093319993206352652725079816584360068770293116847628478921829,9933171473657919528988931191472090847191927220011693186536641153114384705045721659346418627002686157345739096585153854,10738563508212588730932648868835260759026804650671614647999100129975380901063948986860765857042506056068447340912012116885902,69461505983028755377841234069100394924067053122333018300820355835916852634292991110598981730841550440899353331831,34784584232847134401296912496957589532697533720275602681201392909918930727956890808952168349901124190709601110327382,461864384345380096335116173395682755792879300961677360452081194329509464913606007447495889977944096905488210927623,4879557535685101014361786827186475489842678940685730654405752195522743202141995748757861741917317340064113289917762,173220816135072329277292860065992407978715126997073449619333918085071239318596614130102272312459561065775142,375701054115648308563206698459294273077532086029985097122596809472125353589735456852186283497461892131057196598206,46530500430861652835502637957647016011670223645465322836150878377483057664636882712000611498989316893797047303,464241230977502712879066204786980500323164969709839596465961693522102426320381836658084360922291772080148493369558,4490414963407473713180773940618441150072799338704384043863674949775941577859514078061448981594575147356318072950,45693542967792933107115531183009335197602422326723864147461164548759993440430956443501059950680214019911194771614] (by decide +kernel)

private theorem chunk_45_10555815270_5382 : ∀ t : ℕ, 5382 ≤ t → t < 5894 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) :=
  @compactChunks_sound 10555815270 32 5382 [17361028000234637969387433510461916734499100451481984026269690046569965304404301261639135548456007422589732138303519,67829216541439230232022975209410253611494829273554714095181476153842756435161903657609457627604384834330996515577877,9375422707045636229825650746763288854560423446810265621931261547612138385333667725603522208444145172790239097909,1484701582102736708931190199424960391614055362389840960277265000148934612309374039617433800587367315380256112746,212733948575890298022591443431914464797012624093439488308751194908265089609760250488101179037061693046773757600765839338,62889536318967859435868944262822010065770067521316033489679918543074698740831985499059652142411349768008253254402442,10914355840286896961303832001999681435292281334570292051145775827875919763138872211933123912873412898590291357817897042,13609419278168242927987552114876736143362077578138091369350775930975150606614338107190801179147202762500029678616718,122064029086885069868039567639781233505961196650708139825748232344260009105110190411580706817794342992700392005590581694,67889660400589088692583453160288121556602434110104285556909886890136814027478376137281904305028648190716215853104234842,34523745096248174825736473549809326640269931228075290962884523189690116547166256545576548302730977128653190938493002,18777518986211998945516277176038178201054595598991517197344955654208021489711846399752058497870960348777933441077930,2088306371276120574621501598763826394474778179428726029283806053946815944462580820455979281511418890893030444702370002,293360250171905725573995744081777641493783404294129016410339438478124654728404352843752416133045198019220497158373414,30503315434785607446320177778411625229429991589429246195798707583513984351408402568885285140514482654767747177338,5398074890594685008434993886782374338272038763534809067709501637208807411405857727941032972741236205501931038386394050] (by decide +kernel)

private theorem chunk_45_10555815270_5894 : ∀ t : ℕ, 5894 ≤ t → t < 6406 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) :=
  @compactChunks_sound 10555815270 32 5894 [696914298230534431572427915030998902490039343871985181332556093687366305454399973023282947907830556104266351898,2611579364086415419681818111999863293757061649726922340966426153447642556017983843391880763832137185714753241306,5848736730507441920272507874445051683311774848214294747272170759646341069341629417473393917358773349913230234923087,999126829621402453940825713277732100516571292965757020950485210273638482676624821057320307158784188584897531466549269398,141682878456886205419082230383610778608175283724694805177487178776651510446249954333000533605827210529786584671303,68645700646723628526565041756370106642806906469397300144221667317073129169706808038380270204482090313393588771290458,52663718890979547329866653212510081620342016799602127724175792283659449825909626002445311849898636174641128800402,1615482275776193054552583000496800731181432840020527358933340924584470808069664791349711871150083935899822260899283122,8999615182508736755250048766550349937843427586606073895119453654650930923946131549762444467971990832702775401547,807898776419617573925807302338781751379129614898690209729545025093839895484302473285416849925887290868058172042,20624639672796641687817143869487796230427061421545824150783370190342912270876228772861170796884486551661371216363986,3580907436138321728701268266298990595840642890411496576760701779325414407046482594755397529370053113935892104347742,54253513235985637099693389761388899589020214127728892216804121056639466031556197158916507604352061720701628664957570,883676219043187046303081498742858502276073163921619983327428205388623995422008613566763703031546080003147036082,23365389899334878639868975654230799584425448085618408521001555349408544766335294607659355321327633114943974989749027478,48039231889819971687862799305096218768337019337092036995350616963853367657808305080245730024654078528793478990659706] (by decide +kernel)

private theorem chunk_45_10555815270_6406 : ∀ t : ℕ, 6406 ≤ t → t < 6662 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) :=
  @compactChunks_sound 10555815270 32 6406 [839312755745669498069798653117993831665212742031850187162857121390078963764120195609021580662928733291099249967142,85244224541531664736320127523406095400352539245229264743470517914114099192870066611763818678563273384570846464442534,1705079493889446373969060057766815731166164901199749798927637949287152130628529850348526871105909164147088270819414,2858102931767800269212672689612077331921002081343805515794397343668357880215391750632654935372002362666528024581,479329174463482786497491418057423691499666598149511797088066364330508528241654989703103108487504929809545764590613,5848736060909007116446494135042050172082204988747560634047530735016210332320580390095053516159866385901631341334654,91352881549339109844222001338948140824265218661181996522175411559029924814163013063649229730411629287505210690784128762866,706537074516358340794770634147145731056144072176470526806765288107252231389847279218637768798567979971991460513883096442] (by decide +kernel)

private theorem chunk_45_10555815270_6662 : ∀ t : ℕ, 6662 ≤ t → t < 6667 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) :=
  @compactChunk_sound 10555815270 5 6662 38838325 (by decide +kernel)

private theorem band_45_10555815270_3334_4358 : ∀ t : ℕ, 3334 ≤ t → t < 4358 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 3846
  · exact chunk_45_10555815270_3334 t h₁ h hp
  · exact chunk_45_10555815270_3846 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_45_10555815270_4358_5382 : ∀ t : ℕ, 4358 ≤ t → t < 5382 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 4870
  · exact chunk_45_10555815270_4358 t h₁ h hp
  · exact chunk_45_10555815270_4870 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_45_10555815270_3334_5382 : ∀ t : ℕ, 3334 ≤ t → t < 5382 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 4358
  · exact band_45_10555815270_3334_4358 t h₁ h hp
  · exact band_45_10555815270_4358_5382 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_45_10555815270_5382_6406 : ∀ t : ℕ, 5382 ≤ t → t < 6406 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 5894
  · exact chunk_45_10555815270_5382 t h₁ h hp
  · exact chunk_45_10555815270_5894 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_45_10555815270_6406_6667 : ∀ t : ℕ, 6406 ≤ t → t < 6667 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 6662
  · exact chunk_45_10555815270_6406 t h₁ h hp
  · exact chunk_45_10555815270_6662 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_45_10555815270_5382_6667 : ∀ t : ℕ, 5382 ≤ t → t < 6667 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 6406
  · exact band_45_10555815270_5382_6406 t h₁ h hp
  · exact band_45_10555815270_6406_6667 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_45_10555815270_3334_6667 : ∀ t : ℕ, 3334 ≤ t → t < 6667 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 5382
  · exact band_45_10555815270_3334_5382 t h₁ h hp
  · exact band_45_10555815270_5382_6667 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_45_10555815270 : ∀ t : ℕ, 3334 ≤ t → t < 6667 → (10555815270*t+1).Prime → orderCertificate (10555815270*t+1) := band_45_10555815270_3334_6667

private theorem chunk_45_11797675890_2983 : ∀ t : ℕ, 2983 ≤ t → t < 3495 → (11797675890*t+1).Prime → orderCertificate (11797675890*t+1) :=
  @compactChunks_sound 11797675890 32 2983 [4527990114426260060453013489431123526290224801466399244308539624656590100359214288929071832041289483704295524397,18161870428114641124047097516873703437816123048978309811998610900659726390527386948119056913292017282608636198927694,29217885787470685621155697725703139932688694008312535575050819953645199264740084092540127506077613286420909958,13893119969016351509282266625517076654598175249552071813412050436518905200619682819741794620889809775344381852337045670,1615507964135043068164805822210100623004568413656346012152601270169794975708418482381074864585279131005449865252569230,268946089005013575823806597556164250131209473137514513409462701187690196504253302021990132389429840092469103023816199193,626647526110804735772582785102454539863444156639381217933832251336180197258125297230604741960542743204968139850882,5233080869910684085699075880333666663861203326185038688704154659941897093896310332310792642522263820310283473126242,48089734923932449097901069255131680160719526627109395899489752964346554510130429764184938088977927620165720969612306,1356137159075358874753755117664949423342821504116212908896706746948276715393883774246587085177534291749002805282,247813697435523620394943578523097958658543229314261829253383914295779788779996740272291049878257165761000406778278,4586043141374404503461637128815296642738992973916959007443765535620945004236338389500243955457192254937375965510,2840176642286959017251033069382344120887881952509692165372508537594851488103013990335007014498357397294382158654210226,226049309685517734410974971471804797560806866577856855374643798229882889644736726183136631390574476325149266436937482358,248359524887671454115498287742873325109854514178615302466283166670708958619447578857838911256048215136287177863,9848725553668639912228675740811517102306362470509122440774904245709738848479360372473974960256352477241147466] (by decide +kernel)

private theorem chunk_45_11797675890_3495 : ∀ t : ℕ, 3495 ≤ t → t < 4007 → (11797675890*t+1).Prime → orderCertificate (11797675890*t+1) :=
  @compactChunks_sound 11797675890 32 3495 [435348140466611165057897126488384244977976918979259554352073491330871327811369756791446444645041062415413192687702,189987710415933434934302692296685436331829653294723558749169657401748649728368868359679212255975586253072733569326,19331579696891277865913941344710581292014011729600429428884038418970971354181050022429770728706296391793033775369225978202,349331618061736850311329470461996516528746716820856102283906144638518829575987305216688859794039870911343304376906,605678712612654143302126332947707565482023732853457172623668571405275077781411770179889904530075545733686604159378260890,88981585210592923030055430739152669542920155832495885887374957326540188982372537247173742861008525496387752689758,73985648488278329912765497701121948364968520371401639368138969433500218681539938710085819801398608976587816806908158,14467924228217557819634496363853758546931459999658732879956918680933097713754632650254629319097303649126752467290642,669834186950656166404712303244120008458640007436915948842865471956479836202566072661191055738565902160569471869126314,298424609174715186324817602269613211462105000751230154492752712301769691894884225094163602647198456327222934316994,5398074876501425500183928583372949432941871385345412585721295624938611460252592264382971928447082183520108719816835106,41889948925461909652790060384858170912521381372766614243880763166017542059658027668748034836106404328017555639258746,25549738562693504692380356836599261765564492390173375406885206875740521885878142236412405818967084930674840725094482,111286287775495168156282376179718294423327540606045468318385278146167363942272392751621146716416040980991001,96373703409404526479204344210722527369914271240732321297053051405174070522795987813245234540721963527054067624907318,9156810764279269122813090625572140292518946446927813149001837580903691396156102551393081802190443011324626214802967970] (by decide +kernel)

private theorem chunk_45_11797675890_4007 : ∀ t : ℕ, 4007 ≤ t → t < 4519 → (11797675890*t+1).Prime → orderCertificate (11797675890*t+1) :=
  @compactChunks_sound 11797675890 32 4007 [2935173086401892028284680904231237973552577350365471720865734726788071254339587629743911309319389672399253347238,14523947164770147066276239474809588401291779972133436249856930826593862139267587694178985272136153324167710638594,8791836019384298413705964717762571133342220202055151443045970203886809452703336736040401774787944117151345061920874,464451148128657406538164707870676308587060216907236950680890183033222674699383127766726014358356835790089734478950857759,201836776780368809329962605800395476792049938566460936956859840581005751431280344036624473740766250966451252230086459586,604496652048335036289466091855531628066017783900271274760147171732985736397709864282114990855533223783336508860984741854,8140802319199269324866237134389033671934956246705105608010316200386655181909813727776874053577446024269761096640938798,5838730879641484921782990274041186258803002624179434676938552544696948778870413828374013659045852553868468032940073031,45649796489849647025314290909855368557466133907229822322021381011103637396454283384382966453674612046476909599,5259077997933252975874231860063626127826143689798159318813814431516205804512844816560408682588816700228045133370399,77264871722991946624731133376176272424240110140939190679512610213445558365990046067031831767296923373104938084204858,60861860234097713814478928848856508789722654673769886638674698201106878190180804905055921943068098596700194,101891125916819578111515494482530266782856998797474976097596273253990884479988645079216865134255609669674377662173886,98777419000353196158173611861847028203235653122075799021038321180872917501301296673683367629373258516306733348943,100985685220765438926152980431046990866966137548669644408354288810718962035717569536617160346756250860760710296633490,3476238514249688804554587913286238518291916286809742601043895639397035013056931037663262490591210396440645316358294] (by decide +kernel)

private theorem chunk_45_11797675890_4519 : ∀ t : ℕ, 4519 ≤ t → t < 5031 → (11797675890*t+1).Prime → orderCertificate (11797675890*t+1) :=
  @compactChunks_sound 11797675890 32 4519 [19777718804529940651281028673965520132892901356957490797587476739118817618963093192000557784723189014343393545098635513326,20979079971759286243696087937699870223635778607748533290288986453713718335926338147074089868646714766548893959237671,103411033492186352040015115886433486877929280892699777736555879913208250535629527895449401461774736995234751711078,1012705962736695785118424996019254742081648264646127467564308538504986933868146127743751627636137652471682,11975858296021390542012359299890391896703954463793651590323025883969446668196140258168651156559773994482202570653770,43126005624265460071883837010505003361333158372900717420672950681146149767614537937284035370316512827006068269807645,35330362947089967366500131938366332996651882621089055730632518111367626441457117940437784687402030657717636352549397846,180691002851578071811183452418454355792216595876485336586292541092743276484937010519934981359225453490819802626,146699377472196844391054010125425155714412063289892954605117928965871250679829644977097262668239715543808420610250,482781458956404307143728761912804001785896011302887405840172011406608422528892768685545094360090070920276999,40883437491168061093236831250626072414377080397785506653141479931223293895523993634758641051577753992571385814994,105604974247032645689825097761666785972567372953269465539748214961116145873019233845533090175319658284452016153207045619798,18168479543469664364817447743619989550344367559296297121788044918071009993545665577452121650709595404348817886150690,822083582712537018990648765945337280147583420746635455749304462924995956926991210503231366081044944501764970141557200558,58354908176439295726487975177701422250320566610380976934462743873505520779232012443469796908708559563785537558627221638,762355712178321035609220021639835056212171464174183871892398744608060964904031876843285521774581566331030556679197] (by decide +kernel)

private theorem chunk_45_11797675890_5031 : ∀ t : ℕ, 5031 ≤ t → t < 5543 → (11797675890*t+1).Prime → orderCertificate (11797675890*t+1) :=
  @compactChunks_sound 11797675890 32 5031 [843648802477458939340335122439228267288112226319905627138254855474760002557275609895646777678949825551912017420354354,727342256867033838394305855971562919800073953402380790807723200215485647917019489837356025818677825161139321012275476589,1220792358096207380400837150131386937212103498406879223970163735834924676945790633180713418288604430484854826017035911550,50183708348049128575249613736323142270095745317093612234986574291502355957964295160409809953052969582317868680126,643053054724554993902769729399628205056448952533353944085453510088665223940098060492464792884763385061323123214778462,13562476561289426048113586432256766410747237889421256328071830281451317368777854405025163579251166433952844526649426,1851894625310758102347793426766448960733075250327401205337667081818238150983862570675353965704615695274104825668859002,7567502370839448794848910471390102585522341651970887302507337881013898875877526904668219507495861869887966966769400742,342451767988835416760243028307112495310493919366232893565761661075660507004745177095746896580816882647141569308479455350,262134930603172224759766357740577002596334075123151184426173624320504462718059915096244617043617253606467668280938,14825175090943389998503918299984022427643637194289703678082810379192617005890776944384539217680281523732873670,40894091290130552449892140944682384463650136715246777686549472094345185238068937778026283189260818605005418266766,2128342683220354185600787026126549155428621354775841584559826440468524718303303691134599810403388981044005830778,368172444124555043846855957047136267073319900110172310278973431848676702925643237950892492286237402372403928989379330082,7604587837643399631668251258359856313114919767435319471768221107773919387224957588063916812315094077761544669014664738,5043421805314445679541706327814606969606839498643482089696031117439572464247104474694370736876821929287907014462] (by decide +kernel)

private theorem chunk_45_11797675890_5543 : ∀ t : ℕ, 5543 ≤ t → t < 5959 → (11797675890*t+1).Prime → orderCertificate (11797675890*t+1) :=
  @compactChunks_sound 11797675890 32 5543 [2336108357803241471918671262222823811514691095377751640534977592043963196611158644392591903616236352442011773919338622,11266205022957415582468529045951961116212331041170009232757667171619041408755300788585147615051853726267587868636480102,1258822967054661012020878341343304336072104279209875061390575143301133946667306459090218573273384092529810485754,524176893729724397745785594638911062621271010808800862080789531954841199085497696343563014150672264878834806505928150002,5088103012429665151623594338678728120242217947430899904424126201345039409793196055370046627063659057323415612701089778,1916711362534987808079997524284107144963508813471130412986165411903283295841999543659877895269327759272174316197923,770322005515827235113350715411617126672376050780993719991514315221093675395621405363477142529008925758363533478,39756630509266616695514734459424913548405185858492624900243533701464514831936516696104627219825298637543104269120438378,2364889944937281539331013182848498806122057066697427178954922553579106780223817414116667969164112957666467720207938310,2325545656993794574998600149754866731016083208769791595631342877204309070927044237885149631017469329944018562318410,3172073583680787075299605542184412037851381836452744485595805049734047873533408473364018347837013792226656458375566,675779037546887082044330174774829287389235201341794440032852068382119912320396332331320946112430064468595769868674,2503213898217580299103943983660233572983325716509441828548955680275534385463357635873563457776238596739563678] (by decide +kernel)

private theorem chunk_45_11797675890_5959 : ∀ t : ℕ, 5959 ≤ t → t < 5965 → (11797675890*t+1).Prime → orderCertificate (11797675890*t+1) :=
  @compactChunk_sound 11797675890 6 5959 70606660902149185551 (by decide +kernel)

private theorem band_45_11797675890_3495_4519 : ∀ t : ℕ, 3495 ≤ t → t < 4519 → (11797675890*t+1).Prime → orderCertificate (11797675890*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 4007
  · exact chunk_45_11797675890_3495 t h₁ h hp
  · exact chunk_45_11797675890_4007 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_45_11797675890_2983_4519 : ∀ t : ℕ, 2983 ≤ t → t < 4519 → (11797675890*t+1).Prime → orderCertificate (11797675890*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 3495
  · exact chunk_45_11797675890_2983 t h₁ h hp
  · exact band_45_11797675890_3495_4519 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_45_11797675890_4519_5543 : ∀ t : ℕ, 4519 ≤ t → t < 5543 → (11797675890*t+1).Prime → orderCertificate (11797675890*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 5031
  · exact chunk_45_11797675890_4519 t h₁ h hp
  · exact chunk_45_11797675890_5031 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_45_11797675890_5543_5965 : ∀ t : ℕ, 5543 ≤ t → t < 5965 → (11797675890*t+1).Prime → orderCertificate (11797675890*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 5959
  · exact chunk_45_11797675890_5543 t h₁ h hp
  · exact chunk_45_11797675890_5959 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_45_11797675890_4519_5965 : ∀ t : ℕ, 4519 ≤ t → t < 5965 → (11797675890*t+1).Prime → orderCertificate (11797675890*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 5543
  · exact band_45_11797675890_4519_5543 t h₁ h hp
  · exact band_45_11797675890_5543_5965 t (Nat.le_of_not_gt h) h₂ hp

private theorem band_45_11797675890_2983_5965 : ∀ t : ℕ, 2983 ≤ t → t < 5965 → (11797675890*t+1).Prime → orderCertificate (11797675890*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 4519
  · exact band_45_11797675890_2983_4519 t h₁ h hp
  · exact band_45_11797675890_4519_5965 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_45_11797675890 : ∀ t : ℕ, 2983 ≤ t → t < 5965 → (11797675890*t+1).Prime → orderCertificate (11797675890*t+1) := band_45_11797675890_2983_5965

private theorem chunk_45_200560490130_176 : ∀ t : ℕ, 176 ≤ t → t < 336 → (200560490130*t+1).Prime → orderCertificate (200560490130*t+1) :=
  @compactChunks_sound 200560490130 32 176 [209439209142890604042173100954011016060945824314030959248973801219493392046774940385872012988161403806083665674027139398,383755839389122122232783643502273887756606283836949281055944536673853424982283130973057364503543173876126654552931827906,473766799463728773902603074221364937642339046253581841904471623825511230805986335116042265954719772175734329573462,24444403160892050959511849464490507957723679691613565417016580238149260962981422275983376566563189662504724726074,7292141600136881067751396005340870012075144060634318636599844741081873125611374414244163552736332872894097341787668626] (by decide +kernel)

private theorem chunk_45_200560490130_336 : ∀ t : ℕ, 336 ≤ t → t < 351 → (200560490130*t+1).Prime → orderCertificate (200560490130*t+1) :=
  @compactChunk_sound 200560490130 15 336 7816661970865681860027552262863630947246409406 (by decide +kernel)

private theorem band_45_200560490130_176_351 : ∀ t : ℕ, 176 ≤ t → t < 351 → (200560490130*t+1).Prime → orderCertificate (200560490130*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 336
  · exact chunk_45_200560490130_176 t h₁ h hp
  · exact chunk_45_200560490130_336 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_45_200560490130 : ∀ t : ℕ, 176 ≤ t → t < 351 → (200560490130*t+1).Prime → orderCertificate (200560490130*t+1) := band_45_200560490130_176_351

private theorem chunk_45_239378649510_147 : ∀ t : ℕ, 147 ≤ t → t < 275 → (239378649510*t+1).Prime → orderCertificate (239378649510*t+1) :=
  @compactChunks_sound 239378649510 32 147 [95395542811014534621564686290345430205787377063393267068862863838720253117611595117500427001560484551970467468019010,1897844566882345249670367695769550926140697236529794944059516056255663095994756722690258293048668790466364360793,315043100524169749229554881528428821809360135762874690005036860475073895082436180094703457322935862845482551214414,1473575928775197019773050622389725112259068921995180752083720388749876224001030701884803772871141659951755278314203324430] (by decide +kernel)

private theorem chunk_45_239378649510_275 : ∀ t : ℕ, 275 ≤ t → t < 294 → (239378649510*t+1).Prime → orderCertificate (239378649510*t+1) :=
  @compactChunk_sound 239378649510 19 275 380027602601809189438486828616465957827729632596226535109957067162517586 (by decide +kernel)

private theorem band_45_239378649510_147_294 : ∀ t : ℕ, 147 ≤ t → t < 294 → (239378649510*t+1).Prime → orderCertificate (239378649510*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 275
  · exact chunk_45_239378649510_147 t h₁ h hp
  · exact chunk_45_239378649510_275 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_45_239378649510 : ∀ t : ℕ, 147 ≤ t → t < 294 → (239378649510*t+1).Prime → orderCertificate (239378649510*t+1) := band_45_239378649510_147_294

private theorem chunk_45_255887521890_138 : ∀ t : ℕ, 138 ≤ t → t < 266 → (255887521890*t+1).Prime → orderCertificate (255887521890*t+1) :=
  @compactChunks_sound 255887521890 32 138 [170642838914866124804044622969462897024839499291780454486386353820356016812721737353500399949098504085626304607832477723250,1333972200174038288716226205483429114745398603893485055841413128857977414785109179438216818941360347367861180465,141908788212334943944908076422563082883046511459500051515216121453489161371242737377038390932288679980323820902812098,35771679600033356605110176361884583054363676329978475256217653810465039296074558246634885776113841936830526665314] (by decide +kernel)

private theorem chunk_45_255887521890_266 : ∀ t : ℕ, 266 ≤ t → t < 275 → (255887521890*t+1).Prime → orderCertificate (255887521890*t+1) :=
  @compactChunk_sound 255887521890 9 266 18558975922675054107697 (by decide +kernel)

private theorem band_45_255887521890_138_275 : ∀ t : ℕ, 138 ≤ t → t < 275 → (255887521890*t+1).Prime → orderCertificate (255887521890*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 266
  · exact chunk_45_255887521890_138 t h₁ h hp
  · exact chunk_45_255887521890_266 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_45_255887521890 : ∀ t : ℕ, 138 ≤ t → t < 275 → (255887521890*t+1).Prime → orderCertificate (255887521890*t+1) := band_45_255887521890_138_275

private theorem chunk_45_265257422430_133 : ∀ t : ℕ, 133 ≤ t → t < 261 → (265257422430*t+1).Prime → orderCertificate (265257422430*t+1) :=
  @compactChunks_sound 265257422430 32 133 [67807572416859548700925933828589893983272434699508548083061549054254006036901778927992626444558114455322817592295498,22491493410471109136826805856273948788908014360983016265569294731618118132698512733392848263936885512412342064775646,96361650688847456211561159946363376624527591320829049939529272289438944703878691383603442614206015732065003370450974,183574449314217131272180138473633185376795528060188311943871051768557606849839587664046741578954218095509698] (by decide +kernel)

private theorem chunk_45_265257422430_261 : ∀ t : ℕ, 261 ≤ t → t < 266 → (265257422430*t+1).Prime → orderCertificate (265257422430*t+1) :=
  @compactChunk_sound 265257422430 5 261 2549037407479534766 (by decide +kernel)

private theorem band_45_265257422430_133_266 : ∀ t : ℕ, 133 ≤ t → t < 266 → (265257422430*t+1).Prime → orderCertificate (265257422430*t+1) := by
  intro t h₁ h₂ hp
  by_cases h : t < 261
  · exact chunk_45_265257422430_133 t h₁ h hp
  · exact chunk_45_265257422430_261 t (Nat.le_of_not_gt h) h₂ hp

theorem leaf_45_265257422430 : ∀ t : ℕ, 133 ≤ t → t < 266 → (265257422430*t+1).Prime → orderCertificate (265257422430*t+1) := band_45_265257422430_133_266

private theorem cases_45_0_7 : rangeCases 45 [200560490130,239378649510,265257422430,255887521890,8720021310,10555815270,11797675890] :=
  ⟨leaf_45_200560490130, leaf_45_239378649510, leaf_45_265257422430, leaf_45_255887521890, leaf_45_8720021310, leaf_45_10555815270, leaf_45_11797675890, True.intro⟩

theorem cases_45 : rangeCases 45 [200560490130,239378649510,265257422430,255887521890,8720021310,10555815270,11797675890] := cases_45_0_7

end PrimitiveRootSums.Witness

namespace PrimitiveRootSums.Witness
theorem complete_45 {N : ℕ} (even : 2 ∣ N) (lo : 2^45 ≤ N) (hi : N < 2^(45+1)) (hp : (N+1).Prime) :
    sieveWins N ∨ orderCertificate (N+1) :=
  finish_band (cover_45 even lo hi) cases_45 lo hi hp
end PrimitiveRootSums.Witness

open PrimitiveRootSums PrimitiveRootSums.Witness

theorem OMA.solution : OMA.R_oeis_a260947_R2_H1_R1_H1_R1.H3 := by
  intro p hp lo hi exc
  have h37 : 37 ≤ p := by omega
  have he : p-1+1=p := by omega
  have eq : ((p-1 : ℕ):ℝ)+1=(p:ℝ) := by exact_mod_cast he
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  have even : 2 ∣ p-1 := ⟨k,by omega⟩
  have pp : (p-1+1).Prime := he ▸ hp
  have hit : sieveWins (p-1) ∨ orderCertificate (p-1+1) := by
    by_cases h43 : p-1 < 2^43
    · exact complete_42 even lo h43 pp
    by_cases h44 : p-1 < 2^44
    · exact complete_43 even (by omega) h44 pp
    by_cases h45 : p-1 < 2^45
    · exact complete_44 even (by omega) h45 pp
    exact complete_45 even (by omega) hi pp
  rcases hit with h | h
  · obtain ⟨j,hj,hw⟩ := h
    rw [eq] at hw
    exact (exc ⟨h37,j,hj,hw⟩).elim
  · change orderCertificate p
    rw [he] at h
    exact h
