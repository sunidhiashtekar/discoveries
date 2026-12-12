import OMAReductions.R_oeis_a260947_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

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

private theorem prime_in_prod {q : ℕ} (hq : q.Prime) (xs : List ℕ)
    (hp : ∀ v ∈ xs, Nat.Prime v) (hd : q ∣ xs.prod) : q ∈ xs := by
  induction xs with
  | nil => simp_all [Nat.Prime.not_dvd_one hq]
  | cons x xs ih =>
    rcases hq.dvd_mul.mp (by simpa using hd) with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hp x (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun v hv => hp v (by simp [hv])) h))


def valid (p a b : ℕ) (fs : List ℕ) : Bool :=
  decide (1 < p ∧ 0 < a ∧ a < b ∧ a+b < p ∧ a+b ≤ 410 ∧ fs.prod = p-1) &&
    [a,b,a+b,a*b*(a+b)].all (fun x =>
      powMod x (p-1) p == 1 && fs.all (fun q => powMod x ((p-1)/q) p != 1))

theorem sound {p a b : ℕ} {fs : List ℕ} (hq : ∀ q ∈ fs, Nat.Prime q)
    (h : valid p a b fs = true) :
    p.Prime ∧ 0 < a ∧ a < b ∧ a+b < p ∧ a+b ≤ 410 ∧
      ∀ x ∈ [a,b,a+b,a*b*(a+b)], IsPrimitiveRoot (x : ZMod p) (p-1) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp,ha,hab,hs,hmax,hprod⟩, roots⟩ := h
  have allroot (x : ℕ) (hx : x ∈ [a,b,a+b,a*b*(a+b)]) :
      (x : ZMod p)^(p-1) = 1 ∧
      ∀ q : ℕ, q.Prime → q ∣ p-1 → (x : ZMod p)^((p-1)/q) ≠ 1 := by
    have h := List.all_eq_true.mp roots x hx
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨(cast_test p x _ hp).mpr h.1,?_⟩
    intro q hprime hd eq
    rw [← hprod] at hd
    have hm := prime_in_prod hprime fs hq hd
    have he := List.all_eq_true.mp h.2 q hm
    simp [(cast_test p x _ hp).mp eq] at he
  have first := allroot a (by simp)
  refine ⟨lucas_primality p (a : ZMod p) first.1 first.2,ha,hab,hs,hmax,?_⟩
  intro x hx
  have th := allroot x hx
  exact IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_of_pow_and_pow_div_prime (by omega) th.1 th.2)

theorem largest_modulus : Nat.Prime 560566569913351 ∧
    ∀ x : ℕ, x ∈ [11,44,55,26620] → IsPrimitiveRoot (x : ZMod 560566569913351) (560566569913351-1) := by
  have h := @sound 560566569913351 11 44 [2, 3, 5, 5, 7, 11, 13, 13, 17, 19, 23, 29, 31, 43] (by norm_num) (by decide +kernel)
  exact ⟨h.1,h.2.2.2.2.2⟩

theorem largest_sum : Nat.Prime 53208342331 ∧
    ∀ x : ℕ, x ∈ [204,206,410,17229840] → IsPrimitiveRoot (x : ZMod 53208342331) (53208342331-1) := by
  have h := @sound 53208342331 204 206 [2, 3, 5, 11, 13, 17, 19, 19, 43, 47] (by norm_num) (by decide +kernel)
  exact ⟨h.1,h.2.2.2.2.2⟩

end PrimitiveRootSums.Witness

namespace PrimitiveRootSums.Witness

/-- Use one machine-integer exponentiation per base-r digit before reducing
modulo p. The radix is selected independently of the correctness argument. -/
def windowAux (r m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | n+1, b, e, acc => if e=0 then acc else
      windowAux r m n (b^r % m) (e/r) (acc*b^(e%r) % m)

theorem windowAux_eq (r m : ℕ) (hr : 2 ≤ r) (hm : 0 < m) :
    ∀ n b e acc, e < r^n → acc < m →
      windowAux r m n b e acc = (acc*b^e)%m
  | 0,b,e,acc,he,hacc => by
    have h : e=0 := by simpa using he
    subst e; simp [windowAux,Nat.mod_eq_of_lt hacc]
  | n+1,b,e,acc,he,hacc => by
    unfold windowAux
    split_ifs with h
    · subst e; simp [Nat.mod_eq_of_lt hacc]
    · have hlt : e/r < r^n := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [pow_succ] using he)
      rw [windowAux_eq r m hr hm n _ _ _ hlt (Nat.mod_lt _ hm)]
      have hbase : b^r % m ≡ b^r [MOD m] := Nat.mod_modEq _ _
      have hacc' : acc*b^(e%r)%m ≡ acc*b^(e%r) [MOD m] := Nat.mod_modEq _ _
      have step := hacc'.mul (hbase.pow (e/r))
      have iden : acc*b^(e%r)*(b^r)^(e/r) = acc*b^e := by
        rw [← pow_mul,Nat.mul_assoc,← pow_add,Nat.mod_add_div]
      rw [iden] at step
      exact step

def windowPow (r b e m : ℕ) : ℕ :=
  windowAux r m (e.log2+1) (b%m) e 1

theorem windowPow_eq (r b e m : ℕ) (hr : 2 ≤ r) (hm : 1 < m) :
    windowPow r b e m = b^e%m := by
  have he : e < 2^(e.log2+1) := by
    rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide) e
  rw [windowPow,windowAux_eq r m hr (by omega) _ _ _ _ (he.trans_le (Nat.pow_le_pow_left hr _)) hm,one_mul]
  exact (Nat.mod_modEq b m).pow e

theorem window_test (r p a e : ℕ) (hr : 2 ≤ r) (hp : 1 < p) :
    (a : ZMod p)^e = 1 ↔ windowPow r a e p = 1 := by
  rw [← Nat.cast_pow,← Nat.cast_one (R:=ZMod p),ZMod.natCast_eq_natCast_iff',
    windowPow_eq _ _ _ _ hr hp,Nat.mod_eq_of_lt hp]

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

namespace PrimitiveRootSums.Witness

def productTest (r p e a b : ℕ) : Bool :=
  let u := windowPow r a e p
  let v := windowPow r b e p
  let w := windowPow r (a+b) e p
  decide (u ≠ 1 ∧ v ≠ 1 ∧ w ≠ 1 ∧ u*v*w%p ≠ 1)

private theorem test_correct {r p e a b : ℕ} (hr : 2 ≤ r) (hp : 1 < p)
    (ok : productTest r p e a b = true) :
    ∀ x ∈ [a,b,a+b,a*b*(a+b)], powMod x e p ≠ 1 := by
  simp only [productTest, decide_eq_true_eq, windowPow_eq _ _ _ _ hr hp] at ok
  obtain ⟨u,v,w,z⟩ := ok
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rw [powMod_eq _ _ _ hp]
  rcases hx with rfl | rfl | rfl | rfl
  · exact u
  · exact v
  · exact w
  · rw [mul_pow,mul_pow]
    have congr := ((Nat.mod_modEq (a^e) p).mul (Nat.mod_modEq (b^e) p)).mul
      (Nat.mod_modEq ((a+b)^e) p)
    change _ % p = _ % p at congr
    exact fun h => z (congr.trans h)


def productRow (r d k row : ℕ) : Bool :=
  let p := d*k+1
  let a := row%1024
  let b := row/1024
  if a=0 then decide (1 < b ∧ b < p ∧ b ∣ p) else
    decide (a < b ∧ a+b < p) &&
      (d.primeFactorsList ++ k.primeFactorsList).eraseDups.all
        (fun q => productTest r p (d*k/q) a b)

theorem productRow_sound {r d k row : ℕ} (hr : 2 ≤ r) (ok : productRow r d k row = true)
    (hp : (d*k+1).Prime) : orderCertificate (d*k+1) := by
  apply row_sound (d:=d) (k:=k) (row:=row) _ hp
  unfold productRow at ok
  unfold rowOK
  dsimp only at ok ⊢
  split_ifs at ok ⊢ with h
  · exact ok
  · simp only [Bool.and_eq_true,List.all_eq_true] at ok ⊢
    refine ⟨ok.1,?_⟩
    intro x hx q hq
    have h := test_correct hr hp.one_lt (ok.2 q (by simpa using hq)) x hx
    simpa using h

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

/-- A factor shared with a prechecked divisor of n! excludes a prime above n.
For all skipped rows the next row receives exactly the same bit stream. -/
def sievedStep (r n mask d k bits : ℕ) : Bool × ℕ :=
  let p := d*k+1
  if 37 ≤ p ∧ p%4=1 then (true,bits)
  else if n < p ∧ Nat.gcd p mask ≠ 1 then (true,bits)
  else if bits%2=0 then
    let factor := (bits/2)%2^25
    (decide (1 < factor ∧ factor < p ∧ factor ∣ p),bits/2^26)
  else if bits%4=1 then
    let a := 1+(bits/4)%16
    let b := a+1+(bits/64)%32
    (productRow r d k (a+1024*b),bits/2048)
  else
    let a := (bits/4)%512
    let b := (bits/2048)%512
    (productRow r d k (a+1024*b),bits/2^20)

theorem sievedStep_sound {r n mask d k bits : ℕ} (hr : 2 ≤ r) (hm : mask ∣ n.factorial)
    (ok : (sievedStep r n mask d k bits).1 = true) (hp : (d*k+1).Prime) :
    orderCertificate (d*k+1) := by
  unfold sievedStep at ok
  dsimp only at ok
  split_ifs at ok with sym drop tag short
  · exact OneModFour.certificate hp sym.1 sym.2
  · exact False.elim (drop.2 (Nat.Coprime.of_dvd_right hm (hp.coprime_factorial_of_lt drop.1)))
  · obtain ⟨lo,hi,dvd⟩ := of_decide_eq_true ok
    rcases (Nat.dvd_prime hp).mp dvd with h|h <;> omega
  · exact productRow_sound hr ok hp
  · exact productRow_sound hr ok hp

def streamOK (step : ℕ → ℕ → Bool × ℕ) (k : ℕ) : ℕ → ℕ → Bool
  | 0, bits => bits == 0
  | count+1, bits =>
    let v := step k bits
    v.1 && streamOK step (k+1) count v.2

theorem stream_sound {step : ℕ → ℕ → Bool × ℕ} {d : ℕ}
    (sound : ∀ k bits, (step k bits).1 = true → (d*k+1).Prime → orderCertificate (d*k+1))
    {size k bits : ℕ} (ok : streamOK step k size bits = true) :
    ∀ t, k ≤ t → t < k+size → (d*t+1).Prime → orderCertificate (d*t+1) := by
  induction size generalizing k bits with
  | zero => omega
  | succ n ih =>
    simp only [streamOK,Bool.and_eq_true] at ok
    intro t hl hh hp
    by_cases eq : t=k
    · subst t; exact sound k bits ok.1 hp
    · exact ih ok.2 t (by omega) (by omega) hp

def streamListOK (step : ℕ → ℕ → Bool × ℕ) (size k : ℕ) : List ℕ → Bool
  | [] => true
  | v::vs => streamOK step k size v && streamListOK step size (k+size) vs

theorem streamList_sound {step : ℕ → ℕ → Bool × ℕ} {d : ℕ}
    (sound : ∀ k bits, (step k bits).1 = true → (d*k+1).Prime → orderCertificate (d*k+1))
    (size k : ℕ) (vs : List ℕ) (ok : streamListOK step size k vs = true) :
    ∀ t, k ≤ t → t < k+size*vs.length → (d*t+1).Prime → orderCertificate (d*t+1) := by
  induction vs generalizing k with
  | nil => simp; omega
  | cons x xs ih =>
    simp only [streamListOK,Bool.and_eq_true] at ok
    intro t hl hh hp
    by_cases lt : t < k+size
    · exact stream_sound sound ok.1 t hl lt hp
    · apply ih (k:=k+size) ok.2 t (by omega) _ hp
      simp only [List.length_cons,Nat.mul_succ] at hh
      omega

end PrimitiveRootSums.Witness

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

namespace PrimitiveRootSums.Witness

def threePowers (p a b : ℕ) : Prop :=
  ∀ q ∈ (p-1).primeFactors, let e := (p-1)/q
                            let u := a^e%p
                            let v := b^e%p
                            let w := (a+b)^e%p
                            u ≠ 1 ∧ v ≠ 1 ∧ w ≠ 1 ∧ u*v*w%p ≠ 1

theorem threePowers_iff {p a b : ℕ} (hp : 1 < p) : threePowers p a b ↔
    ∀ x ∈ [a,b,a+b,a*b*(a+b)], ∀ q ∈ (p-1).primeFactors, (x : ZMod p)^((p-1)/q) ≠ 1 := by
  have natTest (x e : ℕ) : x^e%p ≠ 1 ↔ (x : ZMod p)^e ≠ 1 := by
    rw [← powMod_eq _ _ _ hp]
    exact (cast_test p x e hp).not.symm
  have fourth (e : ℕ) :
      (a^e%p)*(b^e%p)*((a+b)^e%p)%p = (a*b*(a+b))^e%p := by
    rw [mul_pow,mul_pow]
    exact ((Nat.mod_modEq (a^e) p).mul (Nat.mod_modEq (b^e) p)).mul (Nat.mod_modEq ((a+b)^e) p)
  constructor
  · intro h x hx q hq
    obtain ⟨u,v,w,z⟩ := h q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (natTest _ _).mp u
    · exact (natTest _ _).mp v
    · exact (natTest _ _).mp w
    · apply (natTest _ _).mp
      rwa [fourth] at z
  · intro h q hq
    dsimp only
    rw [fourth]
    exact ⟨(natTest _ _).mpr (h _ (by simp) q hq), (natTest _ _).mpr (h _ (by simp) q hq),
      (natTest _ _).mpr (h _ (by simp) q hq), (natTest _ _).mpr (h _ (by simp) q hq)⟩

theorem from_three {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hab : a < b) (hs : a+b < p)
    (tests : threePowers p a b) : orderCertificate p := by
  let : Fact p.Prime := ⟨hp⟩
  have nz (x : ℕ) (hx : 0 < x) (hy : x < p) : (x : ZMod p) ≠ 0 :=
    fun h => Nat.not_dvd_of_pos_of_lt hx hy ((ZMod.natCast_eq_zero_iff x p).mp h)
  have u := nz a ha (by omega)
  have v := nz b (by omega) (by omega)
  have w := nz (a+b) (by omega) hs
  refine ⟨a,b,ha,hab,hs,?_⟩
  intro x hx
  refine ⟨ZMod.pow_card_sub_one_eq_one ?_, (threePowers_iff hp.one_lt).mp tests x hx⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact u
  · exact v
  · exact w
  · simpa only [Nat.cast_mul] using mul_ne_zero (mul_ne_zero u v) w

theorem order_three {p : ℕ} (hp : p.Prime) (cert : orderCertificate p) :
    ∃ a b, 0 < a ∧ a < b ∧ a+b < p ∧ threePowers p a b := by
  obtain ⟨a,b,ha,hab,hs,h⟩ := cert
  exact ⟨a,b,ha,hab,hs,(threePowers_iff hp.one_lt).mpr fun x hx => (h x hx).2⟩

end PrimitiveRootSums.Witness

namespace PrimitiveRootSums.Witness

abbrev ProgressionRecord := ℕ × List ℕ × ℕ

def recordOK (r n mask i : ℕ) (row : ProgressionRecord) : Bool :=
  let d := row.1
  let k := (2^i + d-1)/d
  let stop := (2^(i+1)-1)/d+1
  let words := row.2.1
  let middle := k+32*words.length
  decide (middle ≤ stop ∧ stop-middle < 32) &&
    streamListOK (sievedStep r n mask d) 32 k words &&
    streamOK (sievedStep r n mask d) middle (stop-middle) row.2.2

theorem record_sound {r n mask i : ℕ} (hr : 2 ≤ r) (hm : mask ∣ n.factorial)
    {row : ProgressionRecord} (ok : recordOK r n mask i row = true) :
    ∀ k, (2^i+row.1-1)/row.1 ≤ k → k < (2^(i+1)-1)/row.1+1 →
      (row.1*k+1).Prime → orderCertificate (row.1*k+1) := by
  simp only [recordOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨le,_⟩,blocks⟩,last⟩ := ok
  have sound (k bits : ℕ) := @sievedStep_sound r n mask row.1 k bits hr hm
  intro k lo hi hp
  by_cases lt : k < (2^i+row.1-1)/row.1+32*row.2.1.length
  · exact streamList_sound sound 32 _ _ blocks k lo lt hp
  · exact stream_sound sound last k (by omega) (by omega) hp

theorem records_sound {r n mask i : ℕ} (hr : 2 ≤ r) (hm : mask ∣ n.factorial)
    (rows : List ProgressionRecord) (ok : rows.all (recordOK r n mask i) = true) :
    rangeCases i (rows.map Prod.fst) := by
  induction rows with
  | nil => trivial
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    exact ⟨record_sound hr hm ok.1, ih ok.2⟩

def bandData (i : ℕ) : Prop :=
  ∃ ds : List ℕ,
    (∀ p : ℕ, p.Prime → 2^i ≤ p-1 → p-1 < 2^(i+1) → p%4 ≠ 1 →
      sieveWins (p-1) ∨ ∃ d ∈ ds, d ∣ p-1) ∧
    (∀ d ∈ ds, ∀ k : ℕ, 2^i ≤ d*k → d*k < 2^(i+1) →
      (d*k+1).Prime → (d*k+1)%4 ≠ 1 →
      ∃ a b, 0 < a ∧ a < b ∧ a+b < d*k+1 ∧ threePowers (d*k+1) a b)

theorem makeBandData {i : ℕ} {ds : List ℕ} (ib : 2 ≤ i)
    (cover : ∀ {N : ℕ}, 2 ∣ N → 2^i ≤ N → N < 2^(i+1) →
      sieveWins N ∨ ∃ d ∈ ds, d ∣ N) (rows : rangeCases i ds) : bandData i := by
  refine ⟨ds,?_,?_⟩
  · intro p hp lo hi _
    have h4 : 4 ≤ p-1 := (Nat.pow_le_pow_right (by decide : 0<2) ib).trans lo
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    exact cover ⟨k,by omega⟩ lo hi
  · intro d mem k lo hi hp _
    exact order_three hp (residual_sound rows mem ⟨k,rfl⟩ lo hi hp)

end PrimitiveRootSums.Witness




namespace PrimitiveRootSums.Witness
open Finset

def indexedBandData (i n : ℕ) : Prop :=
  ∃ ds : List ℕ, ds.length=n ∧ ds.all (fun d => decide (2 ≤ d ∧ d%2=0)) = true ∧
  (∀ p : ℕ, p.Prime → 2^i ≤ p-1 → p-1 < 2^(i+1) → p%4 ≠ 1 →
      (∃ J : Finset ℕ, J ⊆ (p-1).primeFactors.erase 2 ∧
      3*Real.sqrt p*(1+Real.log p)/(2*((p-1 : ℕ) : ℝ)) *
        (∏ q ∈ J, (1+Real.sqrt (((q-1 : ℕ) : ℝ)*(min 4 (q-1) : ℕ)/(q-min 4 (q-1) : ℕ)))) <
        1/2 - ∑ q ∈ (p-1).primeFactors.erase 2 \ J, ((min 4 (q-1) : ℕ) : ℝ)/q) ∨ ∃ d ∈ ds, d ∣ p-1) ∧
    (∀ d ∈ ds, ∀ k : ℕ, 2^i ≤ d*k → d*k < 2^(i+1) →
      let p := d*k+1
      p.Prime → p%4 ≠ 1 → ∃ a b : ℕ, 0 < a ∧ a < b ∧ a+b < p ∧
        ∀ q ∈ (p-1).primeFactors, let e := (p-1)/q
                                  let u := a^e%p
                                  let v := b^e%p
                                  let w := (a+b)^e%p
                                  u ≠ 1 ∧ v ≠ 1 ∧ w ≠ 1 ∧ u*v*w%p ≠ 1)

theorem indexed_from {i n : ℕ} {ds : List ℕ} (ib : 2 ≤ i) (sz : ds.length=n)
    (ev : ds.all (fun d => decide (2 ≤ d ∧ d%2=0)) = true)
    (cover : ∀ {N : ℕ}, 2 ∣ N → 2^i ≤ N → N < 2^(i+1) →
      sieveWins N ∨ ∃ d ∈ ds, d ∣ N) (rows : rangeCases i ds) : indexedBandData i n := by
  refine ⟨ds,sz,ev,?_,?_⟩
  · intro p hp lo hi _
    have h4 : 4 ≤ p-1 := (Nat.pow_le_pow_right (by decide : 0<2) ib).trans lo
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    rcases cover ⟨k,by omega⟩ lo hi with good | bad
    · obtain ⟨j,hj,win⟩ := good
      have ep : p-1+1=p := by omega
      have er : ((p-1 : ℕ):ℝ)+1=(p:ℝ) := by exact_mod_cast ep
      rw [er] at win
      exact Or.inl ⟨j,hj,win⟩
    · exact Or.inr bad
  · intro d mem k lo hi
    dsimp only
    intro hp _
    exact order_three hp (residual_sound rows mem ⟨k,rfl⟩ lo hi hp)
end PrimitiveRootSums.Witness


namespace PrimitiveRootSums.Cert18

private def s := CoverTree.split
private def r := CoverTree.residual
private def j := CoverTree.prune

set_option maxRecDepth 64000 in
private def tree : CoverTree := (s 5 (s 7 (s 11 (r 210) (s 13 (r 330) (s 17 (r 390) (s 19 (r 510) (s 23 (r 570) (s 29 (r 690) (s 31 (r 870) (s 37 (r 930) (s 41 (r 1110) (s 43 (r 1230) (s 47 (r 1290) (s 53 (r 1410) (s 59 (r 1590) (s 61 (r 1770) (s 67 (r 1830) (s 71 (r 2010) (s 73 (r 2130) (s 79 (r 2190) (s 83 (r 2370) (s 89 (r 2490) (s 97 (r 2670) (s 101 (r 2910) (s 103 (r 3030) (s 107 (r 3090) (s 109 (r 3210) (s 113 (r 3270) (s 127 (r 3390) (s 131 (r 3810) (s 137 (r 3930) (s 139 (r 4110) (s 149 (r 4170) (s 151 (r 4470) (s 157 (r 4530) (s 163 (r 4710) (s 167 (r 4890) (s 173 (r 5010) (s 179 (r 5190) (s 181 (r 5370) (s 191 (r 5430) (s 193 (r 5730) (s 197 (r 5790) (s 199 (r 5910) (s 211 (r 5970) (s 223 (r 6330) (s 227 (r 6690) (s 229 (r 6810) (s 233 (r 6870) (s 239 (r 6990) (s 241 (r 7170) (s 251 (r 7230) (s 257 (r 7530) (s 263 (r 7710) (s 269 (r 7890) (s 271 (r 8070) (s 277 (r 8130) (s 281 (r 8310) (s 283 (r 8430) (s 293 (r 8490) (s 307 (r 8790) (s 311 (r 9210) (s 313 (r 9330) (s 317 (r 9390) (s 331 (r 9510) (s 337 (r 9930) (s 347 (r 10110) (s 349 (r 10410) (s 353 (r 10470) (s 359 (r 10590) (s 367 (r 10770) (s 373 (r 11010) (s 379 (r 11190) (s 383 (r 11370) (s 389 (r 11490) (s 397 (r 11670) (s 401 (r 11910) (s 409 (r 12030) (s 419 (r 12270) (s 421 (r 12570) (s 431 (r 12630) (s 433 (r 12930) (s 439 (r 12990) (s 443 (r 13170) (s 449 (r 13290) (s 457 (r 13470) (s 461 (r 13710) (s 463 (r 13830) (s 467 (r 13890) (s 479 (r 14010) (s 487 (r 14370) (s 491 (r 14610) (s 499 (r 14730) (s 503 (r 14970) (s 509 (r 15090) (s 521 (r 15270) (s 523 (r 15630) (s 541 (r 15690) (s 547 (r 16230) (s 557 (r 16410) (s 563 (r 16710) (s 569 (r 16890) (s 571 (r 17070) (s 577 (r 17130) (s 587 (r 17310) (s 593 (r 17610) (s 599 (r 17790) (s 601 (r 17970) (s 607 (r 18030) (s 613 (r 18210) (s 617 (r 18390) (s 619 (r 18510) (s 631 (r 18570) (s 641 (r 18930) (s 643 (r 19230) (s 647 (r 19290) (s 653 (r 19410) (s 659 (r 19590) (s 661 (r 19770) (s 673 (r 19830) (s 677 (r 20190) (s 683 (r 20310) (s 691 (r 20490) (s 701 (r 20730) (s 709 (r 21030) (s 719 (r 21270) (s 727 (r 21570) (s 733 (r 21810) (s 739 (r 21990) (s 743 (r 22170) (s 751 (r 22290) (s 757 (r 22530) (s 761 (r 22710) (s 769 (r 22830) (s 773 (r 23070) (s 787 (r 23190) (s 797 (r 23610) (s 809 (r 23910) (s 811 (r 24270) (s 821 (r 24330) (s 823 (r 24630) (s 827 (r 24690) (s 829 (r 24810) (s 839 (r 24870) (s 853 (r 25170) (s 857 (r 25590) (s 859 (r 25710) (s 863 (r 25770) (s 877 (r 25890) (s 881 (r 26310) (s 883 (r 26430) (s 887 (r 26490) (s 907 (r 26610) (s 911 (r 27210) (s 919 (r 27330) (s 929 (r 27570) (s 937 (r 27870) (s 941 (r 28110) (s 947 (r 28230) (s 953 (r 28410) (s 967 (r 28590) (s 971 (r 29010) (s 977 (r 29130) (s 983 (r 29310) (s 991 (r 29490) (s 997 (r 29730) (s 1009 (r 29910) (r 30)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (s 11 (s 13 (r 462) (s 17 (r 546) (s 19 (r 714) (s 23 (r 798) (s 29 (r 966) (s 31 (r 1218) (s 37 (r 1302) (s 41 (r 1554) (s 43 (r 1722) (s 47 (r 1806) (s 53 (r 1974) (s 59 (r 2226) (s 61 (r 2478) (s 67 (r 2562) (s 71 (r 2814) (s 73 (r 2982) (s 79 (r 3066) (s 83 (r 3318) (s 89 (r 3486) (s 97 (r 3738) (s 101 (r 4074) (s 103 (r 4242) (s 107 (r 4326) (s 109 (r 4494) (s 113 (r 4578) (s 127 (r 4746) (s 131 (r 5334) (s 137 (r 5502) (s 139 (r 5754) (s 149 (r 5838) (s 151 (r 6258) (s 157 (r 6342) (s 163 (r 6594) (s 167 (r 6846) (s 173 (r 7014) (s 179 (r 7266) (s 181 (r 7518) (s 191 (r 7602) (s 193 (r 8022) (s 197 (r 8106) (s 199 (r 8274) (s 211 (r 8358) (s 223 (r 8862) (s 227 (r 9366) (j [229] [3,7]))))))))))))))))))))))))))))))))))))))))))))) (s 13 (r 66) (s 17 (r 78) (s 19 (r 102) (s 23 (r 114) (s 29 (r 138) (s 31 (r 174) (j [37,41,43] [3]))))))))) (s 7 (s 11 (r 70) (s 13 (r 110) (s 17 (r 130) (s 19 (r 170) (s 23 (r 190) (s 29 (r 230) (s 31 (r 290) (s 37 (r 310) (j [41,43] [5]))))))))) (s 11 (s 13 (r 154) (s 17 (r 182) (s 19 (r 238) (s 23 (r 266) (s 29 (r 322) (s 31 (r 406) (j [37,41] [7]))))))) (s 13 (s 17 (r 286) (s 19 (r 374) (s 23 (r 418) (s 29 (r 506) (j [31,37] [11]))))) (s 17 (s 19 (r 442) (s 23 (r 494) (j [29,31] [13]))) (s 19 (s 23 (r 646) (j [29,31] [17])) (j [23,29,31] [19])))))))

set_option maxRecDepth 64000 in
private theorem checked : tree.checked 18 513 3 {2} = true := by decide +kernel

set_option maxRecDepth 64000 in
theorem cover_18 {N : ℕ} (even : 2 ∣ N) (lo : 2^18 ≤ N) (hi : N < 2^(18+1)) :
    sieveWins N ∨ ∃ d ∈ ([210,330,390,510,570,690,870,930,1110,1230,1290,1410,1590,1770,1830,2010,2130,2190,2370,2490,2670,2910,3030,3090,3210,3270,3390,3810,3930,4110,4170,4470,4530,4710,4890,5010,5190,5370,5430,5730,5790,5910,5970,6330,6690,6810,6870,6990,7170,7230,7530,7710,7890,8070,8130,8310,8430,8490,8790,9210,9330,9390,9510,9930,10110,10410,10470,10590,10770,11010,11190,11370,11490,11670,11910,12030,12270,12570,12630,12930,12990,13170,13290,13470,13710,13830,13890,14010,14370,14610,14730,14970,15090,15270,15630,15690,16230,16410,16710,16890,17070,17130,17310,17610,17790,17970,18030,18210,18390,18510,18570,18930,19230,19290,19410,19590,19770,19830,20190,20310,20490,20730,21030,21270,21570,21810,21990,22170,22290,22530,22710,22830,23070,23190,23610,23910,24270,24330,24630,24690,24810,24870,25170,25590,25710,25770,25890,26310,26430,26490,26610,27210,27330,27570,27870,28110,28230,28410,28590,29010,29130,29310,29490,29730,29910,30,462,546,714,798,966,1218,1302,1554,1722,1806,1974,2226,2478,2562,2814,2982,3066,3318,3486,3738,4074,4242,4326,4494,4578,4746,5334,5502,5754,5838,6258,6342,6594,6846,7014,7266,7518,7602,8022,8106,8274,8358,8862,9366,66,78,102,114,138,174,70,110,130,170,190,230,290,310,154,182,238,266,322,406,286,374,418,506,442,494,646] : List ℕ), d ∣ N := by
  have result := CoverTree.band_sound tree even lo hi checked
  have eq : tree.leaves = [210,330,390,510,570,690,870,930,1110,1230,1290,1410,1590,1770,1830,2010,2130,2190,2370,2490,2670,2910,3030,3090,3210,3270,3390,3810,3930,4110,4170,4470,4530,4710,4890,5010,5190,5370,5430,5730,5790,5910,5970,6330,6690,6810,6870,6990,7170,7230,7530,7710,7890,8070,8130,8310,8430,8490,8790,9210,9330,9390,9510,9930,10110,10410,10470,10590,10770,11010,11190,11370,11490,11670,11910,12030,12270,12570,12630,12930,12990,13170,13290,13470,13710,13830,13890,14010,14370,14610,14730,14970,15090,15270,15630,15690,16230,16410,16710,16890,17070,17130,17310,17610,17790,17970,18030,18210,18390,18510,18570,18930,19230,19290,19410,19590,19770,19830,20190,20310,20490,20730,21030,21270,21570,21810,21990,22170,22290,22530,22710,22830,23070,23190,23610,23910,24270,24330,24630,24690,24810,24870,25170,25590,25710,25770,25890,26310,26430,26490,26610,27210,27330,27570,27870,28110,28230,28410,28590,29010,29130,29310,29490,29730,29910,30,462,546,714,798,966,1218,1302,1554,1722,1806,1974,2226,2478,2562,2814,2982,3066,3318,3486,3738,4074,4242,4326,4494,4578,4746,5334,5502,5754,5838,6258,6342,6594,6846,7014,7266,7518,7602,8022,8106,8274,8358,8862,9366,66,78,102,114,138,174,70,110,130,170,190,230,290,310,154,182,238,266,322,406,286,374,418,506,442,494,646] := by decide +kernel
  rwa [eq] at result

end PrimitiveRootSums.Cert18

namespace PrimitiveRootSums.Witness.Cert18

private def mask : ℕ := 0xb7d179681be0a7a10ce608f14cffea50afd39a59245bffbdf693d70b90e9f5290e3f3207dfbb1a846ae30dd5a0d15624eb7bbf2afbd475edd69edb0e5ddc2aeb5527f60251e309b8ca6954052ecebde40c7f814e7a8e177184db0f824bcfa569b61e9feb556ac85cb3f9603d84d4027d5e50e4d87eea836597d939d5a417eb50cd1f89b1edad20531561e05ee10dfbd68f9888c7ec39e79b3ad7114ce5331fa90a6f89ab8848a2d994923d086ba0b993c32
set_option maxRecDepth 64000 in
private theorem mask_valid : mask ∣ Nat.factorial 1021 := by decide +kernel

private def rows0 : List ProgressionRecord := [(210,[0x189bca1b63caad,0x94398e04785825919,0x2951930646e1ed44a0917073,0x1a0b6b242c12d36a25,0x14a0a7c28bc07888438a02fdc5,0x17863193a24ec894258b0358c0199e5,0x1f0b60a64c8f0178c015c55,0xb857c55,0x602f8c90d047f93f943813de4cf9,0x1a097412c148cfc9,0x11946e1cfb285c25de918033,0x1d48f00788c39a09178331188b,0xb84bbd39e496898059d9,0x2329d5189c50e84f,0x14b1c6fc8602f8711584f,0x3f0761a59c8c9,0x1048cc17a091587f,0x952464e2fa5,0x5123415f0a44ca09,0x9047a328241a8f4399101dd19,0x4b39e436f311a8b3,0x2ad412a2764b29218df0f063,0x8827fd92328249c07cc4d19,0x519372220ee8245c2af44931,0x5a88c4385c239d91804f,0x7250487839c291981b,0x4127e48a8e9,0x5c06ce4a85,0x1fc87831a091d89b,0x16d45e03ce48b027bb5,0x2c0f6210bf15496f05,0x96564bd91d3154d6cf9,0x2a0d6250b68c62a829,0x9930c65286d,0x8328244622c38ad91d037,0x421dc4a22c600fc6c06c8aa051300b,0x8244217c581fd9cc79,0x18245e0dc681fc4611d4a8f047de5,71775],0),(330,[0xeca3811e3643685c2bd191501b,0x6e1ed048d90f877,0x3f21a0b6b6412a25,0x25572ac4f4c051606b0d04b,0x1c62adb5,0x3348f94123243c18de4a09,0x764f88c019a15,0xb04716b0a5649e5,0x6a13c3e16c5222f3ca890b8570b84b1588f,0x35a9d764871,0x1797d28d831c85,0x13244ca09,0x1ab44e15feaab12203b,0x1b948637c78989,0x2e0ae29504989,0xec8d84f8b516057,0x6da3a4e4d191e83b1305b0c04f,0x38a3b13632564a05,0xb645c0bc5813c8afc9,0x234f39792825ea8bc5392d,0x669053054e29c9,0x260b7dd464fad,0x3921a71a8c01fb29,0x8247c1dc14c490c05b],0x8c27a091e08b0b04f),(390,[0x8c8e047c791b07b,0xb04b1609b413b242612d4a8883589c0792d,0x3412c368e913063,0x4128243e16d0a9690b057,0x827e4c491e83b,0x11955a220d63006712544a09,0x7e73c85425e89,0x1f252c8ec19c55,0x1b0631185b1587f1923f076f24e2e95,0x9843c4612c4c8c815e350f05f,0x7242411d049101dab9,0x13a894278b04589c078a83f87025e79,0x3247c29e568b855b89,0x7a0ee8c9c5,0x1e0ae170ae8244e1ccd6ead,0x8aa091380b1d89b1300f,0xc213d048a42d9f9,0xae44a18c541ac2411d828d9,0x8544c16e029c9,0x1b9220df38ace71a915,0xf25048f0458842b8c03fc55],0),(510,[0x330be1a0b769656a09,0x5371504b251707b,0x22a8dc1dc551385f110870d057,0x2c9412764561eff2a09,0x1648a40d8f007e890b84b,0xda097728ec198742dfa5,0x8c869,0xdc5fbc945b2a45026f1ad19,0x2a0fefe756b89,0x2e156626fcd19,0x1c488835a2d172714dccc9,0xa3205474e85,0x184278c02b8842fe85178a70e05f1780f,0x3f10984b1286338a71474ac9,0x71594c191a88b0e85b,0x650b04b0f077],969),(570,[0x1191d047,0x1ab62a88843898318a50a847,0x8d30b704cc9,0x441aef4a4545a81504ac9,0x2b9192b26f48f0079ad,0xac3f829413bc436a75,0x1a0af8922671a9c9,0x4b26b48c9c9,0x1d22801e724f4b89,0x16c8c019ead1305b0f84711887,0x413f24662bc0aed9,0xc938ab24fcf39,0x2150e85b1d0371787b09047,0x854681fc581fce2a09],0x1a55049c9),(690,[0x651380f0d05b,0x99230167e243412cd6aa5,0x10484c25931,0x22a825feb3245c8982d8711b873,0x3c91a84f,0x1923d0e7326429c5,0x2e13cdcd1910863,0x2e44c16c3a17de48a5,0x51209504c8517063,0xa464a09,0x26017c144c16d04cc9],0xece093131b5048291085f),(870,[0x6cb25,0x824600de2ade9180b31284b,0x7b9512327e4a59,0xd831a092337e4c48a445de9,0x14a8482385825db9,0x25687c3d9c9,0x48239191981b,0xc9573794fc8a03fa89,0x2569106f88c45ab9],0x264f6d),(930,[0x11b44e03c7006ed2a95,0x2612c0a86023c99,0x4e15f5c87c2f85c25aa5,0x2b0fe8255c871,0x1bc71cb890f863,0x74a09413c14dca09,0x16e49685c2bad9,0xd0477e28e5029c5],0x149d90a84f1803f),(1110,[0x164b25c6246504919,0x8544e16cece89,0x368351488b,0xd68b0258980788825d19,0x8245c8b57920d656cf1,0x1d30b5169c50b857,0x6720a464ee5],0x4612c1486d),(1230,[0x381ad12969,0x3ca0943e15d0aa59,0x1501b7927262a9c5,0x71594815,0xe6582a091187338b125e49b9,0xac1cc740dc3415d04854279f9],0x3b23e772989),(1290,[0x4e13c581ac3285423a0917897,0x1a0973e4ec9e9,0xa5504ab90f85b,0xe4eb11b00f17837,0x1e48bc078e9,0xae48c9c5],0x1a07f),(1410,[0x12644e13cc491942a4b65ade5,0x968682b8c02da09,0x8e4fc8d427a09,0x5c15d44b290f047,0x455e0a055229c9],0x3b2f25c2a09),(1590,[0x6b904ba25cca2d1501b,0x3b0661a096857e4a2d,0xf2504a09,0x17a43e1dc329d90f87b,0x4491981b],53),(1770,[0x220be8b4e4c19,0xe4df9,0x1c09ea243416e2aec9,0xa8358a03f9898aa71756c29],0x28cfa9),(1830,[0x8d282502b991707b,0x8263c931412b24648ec278b9,0x1049c51507f178370f0571701f,0xaf27946606c74e851701b],0x34a87831915)]
set_option maxRecDepth 16000 in
private theorem ok0 : rangeCases 18 (rows0.map Prod.fst) :=
  records_sound (r:=16) (i:=18) (by decide) mask_valid rows0 (by decide +kernel)

private def rows1 : List ProgressionRecord := [(2010,[0x22d02a4663c9f1,0xa331e43a13ce29f1,0x4121709e716c48e9,0x2942a6268c92d],0),(2130,[0x5921d0e68b6f498918033,0x1ab43c15c7c2ff648cc179d9,0xb831a091981b],0x982b86d3084f),(2190,[0x1c5110870b857,0x8262aa750f85b,0x3e4a09],0x740cdc2fd51287b12863),(2370,[0xc02d815462b6412919,0,0x104871160770e04f],0x1e48e819a09),(2490,[0x3c18ef486d,0x3e14eec45026d9ce89,0x6a2f14e194e2878398e9],0x104989),(2670,[0x4f90f857fcb0660cd19,0x669b728e4e292c3da75,0x1158f2794662bd92b6d],0),(2910,[0x2890e2814780be428e00dc79,0x1264682bd4ace9],0x1e48843d92d),(3030,[0x251086338a29636b25,0x1e83b7ea9641a9ad],0xe4cc9),(3090,[0x264b05ae32154aa09,0x1e0c6180b7ac45406c34fc9],0x104898059a9),(3210,[0xd4e2a05,0x8aa458335b65688c43ca9],0x304868239ad),(3270,[0x84319ad,0x825049c913857],0x1aab9),(3390,[0x8ccc940a1f0b7066ca825,0x8aaa27b69c91104b],0x13262aa05),(3810,[0x33ccf9,0x2e05e825e4f31],90239),(3930,[0x7b90c05f,0x38a210be824c4835],45135),(4110,[0x1f0c64b0f6625e4c79,0x826b6bf5],0),(4170,[0x71412e8902a324e28c019aa5],0x4c25c1980b0b60c8602da09),(4470,[0x5825a2d],0x6262a8b03da05),(4530,[0x5c258a82387439c19],1225),(4710,[0x1f0b6824f29c9],0x230966a4421ef6ce69),(4890,[0x189762627d28b9],1965),(5010,[0x4c8b857a051105f],0x16e592cc9),(5190,[0x3b27162a825],969),(5370,[0xb03bd794127e45ce09],1305),(5430,[0x7c2fd2c8ec27c05],0x766f2865),(5730,[0x1185b45a094148c9],0x2612d64871),(5790,[0x3c17f5c8682bcb5],0x8aa09),(5910,[0x108631d24c21e824d6e69],1545),(5970,[0x5724c7c2a15],0x3b68351604f),(6330,[0x1701f17897],57423),(6690,[0x441dce28a40dca50a847],0),(6810,[0x32632969],88135),(6870,[0x17945e0cd04865],75899),(6990,[0x824fc8682da090e06b],0x3ea86d),(7170,[0x1465c49e9],0x982bf05),(7230,[0x312fe5188682b84c25a09],0),(7530,[0x3d98aa1f08e824c4e31],0),(7710,[0x94a624600cde49f90b0570b04b],0),(7890,[0x214a1517073],0),(8070,[0x5927668cc49],0),(8130,[0x15e4329c504b125368d9],0),(8310,[0x3c18c3e1dd4488431e89],0),(8430,[],0xe29380fa09),(8490,[],0xf52f56f488827878238c019a95),(8790,[],0xa328262a89c2d829),(9210,[],0x1126b88d8078602f825),(9330,[],0x3a74adb5),(9390,[],0x1124e4908199c51a097),(9510,[],0x4421c0a8ac3ff65),(9930,[],49223),(10110,[],0x16096824eca09),(10410,[],0x3428b045898078b5),(10470,[],0xa5624858238b9),(10590,[],0x8c2f88c3985c2baa5),(10770,[],0x5812c3e17c600dc36a35),(11010,[],0x3c960a8275c931),(11190,[],0x11538ae667889c2ba2d),(11370,[],0x2a13c4e1cc1a8d459a15),(11490,[],0x8243c15d04a6d),(11670,[],0x28926877),(11910,[],0xd057263f5504a09),(12030,[],0x15839f65),(12270,[],0x6ca2d),(12570,[],0x3729ad),(12630,[],0x3e48c86d),(12930,[],0x1b945815c14f89),(12990,[],0xd84fe391280f),(13170,[],0x455b6b46778f6d),(13290,[],0x1085719315504a09),(13470,[],0xa67c8742b931),(13710,[],661),(13830,[],0x36f05),(13890,[],0xc91780f1d047),(14010,[],0xb65048a5),(14370,[],457),(14610,[],0xf047a451305b),(14730,[],0x64cc9),(14970,[],53),(15090,[],0x7f50e04f0a847),(15270,[],0xe4919),(15630,[],0x40a46756cad),(15690,[],0x11c84823a85),(16230,[],0x2a13d029c51985f),(16410,[],0x9805c2d),(16710,[],0x5406e42ac9),(16890,[],0x264a09),(17070,[],0x7c2d8c90c05f),(17130,[],0x164c71),(17310,[],0x164a45),(17610,[],0x4ad11087),(17790,[],0),(17970,[],453),(18030,[],0x1324dc89c2fd89),(18210,[],0x1b83b),(18390,[],713),(18510,[],0x1448c9),(18570,[],0x7e34655ca09),(18930,[],429),(19230,[],0x4850f063),(19290,[],0x364ef1),(19410,[],0x8a829),(19590,[],1673),(19770,[],0x1d9413f64e492d),(19830,[],0xe4825),(20190,[],0x8246013c4ca45),(20310,[],0xe85b0b8471b07b),(20490,[],457),(20730,[],0xe4ee5),(21030,[],0x8248ca09),(21270,[],0),(21570,[],0x1e91106b),(21810,[],0),(21990,[],0x1400f1609b),(22170,[],0x104d19),(22290,[],0x2368e9),(22530,[],0xeca2d),(22710,[],601),(22830,[],0x1155e4a09),(23070,[],53339),(23190,[],0x218969),(23610,[],1017),(23910,[],521),(24270,[],0x2fc86d),(24330,[],0x2f2a091e83b),(24630,[],1893),(24690,[],0),(24810,[],0x1f90f877),(24870,[],0),(25170,[],649),(25590,[],0),(25710,[],0x116aad),(25770,[],0x1787b1106b),(25890,[],0x1c48d01b919),(26310,[],0),(26430,[],0x71474e89),(26490,[],0x1f10a84b),(26610,[],0xc00f9f9),(27210,[],0x10a8702f9e9),(27330,[],0xf4ab1),(27570,[],0x6015ccaab9),(27870,[],1477),(28110,[],0),(28230,[],0),(28410,[],0xe28c9),(28590,[],0x7c2b871),(29010,[],63611),(29130,[],0x1a88b1902b0f063),(29310,[],809),(29490,[],0x8c258f9),(29730,[],453),(29910,[],61559)]
set_option maxRecDepth 16000 in
private theorem ok1 : rangeCases 18 (rows1.map Prod.fst) :=
  records_sound (r:=16) (i:=18) (by decide) mask_valid rows1 (by decide +kernel)

private def rows2 : List ProgressionRecord := [(30,[0x2328274c8a80daad,0x360f63a08ec9464a95,0x2e15c5011cd6c791385755b46582a09,0x50a6e6568d01f86d,0x9831de5,0x12a0950aac60c86d,0xb4bd946c989,0x3416c8ca351107f,0x7006ec48e047d890b04b,0x1400b8327c4e4f65,0x2f12f2d7b2ac9,0x14a090f877,0x2ca89439919,0x152c792627149687031f2d,0xb8398991985f,0x82698a45,0x8244e03ce48d9,0x169c2aa2718825,0x10645c1ed168f0058dc3d865,0xe459a95412327c4a151106b,0x160ae130971b52ca2d,0x982db250d22e76cb39,0x1506344a724c4919,0x215412ac4780fd36ec9,0x5826df8825,0x3013d6c85423858258703584c25931,0xa554a1508e4b564a6d0f063,0x98318e04b8682d835,0x4551d2f26e29ad,0x1b6249c51405f,0x9a1dc5e03c3688843b99,0x1f9f0a5a636829,0x523c62abf5,0x3017c348a5,0x220be1943415fb4b6d,0x4b5188c0198682591467c55,0xf1230067ab5169e5,0x25096724581ac4e1dd04ae9,0x2210e7a4601dce2c05,0xd12624602ce429d9,0x2d3294648582bab1,0x17863893067b6cc9,0x2b91384f1385725a914cad19,0x4b15412ee5,0x30056824e485c239c5,0x18264ca051e02f,0x4da8575c89c2f8d9,0xb6a1808e85414e89,0x2455137a62a87c2d9e9,0x3a1cc2e12c988dc1d8b017a09,0x209be22509f154e2a09,0x1d30b40aa05,0x11a5528c01bf65,0x108739d90b047,0xe2871,0x412465048b857a09,0x4c02de48f41dcf9,0x1f943e1ed64bd945b127728f10e04f,0x1587b4135c504b05,0x45bf241aa45,0x30487831a450d047,0x3a1cd04a091929650484c259d9,0xb8570c05f3122909e814caa09,0x10482960bcb504fc9,0x3051f2714e4919,0x6c89c2de694122d504f65,0x3250aac9,0x32544a2d,0x54a2701e2b0fff545ca89,0x655228d04bc790f857,0x210c685624815,0xec27de918033,0x10485c258f05f9f1,0xd13d945c25ce4a09,0x1f0bf194ec888358251b873,0x19282438aad1805b,0x982da89,0xd68bc199191188b0f063,0x412c145c825,0x313324461cd449e5,0xd0571504732b214128f007cf9,0x582b93c67ba9,0xa02deb91481b,0x210ee82564fb90d04b,0xd122d4600ac6cc29,0x1980f1300b0a84bf4b1246487c2d9d9,0x2642c11c968742d995,0x3448682d8c9,0xc9bd3fd44e15c5623f3c8b9,0x96249c51e873,0x5c2bac9313324fc8682d85c25989,0x9b74ac55,0x1d8330d205582e591280f,0x5128b43e11d22874278c9,0xe2a595739e40aee5,0x4622911682504b05,0xd0a9d43e16c12db5,0x464421cc64f6d,0x3d48d427835,0x1c4c4ab91584f,0xc2bb250486d0c05f1805b,0xae44c02e38df9,0x4131559c92d,0x38bf2452a750b047,0x2393926b4fcc71,0xd2b3a43a15e3685823c49,0xc1272504931,0x4b0f632522a85,0x1adde27159c9c5,0x1a5048982b8b51106b,0x3f0767663cbc9,0x19282544829,0x825c48782f919,0x209d732160c9c51587f1587f,0x2e13c4616d048a02bd19,0x7146c18d048151982f,67683,0x14aa45,0x782f88825d191604bb4a72504cf1,0x455d93467d2a39,0x209c6b7968c9c5,0xc8159c5,0x1c48a80da45,0x5026c8c899,0x254c6d,0x1168e81987c31a09,0x1048991184b,0x11245cc852610f,0x6891326547c2fc36a09178b31300f,0x2801e2901f0a664a091701f,0x22adb91a0af,0x1448b99923406f155e4ab9,0xf0570b04b,0x23244077c146e2fe8c815,0x5635b5c48f4399ad,0xc950a82504a09,0x1048bc1ba094b3f541ac99,0x25a825229c9,0x3507f465c4a39,0x6246c03c748482389c2ba09,0x3e28241a94c3f9c9,0x1ab5648d459a95,0x7e31b46007c3c11d64eb11604b,0x189e628563c919,0xcf26b4d686d,0x1c0976550abf9,0x12cd79c729b62aa45,0xd6c48b04d878318f1,0x36491c51b291507f218df,0xb045bb11380f,0x8b43c15d229c5,0x14644218e2aa89,0x389793bc7729c5,0x1e91284f3d2ab45421d04a09,0x160ae9d68cd19,0x104a451488b,0x825cc989bf21a0b6624e2a09,0x654e49380f989,0xdcb89ae246678a09,0x1898abf65fa87c3da09,0x1d485c2788827a89,0x1187b1588714a82744931,0x12b504dc50e8571400f1501b170ab,0x7027e6917057,0x32504a09,0x441dc7c29c1a9b9,0x209a326e4e4a09,0x6cbc921033,0xf24581dc6013c64f6d,0x7643011d04919178ab,0xe21708e3c6648e9,0x2310e6e45815d04a89,0x4421cec8c04b8b5,0x1f0afc146c27d6cac9,0x3b2714f88602dc490f847,0x32a09,0x1808f0b4e28882d8b025860278742fc49,0x8c8982dd191981b,0x852826568f41da05,0x1464461fd0488c398b9,0x3c1cd028f90f87b,0x6833d049c9b8ac1504a09,0x1ab5168e9,0x32ab648aa051106b,0x180331287f,0x1b687c3b9f935ae2474d6d,0x1048b8319c5,0x20590ba1542ad9,0x9c3d89c398702d919,0x455392b2504a85,1593,0x106592a09,0x2e15d64ca91e02b,0x2e0361e0ae82504ed9,0x3a4649c51400f,0x2f4ac91300f,0x25a824e28651d89b1a87b,0x8928244a13ce2b05,0x1b2438a45,0x45a7e62489c05a05,0x1208e62504a090f063,0x1fc815,0x1f11087b9923315f465d4825,0x1f2544a09,0xe6432a15,0x1604f412ed42a12c8a9d9,0x2985a2f01ea24781ace4a05,0x2248b817db50f85b,0x3817d6ca091407f,0x7e4e2854238782bc2d,0x82496bf15927e782a95,0x2f14eae45216f76c55,0x5427db9,0x1d0b61e0c6b25eae85,0xd0af26368842fa09,0x1d8771607b18057,0x1ce5648c9,0x3f2824d698427919,0x104ac93126b634cf9,0x115892a262ade5,0x1c95723a60c9c5,0x24538ab243813cd4bd9,0x74a09,0x38a1e0ee964e2df1,0x6958ab21544c15,0x19a704a091b3b95e4829,0x1898aa32414a09,0x968cb05,0x1208e8c43e1ece29d9,0x1048942dab9,0xb248c8a835878319c5,0x40a624e2fad12863,0x4a58ab624369a91981b,0x4b28e55c8c9,0x1509e8b4e484c25c31,0x3ca1a0af1e602cc9,0xbc3d85425919,0x412fc4369a9,0x3ba9c51983f1400b1d037,0x3603671464ad9,0x4c16c4622cac1cc3c15c3892d,0x7643a16d04ac9,0x351170c782b29,0x36c1945b5e4e48bc1d835,0x313d96b6a15,0x19488c35c490d0471300b,0x38a32414a05,0x8c39915,0x413ea434bf11b01b,0x6351288b1287b1300b1803f,0x1a0af964349c5,0x1c948a210ee7148abc90a84f,0x76654c7919863,0x2a0c67143016e2ab39,0x3c18d1c8b03fc4948a8263c8e9,0x648d00da091085f,0x714148783b9c5,0x1b913057220df,0xac23cad313c17ea87423a09,0xdb1247823c7c1dcd6de5,0x236d89392a2664a09,0x22a85827a95,0xada625ea88c23bb5,0x1b948a8c03f858278d03fb85,0x5e0dc149c50b04b,0x1e4c8542b32624e09,0x1609e210ae764e48f90f077,0x1db6b68f0458e81988c2fd19,0x3b24641a865,0x4c25a09,0x4122210e6574aac9,0x4c91184b1184f,0x455e4a09],0)]
set_option maxRecDepth 16000 in
private theorem ok2 : rangeCases 18 (rows2.map Prod.fst) :=
  records_sound (r:=16) (i:=18) (by decide) mask_valid rows2 (by decide +kernel)

private def rows3 : List ProgressionRecord := [(462,[0x1f2454b68e047959,0xd05bf92894288dc3dbc9,0x2c91606b0f8531604b,0x3244616de492d022364ac9ad,0x693194600cc368c9,0x5c2581540a0543c12d3a915,0x7b57a871,0x2d3e957a96d,0x2b11e440762643a16d0286d,0x2db2448637c0ac51,0x10a43416cb69d50b85b,0x3293923979a8b515053,0xec4d8e51187f,0x1496a051604f,0xa3406e0a6c4919,0x441cc0aa35,0x1915ea8c01f899],0x281331300b),(546,[0x23244428e0478b025c790a04f,0x4123642c12c421cc42a950d047,0x2887c2d9c9,0x39230066827e488c2d885,0xcf29d6ec8c9,0x1781fb8b11408915,0x3d213097b14b4a251a85b1f83b,0xcf25d42411c3a1cde29101ddc5,0x4c11c5c2ac4012e8cc51,0x4127545414c02851,0x3b13632428b29,0x648842fc09,0xd94541ad6c85827811,0xce52c915,0x50266b944e06de2975],0),(714,[0x28a839a091604b,0x10a5ccdc5,0x4121f0a6827f2c55,0x3017e8c8f007c150b84b,0x1a508851,0x10a1d0b7c2654ec5,0x2e1567568c8d9,0xf16d681117817,0x4217cb6a051780f0b04f,0xd12b2408dd9,0x514da0a438c1911073],101),(798,[0x1e0a61a08e270b63c48c884278c9,0x2813c8ca950f04b1607311087,0x4517637a502805,0x275a337a464a751e00f,0x3415e7a47a2ac561fd6c851,0x170b6b652ce99,0x1488c43919,0x3817ce49ad,0x1d03706b025648c9,0x340feac4ba8b03f829],0x8c8c9),(966,[79955,0x108538050a2267229ed,0xc05f06b7646e1cd18919,0x8c9151781f,0xa32626048f439dc5,0x3050a2196289c9,0x53da402a091085f,0x842f8a00d8991300b05391664aad],0xc8e09),(1218,[0x1284b0d047138631604b,0xf93154d6ad1,0x2091781f3db7e5448b00fde9,0x210e64650285109047,0x7003c64bc51981b0f073,0x8c45a09],0xa04cfa286825fd1),(1302,[0x224309f8c5cc851,0x4c85c258943585023c99,0x564428ac3f871,0x2642811c64dc5,0x13302472a09,0x12b4600fcc89ad],201),(1554,[0x2f09eb246c8050a04f,0x3814e28899210a7,0x34902a2e4f4851,0x1609e2d4029ed,0x6d672714748511085f],0),(1722,[0xa2016e2a25,0x293127145807d449f9,0x373a5594ec5,773],0x3d5d22054388e81b92d),(1806,[0x9f2464581ac4e14d04805,0x1b2935,0x2c48c90da5b5648c9,0x171604ee51780f],0x1a07f),(1974,[0x932266f28c9,0xac67892d,0x1c98a2170b6ca5029d113087,0x2648af05],0),(2226,[0x1f244616f44851,0x42d19,0xc91c00fd22744eac19],94287),(2478,[0x4013c428d9,0x130472b2270369b6fccf1,0x1b22a0d68140a8982fc29],0),(2562,[0x28c29,0x83221592a09,0x8a9d51d27245c06f04a09],0),(2814,[0xe84f1ca62442815,0x2d941204628935],0x385e8a4b724e91),(2982,[0xf14c88b0258850f047,0x6606c5414c660bc14af5],0x1aaa59),(3066,[0x445130876920144421dcc811,0x194a09],0x23391402dd9),(3318,[0x7aa5b464a95,0x48238c9],0x4c8c9),(3486,[0x130176737a44a1ac42ad1,0x3c1ce14815],0x5823915),(3738,[0x4ebf94e2c190f047,0xecc09],1145),(4074,[0x3415e215448c91b23c05e0140ac79,0x6a0542c13c5a815],0),(4242,[0x2811da4991],0x1eae45053324288682da59),(4326,[0x78a1a5a4b0578a2154a8c9],0x9805878318b5),(4494,[0x9522602e5b40a89843899],0x1824289ad11887),(4578,[0xa2f5428989],0x36851),(4746,[0x1087302a4647287c2dd99],0x1029d5),(5334,[0x398915cf22154a851],0x1a8b03f991),(5502,[0x1208e6242888027805],0x1d91085f),(5754,[0x8c3fc0926a815e4b11],0),(5838,[0x312ec464c99],0x6825c19),(6258,[0x5164a82428899],0x764648051607b),(6342,[0xb84b0f853],153),(6594,[0xb644e06c429e5],5),(6846,[0x19274cfa5],0),(7014,[0xe8a5644c811170af],0),(7266,[0x1826e2805],853),(7518,[0xe48982ff09],0xc8b85),(7602,[0x1808e05402a09],0),(8022,[0x754368c9],0),(8106,[0x158935],0),(8274,[0x1927444c21db28bc2796d],0),(8358,[],0x6cc091604f26a74544f85),(8862,[],0x324c4851),(9366,[],0xb827c5111077593144d6e31)]
set_option maxRecDepth 16000 in
private theorem ok3 : rangeCases 18 (rows3.map Prod.fst) :=
  records_sound (r:=16) (i:=18) (by decide) mask_valid rows3 (by decide +kernel)

private def rows4 : List ProgressionRecord := [(66,[0xac8051501b,0x1a42813c2e15c12d19,0x3643c14c36a09,0xe047a05,0x692dbd948c805,0x14c48a96d0f877,0x3e45216cdcc65,0x412f246ca29,0x1a17248291b87b,0x514da7145e28fe4805,0x146648a25,0x1155b2727e4825,0x2f50d05b,0,0xca0a4fca25,0x10a8b0258c9,0x1606b0a04f0f8530d04b,0x7a4e2c05,0x1a8a09392ac4148c9,0x11904aae4e2c49,0x455c4ac9,0x455b6a46402811,35245,0x565e8959,0x88711e27b46c811,0x7923250492d,0x16488c2d8d017c19,0x3241487831cc9,0x19275504c29,0x8e695123e5bc829,0x1b4028c9,0x85552f69,0xf8c71a5230066724c896d,0x3b2045a4c65,0x194c8825,0x25a8a48a8b007805,0x726249e5,0x4eab24288c9,0x5a87825c290d05b,0x2502af144285823874279151184b,0x1c481585a725028ac47f65,0x4285c2bb510b84b,0x19e5449ad,0x8c87c2d9891488b,0xd427854298e9,0xd9209438bc5,0x275412bd514865,0x138631e2f140887c359ed,1417,0x18916a6b408bf9,0xca19428b05,0x8243017e42a05,0xd91b063,0x1508ebd4b6f59,0xbca30016647d2bc9,0x914640ad0a969,0x19724de5,0x91502a0904bd6436b11,0x9923644c8150e85b,0,0x2203b,0xfaa1b43014c5623d58e49,0x304a45,0x824e889c2bc49,0x356c6d,0x14c4cc9,0xf102ad262885427811,0x1c0bedb46490c6fa09,0x2a14e489d5,0xba30577296d,0x1f28d44a16cc892d,0x3f16928242e16c12989,0x3aa2701f024748d9,0x52294b6ee9,0x3416c6c8d917057,0x10d6148ec27a45,0xc4811,0x160571505348a62502b89,0x1b09f3f2045048b5,0xe6aa94ec9c90f853,0x4c16d64a450c04f,0x4a3968c9950f0531e83b,0x72692805,0x8ab29,0x5823e64b896da04474915,0x1e0a6230fe817d4b11,0x40a04472ac9,0x454e29c9,0x812325049750e863,0x16d4e28691d89b,0,0xc48602792d,0x413f25a8885,0x10245813c02915,0x456c92d0a26d74caf51702f,0x9685829a05,0x7aa72408969178a7,0x191792195048a40d805,0x2321979ca05,0x45362634915,0x44e4b05,0x20a9c54120a43692d,0x2b02ef17348290f873,0x251a037,0x19209412805,0x7a93921b51a87029fad,84169,0x54c4b85,0x40a047ba989,0x8878298982d9c5,0x28942b624441cd94a05,0x25a1b414b51,0x122a3504a2648aec5,0xd20471a8c01fa09,0x1ea829392714c8825,0x3d302624bc90c05b,84069,0x3e0efad4b686825811,0x191588a09,0x1028602d92d,0x2c488578a260166548a851,0xe14c48f04585827b05,0x104915,0x1e0ae724a04cc4613d648c9],0)]
set_option maxRecDepth 16000 in
private theorem ok4 : rangeCases 18 (rows4.map Prod.fst) :=
  records_sound (r:=16) (i:=18) (by decide) mask_valid rows4 (by decide +kernel)

private def rows5 : List ProgressionRecord := [(78,[0x728d83d8250a04f,0x20910a8b5a485027c79,0xb02589c07c85,0x428111c08f,0x8c835,0x922016328e46b92d,0x45c489c07c45,0x2612d4a8291106b0d047,0x85d921409fd662aa95,0x58258b04d88439a091400f,0x9831a15,0x1b44288c2d8e9,0x145e296d,0x4121a0979246cbd9,0x34a9c50a04f,0x3a12cb4a090b057,0x3c1dce4805,0x19504851,0x4121f0b6854e4bc5,0x904748a8246c851,0x9402a890a847,0xec8f41dc55,0x7c91185b51271442c49,0x825d4aa5,0x2154a8291d0cf,0x82a04522a09,0x1b516a89,0x1729c92da30067965a8c49,0x232ab4441afe4b49,0xa04f232044288c9,0x23765e4e89,0x1e89b,0x15097a253ab11,0x1b5cf21e08e64568bc5,0x3513f22e604a09,0x2d91d83322b0662abd5,0x3c9022964f6b25,0x1388f160a7,0x270f7115e2a09,0xb6899f92826e2919,0x2f03ed274ab85,0x715c4a09,0x3247e0ec28bc9,0x421dc561fe14c49,0x6c18d22bc91185b,0x1048782f8582b8f51a85b,0xc8159696938d504a25,0x14762899,0x4c21e7a4e4f591184b0984b,0x39624899,0x17142e13cbaab9,0xa55a89101d919,0x825e2bd5,0xe484823a950e873,0x1228052da14564975,0x33ce89,0x4127150ac510e04b,0xb045d191380f1507f,0xba20143a16c14805,0x250b69d44c25c36894279c5,0x17a8ac2fbc5198bb,0xe16428802588c2db89,0xe244c11e568b855bc9,0x1d84fb121447c29c648d9,0x146489c47b85,0xa242a14c5414c9a969,0x6825811,0x714ba805,0x2ad1e83b4134644c25c369d5,101,0x102594ead,0xb23294d6a2d,0x1921e0a6270e691428c09,0x104991,0x8443c15c2e15ce2c91,0x1c4b491d89b1300f,0x2151380b,0x8a860278782985c29a09,0x454561ec12c09,0x3a464811,0x1b4fc8782fbd1,0x648a42dbc51085f,0x48a75504a09,0x20498427da5,0x14408bc5,0x1609e2143c15c02c49,0x1155b23641292d,0x4823b0515817,0x94318582b8651506b60ad2508c09,0x4c957214504b65,0x570b014d69c9,0x54278c9,0x982d8051b8cf,0x42b624e492d,0x29513857,0x2898921f0bf125c4915,0x2594d264624e35,825,0x441be5d4e29e9,0x1e2b5155a0d4dcf95,0x3016e2a9c9,0xb6b511807f,0x3c116824368842ba151185b,0xf6402ae51381b,0x602bbc9513154a04cd04c49],0),(102,[0x94b6a09,0x102cad,0x3416c088b025da5,0,0x2a0e68246617c289c5,0x3e4a0900a2e0f702412b89,0xc960ac55,0x1cd62aa09,0x22d2b2f16e2995,0xb6d1138a0a5ccc05,0x1a692e490d057,0x76522989110871a03f,0x464e2805,0xa89c2fc29,0x8aa370770662a871,0x128b03b87c298ec1596d,0x3da01504805,0x1d9e8aa95048ac3dfe5,0x443e14d8885425919,0x20988a32564a09,393,0x415d127542e12cb68782b919,0x328c9,0x1e00f,0x4d5648a40dd19,0x135ecb1243a16e228602ffa5,0x8a59c8b9,0x23aee51d8331381b,0xa25641285c27bc9,0x4221b464995,0xc48112da724c4a29,0x1028a5,0x46402869,0x7925d43017ce2a09,0xe123d402a09,0x649c6b46408851,0x1126548a04dec5,0x6aa1d0b629784a2d,0x2e13de4ad9,0x852217249896223717e01592a09,0x71204604971,0x3568050f057,0x7f291504a09,0x1168a83f8f5,0x5c13c2a14c028d9,0x1464cad91,0xa2230b6fc6fcbc5,0xa22e1565d4ea989,0x8c825,0x35117817,0x76d0d04b32a6e664959,0x2da044e29c9,0xf145cdad,0x1106b45b494329c9,0x713024ca835,0xa2014e2e85,0x102602c91,0xf26928e90b04f,0x34a25,0xd8b4640abc5,0x2f51780f,0x2050e05f,0x210bfa14b68bc53e09,0x6109f4b6ec8c02ba09,0x88943b9c5,0x1049c57e23a564ac9,0x164a11,0x128632da71516829,0x2612e649c9,0x344bf1,0x6485c29bc51005f11853,0xd460cd291a88b110730e85b,0x2458927a594871,0xe486d,0x1649c5053d16569c5,0x650f077,0x5132a9b43285829d89,0x650b04b,0x3298900a1b412bc5,0x1e8bd9],969)]
set_option maxRecDepth 16000 in
private theorem ok5 : rangeCases 18 (rows5.map Prod.fst) :=
  records_sound (r:=16) (i:=18) (by decide) mask_valid rows5 (by decide +kernel)

private def rows6 : List ProgressionRecord := [(114,[0x4213c7411d228c9,0x448ced1,401,0xc96934c48c991,0x521a08e9144e16c8c8f1,0x10aa35,0x4542a11c3c14c08d19,0x2210e0142c13c4c18ce88a5,0xf64581cd12851,0xa275689c3fc55,0x45599262402a09,0x725c4a950f04b,0x8c8602fe09,0x23485423c2d0a04f,0xa26b7b2885,0x1564c19,0x454480540ad540aa09,557,0x3c15ef486d2db0c522a05,0x323144ca88835bb1,0x1149ad0f857,0x275312815ea8251e00f,0x5a262464a89,0xb24eada90f07385b7a49ab51,0xae68c8c9,0x2a1d0be4b53a919,0xe24369c9,0x6b408a11,0x16ca09813bc4289d9,0x6491587f0f053412170ae65414a45,0x351e8ab,0x3013f1a9c9,0x824c8a45,0x224b55892844f4899,0x104bc91a0af,0x30486029e99,0x3228242a11ce29c9,0x35a46512c6d,0x31296428d89,0x16cbb5,0xf4b89,0x7242e16c64805,0x1400f053e95c2919,0x134a09,0xe92ea815a8a05,0xf8470d04b11887,0x288982d850279d9,0x356ad105246412c45,0x19518033,0x35a2209e6456c9c9,0x176cb49,0x3621447cb85,0x1539271442a89,0x7c9198af0e05f,0x8a0541332464bc5,0x454e486d,0x1408ece432829,0x389692324fcf39,0x71508c0959232412b89,0x220d4648c9,0xca9f109047,0x2489c9,0x740dc648bc3d96d,0xa6968742dbf1,0x10a0a50a805,0x38a824f4c49,0x32ac9,0x2369751607f,0x2b10d04b,0x10ab891a07f,0x409412325889c9],0x464e88782be95),(138,[0xf2402915,0x194d88682dc85,365,0x19408a111380f,1005,0x1952da295528c9,0x140289c299ad,0xf127b44e1fc3412d04b11,0x264e45180b3,0xa48a854299c9,0x1b226498a09,0x5927b434c09,0x1e0ae7160c851,0x1e8908538542584c25805,0x22d5b246504915,0x23114a465b6a89,0xe244c16c388351b873,0x1aa05193766648b9,0x8143017c4612cc4a45,0x3c58aa09504ff5,0x7242e13c42a11,0x10a9e91a84f,101,0x115792195fc9d91781f,0x210ee3c48c85c2b805,0x1711cba54e2f65,0x324959,0x8ac85,0xb8aa9664811,0x648351e873,0xb6865193025049c5,0x6246ca05,67683,0x46b46504805,0x1921709e6e452a05,0x52a7240a8a5,0xc4bc9,0x1432c51,0xb93a2260b61443a17d74dc5,0xca805,0x2db214b68b831a85,0x182b29,0x1a41ab85,0xa504a220fe82504a89,0x144815,0xa210be824c88e9,0x824ca969,0x224a450da014088c9,0x5332464f69,0x6a20970c915,0xab4c887029a45,0x8248acc9,0x29e0b9144c16e64a05,0x7c2f8991300b,0x1d44b49191401b,0x6d0521944217d04865,0x8da01464a09,0x1d9b1232704989,0x52f24c886d],10321),(174,[0x8aa1a45e21d9286d,0x649d51e8bb1604b,0xe246cc2913863,0x31291472989,0x39a9c9,0x50d047,0xa4602ccb68d01f894258a80d989,0x35a04568805,0x115402de90e05f,0x2a090f05718037,0xf9296664989,0xa272464829,0xe29c9,0x6caa27448c8079b5,0xa0443416fdcbd5,0x5807ef4899,0x5b5448a445851,0x7b4a443efc989,0x193024388bc0fbc5,0x1b0634121a48ca15,0xc005f09,0x32a45,0x5825db9,0,0x10285138aa5748a0909047,0x116919,0x1049c5,0xa943e1ec029c910873,0xe2cad,0x102ac90f073,0xca8511981b0da8e594a09,0x7929b464bc5,0x8c805,0xd5436865,0x5b42411c42a891c00f,0x280fea2428825,0x42a7e4c8805,0xbca32428995,0x8120a69689823ab9,0x3814e048c9,0x32a82504ab9,0x8c45a05,0x71312474fd1,0x59201412b490b057,0x3a3ad656b55220df0d04b,0x10a99171281434f45,0xe166494099f6d],0)]
set_option maxRecDepth 16000 in
private theorem ok6 : rangeCases 18 (rows6.map Prod.fst) :=
  records_sound (r:=16) (i:=18) (by decide) mask_valid rows6 (by decide +kernel)

private def rows7 : List ProgressionRecord := [(70,[0x16ab31,0x1794cc9350da0563caad,0xc48c5,0xed47023c2e85825919,0x314cc85d,0x19912873,0x2a8245c1cca29b5,0x6e1ed44ba9,0xa5464c19,0x1128c50b84f,0x2c12c2612cdaa6d,0x682d8682bac9,0x2d2280be6d6e2999,0x3c2ad91780f11087,0x1a08e29414ad5,0x300667949a9b5,0x5a4ec9451284b1606b,0x2f0c746464e89,0xd662a878318c5,0x24c8f0179951802b,0x1f0b60a68c85d,0xa2c55,0x628702fbb5,0xb857ad9,0xfca230e68943813de4cf9,0x3411c4212fe4999,0x602f848238c9,0x3052327c7e4969,0x7c462a09,0x1028d04b85c27815,0x6b37a76c8c518033,0x4651b87328bd95ac85c25b31,0,0x11d413b64cc8bc198251188b,0x3a91e00f11873,0x1ceb59,0x4c02cecad90b047,0x5e9cf2514969f1,0x2e12cda8d9,0x815ccb59,0x70279c50e84f,0x8c8c54ea8156ca31,0x628711584f,0x11c6fc8a50c05f,0x295cc945,0xc51c057,0xce464b31,0x7e0eca2869,0x824561fccc85d,0x1048cc17899,0x2728c5,0x36a7143813c62fa5,0x6648c935,0xcc654899,565,0x3415e31614b595aa265cca09,0xb4a89,0xf4398702f9101dd19,0x2650487c2b8351185b,0x4823d19,0x6a2cca285d,0xda51798888239451a87f,0x96462e79,0x1b244417d94ad5218df0f063,0xd65449b5,0xab5049b5,0x3168c915,0x465049380f989,0x544413fec858238c5,0x5143a1cc5c2af44931,0x82462b59,0x1464dc8883bc05,0x765548c027d19,0xb5118870b847,0xc511047,0x62888238c5,0x62c291981b,0x7250487839b99,0x37522a26474b59,0x2411cfc9e5,0x62a09,0x1b2664e4a850a847,0xf88d01ba35,0x62b751701b,0x1048ec4d935,0x3c18d54935,0x1175fca5d,729,0x16d45e03ce48b027bb5,0x1188c5,0x22aad53324b4a2f05,0x842f899,0xda8b03d8c5,0x16935b3e56ab59,0x164b597b23a44cc55,0x4b2d64cc8c5,0x7e3bc62829,0x118c55,0x991506b1c0731285b0b84f,0x94a1b44ead9,0x132462c31,309,0x3156c8e81b999,0x10488c45871,0xccc19,0x31502bd51300b1c89b,0x4a22c600fc628d80d915,0x843b87027899,0xb559cc79,0x220ae825188842f8b03fb59,0,0x7a4561cc7823c62de5,0x1a07f8322308e315baa95,0x517048bc1b91d,0x3144617c628b5,0x62ad9,0],75863)]
set_option maxRecDepth 16000 in
private theorem ok7 : rangeCases 18 (rows7.map Prod.fst) :=
  records_sound (r:=16) (i:=18) (by decide) mask_valid rows7 (by decide +kernel)

private def rows8 : List ProgressionRecord := [(110,[0x5c2bd191501b,0x36436935,0x2ef651c08f,0x22a9450f877,0x4ba370f6825d48d9,0,0xb6412a25,53339,505,0x3412c62868238c5,0x1455621608e7a602c051606b,0x1ac82526aae4cc85d,0x16d44cd69,0xa2c55,0xcc438999,0x1104718af24daa09,0x8242c15c6487831b31,0xa339a47c8dc2d969,21,0x6627c4600cc4ca15,0x515189d9,0xf2825,0x852b24a2855,0x19c4a2858238b5,0x5c2b85c258c51588f,0x135cf2a24a2b99,0xd427a050f85b1488b,0x82bb2438c55,0x7c35a75,0x314d6b85,0x1215128c5,0xc944c13c6c18c6c999,0x6d6f2fa5,0x62aa9,0xa2a09,0xb4a3166485827899,0x2b12203b,0x3144e15c3415c34fd5,0x356945,0xc4945,0x10c6f8f1,0x9aee5,0x41262554915,0x6285823b59,0x18a2e0ae455d48a5,725,0x5a8b02b93443aa9,0x1d90b0471b09f0e86b,0x5191e83b1305b0c04f,0x132210b6054e4aa90b04f,0x1b68e9,0x164a05,681,0x38a3147626c128c9,0x2051085b,0x22bf2574c5d,0x16c868318b8178c51604f,0xbc5392d,0xa28c579282462bd5,0x5531a5acf39,0x38aaa4629c9,0x6693320a4a2c15,0x1304f0b84f,0x2411c64fad,817,0x260b64210e514ccf75,0x5a4a2b29,0xc01f9f1,0x72434e35,0x5231518c490c05b,0x209110871f077,0x6642aaa9,0xf04585827f69,0x4613c2c11d048c5],0),(130,[0x982fc791b07b,0x7023f6c888238d9,0x232514cc8c51a877,0x4216c4e03e9292d,0x4c25a951106b,0x58258b04d8c54126d7648c5,0x748f83f898318d9,0x2b486d,0x68259b5,0x4c13c2e13cb4d190b05711047,0x42a264cc8c5,0x412515048550f85b,0xda945,0xb57e488c39c491e83b,0x10817a09,0xb84f5122d672a09,0xa28c019c49,0x4668caad1106b,0xb651a945,0x2a12c3a16f44945,0x7e4a2e79,0x110474b2314760cdccc55,0x12d46289827899,0x1f25ccc15,0x1a54a2ad9,0x18a324741dc7e0ede49c5,0x6c18d2e88c2d8ac3fd19,0x31a8782f8ec5f945,0x2ae8991902b,0x1308785d1184b,0x1101dab91304f,0x315048c5,0x1749646b9c909047,0x7007c3812f3c945,0x628b0458c51380f1105f1507f,0x13a9151284f10877,0x1c4bb5,0x4ad170ab,0x3279ac051f0a711047,0x2728c5,0xa32314e28c51304f,0x2a90b84f1e83b,0x5c2bcd6ead,0x9c398c5,0x1ba8782b85c2ba09,0x210b63144e8ec4d89807b59,0x2091380b,277,0x5216d6a9f90b84b0d063,0x72a09,0x18427b59,0x11047218fb,0x2411d828d9,0x2b91285b128631506b,0x4c17e029c9,0x20a8982d8c5,0x732f550a945,0xe04f3538d4ae88823915,0x6611d9c945,0xdc9106f9c5,0x1807f8aa155ba8c5,0x628f045aa910857,0xf24cca09],0),(170,[0x51656a09,0x18a1743416ed2945,0x5251985f,0x1928b83d999,0x2e2a09,0x148c51f07f,0x15a44421ca28e50d057,885,0x5ab1546e0ee2a9b51385f,0x1b5412055988c51304f,0xec8ac3dfe5,0x5564a09,0x2e12dacb31,0xcae89,0x1648a40dad51e00f,0x6d4a28742dfa5,0x4bb958e8ec19999,0x1b44c1dc62e71,0x1c057,0x1748c8e83b869,0x582b8d9,0x281363171a87027d19,0x18a3a06e8b6aeca9,0x1514628dc5fbc9,0xe2434999,0x1465fcead,0x1451507f,0x680defcd19,0x28b5a45c2acc4a25,1845,0x7143a1acdccc9,0x5c278b9,0xaa5c488835a2d,1669,0x28a3a5ba8c5,0x15a68c815,0x1188702f86831aa91780f,0x300ae3144217f428bc539b5,0x3084f260e7,0xa327147490c7dac9,0x94319c5,0xfc598b990984b1b82f,0xd4458742d8c5,0x31594c19,453,0xc50f077,0x16c858259e9,0xc55b2194a2f69],969)]
set_option maxRecDepth 16000 in
private theorem ok8 : rangeCases 18 (rows8.map Prod.fst) :=
  records_sound (r:=16) (i:=18) (by decide) mask_valid rows8 (by decide +kernel)

private def rows9 : List ProgressionRecord := [(190,[0x1451d0471304f,0x232314a2ed9,85,0x66462b31,0x8843898318a50a847,0x1ab49ac5511047,0xcccc9,0xa2e09,0x2348702fc2d,0x8150485423ac9,0x12285c27a2d1b85b,0x441adbade91304f,0x7803cd6825,0x2f485827ba9,0x2b91925a564945,0x51436a75,0,0x1587f05251504ef1,0x3920544c13d2eaa9,0x2642e13c2a89c35e35,0x3144c13c682bc62c49,0x98279c91185b,0x6b4a2919,601,0x3927a5c49b5,0xa4358a007815,0x3a5548c5,0x3146287c2388c43b31,0x3568151305b,0x2d918033,0x1b656a9b5,0xcc57815,0x8243418d12fc9,0x2208e314a2a35,0x5925a4fcf39,0x3268c9c5,0x2411d549451104f09047,0x2ec8c51d0371787b,0x10a8742d8c5,0xe2a09,0x2d51607f19847,0x10a9451a07f,0xd2a8256c9c9],0),(230,[0x982f8e5,53339,0x18a5a4a28651380f,0xd68682baa5,0x7890d04b,0xcc4a285c27cc9180b3,0xaa498d19,0x2612d6aa25,0xf8a090b057,0x388dc39cf1,0x9928d45c8251305b,0x11546a22c12ff513077,0xd4278c5,197,0x28a1d08ef2462b31,0xcc9c5,0x2428e5,0xc918a3d0e631664b31,0x16c945,0x6288431945,0x18a1709e6e462d19,0x14643a11c528a5,0x3a17c3a11ca2bc9,0x395548b91305b,0x62c85170631288b,325,0x51209452a09,0x8823a090b84b,0x628c9,0xd43b829,0x264b31,0x1300be0a3144c16ccca09,197,0x1048291085f,0x1d9c1262502c6d],0x16aad9),(290,[0x8823b25,0xea46c945,0x1b51a06b,0x94258c5,0xae945180b3,0xf85b412b64600de2ade9,0x1f1193f248aa59,0x11c6bb59,0x561ffdca89,0x5222c78de9,0x316fc989,0x360c68248c8c5,0x88238c5,0x5825db90b04f,0x4411c62a9509047,0xe00f8c5,0x28b2b55487c3d9c9,0x66672aa9,0x1981b,0xa2919,0x2411c62b75,0xb64fc8a03fa89,0x15cde5,0xcc238c9,0x231163155c89d,0xf88e44d945,0x4ad220df0b047,0x62f6d2f0af],1225),(310,[0x380376944ca95,0x11b4cc89c079b5,0xf85b0f85b,0x2ad69,0x155aa1808f2668c935,0x4c25ad9,0xb4aa51b85b,0x6b90f85f0b84b,79959,0x2b928a1c43e1cc6287027945,0x561fd52a09,0x9a969,0x1450f863,0x3891304f,0xde23171cb31,0x1d08e51504945,0x317829b9,0x3a504a0911047,0x9a85c2b88823ad9,0xb655492d,0x9839c62db90b84b,0xe289c2fad5,0x7e28e502945,0xbc3f86823874358c5,0x629d90a84f1803f,84165],0),(154,[345,0x2e8e047b59,0x1f29448a96d,0x370f6244ccbc9,0xf9231512851,53339,0x1604b0d047,0x1328b0358d90f853,0xb6564b59,0xac9ad,0x4b4088d9,0x3244616c12bc9,0x324b4885,0x600cc36815,0xcc8d936ad2632b31,0x2b23148a825,0x5141287825a75,0x3990b84b02a31502815,0x81412885,0x314388c5,0x854f6af5,729,0xb6969,0x16936a277d2af5,0x1d0b681436885,0x62899,0xc51588f2203b,405,0x431be05628b59,0x10a5b4ccc91,0x245ac85c2d915,0x314b69d50b047,0xaa442c290d05b,0x4445a93115053,0x18a0d79aa95,0x194899392314b48e5,0x394461fc62911,593,0x1d89b,0x1174cc811,0x45028b027959,0x2528a0144c92d,0xdb36248cb59,0x10a0a4128c5,0x844088051a037,0xa2a35,0x88815,0x9911073,0xc01f899,0x8c442bd5,0x322811,0x4c02c4c8d9,0x28133],345)]
set_option maxRecDepth 16000 in
private theorem ok9 : rangeCases 18 (rows9.map Prod.fst) :=
  records_sound (r:=16) (i:=18) (by decide) mask_valid rows9 (by decide +kernel)

private def rows10 : List ProgressionRecord := [(182,[0x23c8c50a04f,0x428e047c511604b,0x226664889d,0x36a2154a9750d047,0xb04b10873,0x854126d46c8c5,0x1464daa51,0x7c2d9c9,81,0x7c9032230b6230e62152e999,0x824cc885,0x724600cd0a85c2785d,201,0x9d6ec8c5,0x33cd69,0x33a0448ab99,0x1716228c5,0x6645e07d0ab99,0x4c8fc1da51,0x5a5128851a85b,0x214f484c25ec5,0x4cdc5,0x2411c3a1cde28992203b,0x19e4a2975,0x14644417c88c51,0x132915,0xd644c11c5c2ad28880259e5,0x1602851,0x8515053,0x824629d5,0x62b29,0x4a232462851,0xec4db75,0x88c09,0xc95aa210be66442885,0x1ac85d,0x2c13dba811,0x2a0d60456aad9,0x88b65,0x42945,0x455ea885,0x10ace442a590e04f,0x78a444ba999,197,0x4a250266665728c51381b],0),(238,[0xb025911,0x10485d,0x515073,0xe66e2b59,0x36a514888d9,0xa2c29,0x2e13c62c55,0x8240cfe5,0xaa090f853,0x4150b84b,0x3017e8c9111e00f,437,0x1088c533214462b59,0x1a4628e02b891,93,0x1c2654ec50e04f,0x628c50e85b,0x56532885,0x6c815,0x9968c815,0x5c2acea811,0x664888bc0b911,0x1578b6b5e2811,0x62b59,0x5827b75,0,0x210be5b502a311780f,0x2c9022316ec825,0x1a891,0x344a51,0x1c60c88839911,0xa4428c5,0xa27a536911,0x16c865],593),(266,[0x46488884278c9,0x4e16c788c5,0xf0530d047,0x3591607311087,0xa543c12c0a935,0x1c0be1409e2d48c911,10513,0x2e13d02999,0x258a2515d8de9,0x17a464a751e00f,0x10a9d412d19,0x62999,0x3d1562b0fe5156c851,409,0x682bccc9e9,0x5644288c2de99,0xb652c945,0x2e16d329b5,0x6b20440a919,0x6288c43aa9,84313,0x18a6b44c8c5,0x3817ce4911,0x51462959,0xb24b48c9,0x441ac09,0x1d037,0x42829,0x1751607f,0xf88d03fab1],0x4656c8c9),(322,[273,0x5d5cc885,0x138530d057,0x3229ed,0x222668c999,0x4214e01512851,0x370e68c4f8919,0x6b76488825,0x28c8190c05f,0xbc0f8c5,0x3324648ab31,0,0x6647a1cee2885,0x625acc09,1305,0x45110b464129c9,0x1440a865,0x182911,409,0x22a8244217c08911,0xa7b4805,0x99294556811,0x4c44c02c14e45,0x6b2210be2145006c0a899,0x64462e09],729),(406,[90187,0xaba913863,0x94259590d047,0x45518a6b442ad1,0x3e3f2412ad9,197,0x5807ef4959,0x5e07c629edbf22654499d,0x824b4815,273,0x1112328144411c28848239b5,0x12888439815,0x4287839aa9,0x6b244464bc51981b,0xe007b75,153,0xb5412885,0x231168252889d,0x3412c62fd11c89b,0xf8f45],0x28133),(286,[0xe047a090a04f,0x33319488945,197,0x2813c3412cda8c5,0x4ca09,0x6d462ad1,0x14a091185b,0xc019b05,0x9d4a28c5,0x1ccb51,0x10aa0982af14a2911,0x28aa9,0x1691b063,0x317acaa9,0x1112203b,0x82462c51,0x2d24444a16c8add1,0x5414c628ec278d9,0xf41d811,0xf053222ca462aa9,0x210b63b136aa4e2a51,0x68319150c04f,0x1aca09,0xac0b945,0x1c2811,0xa2d891305b,0x2253d2214c8e35,0x4443016c2a85d],0x85281331e08b)]
set_option maxRecDepth 16000 in
private theorem ok10 : rangeCases 18 (rows10.map Prod.fst) :=
  records_sound (r:=16) (i:=18) (by decide) mask_valid rows10 (by decide +kernel)

private def rows11 : List ProgressionRecord := [(374,[233,0x3e48c5,0x888c5,0x8aa46488819,437,0x3140a8c9,0x16499d,1893,0x45148c5,0xd90c05f,0x1924629350e85b,0x18a31756869,0x3aa445f8b590a853,0x74358c5,0x1494429c9,197,0x2050d0635ea3a442d69,0x71462825178a7,457,0x35111073,0xec9c5],0x1f0b6627b4bc5),(418,[0x298aa9,0x5524568c9e9,35365,905,0x6e16c62c19,0x27518a1609e8a41296d,0x46412c2d,0xaa4089e9,0x2451304f,0x3014c62899,1133,0x290b85b,0x25422260b631502aa9,0x62815,0x221a0c6567e4815,0x2179c865,0x19909047,41,0x3412c889d9],0x1e0ae215048c5),(506,[0xb68e9,489,0xb448aa650d04b,0x160af064f6811,0x78825,0xd4279f11184b,0x18afe42a865,1609,0xd64a2a09,0x29462a35,77915,43113,0xb4811,0x3814c12829,0x4c8982d911,0x58918a44414885],0),(442,[0x5251604b,0x1f07f18a8262aa51,0x6d442e49,0x1936a09512a51,0x22282462aa5,0,0x315e48ec198b9,0x1eaf24741dc62911,0xb84fabbb1554e35,197,0x2e156230b6f15328051507f,0x3412f9a8c5,47183,0x315bac91,0x898427a090d063,0x4c912863218fb,1097,133],0x792945ec86d),(494,[0x5524676c911,0x4c18c62868238c5,985,0x10885423a25,0x1106b0b84f,0x168a75,681,0x1304f0227a71aa5d,593,0x70a215328c5,0xc50d04b,1709,0x36868318c9,0x4823911,0x21518a32488855,0x17519847],273),(646,[0x44408945,197,0x4442a25,0xf0079450f057,0x221b4cc935,0xd571aa09,521,0xd4462a65,0x428910d04b,0x6831815,0x164999,0x1649d90e85b],0x62ad9)]
set_option maxRecDepth 16000 in
private theorem ok11 : rangeCases 18 (rows11.map Prod.fst) :=
  records_sound (r:=16) (i:=18) (by decide) mask_valid rows11 (by decide +kernel)

private def divisors_ok1_ok2 := (rows1.map Prod.fst) ++ (rows2.map Prod.fst)
private theorem ok1_ok2 : rangeCases 18 divisors_ok1_ok2 :=
  range_append _ _ ok1 ok2

private def divisors_ok0_ok2 := (rows0.map Prod.fst) ++ divisors_ok1_ok2
private theorem ok0_ok2 : rangeCases 18 divisors_ok0_ok2 :=
  range_append _ _ ok0 ok1_ok2

private def divisors_ok4_ok5 := (rows4.map Prod.fst) ++ (rows5.map Prod.fst)
private theorem ok4_ok5 : rangeCases 18 divisors_ok4_ok5 :=
  range_append _ _ ok4 ok5

private def divisors_ok3_ok5 := (rows3.map Prod.fst) ++ divisors_ok4_ok5
private theorem ok3_ok5 : rangeCases 18 divisors_ok3_ok5 :=
  range_append _ _ ok3 ok4_ok5

private def divisors_ok0_ok2_ok5 := divisors_ok0_ok2 ++ divisors_ok3_ok5
private theorem ok0_ok2_ok5 : rangeCases 18 divisors_ok0_ok2_ok5 :=
  range_append _ _ ok0_ok2 ok3_ok5

private def divisors_ok7_ok8 := (rows7.map Prod.fst) ++ (rows8.map Prod.fst)
private theorem ok7_ok8 : rangeCases 18 divisors_ok7_ok8 :=
  range_append _ _ ok7 ok8

private def divisors_ok6_ok8 := (rows6.map Prod.fst) ++ divisors_ok7_ok8
private theorem ok6_ok8 : rangeCases 18 divisors_ok6_ok8 :=
  range_append _ _ ok6 ok7_ok8

private def divisors_ok10_ok11 := (rows10.map Prod.fst) ++ (rows11.map Prod.fst)
private theorem ok10_ok11 : rangeCases 18 divisors_ok10_ok11 :=
  range_append _ _ ok10 ok11

private def divisors_ok9_ok11 := (rows9.map Prod.fst) ++ divisors_ok10_ok11
private theorem ok9_ok11 : rangeCases 18 divisors_ok9_ok11 :=
  range_append _ _ ok9 ok10_ok11

private def divisors_ok6_ok8_ok11 := divisors_ok6_ok8 ++ divisors_ok9_ok11
private theorem ok6_ok8_ok11 : rangeCases 18 divisors_ok6_ok8_ok11 :=
  range_append _ _ ok6_ok8 ok9_ok11

private def divisors_ok0_ok2_ok5_ok11 := divisors_ok0_ok2_ok5 ++ divisors_ok6_ok8_ok11
private theorem ok0_ok2_ok5_ok11 : rangeCases 18 divisors_ok0_ok2_ok5_ok11 :=
  range_append _ _ ok0_ok2_ok5 ok6_ok8_ok11

set_option maxRecDepth 16000 in
theorem indexed_18 : indexedBandData 18 237 := by
  have eq : divisors_ok0_ok2_ok5_ok11 = [210,330,390,510,570,690,870,930,1110,1230,1290,1410,1590,1770,1830,2010,2130,2190,2370,2490,2670,2910,3030,3090,3210,3270,3390,3810,3930,4110,4170,4470,4530,4710,4890,5010,5190,5370,5430,5730,5790,5910,5970,6330,6690,6810,6870,6990,7170,7230,7530,7710,7890,8070,8130,8310,8430,8490,8790,9210,9330,9390,9510,9930,10110,10410,10470,10590,10770,11010,11190,11370,11490,11670,11910,12030,12270,12570,12630,12930,12990,13170,13290,13470,13710,13830,13890,14010,14370,14610,14730,14970,15090,15270,15630,15690,16230,16410,16710,16890,17070,17130,17310,17610,17790,17970,18030,18210,18390,18510,18570,18930,19230,19290,19410,19590,19770,19830,20190,20310,20490,20730,21030,21270,21570,21810,21990,22170,22290,22530,22710,22830,23070,23190,23610,23910,24270,24330,24630,24690,24810,24870,25170,25590,25710,25770,25890,26310,26430,26490,26610,27210,27330,27570,27870,28110,28230,28410,28590,29010,29130,29310,29490,29730,29910,30,462,546,714,798,966,1218,1302,1554,1722,1806,1974,2226,2478,2562,2814,2982,3066,3318,3486,3738,4074,4242,4326,4494,4578,4746,5334,5502,5754,5838,6258,6342,6594,6846,7014,7266,7518,7602,8022,8106,8274,8358,8862,9366,66,78,102,114,138,174,70,110,130,170,190,230,290,310,154,182,238,266,322,406,286,374,418,506,442,494,646] := by decide +kernel
  exact indexed_from (by decide) (by decide +kernel) (by decide +kernel) (fun h lo hi => PrimitiveRootSums.Cert18.cover_18 h lo hi) (eq ▸ ok0_ok2_ok5_ok11)
end PrimitiveRootSums.Witness.Cert18


namespace PrimitiveRootSums.Cert19

private def s := CoverTree.split
private def r := CoverTree.residual
private def j := CoverTree.prune

set_option maxRecDepth 64000 in
private def tree : CoverTree := (s 5 (s 7 (s 11 (r 210) (s 13 (r 330) (s 17 (r 390) (s 19 (r 510) (s 23 (r 570) (s 29 (r 690) (s 31 (r 870) (s 37 (r 930) (s 41 (r 1110) (s 43 (r 1230) (s 47 (r 1290) (s 53 (r 1410) (s 59 (r 1590) (s 61 (r 1770) (s 67 (r 1830) (s 71 (r 2010) (s 73 (r 2130) (s 79 (r 2190) (s 83 (r 2370) (s 89 (r 2490) (s 97 (r 2670) (s 101 (r 2910) (s 103 (r 3030) (s 107 (r 3090) (s 109 (r 3210) (s 113 (r 3270) (s 127 (r 3390) (s 131 (r 3810) (s 137 (r 3930) (s 139 (r 4110) (s 149 (r 4170) (s 151 (r 4470) (s 157 (r 4530) (s 163 (r 4710) (s 167 (r 4890) (s 173 (r 5010) (s 179 (r 5190) (s 181 (r 5370) (s 191 (r 5430) (j [193] [3,5])))))))))))))))))))))))))))))))))))))))) (s 11 (s 13 (r 462) (s 17 (r 546) (s 19 (r 714) (s 23 (r 798) (s 29 (r 966) (s 31 (r 1218) (s 37 (r 1302) (s 41 (r 1554) (s 43 (r 1722) (s 47 (r 1806) (s 53 (r 1974) (s 59 (r 2226) (j [61,67] [3,7]))))))))))))) (s 13 (s 17 (r 858) (s 19 (r 1122) (s 23 (r 1254) (s 29 (r 1518) (s 31 (r 1914) (s 37 (r 2046) (s 41 (r 2442) (s 43 (r 2706) (j [47,53] [3,11]))))))))) (s 17 (s 19 (r 1326) (s 23 (r 1482) (s 29 (r 1794) (s 31 (r 2262) (s 37 (r 2418) (s 41 (r 2886) (j [43,47] [3,13]))))))) (s 19 (s 23 (r 1938) (s 29 (r 2346) (s 31 (r 2958) (s 37 (r 3162) (s 41 (r 3774) (j [43,47] [3,17])))))) (s 23 (r 114) (s 29 (r 138) (j [31,37,41] [3])))))))) (s 7 (s 11 (s 13 (r 770) (s 17 (r 910) (s 19 (r 1190) (s 23 (r 1330) (s 29 (r 1610) (s 31 (r 2030) (s 37 (r 2170) (s 41 (r 2590) (s 43 (r 2870) (s 47 (r 3010) (s 53 (r 3290) (s 59 (r 3710) (s 61 (r 4130) (s 67 (r 4270) (s 71 (r 4690) (s 73 (r 4970) (s 79 (r 5110) (s 83 (r 5530) (s 89 (r 5810) (s 97 (r 6230) (s 101 (r 6790) (s 103 (r 7070) (s 107 (r 7210) (s 109 (r 7490) (s 113 (r 7630) (s 127 (r 7910) (s 131 (r 8890) (s 137 (r 9170) (s 139 (r 9590) (s 149 (r 9730) (s 151 (r 10430) (s 157 (r 10570) (s 163 (r 10990) (s 167 (r 11410) (s 173 (r 11690) (s 179 (r 12110) (s 181 (r 12530) (s 191 (r 12670) (s 193 (r 13370) (s 197 (r 13510) (s 199 (r 13790) (s 211 (r 13930) (s 223 (r 14770) (s 227 (r 15610) (s 229 (r 15890) (s 233 (r 16030) (s 239 (r 16310) (s 241 (r 16730) (s 251 (r 16870) (s 257 (r 17570) (s 263 (r 17990) (s 269 (r 18410) (s 271 (r 18830) (s 277 (r 18970) (s 281 (r 19390) (s 283 (r 19670) (s 293 (r 19810) (s 307 (r 20510) (s 311 (r 21490) (s 313 (r 21770) (s 317 (r 21910) (s 331 (r 22190) (s 337 (r 23170) (s 347 (r 23590) (s 349 (r 24290) (s 353 (r 24430) (s 359 (r 24710) (s 367 (r 25130) (s 373 (r 25690) (s 379 (r 26110) (s 383 (r 26530) (s 389 (r 26810) (s 397 (r 27230) (s 401 (r 27790) (s 409 (r 28070) (s 419 (r 28630) (s 421 (r 29330) (s 431 (r 29470) (s 433 (r 30170) (s 439 (r 30310) (s 443 (r 30730) (s 449 (r 31010) (s 457 (r 31430) (s 461 (r 31990) (s 463 (r 32270) (s 467 (r 32410) (s 479 (r 32690) (s 487 (r 33530) (s 491 (r 34090) (s 499 (r 34370) (s 503 (r 34930) (s 509 (r 35210) (s 521 (r 35630) (s 523 (r 36470) (s 541 (r 36610) (s 547 (r 37870) (s 557 (r 38290) (s 563 (r 38990) (s 569 (r 39410) (s 571 (r 39830) (s 577 (r 39970) (s 587 (r 40390) (s 593 (r 41090) (s 599 (r 41510) (s 601 (r 41930) (s 607 (r 42070) (s 613 (r 42490) (s 617 (r 42910) (s 619 (r 43190) (s 631 (r 43330) (s 641 (r 44170) (s 643 (r 44870) (s 647 (r 45010) (s 653 (r 45290) (s 659 (r 45710) (s 661 (r 46130) (s 673 (r 46270) (s 677 (r 47110) (s 683 (r 47390) (s 691 (r 47810) (s 701 (r 48370) (s 709 (r 49070) (s 719 (r 49630) (s 727 (r 50330) (s 733 (r 50890) (s 739 (r 51310) (s 743 (r 51730) (s 751 (r 52010) (s 757 (r 52570) (s 761 (r 52990) (s 769 (r 53270) (s 773 (r 53830) (s 787 (r 54110) (s 797 (r 55090) (s 809 (r 55790) (s 811 (r 56630) (s 821 (r 56770) (s 823 (r 57470) (s 827 (r 57610) (s 829 (r 57890) (s 839 (r 58030) (s 853 (r 58730) (s 857 (r 59710) (s 859 (r 59990) (s 863 (r 60130) (s 877 (r 60410) (s 881 (r 61390) (s 883 (r 61670) (s 887 (r 61810) (s 907 (r 62090) (s 911 (r 63490) (s 919 (r 63770) (s 929 (r 64330) (s 937 (r 65030) (s 941 (r 65590) (s 947 (r 65870) (s 953 (r 66290) (s 967 (r 66710) (s 971 (r 67690) (s 977 (r 67970) (s 983 (r 68390) (s 991 (r 68810) (s 997 (r 69370) (s 1009 (r 69790) (r 70))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (s 13 (r 110) (s 17 (r 130) (s 19 (r 170) (s 23 (r 190) (s 29 (r 230) (s 31 (r 290) (j [37,41,43] [5])))))))) (s 11 (s 13 (r 154) (s 17 (r 182) (s 19 (r 238) (s 23 (r 266) (s 29 (r 322) (j [31,37,41] [7])))))) (s 13 (s 17 (r 286) (s 19 (r 374) (s 23 (r 418) (s 29 (r 506) (j [31,37,41] [11]))))) (s 17 (s 19 (r 442) (s 23 (r 494) (s 29 (r 598) (j [31,37,41] [13])))) (s 19 (s 23 (r 646) (s 29 (r 782) (j [31,37] [17]))) (s 23 (s 29 (r 874) (j [31,37] [19])) (j [29,31,37] []))))))))

set_option maxRecDepth 64000 in
private theorem checked : tree.checked 19 725 3 {2} = true := by decide +kernel

set_option maxRecDepth 64000 in
theorem cover_19 {N : ℕ} (even : 2 ∣ N) (lo : 2^19 ≤ N) (hi : N < 2^(19+1)) :
    sieveWins N ∨ ∃ d ∈ ([210,330,390,510,570,690,870,930,1110,1230,1290,1410,1590,1770,1830,2010,2130,2190,2370,2490,2670,2910,3030,3090,3210,3270,3390,3810,3930,4110,4170,4470,4530,4710,4890,5010,5190,5370,5430,462,546,714,798,966,1218,1302,1554,1722,1806,1974,2226,858,1122,1254,1518,1914,2046,2442,2706,1326,1482,1794,2262,2418,2886,1938,2346,2958,3162,3774,114,138,770,910,1190,1330,1610,2030,2170,2590,2870,3010,3290,3710,4130,4270,4690,4970,5110,5530,5810,6230,6790,7070,7210,7490,7630,7910,8890,9170,9590,9730,10430,10570,10990,11410,11690,12110,12530,12670,13370,13510,13790,13930,14770,15610,15890,16030,16310,16730,16870,17570,17990,18410,18830,18970,19390,19670,19810,20510,21490,21770,21910,22190,23170,23590,24290,24430,24710,25130,25690,26110,26530,26810,27230,27790,28070,28630,29330,29470,30170,30310,30730,31010,31430,31990,32270,32410,32690,33530,34090,34370,34930,35210,35630,36470,36610,37870,38290,38990,39410,39830,39970,40390,41090,41510,41930,42070,42490,42910,43190,43330,44170,44870,45010,45290,45710,46130,46270,47110,47390,47810,48370,49070,49630,50330,50890,51310,51730,52010,52570,52990,53270,53830,54110,55090,55790,56630,56770,57470,57610,57890,58030,58730,59710,59990,60130,60410,61390,61670,61810,62090,63490,63770,64330,65030,65590,65870,66290,66710,67690,67970,68390,68810,69370,69790,70,110,130,170,190,230,290,154,182,238,266,322,286,374,418,506,442,494,598,646,782,874] : List ℕ), d ∣ N := by
  have result := CoverTree.band_sound tree even lo hi checked
  have eq : tree.leaves = [210,330,390,510,570,690,870,930,1110,1230,1290,1410,1590,1770,1830,2010,2130,2190,2370,2490,2670,2910,3030,3090,3210,3270,3390,3810,3930,4110,4170,4470,4530,4710,4890,5010,5190,5370,5430,462,546,714,798,966,1218,1302,1554,1722,1806,1974,2226,858,1122,1254,1518,1914,2046,2442,2706,1326,1482,1794,2262,2418,2886,1938,2346,2958,3162,3774,114,138,770,910,1190,1330,1610,2030,2170,2590,2870,3010,3290,3710,4130,4270,4690,4970,5110,5530,5810,6230,6790,7070,7210,7490,7630,7910,8890,9170,9590,9730,10430,10570,10990,11410,11690,12110,12530,12670,13370,13510,13790,13930,14770,15610,15890,16030,16310,16730,16870,17570,17990,18410,18830,18970,19390,19670,19810,20510,21490,21770,21910,22190,23170,23590,24290,24430,24710,25130,25690,26110,26530,26810,27230,27790,28070,28630,29330,29470,30170,30310,30730,31010,31430,31990,32270,32410,32690,33530,34090,34370,34930,35210,35630,36470,36610,37870,38290,38990,39410,39830,39970,40390,41090,41510,41930,42070,42490,42910,43190,43330,44170,44870,45010,45290,45710,46130,46270,47110,47390,47810,48370,49070,49630,50330,50890,51310,51730,52010,52570,52990,53270,53830,54110,55090,55790,56630,56770,57470,57610,57890,58030,58730,59710,59990,60130,60410,61390,61670,61810,62090,63490,63770,64330,65030,65590,65870,66290,66710,67690,67970,68390,68810,69370,69790,70,110,130,170,190,230,290,154,182,238,266,322,286,374,418,506,442,494,598,646,782,874] := by decide +kernel
  rwa [eq] at result

end PrimitiveRootSums.Cert19

namespace PrimitiveRootSums.Witness.Cert19

private def mask : ℕ := 0xb7d179681be0a7a10ce608f14cffea50afd39a59245bffbdf693d70b90e9f5290e3f3207dfbb1a846ae30dd5a0d15624eb7bbf2afbd475edd69edb0e5ddc2aeb5527f60251e309b8ca6954052ecebde40c7f814e7a8e177184db0f824bcfa569b61e9feb556ac85cb3f9603d84d4027d5e50e4d87eea836597d939d5a417eb50cd1f89b1edad20531561e05ee10dfbd68f9888c7ec39e79b3ad7114ce5331fa90a6f89ab8848a2d994923d086ba0b993c32
set_option maxRecDepth 64000 in
private theorem mask_valid : mask ∣ Nat.factorial 1021 := by decide +kernel

private def rows0 : List ProgressionRecord := [(210,[0x13845870259c91a00f,0x4651387b1700b,0x2090e04b1405f,0x1e0c6464ca89c258883b9f9,0x178734b223017064580bd04935,0x136a0940ba6556a09,0x4b27144c8843d8984bca90f073,0xa4398a407a091b89f,0x180ab9931944a11c3818ee28a5,0x2394b2a144e1ee569310d047,0xa843870318f906a9b4348a047a09,0x5002c7c0fe8cd191387b,0x3ca71518a85,0x1586b0f04710863,0x10b4369d9,0xfc8702dc55118731a03711077,0x1e4dc51d0b30f8471280f11873,0xa4078294136e6cc898059c5,0x2c12dccff5,0x3b24711e324e4c551184b1980f,0x7431f85,0x8c31ef157279564835,0x3cb06498b05,0x883188c3989919833,0xc039835158471280f0e205512dad,0x5a47233c6a2cd56cf9,0x290e61f0ef156d6ba91802b1803f,0x3134662a8843de95,0x260e6ac46007d04c99,0x651504b3d2325368a405a051f83f,0x461cc861cc4e1cc148e04798913863,0x5f5c2afb4d4b29,0x155464a0913863,0x1489c05995,0x12652c8a0478c019ab11184b,0xf05b1921d08e270e7e14f2899,0x300ef2a556fad150a3,0x6487025f29,0x180731387f3521e0e67674a919,0x3a4441ad048c815ba9,0x5e06c7418cf28c035a09,0x1e0c63009e815ecbed0b8471b0c31300b,0x5a4f287031d990e863,0xc9118730522e016f544612ceca31,0x1d2825448582587839a0512877,0x84258e01d8c815f15,0x3013ef57448352907f,649,0x461ec461cc7802c461cfe4a6d,0x3647803c1a9c51280f,0x1d8a6d2307f,0x214870358c91e0d31380f,0xe2a2564a098aaab6b8865,0x413b243817ed68d01fe39,0x112d890dace736f39,0xb83ff65bf23244a1dc4218c6c835,0xa005a09,0x7b39b4660fef29190e86311847,0x1b81f1c07f732320569d5c2c65,0xc944602df8bed,0x2d45e2cf18b05,0x2324b44618c5607eca88c39b85,0x38ac90f05f0b84b1600f,0x6d38a260e75c6e2c19,0x5e54121c096ca4f48e9,0x2091401f1981becab2504a09,0x1b94ecb051a037,0x34a8cc2f9c91180b0e04b,0xf928247821c4c8bc1d9e5,0xf11187f,0x50b4656cd991a0bb,0x5002c5afd91a84f,0x34ca9516077,0x192724dcc550e05b,0x9427a09513464600cc36fc9,0x7e2be8c8e05df85,0x291c00f,0xfb4ec995],0),(330,[0xf72a54e49d9,0x1d0d6de5fc9c9,0x348c970a3c07e8244613c4e03c8ca09,0x6241489c27f39,0xa61cf5c8c9,0xa03b9f11c01f,0x72664a091380f,0x20aa8576a0a59cb89,0x209178330a84f1305f,0xe49a911873160470f0471106b178b3,0xdb4742cc441cc0a9ad,0x39236414ac9,0xbf20d4ec89c47a05,0x9823a15,0x1327c518a090b84f,0x7c2bcc9160a7,0x4558aa300560a4ec835,0x192625bca091105714873,0x1e9af27242c15c4c1cde4a05,0x3a9faa230e6ba504c6d1a07f18073,0x6e6d69b92b0d71585f,0x2811f1b52288c23ba916057,0x2648c913897,0x300b60a46e16e54ae9,0x752717649a955a3c6fc829,0x11b43411c7418e428c0198e04bc6d,0x4dbba5028f067bed,0x27136094ec9c91787f1481f,0xfd42c11d048351c8a71305712877,0x714e2d79,393,0x1028c01987c3d9c51107f118731187b0b847,0x15c27c290da3a5b691077c49,0xc01988825d711b81b,0x39cef13f21b4c4919,0xe91400b9d3ec434c69,0x827368602dc491602f118471280b,0x582bd04d191284b,0x4e1dc5e2cdbce6d,0xde5448c91400f1b85b,0x11c664df9,0x14aa09,0x12857892624ec9a9,0xec8d067a6d,0xc0471a0bbf62726649e5,0x5eaa24dcd19,0x1c91186b1d23e438a1511057,0xcc35b85,0x2c15c4a17d56d190c05b],0x8e4ca8d916047),(390,[0x1049d9,0x943dac92109f218af1405f,0x3816dc28b5,0x12289c0586023894258940787839d19,0xc2b1945406ce28a439a09,0x304a091b0cf1280b1380f1387b,0x7891933250ab05,0x441adb69d91188717833,0x1d08e854128882b8883bcad,0x399f536645c02db6a39,0x23c91c4789c47935,0xe29e51e0a7,0x156888319c91380f,0x2a12c3415e8c919,0xfce951106b04a30036ea496829,0x2a096b245406ce28d847c990c04f,0xfab0147023d22a89,0x22489c45a45,0x80a8549421c12ec9,0x1f68c03b9f9150a31705b13873,0x1387bd5a76464c491404f,0x11e50488835d990b0471902b,0x1800b1e0cf1300b,0x4e26ce2bd50e85b0984b,0x1e4b250b04713857,0x118798a4398602d9f90e84f,0x7c8bc0fa39,0x852097649e5,0x2f01e1d0b6f65568a00fcad,0xecbb245c1ce428f9,0x2328b516e35,0x160af7ea3703f125048843d9c5,0xce63c8bc59e59,0x2648f4438dc2d84823d95,0x80aca4e2a89,0xe84f4da25096b27348f9,0x4ccf9393d962aa95,0x84239a9,77785,0x2350f85f3d26e4748a407a950f877,0xf2a89,0x740fc369150f87b],0)]
set_option maxRecDepth 16000 in
private theorem ok0 : rangeCases 19 (rows0.map Prod.fst) :=
  records_sound (r:=16) (i:=19) (by decide) mask_valid rows0 (by decide +kernel)

private def rows1 : List ProgressionRecord := [(510,[0x189a33ee60a8dc05c99,0xd30650a89c2587435a85,0x3818c4c25e8caad,0x4e26dc4ee91c01f14863,0x1624c489c078cc07cf11b0cf,0xa40d9c90c05f,0x220e7db75c8c9,0x6603ce28ac4f9c50e857,0x827b489c47bd9,0x48a1c5cc8884389807931,0x50b4960a8e9,1881,0xea4861cc8c8f9,0x102e150b0572107f,0x174fad1589f39279564815,0xbf31279488435a09,0x7858f2096548151902b1285b,0xe85b0e05f5eb6650aa051e0cf,0x4212ec4a091e0d71983f,0x593665eaaa5,0x1fc8bc0f8f9,0xca714748251e0d3,0xd93ce45617d9c8a80d825,0xe4fc9312a145002e548a5,0xe49c50c05f,0x264eadd92b245c02d9ca85,0xbca1b4fcad9,0xb045c551a037,0x2148582ba75,0x252e350dafe4c4c55,0xc4894278b90c05b,0x1894738d504f85],0x2f2c49),(570,[0xe86787025c05f726b60a9e514857,0xd2a944602c9a995,0x1c50e271478e99,0xd33c4e4e15,0x4621d16c15,0x2a3e45e2cec4a09,0x1ea564a09,0x4127648cbc9,0x461ccb486d,0x2092d2ab45c1ccc48ac23919,0xaf31245c1ec4217d0492d,0x264df50d3f5602919,0x2322712eac4e2ac9,0xc9178771988f1704f,0x1214601aecc8c039829,0x224ac9,0x1f0e68547835fca88c39a31,0x472fe53a8f1,0x1801f1404b0a8473ca3c01edb4caa2d,0x156e892b84f,0x76a1a0b6296fc829,0x3e13ccac49,0x5930a718e59,0x1986380b014662fc3c1dc38c69,0x32a9b4660fcd48702f8f9,0x45582be143415c4c9d9,0x2901f7a4caa891a84f,0x1c2989],0x1b62aa39),(690,[0x883b89807f651b80b,0x1a08e1e0e63a0f73250aac9,0x4122e48817ce48c9,0x5e12dc49891408f,0xc00dc2dcd21b74aa09,0x4e18d12869,0xb84b46289504829,0x258f31707382a914d6919,0x856bc8fc1f858278882b8b9,0x893ba6d6829,0x48a0a414a45,0xa835aad1480b17877,0x1e0c71e47418c3017c1a9c9,0x178337ea3266485c27bd513097,0x23906b3244218df6835,0x2090f87b,0x1028e007d25,0x7c5ec9f11400b,0x724328e42ba1539272504bed,0x19863,0x7c358cc2f85423c791a037,0xd2bbb44416d048f1,0x42d1805f],0),(870,[0x2601fae5048c9,0x6002c14a2d,0x4121a43813d048b9,0x413154441af4aa091387f,0x78ab938bea4e29c50f85f,45143,0x79326504d251380b,0x2c98f36b7728c04fa09,0x2d289807f85,0x1b0331308b,0xd43f8c90f047,0x1708e1c0be461e74644413c8ad79,0x1a268ca8938b0a44211d368d9,0x7d58932a44218cfcab9,0xd6a451c07f0d05b,0x1a0376db55544df90f05f,0x1048cc2fa45,0x1986b0d05b8ab7a48cc550b857],0x2c08e4c536d19),(930,[0x10645aa15,0x440be0a43011c14ca5,0x8c23a151389b,0x2e0167e73487823e95,0x2a11de4fd91280f38af54e2829,0x7148ccc9,0x3415c6027c681fc649191b08f11057,0x138730f05f16057208ef,0x6aa95d48602ff291307f,0x5c238f9,0x11c8ec19ec91809f54a4554ade5,0x1648e9,0xc05b45a2940a9f90e85b,0x2148bc59869,0x9807894058b82b8782f9c5,0xb857863857b29a9,0xdb15438eed],0x270ae3a464c31),(1110,[0x4d438874279e5,0x1fd44e26d0a94c398710f877,0xe05b6db1b582c15,0x716b68d91480f,0x180732c95f1380f,0x41232504e95,0x4a91384f1184bb5b126d6df5,0x1e08e3246c30e6483513057,0x22488c25af5,0x2090ca2108e79536a6d,0x3d5232e1412b79,0x662fe8cc85,0x45504aa24ec8782bb29,0x1f21808f1542e15c4c9e5],0x7031a39),(1230,[0x648782b9d9,0x5023c348c9218c3,0xb0571305f1280b,0x412bd43412ce2ff5,0x815529b9,0x12290c399c5,0x2368b805c29,0x4da8246488c398742d9c9128770b847,0x119d127943a13c461ee4292d,0xde544fb90e04f,0x329473a148cee9,0xf10f85b,0x1d944a13cca899],0x104915),(1290,[0x1c28783189c2b9f91700b,0xca504a891387b5931244c8f1,0x2c91300b6721b5b6a2d,0x8c9b9,0x3122a0368242a11d44a45,0x3d6a092508713877,0xbd4fca2d,0x6e9178771809f13877,0x415393964d6c491e00f1781f,0x582be568cc1f829,0x1f245007e02c19,0xca8ac518582b9c5],0xa80da09),(1410,[0x1808fa650aa09,0x9c07bc929873,0x716aadb9b323253aa09,0xecd250c0471380f1501b,0x3e282504bc917897,0x8ca09,0x3d50b84f1480f1983f1781b,0x1157448d9,0x589053d945a86823825,0x9425a2d472465bcb39,0xe05b0f063dda826cca25],0x368a8238e00792d0d05b),(1590,[0x4c25c3816c4a12cfc8742786d,0x4b50a869,0x9807c794127242a13c6c8b805d19,0xa825a05170731380b,0x7143e1eeaa9c5208ef,0x4492d2055049c5,0xa24e2aa5,0x66d90a2e79cb79,0x4a12c680dc96c29,0x3016d0485427a95b6a0567c87c359c5],901)]
set_option maxRecDepth 16000 in
private theorem ok1 : rangeCases 19 (rows1.map Prod.fst) :=
  records_sound (r:=16) (i:=19) (by decide) mask_valid rows1 (by decide +kernel)

private def rows2 : List ProgressionRecord := [(1770,[0x4127e4148bc399c51602f2289b1700b,0x396cad1784b,0x20a899132b24e4ac9,0xf8a151b08f18057,0x144c6d5130c45e1dc660fd2ca05,0xc815de50e05f,0x3130c4389c5,0x104b05,0x180b6626ca88431c55],485),(1830,[0x25a1e0c6b2478cc9,0x1e08f05504cf1,0x5225d048cc07989,0x96624dad14873,1109,0x5012e24a3910847,0x4b265654a09,0x1b2824e2b79],0x364829d2a916f4f2d),(2010,[0x224ee97b23c07ff25e4c6d,0x16488c39919,0x55a1c4e2c55,0x45a6e6aaa451384f,0xe48d0538c815835,0x38a82544a15,0x7150b84b,0xf48c918033],649),(2130,[0x4651602f45a4d44c995,0xc48980587823a15,0x1a07f5924b6b6ef1,0x1d943a11c6623cf2aad13873,0x3b28943be89,0x38a8245421c64871,0x3d23406f1544a22c3a18d12869],0xa50a84f),(2190,[0x32ec91b89f1802b,0x1945e03fb69c911847,0x1384f4121809e7244a03e249c5,0x17d5648742382916057,0x1ba56496912877,0x370b68245013ce28742db6d,0xb90e06b1981b19863],0),(2370,[0x3890e857c2b1548c8a407bd5,0x449fb2e645013e8ca09,0x2851a85b18057,0xb98921709e7145a919,0x2b90b04f3f2715448c019ac9,0x7145a72504e6d],0x9b474a09),(2490,[0x1943a15cfcc49,0x1480f118871387b,0x11244a16c96cc9,0x2501e3414e7243e1ac7489c3f8250f857,0xa0278e96732b504915,0xd01b89823a09],0x104a398926a47ca09),(2670,[0x1f0aea243a11c6c33d64bc925037,0xc039a31,0x4647023c64b89,0x2e11e56c791803313897,0x8942411c3016c3c1dce2fb9,0xfb4381ac7c86d],0),(2910,[0x1056248942587435cc9,0x5016c4e12c368bc079f90f047,0x6e44612c34a09,0x2ccca9,0xc127156487c2f8c815e09],0),(3030,[0x3b2bc90f877118732289b2708b,0x7923005682432815,0x546c0cfe4a09,0x660fc760cce2a45,0x6023c05b323a46e1ef2ca59],201),(3090,[0x42a301563803e82798c15,0x4c11c34c55,0x8b46c30d568251a85b,453,0xe05b0e3156dcc6d],301),(3210,[0x3fa9f9,0x3935b47a1ec1486825835,0xbc3187c35d991a83b,0x1f0be055048c019aad1085f,0x8e4721dc661ac968c00f8a00fa09],0),(3270,[0x1586b1b89f0a84f,0x5c25815,0xfd40a894078a047eb90f873,0x233ee4e2a6d,0x160471721c4e2ead],0),(3390,[0x330be8247898911077,0x6245c9b911073,0x1151c03b,0xb82b899d128250487c3dea5],0x4b564e95),(3810,[0x6a4d6b89,0x6dfb23c09e81564835,0x782bc851700b,0x5b544a41036a555c8b5],0x2391c01f),(3930,[0xf89891800b0a84b,0x48aea5168c019a15,0x46574825130971608b,0xfe504d8911847],901),(4110,[0x2a13c5002c3489c079950a84b,0x5d28568cee5,0x714461cc96ac9,0x5e58922901e8c516829],0),(4170,[0x104bc91180b,0x5f98aac9412a09,0x324ae13ce4815],0x3e486023989),(4470,[0x1d9192db434bf9,0x22d5127647e0fc3c18ce2871,0x7431a0910847],0x1485ba32ac4f28b9),(4530,[98359,0x10b5448e9792ea70a829,0x1ba4701fd1ca15],713),(4710,[0x7c464aad,0xc02d87831cf90b057,0x8f21f0b6825028c9],0x369d9),(4890,[0xdca6b6648e83d8710a84f,0x3c44e15c3c17f0a829,0x71594a091287f],0x295c2899),(5010,[0x215592914e49891a00f,0x1048602f8ac4fe15,0x295a326562ab6d],0x3b2c55),(5190,[0x2b08e30066160ae62478f31,0x220fe0d654bc9,0x6950f05738aa5504bd9],649),(5370,[0x7246617d0488c39a95,0x64c2d45a82504a2d,0x4e1fc4ca09],0),(5430,[1641,0x1b2592a89,0x1156e2a951287f],0),(462,[0x13245218ce48c9,0x412250b6464f68a44589c29915,0xbc0b9e9,0x2886825bc5,0x290a7154429c5,0xb6542ca51185b,0x118737925642812dd4b850f077,0x1923a16662408ac9,0x3812c3811df68290d05b,0x4228144c1dc3014e169d9,0x9f226428ced,0x30056f54429590b847,0x748c914873,0x700fcf4898399e9,0x70298d911873,0xa047989,0x1b20d6548c9,0xea56cc09,0x1f6b512da4647418ce48d9,0x1c93b2044ec805,0x214959a322a02e825a489912877,0x10a4b6969,0xa5f6888419c51187b,0x57119221614f89,0x10286d25a394bab6d,0x8c238291400b,0xcb9b4088bc27bd9,0x1944c8bc59dc57aa814e4b85,0xb435e195a39a704805,0x1429d9,0x1a4835,0x341767a6748e5,0x863f668c885,0x5b4e4885,0x2169e91923f11f464148d9],0xa40b8c9)]
set_option maxRecDepth 16000 in
private theorem ok2 : rangeCases 19 (rows2.map Prod.fst) :=
  records_sound (r:=16) (i:=19) (by decide) mask_valid rows2 (by decide +kernel)

private def rows3 : List ProgressionRecord := [(546,[0x1d51405fa320140896d,0x3a12dbc9ed,0x14873e8a14504ec50f073,0x2327b44e1ec600ee32919,0x94af248c88c2d915,0x84298883bbd93b2e153a9ed,0x5990a04f,0x8124711e4b5ecb99,0x145f68a0399e513077,0xcb3b952c88831e95,0x499353a55d496d,0x6da1447023c5412c428c9,0x2d6894079c91300f,0x150a3fea4644e1cceccc9,0x45126a326048c03b9e5,0x4c02c8c8a0079d51902b0b047,0x1ea8bc5d8b40792d,0xaab1560c899,281,0xb0a4d49151788711083,0x36d0b04f69232556a75,0x7643013c5e2efb2da9,0x3703e214e4919,0x3348a40fd95178b3,0xa2324e2851,0xb651aac90b053,0x4c8742d9c9,0x14ad95233f67ec919,0xd93daa24dce9517017,0x4cc2d1680f],0),(714,[0x1384b13853,0x1309755a3260cb79,0x194600ed9c87c398511400f,0x882788c2d811,0xb6bd90a04b,0x204f451980f,0x9f22b0d61449887c35fb9,0x309170daf547487831a75,0x5c63c8e04f8c90b84b,0x51a0870f04b0a04b21873,0x7290984bf5a744f2ab1,0x732144640ac649c50b04f,0x228b312877cb3665b6a05,0x7aa2109614504931,0x2d9412ec4b6a75,0x19c8e567219472a091e0d3,0x28016324c4919,0x28cbd9,0x2e436ce9,0x824d4de5,0xc626a4089c5,0x1284f00b8265a815],0x64f85),(798,[0xd49950e04b0b85b,0x8c87829e990e84b1180b,0xd24659c899,0x649ed,0x324b6815,0x464ecbd9,0x2390a25a72c8ac23a7511873,0x23c8c90b04f,0x1588056ab7d4f49c9,0x648742787025919,0xa464601afa28c03986023c09,0x32a8a676c6511873,0xb6d91,0x1888bc439d51e00f,0x2fcc79,0x64a5b7189c9,0x1c52ce09,0x9906a8251a9a9,0xb2a4646a13ce48a44d899,0x2111f88f1b2714ace09],0x46464bd9),(966,[0x452220efae44e14fec85c2d9d1,0xf28990f073,0x9d6648a047bd9,0x3221b582a75,0x28bc5,0xf69ad,0x71414bd91f83f,0x8cff51300f,0xe8318d05f815,0x1e2bd5,0x1aa09,0x28036325ec8e5,0xe4bed7b27e4528a005815,0x16c88431a59,0xe48cc2fc51,0x695c62f5478ce9],0x23226414a85),(1218,[0x3c51285b0b85b0f063,0xe06b14853,0x1c58aa654748f1,965,0x12642889429cf9,0xe4d550f063,0x2aaf85,0x729c913073,0x8523648c919,0x4e06c4218c02a11,0xc321e0be764e496d1c07f,0x6617ce2c451a03710883,0x1b900b15438b05],77975),(1302,[0x832625a496d,0x443a17d6cbd51508f,0x527e502a09,0xd4464a09,0xc90a221772bc5,0x270e656504851,0x30485c23d5575201464f29,0xd8c291809f228b3,0x192b2442c51,0xbc598c9,0x68522a8d508e090f05f,0xda014e2ce9],0x5205c72bc5),(1554,[0x5e05c64935,0x22896d,0x812260ee145d88a407d910e05b,0x64b55193a54601cc0a899,0x5932a46a11c4612efa8d9,0x3c5228b31184b1b0c30b047,0x4da5b536989,0xd92324640aa09,0x1d93aa79594991,0x9900b0c40a835],41),(1722,[0x1922644a16fa28b9,0x1e4c55090471408f1d82b,0xa4e2ff5,0x430e6014b8ee5,0x327629951d8c3,0x1187b118730b847,0x192014caa89,0x329232f54429f9,0x6d38a3c442a09],0x36d1284f),(1806,[0x264b6878319191700b,0x3b2c443689c3db39,0x88150e04b1300b,0x6c851,0xda72428fad,0xf0078c04f9d5,0x3307e6248c885,0x1445007e0c865,0],0),(1974,[0x2801e2674ce45,0x3b3664b692d,0xb49848bb49228f3,0x78a7268c9e9,0x1ea8bc0d919,0x9b7b28d9,0x5ad5b274504865,0x1c0b6566ccc090a04b],0x991c00f),(2226,[0x2612e7e42896d,0xe4a29,0x2a0971e4b68c9,0xec805aca4d442d55,0x2891ca7143e1ec8c969,0x4122175af45,0x14a989138731a037],0x4452a59),(858,[0x412324f6894299d9,0x114b85,0x2528051380f,0x2da5b40888835b851986b17833,0x2711e1709e01504b6d,0x8a9c913077,0x8ca0a6aa80513817,0x108fd5,0x14e28111e8df,0x1191600f,0x2913227136014ea8251e0cf,41,0x64b49c330a61488841e91,0x1445826d22b6d,0x1922f166044582bc14a09,0x132504e691b85b,0x8aa6d,0x1609e3a45803fecbd9,0x5a21e0a70b6248d90f06313017],0)]
set_option maxRecDepth 16000 in
private theorem ok3 : rangeCases 19 (rows3.map Prod.fst) :=
  records_sound (r:=16) (i:=19) (by decide) mask_valid rows3 (by decide +kernel)

private def rows4 : List ProgressionRecord := [(1122,[0x1a4128743589c29fb9,0x3ca2a0363803e1456c825,0xa04b170af1185b,0x2711e1a43016cf881111073,0x3d5d8a0167cb29,0x1d0beea7888602fb51,0x1749d1,0x150a68247833ccadf9,0xf16648b00fa09,0x74b7922897,0x2ea280161e0c7ce5228e5,0x13242a14de4851,0x6d60c9c9,0x17abc5],0x392326248850f063),(1254,[0x51322727dc851,0x1ea90c678a5,0xca0545e2cc14c15,0x1ea4ec96d,0x295af23245e17fb8ac9,0x1f22712e01504fd5,0x23321604a31,0x1950a047,0x2b84f85262496cc9,0x9624b51,0x16d563824c4b49,0x3c53b20d4d4815,0x324648d970b0a4c89c5],0),(1518,[0x324e486d13853,0x52ae24f2b11,0x285c27885,0x2da220afb1414a31,0xda91604d79,0x4f91d0633e2ab412805,0x887c3dbf5,0xa005919,0xb69c9,0x4674b89],0x2d152a0a4089c9),(1914,[0x28942d991,0xc14441ada49b9,0x16d1389b0233e4c8a05,0x36502bc9,0xe4a89,0x3f2a561485c23d79,0x30cdf90a8536da7242411e24c19,0x7254485827869],0x209160471986b13017),(2046,[0x5264522991,0x290f0470f057,0x144415d68805,0xe2860238b02b9c91a07f,0x8524641485027ba9,0x180b67e43a16c428e9,0xc89a97128a7b2991178b3,0x5205ce28510e281674a6d],0),(2442,[0x150a6530e6f445e05ce2829,0x4c1dc6c919,0x16b46ca89,0x254829,217,0x3ca9b41ad19],0x22a3e618b89),(2706,[0x1305f592654648942d9d9,0xc8bc9,0x1028f06b96d,0x461ec2813e36865,35797,0x1888980b915],0),(1326,[0x1465bc851,0x28d8678c01da15,0x28885429811,0xa284474c091388f,10693,0x393127e48f419dad,0x288742d8f0678c815aad,0xbc0f8b4158050e04f,0x35393b2522825,0x9939259c9c9,0x10a8260ccad,365],0xe2c49),(1482,[0x11285c298f80f9ad,0x8c439ed10a4670a991,0x981ac28bd9793ea45aec5,0x200be8272c919,0x188fd5,0x119b3232408a15,0x2390a04f,0x122c2917887,0x17172ca89,0x1329b51ac050c04f,0xda3645203e64d95],0),(1794,[0x1721e0e6a25648e5,0x96a9d55c805,0x148510b84f0a04f,0x8922601f026c4829,0x58f204402ff5,0x7151c87027bd5,0x14496d,0x2958a22651a811,0x108e95],721),(2262,[0x2f0661e08f06432a09,0x7a91106b,0x126712829,0x645e29c9,0x1126148a02f91879919,0x12a414d91,0x980bb49],10693),(2418,[0x602396d,0x1e88b805e850b05726857,0x4b0246c23f72919,0x148b913873,0x1168742dad1,0x26deca8d7448bc59b05],0x7c23a45),(2886,[0x28050c05b,0xd2aba40889c078a80d8983bb6d,0x2c11da4a251005f,0x72516811,0x9b5c2919],0),(1938,[0x672e240afb91785b,0x854b6cf1,0x3e485c29a09,0x1c97124663cb89,0x7835ce8a29,453,0xb250a8a5,0xf162a8883f9a9],0x1928e414b51),(2346,[0x1e58920150ac85138531b80b,0x826648a84ba45,0x31312762c15,0x7027c09,0x2648e5,0xd01b8602b878299c91400b],0x4490538c5ea805),(2958,[0x48a6b6e286d,0x6d1a4b3e5229c5,557,0x4a938a71402ed1,0x12854299c9],0xe29b5),(3162,[0x1389b0cbb160c815,0x80a0a4e29d1,0x148a2cf94a15,0x368a54123a432aa5,849],0),(3774,[0x9c4d8c9,0xb85b7e23250ab51,0x6b59291459af5,0xf2604825],469)]
set_option maxRecDepth 16000 in
private theorem ok4 : rangeCases 19 (rows4.map Prod.fst) :=
  records_sound (r:=16) (i:=19) (by decide) mask_valid rows4 (by decide +kernel)

private def rows5 : List ProgressionRecord := [(114,[0xf28bc2d8a42b86d,0x5148a6b60a991,0x202fb90b85b,0x3812c64a89,0x3648e8678150b053,0x20289c4ba45,0xe29a9392144d6995,0x4d47c07cca815,0x2a5323a544602c0a9c9,0x4434b890e84b,0x65428e992100b,0x894e28f10b853,0x62602871,0x2327144c878299c5,0x725a4ead0d04f,0xc8899,0x968a5c2ae2588b39,457,0x4319e46678b49,0x82434885,0x89602bd5,0x146402c09,1045,0x82414851,0x3244621d169ed,0x413126c4a09,0x3e45e2cd1296d,0x6b4e4ec5,0x2a8248c8b5,0xa85c27805,59471,0x5923650496d,0x7a92b21946ca15,0x3706e464649c5,0xb6bc9,0x245232b25ecbc9,0x729c93b281624851,0x815e2919,0x9b4981ade4c49,0x824c4b85,0x3d4995,0x2e14c4c885,0x5a436c2d,0x1154eb5e4461ccca865,0x1dc402ac9,0xd245611cb8919,0x1f272c8b8399891086b,0x5a556b85,0x2396a28242885c2b989,0xbc2f86029c05,0x4124b40285827b51,0x4017c64a09,0x5c1ec4217c64b89,0x15e464c4900a5d63ca95,0x14aa25,0x202919,0x392264788c9,0x693a27a5e8fd5,0x1c4df5,0x6a3325aaa45,0x4cac9,0xaca01504c150d04b,0x2b1422844029c5,281,0xc0571f246544b110e04b13897,0x192e1624f29,0x1704f0e84f,0x232394e4a151988f,0x8a3117877,0x51236464a45,0x3011c14c09,0x601cda48050e85b,0,0x8429c601ad16a45b328a408f45,0x5027c850b04f1480b,0x180b662402919,0x6440286d,0xa7443411e02a75,281,0x224ac90a047,0x2a230e621474a31,0x9da0163285823f95,0x34a891e0d7,0xcaa29,0x502787c39a15,241,0x13204582c05232fe4caa75,0xb6d91,1225,0x11c9d9,0xcaa2d,0xeab89148971e00f322825b692d,0xe898917887,0x624f2c29,0x50278c00fa051404b0a847,0x1b3a24c895c27f51,0x188a45,0x1a4dd1,0x644e4a09,0xd4556a050b053,0x1f6a45,0x4510529163c9c5,0xa96fc991,0x1dab518921a0b6464529c5,0x714288f9,0x48a724e2c49,0x2a09ee250ac91,0x824ca805,0x691928b544825,0x6487c27851,0x325a4e59,0x64a5b414e31,0x852f14b6a09,0xb2704dc500b714ca989,0x12c8b9,0x1c634ab1,0x2248cc5f8250f077,0x19143013cb6c05,0x330c63c6028c9,0x2049d1,0xc8a351f25b4d49191d88b,0x55e48702fa09,0x3307e824d48883f805,0x9b536835,0x32a644eab49,0x4c815,0x1489baf2264c49d9,0x1b50d057,0x1c502f85,0xa8538aa72522c15,0x78a3509ec1402989,0x1955121b48cc45,0x4c9bd2454c8d95,0x2b271704919,0x170a65645203cc89c5,0xc4c29,0x5d5c2b51,0x3048d93920449a829,0xfc47a45,0x42272402989,0xf6464a39,0x82402c55,0x1b464b050c05f],0x1a4919)]
set_option maxRecDepth 16000 in
private theorem ok5 : rangeCases 19 (rows5.map Prod.fst) :=
  records_sound (r:=16) (i:=19) (by decide) mask_valid rows5 (by decide +kernel)

private def rows6 : List ProgressionRecord := [(138,[0x824e89891b80b,0x5c2dc45,0x1caa57ecf65,0x270a7b444c03cc8b89,0x85110774121b75c851,0x1f940a72564c85,0x2809ea2514a15,0x264915,0x1d07b,0x3411ce4858278050f073,0x1124648b9,0x1320a4e4899,0xf145cc492205f,0x62588aad712794c4805,0x54120d588bd9,0x2945023cf2a89,0x1182a014c4989,0x52b3251685023b89,0x714eaab9,0xb827a451784b,0x150970a28253aa45,0xc174aa75,0x10b436811cd21b65a805,0xea9151801b,0x1e90b84f0f047,0x19106a6247833c42989,0x45a4869,0x42a71414ab10a04f,0x1709f324c8a25,0x204ad113863,0x204a05,0x3120a564851,0x825e2805,0x44ab2464829,0xa50a2170960a518dd1,0x8c96d,0xd6ba9,0x82a324b8a45,0x9145c1cc149d1,0x14d692c79ec5,0x14c353db8945c92d,0xb6b5511057,0x1609e856c4c49,405,0x40942b5e4428fc1f815,0x7b3024ca9c5,0x264c4829,0,0xb5a014529c5,0x112774a451300f,10321,84549,83973,0x2a01436829,0x289feae264ca45,0x2d140a46402a15,0x10240a8bc3b825,0x1a0bf1480b,0x324541ad568b5,0xe4a09,0x6a7c4c49c9,0xe8318110c05f,0x3c18ce4c79,0x13e4028c9,465,0x40913097,0x108638133242e13cb6bd5,0xa1c09e395e28c9,0x2a14c5e0cdfacc9,0x2ec8802fa15,0x3ed06a825a8a09,0x4ccc910863,11285,0xa541aa95,0x51322f448ca39,0xe85b4123243e1eda89c5,17,0,0x1024028e5,0x394b6bc5,0x3121b5ecc49,0x324649d9,0x2da280363801e824b6d25,0x14a919,0x9926d5029b5,0x5002c64815,0x48a74452bc9,0xf64fc9f1,35313,0x3015d449d5,0x2d14127240abed,0x1f0ae854e49c9,0xe42b8153121940a87829811,0x32a35,0x4b27245caa5,0x4218e02915,0x5b504829,0xcc31ad9,0xb64c8811,0x3015c4cc51,0x8ca05,0xe2c511a037,0xa7542a11d22c79,0xc95c4a951985f,0x1f0d7114e4bc5,0x3d54123c5e8ce9,521,0x220b61e0ae625ea811,0x1bb582e311609b,0x2da5674abb1,457,0x6951805f,0x82402c09,0x8a85b2b0b414989,41,0x28a95,0x1d312508a45,0x4cba9],0x8502a0148cad1),(770,[0x232fc60c9c9,0x2c15ed6504b59,0xda8c5,0x1ac89435a851085b,0x14ad51d0b311873,0x982f9d9,0x4c899,0xcc898398a4398c0158d9,0x461cccc9e9,0x952325748a0478c5,0x365d48d9,0x2a53b2cc6b4bed1d063,0x5172ca0912877,0xe288c3dad9,0xda4d6b886023c29,0x3368c5118471400b,0x359178b3,0x1990e86b,0xb4969,0x461ce8cef51a0bb,0x568c898279c9],0x4e999),(910,[0xa02f89827c19,0x1194521ce8c87839999,0x20289c3db65,0x5b2314441dd549d9,0x7948e23dccd99,0xb511063,0x5412ccc945933a55d49b5,0xc51c08f,0x648c03b8d9150a313873,0x1991300b150a71902b,0x73289554bd5,0x2149b5,0x457b2aad,0xbc598dc0f919,0x71554d95,0x28a264e4ac90b057,0x372a54dafd9,0x3e0fe314cca89],0),(1190,[0x55b064da89c25bf1,0x1ac8842f9b513097160af,305,0x4c46c8cc07ad5,0x1450f857,0x10c39999,0x640ad6a935e53eb4cc9e5,0x412aa6cca05,0x3d51084b,0x1400b932ce5ac8651e0d3,0x36cd19,0x332516f286d,0x94da8c5],0x118f851284f),(1330,[0x1a644602c4c1ccca9e50e04b1304f,0x842d869,0x16c87027945,0xac2388c39888279d9,0xa2969,0x192d6558df5,0x8c398991806b18073,0x7803f4cae9,1529,0x1c7189b5,0x225132664a28c5,0xcc8d427aa9],0xcc815)]
set_option maxRecDepth 16000 in
private theorem ok6 : rangeCases 19 (rows6.map Prod.fst) :=
  records_sound (r:=16) (i:=19) (by decide) mask_valid rows6 (by decide +kernel)

private def rows7 : List ProgressionRecord := [(1610,[0x3c1cdac8883b85c27945,0x36c051408f,725,0x291f83f,0x18aba51aad5,0x5a44a15dea8151d063,53,0x7daf66148a0058c5,0x1985f,76017],857),(2030,[0x1ac969,0x7162ac05,0x8c2bc99,0x1e14ccad5,0xb672c8882dd19,0x28a210c70a46c899,0xd01b9990f05f1c07f,0x3324562a9991985f],0),(2170,[0x20cb591304f,0xa43e15cfc931,0x32554c99,0xb847a32ea79489c398c5,0x3646027ca28b5,0x5145e2cc628742dac9,61535],0xcc86d),(2590,[0x7027935,0x545203d6c8702dd19,0x2549451184bbea31464e9518073,0x26d7339644612ccc8d861d31,0x46504a6d,0x25dea76594a59],409),(2870,[0x842d8a047d31,0x3fa85d,0x6c9450e05f21873,0x8c3dad9118730b847,0x28aca48c999],0x5423894278f1),(3010,[0x2e89c3d899160af0f0631700b,0xa28980586d,0x14c7d6ae9,0x628f0079991809f,0x6645007cccc191983f],45131),(3290,[0x3592d3a64cc945,1433,0x3d53333945e06cda919,0x1d946c945],0x58258e0078702dd99),(3710,[0x2612eb64fcc19,0x15545412c629c9,0x51271554969,0x1549e51a037],661),(4130,[0xf857178731700b,0x28a9644c9c9,0x38ad91902b],0x441ddbab05),(4270,[0xcc07a5d0f063,0x12c99914873,0xa28d9],0x29158a7),(4690,[0x8c399450b84f,0x666aa871,0xa285c25a051902b],0),(4970,[0xde26644c02c4217e32935,0x4a1dc0a9e513873,0x198871],43417),(5110,[0x62b59,0xb49991280f,0x1981b],0x54238c5),(5530,[0x1cc919,0x5aa4643a1cca2969],0x14526a1c736a89),(5810,[0x5203dac8c513073,0x3391387f],0x990e85b),(6230,[0x1185718073,0x2d51c08f],0x81436969),(6790,[0x824fc9b5,0x640ac628c51184b],0),(7070,[0x1048c015888278c52708b,0x3a42e8cc1faa9],1433),(7210,[0x22a8c055a09,0x62860239691b0c3],0x702daa9),(7490,[0x1ac8c5,0x5007e4caad],0),(7630,[0x1408f1586b1b89f,0x2648ca6d],0),(7910,[0x8c2b89435a0911077,0x1048e01daa9],0),(8890,[0x40a5a41a8c5],0x26462999),(9170,[0x16a999],0x5d11847),(9590,[0x1548a005995],0),(9730,[0x3a1cd2e88c05bf1],0x3e4aa9),(10430,[0x3b23f07e32434ad9],0x146512969),(10570,[0x3a4149b5],0xb0571c07f),(10990,[0xb567caad1707f],0x36ed9),(11410,[409],0xf83f945),(11690,[0x11570a9991a00f],0x102c55),(12110,[0x3515847],0x2674ab59),(12530,[0x331412314b4a09],0),(12670,[0xd915097],0xa2dc5),(13370,[0xfb544b591f03f],181),(13510,[0x1028f005a31],0),(13790,[0x648c039d311405f],0x1f8af),(13930,[0xd91806b],0xca8c5),(14770,[0xa2b3114873],0),(15610,[0x5e0ec62dad],0),(15890,[0xdd6cc9d9],197),(16030,[0x2b14e9b4a28883b870279c9],0),(16310,[0x31888425ad5],0),(16730,[],0x6d5f8a09),(16870,[],0x11c47d19),(17570,[],0x883b8d4279991106b11063),(17990,[],0xa28702fba9),(18410,[],0x794a2a85),(18830,[],0xaa6f2969),(18970,[],0x19911873),(19390,[],409),(19670,[],0xa851825),(19810,[],0xcc8c03b8c5),(20510,[],0x16c89805945),(21490,[],0x4990e063),(21770,[],0x1180b13073),(21910,[],0x7821ccc9e9),(22190,[],0x16096b64cc8c511873),(23170,[],0x332325548d01b8c5),(23590,[],0x2c12c6e07ee2a35),(24290,[],1005),(24430,[],0x71462f85),(24710,[],0xb24ec88c2bac9),(25130,[],0xe4ad5),(25690,[],0x1f652cd19),(26110,[],441),(26530,[],0x2b88b5),(26810,[],0xcca05),(27230,[],0x28c9a9),(27790,[],0xcc8d9),(28070,[],0x4416d6aa39),(28630,[],0x28c9e5),(29330,[],153),(29470,[],197),(30170,[],0x1a0bb1280f),(30310,[],0xa3251464969),(30730,[],0),(31010,[],0xa2e89),(31430,[],0x3e4bf1),(31990,[],71779),(32270,[],0x16a9b5),(32410,[],0x19833),(32690,[],0x2d6a35),(33530,[],63607),(34090,[],0),(34370,[],0),(34930,[],197),(35210,[],0x456b8b59),(35630,[],0xcca0912857),(36470,[],0),(36610,[],0xa2aad),(37870,[],98355),(38290,[],98383),(38990,[],197),(39410,[],0x2148d9),(39830,[],0xf85715087),(39970,[],0x1acd19),(40390,[],0),(41090,[],325),(41510,[],0),(41930,[],1593),(42070,[],57439),(42490,[],1417),(42910,[],0x41226504999),(43190,[],45131),(43330,[],745),(44170,[],59491),(44870,[],409),(45010,[],0x593a660cb65),(45290,[],0x35913073),(45710,[],0x104935),(46130,[],0x182ad5),(46270,[],0),(47110,[],0),(47390,[],1305),(47810,[],689),(48370,[],0xda8c5),(49070,[],1005),(49630,[],201),(50330,[],0),(50890,[],0),(51310,[],325),(51730,[],409),(52010,[],857),(52570,[],681),(52990,[],181),(53270,[],0),(53830,[],437),(54110,[],0x28c9e5),(55090,[],0x66474945),(55790,[],0),(56630,[],0),(56770,[],197),(57470,[],409),(57610,[],945),(57890,[],0),(58030,[],0),(58730,[],0xc51a03f),(59710,[],75895),(59990,[],94335),(60130,[],0),(60410,[],77919),(61390,[],0x150a71602f),(61670,[],0x11888c05899),(61810,[],0),(62090,[],181),(63490,[],0),(63770,[],0),(64330,[],0x112dc5),(65030,[],53319),(65590,[],437),(65870,[],71807),(66290,[],0xcc8f9),(66710,[],645),(67690,[],0),(67970,[],0),(68390,[],197),(68810,[],0x1c0bb),(69370,[],0x8ac2d),(69790,[],0)]
set_option maxRecDepth 16000 in
private theorem ok7 : rangeCases 19 (rows7.map Prod.fst) :=
  records_sound (r:=16) (i:=19) (by decide) mask_valid rows7 (by decide +kernel)

private def rows8 : List ProgressionRecord := [(70,[0xd007931,437,0x8324e1165143812c5a9c9,0x9c3dad51700b,0x1f8bf1,0x232898278c5,0x5c279450e04b1707f1405f,0x104b85,0x7945a945,0x1951384b2d2220ee514fcb59,0xda919,0x1e0c6264ccb59,0x41928ab64580bd0489839935,0x542388c0585d,0xcc8bc39a59,0x66504b59,0x6642eaad,0x4da825028b057e99,0x12a5acd310f073,0x4cd191087b13097,0x9656a9c5,0x1049451b89f,0x5203dacb75,0xda8c514873,0x1c0c6316e28a5,0x2329b512847,0x602ae64999,0x9c3d8c595a4c5f886823b65,0x5a52ca85,0x1085f0ba8d51c8c5,0x12ea090e04f,0x6a9b4348a047999,0x1188a843870318f9,0x4216e8c89c3db59,0x1ac8f81fd19,0xa0059991105f,0x202945,0x250d671518a85,0x79478b59,217,0x8431ad5,0xd64561ac2a11c3c11c2e945,473,0xa2b5915097,0x42da325155486d,0x8aa4c4cc88c398a4478d01b94511077,0x3816c62b59,0x3813cfc999,0x7c238940788c39935,0x1d0b3,0x55e4dc5,0x3e15d6c9c511857,0x2ccad51300b,0x2901e0a504db9,0xe67faad5,0xc50b04b,409,0x54258cc078c5,0x4551184b,0x7642a11c8e23c64854239c9,0x2ef85,59491,0x16c8982f8c5,0xb241ac99,0x6d55c9e5,0x230c62209fbc40a8d9,773,0x7960c931,0x4ccc50f857,0x19833,0x118736b25144c935,0x5a888319f1,0x112dad,0x4a03c3894516a05412999,0xc03983515847,0x15684823cf9,217,0xa29693323919e2949a8d4598d9,0x628c0159b51803f,0x18b6b4b4ba9,0xa43987c3b88c2bc55,0x843de95,0xda84823c55,0x6242ed19,0x104c99,0x6007c4615ca28b5,0x1e51307355251558ad5,0x4da29016665029991f83f,0x2a0967a464999,0xcc865,0x18913863,0xa4cc8e047ad5,0x461cc861cdac89c39a59,0x665948c5,0x6157da514d4d19,0x316fa8c50e05f,0x19913863,0x104ad5,0x155464815,0x6289c059951a89b,857,0xa462a35,0xa28c019ab11184b,0x2591408f,0x6b3264b48c5,0x138735d3e14f2899,0x3a11ccc945,0xf05b18a324cc945,0xccfad150a3,0x12a502aad0e873,0x601dca28d9,0x1ca45a815,0x4d4628c50e04b,0x14c464b59,0x333a5462919,0x6a4cc878399d9,0xda8c03989c3fad5,937,0x220d7465048d91902b,233,0x2148c035a09,0x3a0c67968ca35,0xbc0daa9150a7,0xfb5c285c238d8618151300b,0x6013d02bd9,0x272878318c5,0x7431d69,0x666cc999,0x169662264f29990e063,0x7644ca311105b,0x52a945c02deaad51184b,0xaa44a15c6499911873,0x9643c1cd02a2512877,0xa2574858258b5,0xe9cb2665aca090a84b,0x38a8c5,0x700eca28c815969,67659,0xd4a2b592907f,0x344a25,0x3013e315eaad9,0x512e656c945,0,0x7c4a2999,0x1f25c2a6d,0x3c016230e62646cad9,0x514da88c3d88c39999,0x4a03f4cad513087,0x3c01e6641a9c5,217,0x9b4628d92307f,0x1d88c5,0,0x3256a8f0698c51380f,0x2148bc1787035999,0x7c46286023945,0x15c43285d,0x104b598aa31556b59,0xe2a2564995,0xb5a316b48d01fe39,0x553b25ac8702f945,0x9aa09,0x6d18ace736f39,0x24cb31,0x112d89,0x4a1dc4218c6c835,0x765bf24d4628c9,0x3a16c5c1fe8c945,0x45504945,81931,0x10a462a05,0x3148c8743188c238c5,0x1794cc999,0x18ad65ece6d1983f,0x4ea515c2c65,0x1ac8151902b0d047,0x18a3703f464701fcdab99,0x1f69f1,0x8c05bf1,0x6d42eb25,0x18c582969,0xb5178b3,0x1b65ac85d,0x2ca88c39b85,0x23266496b75118631581f,0x1bd554945,0xb84b1600f,0x1648990f05f,0xa287435871,0x5425c19,0xb04f13073ae2966e2999,0x369c5,0x26aca4f48e9,0x70258b5,0x5e5332825ac8c5,0x825048582b945,0x3b2ac9,0x4d5048991401f1981b,0x28a5a44cb051a037,0xdca7c4ec9f1,69747,0x54f2945,0x70258ac538782d999,0x34a8cc2f9c91180b,0x5e0eccc9e5,153,0x2d3f24a2a091e087,0x789451187f,0x1aca25,0,0xb32664682eccc945,0x2a95b231554ef5,0x51542d1911047,0x2d554fd91a84f,0xda899,0x315cc8a00588c3985d,409,0xb03bad9,0xb04bd323154a825,0x1154628702d915,0x724dcaa9,0x45464945,0x513464600cc36fc9,0x4c13c4a13d04bf1,0xcc999,0,0x1464702efc2999,0xcc47e2bccc8c5,0x883b8e007999,0xa8f83f8291386b,0x1aca05,0xcc8582585d,405,0x11889d7da1508e76672999],0)]
set_option maxRecDepth 16000 in
private theorem ok8 : rangeCases 19 (rows8.map Prod.fst) :=
  records_sound (r:=16) (i:=19) (by decide) mask_valid rows8 (by decide +kernel)

private def rows9 : List ProgressionRecord := [(110,[0x76462ad9,0x20c87c2d9c9,0x18a667dca95,0x315f89c9,0x1bcbf91085b,59499,0x1380f66246504aa9,0x8246288c27b59,0x69662325c28c51e03f,0x6b21d0d62709e314ccf39,0x160af0524d50285d,0xcc8842d989,0xc91b87f,0x35c825,0xc529873,0xf89991c01f,0x5b2280ef9d4da945,1137,0x2091380f,0x2208e664e4cc9,0,0xa59c8842db89,0x1548c5,0xc582aa152ebb5,0x110471286b1305f,0xbc19854278c5,0x5d6b2514b4a09,0x88358c5178b3,0x461cc5811c6287823b31,0xe49a9,43437,0xb51d0b311073,877,0x2c13d6aac9,0x36414815,0xaa4e4935,0xaa502945,0xb489c478c5,0xbf35a41a9d9,0x260be855ba8c5,681,0x9823aa9,0x462ea504d450b84f,0x2645a9f1,0x26462945,0x6b3325548b053869,63575,0,0x5c2b835,0x1802b052314ec9142f8d9,0x8aa8954ac55,0x4134c44415ca28a439ad9,0x6252eb79,0x7c4648a5,0x1e4a051085b,0xaf2514cc9c90b05713073,489,0x316368d03f94518073,0x1995d2314cca09,0xea42c13fea85d11873,0x1586b9991585f,0x8c3f9b91085b,0x6e6d686831b31,0x4611c62ba916057,0x3144411d22999,0x5aa2811e31636b25,0x138970b047,0x1748742f8c5,0x28b32464945,0x6e16c4411e54ae90f85b,0x732516b48d9,0xc02d829,0x1e21608f7e554829,0xd4aad,0x752716b4ec9,0x7025c6cc6d,0x514600cccc9e5,0x11b43411c628e831c85,0x7833cdabed0e86b,0x374a05,0x1455535a536cf1,0x198ad51787f1481f,0x4a7649a9c9,0x4e26c62aa5,0x1a8e4538982baa912877,0x19642c11c6611d04999,0x198bf5,0x716bcb31,0x514e28c5,0x8c438c5,0xc48c513877,90283,0x3a1ad6c945,0x118731187b0b847,0x3e1ece29451107f,0xb4a0518033,0x2248c5,0x6db154883bc62999,0xc0472b84f8535a4368e9,0x8c2dd711b81b,0x88258a5,0xc019899,0x26a9d51a919,0x2609e7e436989,0x39c85823ef1,0x1a634999,1969,0x1d22801631674a05,0x8c239991280b,0x690c05b55231624aa91602f,0x8245ae6d,0x1548c51284b1084f,0x421cd04d19,0xf85b160af,0x1bc8943be6d,0x6b29d45e2cc4e8c5,0x35913877,0x1b85b1285b,0xaa4648c51400f,0x1d0d6de554a89,0x238ad928b3242edf9,0,0xf85b1304f,0x3326654aa09,0x3a1aca2ba9,197,0x2d4b4969,0x580bcb49a9,0x195128576b3124c49d9,0xcc8d067a6d,0x629d91304f,0x174b4945,0x2b4fb1393325549e5,0xd05d8c5,0x4216cd4ef50c047,0xa24dcd19,0x230e6bd4b4855,1385,0x1f21c738a1511057,233,0x314e49991186b,0x330d62c05ef65c2a05,77903,197,0x5168c8c50c05b,0x18a2d44a17d56945,0x2c15c2e815,0x6546c99916047],0x2751cc71)]
set_option maxRecDepth 16000 in
private theorem ok9 : rangeCases 19 (rows9.map Prod.fst) :=
  records_sound (r:=16) (i:=19) (by decide) mask_valid rows9 (by decide +kernel)

private def rows10 : List ProgressionRecord := [(130,[0x580bcec8e5,0x8260c888238c5,0x9827999,0x4216ca28a02f945,0x1287f218af,0x943dac92109f,0x4c8b5,0x664628b017b85,0x3942e8702d999,0x7839d19,0x9c05d190c0471284b1280f,0x1228c50b04f,0x5a8e83b8a439a09,0x19d6328a80d9c5,0xdd70ab65,0xd867cc51280b1380f1387b,0x1048ec579a9,0x3049691705f,0x10ab05,0x1014a2945,0x1e2464cc9,0x1188717833,0xec999,0xaa4a288835b6d,0x4415e2a8883bcad,0x628582785c278c5,0x9743a11d0a825,0x5b2db51c945,0x1ea49a85827d991700b,0x62b99,0x1549350e847,0xa289c478c5,0x4c13e3cd692388f,0x342b59,0x629e51e0a7,0x4415ce2b59,0x5a94521087,0x629451380f,0xab44418ce4d19,0x4645add9,0x28c8c511047,0x54258682b9b5,0x6006d12ba925a794da829,0x1a54441ac12899,0xfc8582b85d,0xf83f8d847c990c04f,0x2609e4d4a29c5,0x2a096975649991501b,0xa2462aa9,0x2028e047a45,0x3ea9e5,0x260be914b48c5,0x1124f289c45945,0,0xd6764b59,0xb549421d92825,0x202a15,0xb82db5913873,0x1748a851a59,0xfb4601dcfc8d9,0x3531242e8a027ef5,0x1387bd5aaa4ec8c9,47183,0x15a4628c815af5,0x5990b047,0x23c8a853a091106b,0x1605b1e0cf1300b,98315,0x514cca75,0x1990984b,0x27136314e2bd50e85b,76457,0x9c2bb5916047,0x3250b0470b84b,0x3a11de48c5,0x7226ccca25,0x290e6180b6315cc9f90e84f,0x230f3160ab,0x36a8e4a2945,0x7c9451781f,309,0xd92795928b5,0x251304f,0xdac29,0x7b2315568a00fcad,0x3990b84b,0xa28bc079990e85b,0x124578f9,0x2e8b839c85,0x1d9472ec91587f,0x6b245516e350f06b,0x116945,0x2a919,0x5d2824421ece287423945,0x1124d4945,0xb057bf51b81f,0x32c999,0x5e2cca28e5,0x19cc7917087,0x1548dc2d848238d445d95,0x7a21c628c5,0x4c91a887,0x144b59,0x80af65949c5,0,0x5939a47c8582b8c5,361,0x7427a6d1284b17877,661,0x9f21d08e727b28bc2dc55,0x132314a2d19,0x664a29a9,0x62aa910847,0x248f7,2009,0x629b5,76053,0x2aa950f877,0x1e918a6e4748c51480f,0x2350f85f,0xcca89,0x2e8ac45ce5,0x3caaa4da8c52b877,0x8a8f83f87c3d8b5,0x628c5,0xb48e81f86d],0)]
set_option maxRecDepth 16000 in
private theorem ok10 : rangeCases 19 (rows10.map Prod.fst) :=
  records_sound (r:=16) (i:=19) (by decide) mask_valid rows10 (by decide +kernel)

private def rows11 : List ProgressionRecord := [(170,[0xb0178dc05c99,0x7e3467dcc15,393,0x7435a85,0x855ac9b51384b,0x1a4580be0c8c5,0x1569b5,0x984bd19160af,0x628a44d87031b31,0x7007cda94514863,0xe24a2ee9,80027,0x6603e628842fcf11b0cf,0xaa44e03dacaa9,0x2c48a42b989,0x602f8e5,457,0xa40d85d1605b,305,0x76d663ae4628c9,0xc511073,0x16a945,0xe28c50e857,0x2609e3146603ce28ac4fb59,0xda89c47bd9,0x7691304f,0x722ec6ca09,0x4c03dd4931,0x3990f85711087,0xbb2916788711e8bb,0x20a8e9,0x450be97692a35,0x75279542945,857,0xf83ff59,0x664f4e59,0xcc8c5,0x8c8942d8f9,0x3a90b04f21873,0x18544c17c2c15ca2ad52107f,437,517,0xb240ab25,0x392664f2999,0x5d3eb45627dac8c5,0x664628582788435a09,0x2fc9b518a4d624f29,0x2d50e85f,0x2a8f83f8c8158942d8c5,0x12a462815,0x1b5f0b1e412ad5,0x628e44da051e0cf,0x1c0bebd6cca15,0x1989b50e85b,0x628cc1faa9,0x5c17ec4a091e0d7,0x3159888425b59,0x1eaaa5,0x31554d99,713,0x5e07cd48f9,1017,45131,0x314680dc748251e0d3,0x28a194da9c5,197,0x5406c12b59,0x1304fe73264628ac2f8ac3fb39,0x364945,0x280172a452945,645,0x393f24c4869,0x5168c9c5130770c05f,0xe482510873,0xcc8c5,0xce76ca85,0x2609fb2598ac91700b,0x1325928e427ead,0x6d18a7e672ad9,197,0x314a2de5,0x1451587f,0x1a037,0x2c1162f0b66562a999,0x198a75,0x10a554b590b057,1649,0x3f955262462c55,0x369b5,0x1705f04b9c652e350f063,0x628602d8c5,0x4a13c5cbd9,0x3e1ccc48c5,0x28b8d50495c3bf85,0xc4a39,0x2388c513077],0x8c6f2c49),(190,[0xd6c153ca5a45a8a42bad9,0x2609e516028e427fb9,0x1d0cf0e04b,0x654f2aa9,0x4602c9a89839899,0x1a4daaa5,0x38a3c40a88823e99,0x4d42e86823871,453,0xc51489b,0x13c4e4e15,0xb82f869,0x4421c4216c12aa9,0x20aad5,0x4621d168c5,0x5e2cc3a1cec4a09,0x552314a28f9,0x150e04f,0x5b2b2504b31,0x2609fea4628e5,0x1548c5,0x8cbc9,0x314629d9,0x315048c5,0x315d488827b75,0x461ccb486d,1305,0x6245611c62919,0xb4aad17073,0x4d504995,0x8249689827815,0xb48b83d8842f89d1f07f,0x2bcc49,0x260ff0148c899,0x1a4a2fd5,0x264df5,0x3142a88823ac9,0xac4e2999,0x232d644e25f188c5,0xb8278c50b04f,0xbc3b8c51988f,0xc90b047,0x51414999,98419,0x296428c035d99,0x5816c62935,94287,0x89226564ad9,0x18b4c7ca88c39a31,0xcc238f06bae9,0x3e1cd0ab59,0x3f94ea3142c11c788150d047,0,0x2390e86b,0x1e00f2609b6dba64caa2d,0x7945a8c50e873,0x1801f1404b0a847,0x6288c2de892b84f,0xa44d945,0xab4a289827945,0xc51a877,0x296fc829,0x1da8682d8c5,0x16bb66248c5,0xda9950e063,0x2743e13c9aa95,0x51718e59,0x2148c5,0x81564999,0x18a3317eba43c1dc7213c38c69,0x1014ccc05,0xc519863,0x7c945,0x660fd6a9a90e05f,0x65536945,0x99662764ccad50e847,0x1e15128682b85d,0x22a88827c151705f,0x1448d427aa9,0x2f4995,0xa407899,0x70a314c4ad9,0x58238c5,0x62999,0x11540aa39,0x332264368c5],0)]
set_option maxRecDepth 16000 in
private theorem ok11 : rangeCases 19 (rows11.map Prod.fst) :=
  records_sound (r:=16) (i:=19) (by decide) mask_valid rows11 (by decide +kernel)

private def rows12 : List ProgressionRecord := [(230,[0x664a28dc05995,0x667b2855,0x883baa91300f0b84f,0x855acac9,0x2648c5,0x682395d0f0731085b1d07b,0x1304f1ca4d5ac8c9,0x5c9102f9c9,0x2090b047,0x6244411c5023c629b5,0x5527943a11dc4825,0x1988bc25c05,0x9c35a09,0x216e6918a1b45c29c0ae95,98331,0xcc23869,0x44ab54b4ad5,0x6289c31999,77903,0x8242e829,0x5142e12d18a252285f,0x1ac919,0x82a340d6515229ad,0x14a899258f317073,0x1ac8882b8b9,45135,0x10ad791f83f1085b,0x983f829,0xc50d047,0x44946bba56adad1304f,0x8d5228c5,0xa462829,0x31522ae9,0x5226c5e1dc62ae9,0xab4628a4058c5,0x4413d7a8a835999,0x180be7941a9c9,0x1e0c66d40ac791d063,1265,0x1709ef55548c513097,0x648942bcc9,0x5525a45e0cdfaaa9,0x13244218df68350d047,497,0x11c8cc3f835,0x62a090f87b,0,197,0xcc8c50d057,0xd65548e007d25,0x1ca8146285d,0x4291400b,0x16af643a11cf88c5,0x656f49f1,0x39272504bed,0x390aea54a2a15,0x3922609f394cc865,197,0x19863,0x2e999,0x62b31,0xcc2f85423c791a037,0x16a87c35e71,0x33282478aa9,0x882d999,0x34aeed,0x6017c52825,21,0x62c2d0e847,325,857],197),(290,[0x8246499511047,0x62898078842deb9,0xcc969,0xad2d6414a2d,0xc0058c5,325,0x825188b9,0x3487027a59,0x80a825988c5,79999,0x220d7a5504945,0x2e13d04c55,0x1ea4e29c50f85f,0x552154b49c5,0x18a3c554ab9,165,0x10843d45,0xa2cf10b057,0x842dd251380b,0x8823999,0xa2bc911857cb326452a09,0x6027eb4a09,0x28aea772ad5,0x629b55931e4ccdad,0,1925,0x2d28c51300f,0x4e22ca2b31,0x5146c0ce8c89845945,0,0x2788150f0471c89b,0x14c464ad51105b,0xd43fe59,0x1104f5b245462d7922047,0x11879d19,0x5c238990e05f,0x6b2315368d9,0xa24e2c2910847,0x51744d192488b0b84b,0x4218cfcab9,0x55231654945,0x1f5462c49,0x210e6914701fd989690d05b,0x1d48842d9ad,325,0x144df90f05f,0x1996da516aa8c5,0xd01b931,0x8823a45,0x2091985f,0x1acaa9,0x46462c551085b0b857,0x2609e154ccde9,0x330d61a0b64556cc55,0x1991329b4aed19,0x5811c988b5],0)]
set_option maxRecDepth 16000 in
private theorem ok12 : rangeCases 19 (rows12.map Prod.fst) :=
  records_sound (r:=16) (i:=19) (by decide) mask_valid rows12 (by decide +kernel)

private def rows13 : List ProgressionRecord := [(154,[0xe48c9,0x4445218c62c19,0x2648582bbf1,0x9c29915,0x464f69991488b,0x13a824628942db59,0x1ac885,0x582bc429e9,0x21117817,0x2886825bc5,197,0xda911,0,0x214e2825,0x290a63162aa11,0x2511085b,0xa16528991185b,0x2e15d6c894358c5,0x44cc8c50f077,0x110a04b36aea5c2b59,0x314461cde4959,0x44408ac9,0x214742cccc989,0xb54628c9,0x3811df68290d05b,133,0x70258c5,0x180a70b4ec885,0x983b8982f885,0x22284502885,0x6676885,0x1321444c999,0x1dccf9,153,0x2228a4ac9350b847,0x30056f54428d9,0x1088a439885,0x648c5,233,0x66408898399e9,0x700fcf48e9,0x332214888d9,0x2e8d911873,0x9a885,0x7029911,0xc48c5,0x5023c62a65,153,0x4464ae9,0x254885,0x9118a3641a8d9,17,0x5b2744ccc09,0x6cba9,0x39236488945,0x5b48c9111d063,0x1f6b51,0xc53b35a528805,0x26a04598a11,0x8a9c954a444ec8c5,0x825a489912877,0x5145405f2ca65,0x111852d64acd19,0x5b4b4945,0,0xb6442c29,0x8888c3d999,0x4420ce2911,0xa598bed,1929,0x4286023c29,0x18b5c49a8c9,0x5d5b6911,0x25a3949a825,0x81436a59,0x62999,0xa005a11,0x4611c14891,0xce6d0225145e13dec8c5,0x9554865,0,0x3d540a664e4b85,0x265ac8bc59dc5,0x21554865,0x66910b8244c805,59499,0x5a1af0cad1,0x629d9,0x50a66462a51,0x3a462885,0xcc969,0x44462835,0x215a4885,229,0x9674969,0x1bd4682ed549e9,0x4468c885,0x230e631434fd9,0x216189f1,0,0x2da724428b5,0x9827885,0xa4428d9,0x3d2e64648fc47d19,0x32b0b40a8c5,0x2902e1508e324cc885],157)]
set_option maxRecDepth 16000 in
private theorem ok13 : rangeCases 19 (rows13.map Prod.fst) :=
  records_sound (r:=16) (i:=19) (by decide) mask_valid rows13 (by decide +kernel)

private def rows14 : List ProgressionRecord := [(182,[35181,0x28582bc19,0x754628a02fd191304f,0xf6a65,0x3a12c42b79,0xcc911,0,0x42a09a33b1462a110f073,0xa439d91e8a144cc885,0x119462919,0xf689c3db651803b,281,0x4644616c8ad19,0x21528bc9,0x101652b59,0x3329d4629ed,0xf64ecb85,0x18a210a6314441dc42aa9,0x8885027a51,0x16c819,1433,0xccb99,0x4711e4b528bd9,1033,0xf28983b911,0x3ed14073,0x28945,0x1dc88831e95,0x3c510a9645a945,0x32cee5,0x752944da96d,0x664d4e95,0x51442c99,0x332214ba8c9,0x5a8a8258e9,0x1b68511c08f,0x4c8c5,0x1c91300f,0x16b44a03ccc8c5,0x21664999,0x9c399d9,0x5428ffa919,0x99812300ee444f28d9,0x628c9,0x5ab144cc935,0x58279d51902b0b047,81935,0x9805919150a7,0x6645a03d2892d,0x85178bb,0x168aa922a265ea911,0x20c899,1109,0x896aa8c5,0x1cc919,133,0x314629b5,0x5e21c8888841a35,277,0x9900b0a4d4935,0x32556a75,0x995b685827b49,0,0x16a4cc999,0x22a1809e6645e2efb2a15,0xc53b231488a11,0xe4919,0xdc0f885,0x4c885,96435,0x2cad19,0x42e6952a2903eaa44c9e9,0x174428999,453,0x14464999,0x10a8d5648850b0570b053,0xb6462d91,0,0x3a16d089c90a853,0xa2899,0,281,0x2ca9b5232667ecfd9,0x14a999,0x6e74ab5917017,0x7b54488823811,0x6646c945,0x5a03c62969,0x4cc2d1f07f,197],0),(238,[133,1009,0x1384b13853,0x6b064dab79,0x55a064cc8c9,0x4c25c88815160af,0x36ad64288851400f,0xc01db390f873,0x842f865,0xe65aca11,0x8c2d811,0x2351104f,0x1450a04b,0x62931,0x5b5ec885,0x16a825,0x1980f,0x102442f45,0xacfb9,0x4c44287c358d9,0x27c8ac358510f857,0xf06310a045aca75,0xf54a28e9,0xc245c4286d,0x3242e12ccca5d,0x314ccc791c09f,0x5c4cc911,0x2e8502590c398c5,0xd043a250f04b,0x99462805,0x158959,0x7ad3a2664429e5,0x1ca5ac84c25911,0x664749350b04f,0x1902b0323256a9c5,0x7323a508851,0x42a05,0x1966ccb6d,0xaa48a2cc4a1dc42935,0x104931,0x4288425851,0x6b2445eaaa5,0x3329d442811,0x7620451a96d,0x16ca09,0x21472a091e0d3,0x19c865,0xce472b59,0x464ccc99,0x5002c64989,0x88945,0x14640c8c5,985,0x36cd19,0x198911,0x2748c5,0x6645c86d,0x14a6a4e8de5,0x664a2d91,0xcca09,0x44e2911,425,0x18c4428c5,0x452314da815,0x18265a825,0x16644a13c028c5,0x317c2885,233],0x1188c9)]
set_option maxRecDepth 16000 in
private theorem ok14 : rangeCases 19 (rows14.map Prod.fst) :=
  records_sound (r:=16) (i:=19) (by decide) mask_valid rows14 (by decide +kernel)

private def rows15 : List ProgressionRecord := [(266,[0x5c2d885,0x62870258151304f,0x6a4ca9e5,0x74259111180b13073,1689,0x4643c14c4c89d,0xce44c885,0x464cc885,0x210b6f1434a11,0x1c46c911,0x44649ed,0x264a2945,0x6643813c0a8c5,0x422b64b6ad5,0x21464999,0x1191b2765ec8c5,645,0x1991104f,0xa2a7511873,0x19915847,0x472144b4e59,0x1926642c13c42a11,0x23c9d1,233,0x28a7a56c9c9,0x10ad549adf5,0x158805,0x1ac87025919,0x990e84f,0x648c5,0xb64601cc3011e048c5,0x94888c035f45,0xdb201442919,529,0x1194461ccac899,0x19545251574ced,0,0x5b6c8899,0x1a6462911,0x5e21cea8f007bc5,0x42935,0x44588959,273,0x18b7e63c91d,0xac885,0xaa4cc9c9,0x1289b5,0x64a5b718a11,0x1824ec8c5,0x21438a59,133,0x104a3526a6a4cc8c5,0x5141a8c5,0xcc899,0x894628a44d899,0x965549c9,0x453654349191a84f,0x1c52b22d704885,0,0x422314cc8fc478d9,0x9940abd9],0x6648c8c9),(322,[0x1f642e16c2c15ca29d1,0x1ae44e14c4285c27c51,0x114b5911077,0x7839885,165,0xf2899,0x18a2811e844ccbd9,0x66664815,0x9d44cc05,0x1b582a75,273,0x5aa764c8885,21,0x1e2b75,0x1440c911,133,0x6b4428c5,493,0x7e0fc088c5,0xa452bd9,0x4d4e28c5,0x62ad51300f,0x5a442a35,0x232317faae9,0x314682fc62815,409,0x3b20547418c62a05,0x428a5,0xf144a15dea885,0xb4a65,0x2221709e0d442a09,197,409,0x72815,0x995ec999,0x5006d2c8c9,0x14a9645002c0a8c5,0x3d910a7e462c29,0x725f6871,0x28c885,0x9656aa51,0x16c88510863,0x10b144a2999,857,0x1c91985f,0x3d55523c442ce9,0x42e31,0x1a5412999,0x1428c5,41],0x324644cb59),(286,[0x250a7064ec855,0x4216dac8c5,0x412324f6945,0x422314ccb85,0x1088c5,553,0x2701e04508e75,0x44442805,0x1294cca51,0x1986b17833,0x44441ac42b85,0x5b46296d,0x2c13db6911,0xb84f00ab54f4a09,0x5691388f,0x724f48983b945,0x9445a915,0x945dc85d,0x15540289c0baa9,0x55319512829,0x31512811,233,0x3eaa11,0x842da11,0x514128f46f8c5,0x71408b25,0xd900a31488811,0x154d19,409,0x46462bc51600f,0x12a511e0cf,0xa756b48c5,0x524444c89c4d915,41,197,0x111160ab,0x5821c4420ca2e91,0x10a488c29,0x192aa5a4e19,0x914f4b6d,90267,0x14462a11,0xa504911,0x44582bc6289d,0x314648bc59885,0x4139a4628dc2d899,0x62cc9,133,0xb4b59,0,0x8aa6d,0x89462bd9,2009,0x2c13c74aa91600f,0xd90f06313017,0x5ac49,0xb443c14c88c2d],0)]
set_option maxRecDepth 16000 in
private theorem ok15 : rangeCases 19 (rows15.map Prod.fst) :=
  records_sound (r:=16) (i:=19) (by decide) mask_valid rows15 (by decide +kernel)

private def rows16 : List ProgressionRecord := [(374,[0x74fb9,0x1990e86b13853,0x1a462825,0x222b6408825160af,0xa80d8e00f851,0x1089e5,0x170af1185b,0x2e885,0x110a04b,0x1f15aa04412c7111073,0x34a110c05b,0x1111388f,0x75221594a11,11513,0x1ea9142fec5,0xd4488885,0xccf110c05f,0x1d0be175d4911,613,0x222314e8b25,0x154ae9,0xccdf9,0xca911,0x150a6824889951e0cf,0x44462935,0x1988b00fa09,0xf1462cc9,0x1144b8c5,0x74b79,0,0x73948a39452a11,0x851400b0f063,0xba869,0x2155485110873,969,0x2b4cc90a853,0x724888c5,0x654e8999,0xaa4dac19,965,1649,0xf657aaa9,0xaa6248850f063],0xe48c9),(418,[0xf721442aad9,0xe4935,0xa2844c8855,197,165,0x4216dea90c67885,0x2231414c15,0x211178b3,0xcaaa4cc815,0x314b6aa9,0x3aa664629d9,0x1d4fa9,0x91553dc564911,0x648bc2fa11,0xa5474d79,0x128fd5,0xa66504935,0x3e48889c4b945,0x1188c5,0xccc09,0x6548cc85,0xaa42811d08899,0x12894519847,0xca8c5,0x4b43a1ae648c5,0x5709f0a4c48a5,0x1111185b,0x62b51,1097,0x4a275548b5,0x62488b49,0x2da31558e09,0x51488911,0x6a744d4815,0x11c42e9d9,0x34bc5,0xaa4c89c5,0x365c2c29,0x648c5552054648a5],0),(506,[0x62999,0x429116b27243691513853,0xc91085b,0xc44088e5,0x52a665c4888239e5,0,0x42811,47183,0x14a2911,0x6b206518aa9,0xa5762829,0x4216cb688511057,0x52c0918a446bc811,309,0xba436a45,0x6655681104a2d402815,0x7418cf29f1,0x13c67cd69,0x1faa65,0x88811,0x11160870f87b,273,0x6624652c8a5,0xc51400b,0x724888b5,0,0x664b6911,0x888e5,0x1d2aa674b89,35497,457,0x28aa5414811],721),(442,[0x314088b017851,0xb55bc999,0xd453d191602f,533,0x28d8678851803b,0,0,35141,0x1444cc8c50a853,0x4c13e048c51388f,0x51452844628e9,0x42dd9,0x1149e5,0x715288f83f999,5,0x982fdad,0x1088f419b25,0x7247435e24fc9,0x28a3205644556999,0x1e0cf,0x1548510e85b,0x628c50e04f,0x10a31402911,0x4451a8bc0fb111682b,0xda825,0x122a51,0x6a72764999,197,0x72442911,0x4c9c9284554b39,0x62cad,0x4460cd91,0x215048c51785b,197,0x18a5b5549b5,0x15c3ba11,0xe2c49],0),(494,[0x4c13c88855,0x3e03e264d689d,0x11285c29a11,0x30a991,0x2e0be21442919,0x4621cf6911,0x2145aec5,0xf27d4ad9,0x4c0d6145ec8c5,0x628c5,0xcb2aa48cd19,0x7c1fc4017c62a09,0x888e9,2005,785,35349,0xb328445a8c9,0xcc8b02d919,325,41039,0x8e5288c5,0x4d6148b517887,0xa28c5,0x84462a45,157,0x32ca89,0x62dc5,0x8d488c050c04f,0x3a11d368c5,0x1da899,0x1326ca9e9,0x6caa91480f,0x882f86d],0)]
set_option maxRecDepth 16000 in
private theorem ok16 : rangeCases 19 (rows16.map Prod.fst) :=
  records_sound (r:=16) (i:=19) (by decide) mask_valid rows16 (by decide +kernel)

private def rows17 : List ProgressionRecord := [(598,[0xcc8e50b057,0x144ac9,0x428b90f073,10257,0x4ea3144216e02ab9,0x4456acb5,0x5c2785027899,0xa4a28511304f,0x108945,0x1624f4829,1033,0x88c491300f,0x18a01574ff5,0x6657a999,0xb1e408bc5,0x7027bd5,0xf48c5,0x445821ce2a39,0x13296d,93,0xa2462874238c5,0x23518b46408945,153,0x14ac511304f,0x888c5,0x34a999,529],0x168a35),(646,[0x9440afb91785b,0xe24daaa9,0xce462a51,0x154cf1,0x62ad5,0x10a96d,521,0x5c29ba9,0x48fc9,0x4663cb891f07f,905,0x18a724888c5,0x114aa9,0x744ca911,0x3591e0d7,0,133,35269,0x854428a5,21,0xe427ac9,0xe88883f9a9,0x115488b31,0xaa514bc5,0x47265414b51],0x648c5),(782,[0x24289c299991b80b,0x44900a31488a15,485,0x5425d22ad5,17,0x10489827cc9,0x1b160a885,0x224b59,0x88989,197,0xcc8c5,0xe04f552216049b5,0x62911,0x628e5,0x2648a5,0x1111400b,0x4c13c88878299c9,0xd01b8602b8c5,0x7aaaa462805,0x4a2094e8e31],0x224829),(874,[0xe4a510b85b,0x2649a911,0x9508b11,0x2e13d04ad5,517,0x5c44c13c42a09,94323,0x26a2644c1fc62d79,0xbc3b8c5,0x294cc8c5,549,0x8e4628990d047,197,181,0x17266412a89,0xcc8cc3196d11047,0xc49d5,0xa4888c5],0x8c885)]
set_option maxRecDepth 16000 in
private theorem ok17 : rangeCases 19 (rows17.map Prod.fst) :=
  records_sound (r:=16) (i:=19) (by decide) mask_valid rows17 (by decide +kernel)

private def divisors_ok0_ok1 := (rows0.map Prod.fst) ++ (rows1.map Prod.fst)
private theorem ok0_ok1 : rangeCases 19 divisors_ok0_ok1 :=
  range_append _ _ ok0 ok1

private def divisors_ok2_ok3 := (rows2.map Prod.fst) ++ (rows3.map Prod.fst)
private theorem ok2_ok3 : rangeCases 19 divisors_ok2_ok3 :=
  range_append _ _ ok2 ok3

private def divisors_ok0_ok1_ok3 := divisors_ok0_ok1 ++ divisors_ok2_ok3
private theorem ok0_ok1_ok3 : rangeCases 19 divisors_ok0_ok1_ok3 :=
  range_append _ _ ok0_ok1 ok2_ok3

private def divisors_ok4_ok5 := (rows4.map Prod.fst) ++ (rows5.map Prod.fst)
private theorem ok4_ok5 : rangeCases 19 divisors_ok4_ok5 :=
  range_append _ _ ok4 ok5

private def divisors_ok7_ok8 := (rows7.map Prod.fst) ++ (rows8.map Prod.fst)
private theorem ok7_ok8 : rangeCases 19 divisors_ok7_ok8 :=
  range_append _ _ ok7 ok8

private def divisors_ok6_ok8 := (rows6.map Prod.fst) ++ divisors_ok7_ok8
private theorem ok6_ok8 : rangeCases 19 divisors_ok6_ok8 :=
  range_append _ _ ok6 ok7_ok8

private def divisors_ok4_ok5_ok8 := divisors_ok4_ok5 ++ divisors_ok6_ok8
private theorem ok4_ok5_ok8 : rangeCases 19 divisors_ok4_ok5_ok8 :=
  range_append _ _ ok4_ok5 ok6_ok8

private def divisors_ok0_ok1_ok3_ok8 := divisors_ok0_ok1_ok3 ++ divisors_ok4_ok5_ok8
private theorem ok0_ok1_ok3_ok8 : rangeCases 19 divisors_ok0_ok1_ok3_ok8 :=
  range_append _ _ ok0_ok1_ok3 ok4_ok5_ok8

private def divisors_ok9_ok10 := (rows9.map Prod.fst) ++ (rows10.map Prod.fst)
private theorem ok9_ok10 : rangeCases 19 divisors_ok9_ok10 :=
  range_append _ _ ok9 ok10

private def divisors_ok11_ok12 := (rows11.map Prod.fst) ++ (rows12.map Prod.fst)
private theorem ok11_ok12 : rangeCases 19 divisors_ok11_ok12 :=
  range_append _ _ ok11 ok12

private def divisors_ok9_ok10_ok12 := divisors_ok9_ok10 ++ divisors_ok11_ok12
private theorem ok9_ok10_ok12 : rangeCases 19 divisors_ok9_ok10_ok12 :=
  range_append _ _ ok9_ok10 ok11_ok12

private def divisors_ok13_ok14 := (rows13.map Prod.fst) ++ (rows14.map Prod.fst)
private theorem ok13_ok14 : rangeCases 19 divisors_ok13_ok14 :=
  range_append _ _ ok13 ok14

private def divisors_ok16_ok17 := (rows16.map Prod.fst) ++ (rows17.map Prod.fst)
private theorem ok16_ok17 : rangeCases 19 divisors_ok16_ok17 :=
  range_append _ _ ok16 ok17

private def divisors_ok15_ok17 := (rows15.map Prod.fst) ++ divisors_ok16_ok17
private theorem ok15_ok17 : rangeCases 19 divisors_ok15_ok17 :=
  range_append _ _ ok15 ok16_ok17

private def divisors_ok13_ok14_ok17 := divisors_ok13_ok14 ++ divisors_ok15_ok17
private theorem ok13_ok14_ok17 : rangeCases 19 divisors_ok13_ok14_ok17 :=
  range_append _ _ ok13_ok14 ok15_ok17

private def divisors_ok9_ok10_ok12_ok17 := divisors_ok9_ok10_ok12 ++ divisors_ok13_ok14_ok17
private theorem ok9_ok10_ok12_ok17 : rangeCases 19 divisors_ok9_ok10_ok12_ok17 :=
  range_append _ _ ok9_ok10_ok12 ok13_ok14_ok17

private def divisors_ok0_ok1_ok3_ok8_ok17 := divisors_ok0_ok1_ok3_ok8 ++ divisors_ok9_ok10_ok12_ok17
private theorem ok0_ok1_ok3_ok8_ok17 : rangeCases 19 divisors_ok0_ok1_ok3_ok8_ok17 :=
  range_append _ _ ok0_ok1_ok3_ok8 ok9_ok10_ok12_ok17

set_option maxRecDepth 16000 in
theorem indexed_19 : indexedBandData 19 258 := by
  have eq : divisors_ok0_ok1_ok3_ok8_ok17 = [210,330,390,510,570,690,870,930,1110,1230,1290,1410,1590,1770,1830,2010,2130,2190,2370,2490,2670,2910,3030,3090,3210,3270,3390,3810,3930,4110,4170,4470,4530,4710,4890,5010,5190,5370,5430,462,546,714,798,966,1218,1302,1554,1722,1806,1974,2226,858,1122,1254,1518,1914,2046,2442,2706,1326,1482,1794,2262,2418,2886,1938,2346,2958,3162,3774,114,138,770,910,1190,1330,1610,2030,2170,2590,2870,3010,3290,3710,4130,4270,4690,4970,5110,5530,5810,6230,6790,7070,7210,7490,7630,7910,8890,9170,9590,9730,10430,10570,10990,11410,11690,12110,12530,12670,13370,13510,13790,13930,14770,15610,15890,16030,16310,16730,16870,17570,17990,18410,18830,18970,19390,19670,19810,20510,21490,21770,21910,22190,23170,23590,24290,24430,24710,25130,25690,26110,26530,26810,27230,27790,28070,28630,29330,29470,30170,30310,30730,31010,31430,31990,32270,32410,32690,33530,34090,34370,34930,35210,35630,36470,36610,37870,38290,38990,39410,39830,39970,40390,41090,41510,41930,42070,42490,42910,43190,43330,44170,44870,45010,45290,45710,46130,46270,47110,47390,47810,48370,49070,49630,50330,50890,51310,51730,52010,52570,52990,53270,53830,54110,55090,55790,56630,56770,57470,57610,57890,58030,58730,59710,59990,60130,60410,61390,61670,61810,62090,63490,63770,64330,65030,65590,65870,66290,66710,67690,67970,68390,68810,69370,69790,70,110,130,170,190,230,290,154,182,238,266,322,286,374,418,506,442,494,598,646,782,874] := by decide +kernel
  exact indexed_from (by decide) (by decide +kernel) (by decide +kernel) (fun h lo hi => PrimitiveRootSums.Cert19.cover_19 h lo hi) (eq ▸ ok0_ok1_ok3_ok8_ok17)
end PrimitiveRootSums.Witness.Cert19


theorem OMA.solution : OMA.R_oeis_a260947_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro i n mem
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact PrimitiveRootSums.Witness.Cert18.indexed_18
  · exact PrimitiveRootSums.Witness.Cert19.indexed_19
