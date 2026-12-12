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

/-- A prime already covered by an earlier divisor needs only an index and a divisibility test. -/
def sharedStep (r n mask : ℕ) (anchors : List ℕ) (d k bits : ℕ) : Bool × ℕ :=
  let p := d*k+1
  if (37 ≤ p ∧ p%4=1) ∨ (n < p ∧ Nat.gcd p mask ≠ 1) ∨ bits%4 ≠ 0 then
    sievedStep r n mask d k bits
  else
    match anchors[(bits/4)%32]? with
    | none => (false,0)
    | some a => (decide (a ∣ d*k),bits/128)

theorem sharedStep_sound {i r n mask d k bits : ℕ} {anchors : List ℕ}
    (hr : 2 ≤ r) (hm : mask ∣ n.factorial) (prev : rangeCases i anchors)
    (ok : (sharedStep r n mask anchors d k bits).1 = true)
    (lo : 2^i ≤ d*k) (hi : d*k < 2^(i+1)) (hp : (d*k+1).Prime) :
    orderCertificate (d*k+1) := by
  unfold sharedStep at ok
  dsimp only at ok
  split_ifs at ok with normal
  · exact sievedStep_sound hr hm ok hp
  · split at ok
    next => contradiction
    next a get =>
      exact residual_sound prev (List.mem_of_getElem? get) (of_decide_eq_true ok) lo hi hp

private theorem stream_property {step : ℕ → ℕ → Bool × ℕ} {P : ℕ → Prop}
    (sound : ∀ k bits, (step k bits).1 = true → P k)
    {size k bits : ℕ} (ok : streamOK step k size bits = true) :
    ∀ t, k ≤ t → t < k+size → P t := by
  induction size generalizing k bits with
  | zero => omega
  | succ n ih =>
    simp only [streamOK,Bool.and_eq_true] at ok
    intro t hl hh
    by_cases eq : t=k
    · subst t; exact sound _ _ ok.1
    · exact ih ok.2 t (by omega) (by omega)

private theorem streamList_property {step : ℕ → ℕ → Bool × ℕ} {P : ℕ → Prop}
    (sound : ∀ k bits, (step k bits).1 = true → P k)
    (size k : ℕ) (vs : List ℕ) (ok : streamListOK step size k vs = true) :
    ∀ t, k ≤ t → t < k+size*vs.length → P t := by
  induction vs generalizing k with
  | nil => simp; omega
  | cons x xs ih =>
    simp only [streamListOK,Bool.and_eq_true] at ok
    intro t hl hh
    by_cases lt : t < k+size
    · exact stream_property sound ok.1 t hl lt
    · apply ih (k:=k+size) ok.2 t (by omega)
      simp only [List.length_cons,Nat.mul_succ] at hh
      omega

def sharedRecordOK (r n mask i : ℕ) (anchors : List ℕ) (row : ProgressionRecord) : Bool :=
  if row.1 ∈ anchors then true else
    let d := row.1
    let k := (2^i + d-1)/d
    let stop := (2^(i+1)-1)/d+1
    let words := row.2.1
    let middle := k+32*words.length
    decide (middle ≤ stop ∧ stop-middle < 32) &&
      streamListOK (sharedStep r n mask anchors d) 32 k words &&
      streamOK (sharedStep r n mask anchors d) middle (stop-middle) row.2.2

private theorem bounds_of_indices {i d k : ℕ} (hd : 0 < d)
    (lo : (2^i+d-1)/d ≤ k) (hi : k < (2^(i+1)-1)/d+1) :
    2^i ≤ d*k ∧ d*k < 2^(i+1) := by
  have low' : (2^i) ⌈/⌉ d ≤ k := by rwa [Nat.ceilDiv_eq_add_pred_div]
  have a := (ceilDiv_le_iff_le_smul (β:=ℕ) hd).mp low'
  have hq : k ≤ (2^(i+1)-1)/d := by omega
  have z := (Nat.le_div_iff_mul_le hd).mp hq
  have powpos : 0 < 2^(i+1) := by positivity
  rw [Nat.mul_comm k d] at z
  exact ⟨a,by omega⟩

theorem sharedRecord_sound {r n mask i : ℕ} {anchors : List ℕ}
    (hr : 2 ≤ r) (hm : mask ∣ n.factorial) (prev : rangeCases i anchors)
    {row : ProgressionRecord} (ok : sharedRecordOK r n mask i anchors row = true) :
    ∀ k, (2^i+row.1-1)/row.1 ≤ k → k < (2^(i+1)-1)/row.1+1 →
      (row.1*k+1).Prime → orderCertificate (row.1*k+1) := by
  intro k kl kh hp
  have pos : 0 < row.1 := by
    by_contra! h
    have z : row.1=0 := by omega
    exact Nat.not_prime_one (by simpa only [z,Nat.zero_mul,Nat.zero_add] using hp)
  obtain ⟨lo,hi⟩ := bounds_of_indices pos kl kh
  unfold sharedRecordOK at ok
  split_ifs at ok with used
  · exact residual_sound prev used ⟨k,rfl⟩ lo hi hp
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨le,_⟩,blocks⟩,last⟩ := ok
    have sound (k bits : ℕ) := @sharedStep_sound i r n mask row.1 k bits anchors hr hm prev
    by_cases lt : k < (2^i+row.1-1)/row.1+32*row.2.1.length
    · exact streamList_property sound 32 _ _ blocks k kl lt lo hi hp
    · exact stream_property sound last k (by omega) (by omega) lo hi hp

theorem sharedRecords_sound {r n mask i : ℕ} {anchors : List ℕ}
    (hr : 2 ≤ r) (hm : mask ∣ n.factorial) (prev : rangeCases i anchors)
    (rows : List ProgressionRecord) (ok : rows.all (sharedRecordOK r n mask i anchors) = true) :
    rangeCases i (rows.map Prod.fst) := by
  induction rows with
  | nil => trivial
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    exact ⟨sharedRecord_sound hr hm prev ok.1, ih ok.2⟩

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


namespace PrimitiveRootSums.Cert20

private def s := CoverTree.split
private def r := CoverTree.residual
private def j := CoverTree.prune

set_option maxRecDepth 64000 in
private def tree : CoverTree := (s 5 (s 7 (s 11 (r 210) (s 13 (r 330) (s 17 (r 390) (s 19 (r 510) (s 23 (r 570) (s 29 (r 690) (s 31 (r 870) (s 37 (r 930) (s 41 (r 1110) (s 43 (r 1230) (s 47 (r 1290) (s 53 (r 1410) (j [59,61] [3,5]))))))))))))) (s 11 (s 13 (r 462) (s 17 (r 546) (s 19 (r 714) (s 23 (r 798) (s 29 (r 966) (s 31 (r 1218) (s 37 (r 1302) (j [41,43] [3,7])))))))) (s 13 (s 17 (r 858) (s 19 (r 1122) (s 23 (r 1254) (s 29 (r 1518) (s 31 (r 1914) (j [37,41] [3,11])))))) (s 17 (s 19 (r 1326) (s 23 (r 1482) (s 29 (r 1794) (j [31,37] [3,13])))) (s 19 (s 23 (r 1938) (s 29 (r 2346) (j [31,37] [3,17]))) (s 23 (s 29 (r 2622) (j [31,37] [3,19])) (j [29,31,37] [3,23]))))))) (s 7 (s 11 (s 13 (r 770) (s 17 (r 910) (s 19 (r 1190) (s 23 (r 1330) (s 29 (r 1610) (s 31 (r 2030) (s 37 (r 2170) (s 41 (r 2590) (s 43 (r 2870) (s 47 (r 3010) (s 53 (r 3290) (s 59 (r 3710) (s 61 (r 4130) (s 67 (r 4270) (s 71 (r 4690) (s 73 (r 4970) (s 79 (r 5110) (s 83 (r 5530) (s 89 (r 5810) (s 97 (r 6230) (s 101 (r 6790) (s 103 (r 7070) (s 107 (r 7210) (s 109 (r 7490) (s 113 (r 7630) (s 127 (r 7910) (s 131 (r 8890) (s 137 (r 9170) (j [139,149] [5,7]))))))))))))))))))))))))))))) (s 13 (s 17 (r 1430) (s 19 (r 1870) (s 23 (r 2090) (s 29 (r 2530) (s 31 (r 3190) (s 37 (r 3410) (s 41 (r 4070) (s 43 (r 4510) (s 47 (r 4730) (s 53 (r 5170) (s 59 (r 5830) (s 61 (r 6490) (s 67 (r 6710) (s 71 (r 7370) (s 73 (r 7810) (j [79,83] [5,11])))))))))))))))) (s 17 (s 19 (r 2210) (s 23 (r 2470) (s 29 (r 2990) (s 31 (r 3770) (s 37 (r 4030) (s 41 (r 4810) (s 43 (r 5330) (s 47 (r 5590) (s 53 (r 6110) (s 59 (r 6890) (s 61 (r 7670) (s 67 (r 7930) (j [71,73] [5,13]))))))))))))) (s 19 (s 23 (r 3230) (s 29 (r 3910) (s 31 (r 4930) (s 37 (r 5270) (s 41 (r 6290) (s 43 (r 6970) (s 47 (r 7310) (s 53 (r 7990) (j [59,61] [5]))))))))) (s 23 (s 29 (r 4370) (s 31 (r 5510) (s 37 (r 5890) (s 41 (r 7030) (s 43 (r 7790) (s 47 (r 8170) (j [53,59] [5]))))))) (s 29 (r 230) (j [31,37,41] [5]))))))) (s 11 (s 13 (s 17 (r 2002) (s 19 (r 2618) (s 23 (r 2926) (s 29 (r 3542) (s 31 (r 4466) (s 37 (r 4774) (s 41 (r 5698) (j [43,47] [7,11])))))))) (s 17 (s 19 (r 3094) (s 23 (r 3458) (s 29 (r 4186) (s 31 (r 5278) (s 37 (r 5642) (j [41,43] [7,13])))))) (s 19 (r 238) (s 23 (r 266) (s 29 (r 322) (j [31,37,41] [7])))))) (s 13 (s 17 (r 286) (s 19 (r 374) (s 23 (r 418) (s 29 (r 506) (j [31,37,41] [11]))))) (s 17 (s 19 (r 442) (s 23 (r 494) (s 29 (r 598) (j [31,37,41] [13])))) (s 19 (s 23 (r 646) (s 29 (r 782) (j [31,37,41] [17]))) (j [23,29,31,37] [19,23])))))))

set_option maxRecDepth 64000 in
private theorem checked : tree.checked 20 1025 3 {2} = true := by decide +kernel

set_option maxRecDepth 64000 in
theorem cover_20 {N : ℕ} (even : 2 ∣ N) (lo : 2^20 ≤ N) (hi : N < 2^(20+1)) :
    sieveWins N ∨ ∃ d ∈ ([210,330,390,510,570,690,870,930,1110,1230,1290,1410,462,546,714,798,966,1218,1302,858,1122,1254,1518,1914,1326,1482,1794,1938,2346,2622,770,910,1190,1330,1610,2030,2170,2590,2870,3010,3290,3710,4130,4270,4690,4970,5110,5530,5810,6230,6790,7070,7210,7490,7630,7910,8890,9170,1430,1870,2090,2530,3190,3410,4070,4510,4730,5170,5830,6490,6710,7370,7810,2210,2470,2990,3770,4030,4810,5330,5590,6110,6890,7670,7930,3230,3910,4930,5270,6290,6970,7310,7990,4370,5510,5890,7030,7790,8170,230,2002,2618,2926,3542,4466,4774,5698,3094,3458,4186,5278,5642,238,266,322,286,374,418,506,442,494,598,646,782] : List ℕ), d ∣ N := by
  have result := CoverTree.band_sound tree even lo hi checked
  have eq : tree.leaves = [210,330,390,510,570,690,870,930,1110,1230,1290,1410,462,546,714,798,966,1218,1302,858,1122,1254,1518,1914,1326,1482,1794,1938,2346,2622,770,910,1190,1330,1610,2030,2170,2590,2870,3010,3290,3710,4130,4270,4690,4970,5110,5530,5810,6230,6790,7070,7210,7490,7630,7910,8890,9170,1430,1870,2090,2530,3190,3410,4070,4510,4730,5170,5830,6490,6710,7370,7810,2210,2470,2990,3770,4030,4810,5330,5590,6110,6890,7670,7930,3230,3910,4930,5270,6290,6970,7310,7990,4370,5510,5890,7030,7790,8170,230,2002,2618,2926,3542,4466,4774,5698,3094,3458,4186,5278,5642,238,266,322,286,374,418,506,442,494,598,646,782] := by decide +kernel
  rwa [eq] at result

end PrimitiveRootSums.Cert20

namespace PrimitiveRootSums.Witness.Cert20

private def mask : ℕ := 0xb7d179681be0a7a10ce608f14cffea50afd39a59245bffbdf693d70b90e9f5290e3f3207dfbb1a846ae30dd5a0d15624eb7bbf2afbd475edd69edb0e5ddc2aeb5527f60251e309b8ca6954052ecebde40c7f814e7a8e177184db0f824bcfa569b61e9feb556ac85cb3f9603d84d4027d5e50e4d87eea836597d939d5a417eb50cd1f89b1edad20531561e05ee10dfbd68f9888c7ec39e79b3ad7114ce5331fa90a6f89ab8848a2d994923d086ba0b993c32
set_option maxRecDepth 64000 in
private theorem mask_valid : mask ∣ Nat.factorial 1021 := by decide +kernel

private def anchorrows0 : List ProgressionRecord := [(210,[0x462230e63511e231162901e826d689c4da59,0x170770f05b,0x8c318c05d8ec1b9c9,0x724368a447bc9,0x4124b414a95,0x5c25a351c0c39933c504bb1,0x407305,0x7aa197e4a090f87b,0x6099923655689807a05,0x1800b2705f32a2b08e00040f0703188c438e9,0x12c8c02fb991f86b,0xe86b1b81f1d20d42e12c000812,0x5023dbcb29158a3,0xe3657c28682d88423d19,0xd68942d8711185f,0x1948843988839871,0x7837c4a12c6413c8cab9,0x3e49d9c12460b632504829,0x2893f21f0d63259cc19,0x24ca09108731d8e7,0x1704f4123301e7168ca09,0xe2a170964668c8d92283b,0xa1464a091780f,0x48238e82587439f39,0x1d0c6824761fd04c991187f,0xe873af27640a8d911847,0x1964501add8ab91800f,0x1da9190f0631c01b1805f,0x46bfb4e29c5,0x4c16e2aed9268771b82f,0x4b3fa44a1ec6c18cc4919,0x8ca3411e8150484c25871,0x1609b1800f232ba7c29e5,0x6248a8843d87431d6d0b04b1981b,0x205bb36247203c601ce52835,0x9d68c848238e9,0x266ec8582592d64a0d5649ad,0xd05b13097,0xf923e74cbd97abc168ca09,0x4c25d648d81be09,0xb8a7240008321c0d7,0x640bc661ce0cef9,0x1c0d62d4c4a6d,0xb2a266aa8f42d8cc1d8a039a59,0x1448154121b74aac9,0x3201e391be824521ce14c55,0x2eca093521a4602ac0008fe1184b,0x783185827cc91587b,0x50a28017d95e4df91385f1a03f,0x4e03e3487c35a95,0xc01f800118cce4ecbd9,0x2c05f1e5569c9198b3,49223,0xb24d68d95b20004932d9,0x180bef545c02c3818cfc9c9,0x2098aa1d0e78240008862e08f,0x1c096421767248ce69,0x5825bed1b03f2182b0e85b,0x340bf85478cf91e03b,0x533e68cff5,0x7a5cca051983b,0x5c278d8198691504beca46518c15,0x182a090e84f,0x325f6ae9118730984b,0x301161f0ee9b4461ed048e0478b805eb5,0x749c91286b1f8ef1b87f,0x13aab95b30544e23c5c919,0x989542daad3730b68c9c5,0x6d35a3241ab99,0x2a096b243016c328ac35989,0xc4fc9c736559c899,0x5002d2c8c01bbed38a0004076ad,0x193ab4381ad048f9,0x1d9614b991920a47421c600dc00084a,0x592ce7d4dadeca00040f329,0x12a5a244a1cc8226c78fc9,0x1d91184f00026386c03c00085a,0x1048a0398c9,0x87e2321c614a091e83f,0xa44611c6e1cc5e23c4ca091280b,0x9b7048001174826ec86d,0x1568682380013843c19e220e7a2504835,0xe29350e31e6e29c9,0x2a10e0004bd1c5,0x3a90ca82542c2d,0x3e11c740bc8e3cd648843d899,0x641cd448f00789425b7914097,0x2ca86823ac91983f1e8bb160af,0x7642c12d82a091e83b,0x2091b3695fc9b9,0x6d90b047,0x3cbc542e13ec4ac955aa1436c99,0x2711e62704b39170a7,0xab48a18c421cc36bc9,0x82796fed19033,0xe2a75,0x5c868239151f00f,0x3b200050b1f9150871a0a7,0x4b3264461cd82fc91388f,0xf122c1574668ca090d04b,0x12d7aa230fe716349e9,0x6d94a0004555711c8d7,0x11873c6a210e6f252c989,0x1c9d121208f06436815,0x1404b8f3066189c5,0x9a9c5a32fe44618d049c5,0x3816c64848238c9,0x128d556149d9,0x1048dc3f995,0x60a0004690b84bec9,0x5422c8ca0925b7e74cd95,0x210f31400b,0xf85b46a825949b9,0x2850d0471188b090471800f,0xce5049ad1087b,0x4ce5938a4667aa09,0x14c4740bd3688427d71,0x9923d1563301f7a4f2919,0xc04752b4640008fe1106b,0x3b0e61a4f2d89,0x4631e5a32260ee6b400093a,0x2e48e06c700ecc4a890e04f,0x7b11902b1602f,0x2c12c7c0ec4e17d44e590984b0002218000902,0xb0470b04b1d08f,0x1408f7aa3608eba400084e,0x36e6d11873b4a0004932c9,0x26a83c1dc4cb391187f,0xd72326cabb5,0x94a965028710b847,0x2647203d9c874258bc59870259d9,0x14955ca5900028486cc55,0x350362662a9f9,0x1048b01792d,0x19489439a09,0x1481f38a4303e0004070a02dc151a83b,0x766e2bb100028ab4a9ad,0xcc598ec25871,0x3647813c9429e7c87835a0916073,0x1b8b31807f000212b4c815,0x2094131e45e23c00099a,0x28c878398001124055048e41da39,0x216bdc8e019a090c05f,0x8ca75150977aa320968e68cd89,0x600cc680dc0ad890e05f,0x4a0e60005811ad,0x21f86489439d95,0x26246502bf5,0x2643813c4a03d4487831a091f80f,0x602ee8c9690e05f0f873250f7,0x260e74645002e5a8c9,0x413a6638a39,0x344800131c827d4a85,0x1580f00028b836d6d,0x1921c0d72644a18f5287831cf5,0x1280b4ea2c09e7a4421ec5421ce2a09],0)]
set_option maxRecDepth 16000 in
private theorem anchorok0 : rangeCases 20 (anchorrows0.map Prod.fst) :=
  records_sound (r:=16) (i:=20) (by decide) mask_valid anchorrows0 (by decide +kernel)

private def anchorrows1 : List ProgressionRecord := [(230,[0x1ac945,0x7835b59,0x648f8538c50c047,0x6542e919,0x5144a11cb4bb5,0xa29b9,0x11e56c88823b25,0x58259c5,0x628982f945,0x6027e8ca891800b,0x3c6648e9,0xe2935,0xaa5c28dc2f829,0x6256af65,0xd6552ad9,0xcc4dd69,0x628c5,0x18a0a76cf15,0x11548c9451304f,0x2090b84b,0x18e8f83fb99,0xf48c5,0x24c945,0,0x1991d033,0x10ad55,0xba2a14e05502ae9,0x5526259886d,217,0x2428c515063,0x3a15e000449015,0x31582815,0x62969,0xe85f1e3ac5cc9a9,0x5aa667b28c5,0x780ed048c5,0x2b4a89,0x9ea314c4cc9,0xb55749ad0e85f,0xe64a2a59,0xc488c3d9990b84f,0x54a1d0c62e0bfdd4a29d9,0x2d5d48cc31829,0x2450f0771705f712f24000836,217,0xeca950d04b,409,0x3660a9c9,0x16cb25,0x2d50e063,0x18a6640008aa,0x1b21c60c8b853a09,0x1585f0f047,0x28c8d445969,0x314e4899,0xa84b5d21608e31592b99,0x33219400081e1504b,67675,0x315368f1,0x943a17cca86d,0xcaa09,0xcc23999,0x6d18a855e4945,0x8143a13ccc8c51487b,2362,0x1c09e8552cb59,0xa50f05f,0xca858258c5,0x1ae47cdad0e847,605,521,0x6252ec79,0x97a48a8d400087e,0x47f0c51389b,1349,0xb82f89c2d858278c5,0x6d5bc8c9,0x3b2a85,0x32c8e511047,0xb2462e890d0471504f,0x1988c50b857,0x714dcd69,0x31aad5,0x115e2a000503189,0x394e28c5,0xe2aa9,0x982fae9,409,0xe48151185f,0xd01b9f9,0x6825b89,0x4090c007a09,0x664e28e9,0x1548c51105f,0x8160cae9,0x1404b28ae24a29f9,0x5c13d989b5,0xb248af85,0xda6640009521285b,0xb84ba09,21,0x19889c4db31,0x7c23c000982,0x3926d504855,0x628d91d833,0xd64600cc0009c2,0x1606b1084f,0x1980f0a84f,0x1acf89,0x5211c62919,0x154d190e86b,0x82462835,0x174b31,0x37500029385aa95,0xde40ab89,2342,0x3e4858238c5,0x2208f3a45c25dacc5515887,0xc52d231638871,0x1e50d0471705f,0xd42f8c50c04f,0xb6592a6d,101,0x1801f18a0005570a5,0x1154000a2a000221862a95,0x2e96620004fd399,0x3292c178c9,0x1ad5520004250c5,0x1d096000427295,0xd453b591305f,0x62ae91803713097,0x31504a09,1305,0x1a64cad71,0x15d26b2d496d19,0x982785c2b8742f931,0x52fe50487c2f8702fa6d,0x198855,277,0x1605728a1f0f60005290a5,0xaee000251800087e,0x22564ab5636b31],233)]
set_option maxRecDepth 16000 in
private theorem anchorok1 : rangeCases 20 (anchorrows1.map Prod.fst) :=
  records_sound (r:=16) (i:=20) (by decide) mask_valid anchorrows1 (by decide +kernel)

private def anchorrows2 : List ProgressionRecord := [(286,[0x4b408dad,197,0x91412aa9,0xcc81904a8a462b89,0x1e4a6513877,0x154885,0x62a5189294414865,0xa2462a29,0x110e847,0x5829c55,0xa28351305b,0x1c83b,0x845088c5,0x8c2f8cc45aa9,0x315048c5,0x274a29,825,0x582b8c5,0x4a2000443389,0x7006c88b891804b,0xaa532969,0x3f50a047,0x629c9,0x629990a847,0x942b8c5,1497,0x32489827885,0x62bc5,0x4691b5,0x1129d9,17,0x28c805,0x13282616d69,0xf28b5,569,0x26412b89,0x62a95,0x122a51,0xb49110c047,713,0,0x1b97728842dbed,0x1956aa45,0x316049c5,0,0x4239a6b48c5,0x88bc5,0x25122a000463169,0x1994a2d264cc05,0x4a0004810782991c859042d8e9,0x128915,0x372fd462aa5,0x21400098e,0x25188c8f50d057,0x2d231504c15,0x19292d,361,0x2642e15e248c5,0x112462f09,0x71472911,0x154885,0x22454b6aad,0x6e40009aa,0x20d83c87829915,197,133,0x5423811,0x6a2314888c5,0x1fa969,0x6d474a25,0x4b3124d6a51,0x5803c00081e,0x3c17c32a51,0x3ec8943bb75,0x1b2b39,0x5429999,0x18aaa41285d,0,0x1d14888cc0d945,0x2a036b64e4865,0xea614c55,0x222214da825,0x754d4f45,0x1c9222314029b5,773,0x1688e817a15,0xc025a09,0x10941a0ae9448a811,0x6e21c0008ba1085f,0x43f098458c5,0,0x1d312400089e,0x64d69,0,0xb031899272314cc86029d19,0x6d6329a9,0x82514b75,0x1a096316e2945,0x3292187b,0x1488741271528b25,0x942f8e5,0xcc911,0xc525a000551029,593,2126,0x62bf50b85b1904b1304f,0x5023cf4899,2734,0x6d5288e45da451d047,0x216969,0x3159ccc9,0x2650f06309047,0x3919600050b14514817,0x1481b85a94400099e1304f],0x31488ce9)]
set_option maxRecDepth 16000 in
private theorem anchorok2 : rangeCases 20 (anchorrows2.map Prod.fst) :=
  records_sound (r:=16) (i:=20) (by decide) mask_valid anchorrows2 (by decide +kernel)

private def anchorrows3 : List ProgressionRecord := [(238,[0x64b47488851,0xdab31,0x560ac2a12d32a11,853,521,0xf285c25c51,0x1465088d9,0x62df9,0xc50e063,0xd488885,0x1a8995,0x103c1a0b6364ccb59,113,0x7c8d9,0x1b510a465da851,0x6492305b,0x6c5db21a0b631464b75,0x2f50f04b,0x5b33a442ed1,529,0x7468caad,0x3321c0a631632911,5,0x64c05,0x14628782f8c5,36613,0xf48d831945,0x7520472ca31,63595,0x36a0004450c5,0xd6911,0x350d04f,0x815148c5,0x140966d4428682d885,0xb642612c888a5,0x316ec885,0x1289991b8cf,0x9b4cca6d,0x5625c42e991983b,0x2b20a5ac885,0xc0558e02fa51,0x40b1156c88c3d885,0x381adbaa09,0x88c51,0x214999,0x48539266462959,0x1ecb31,0x1acc15,0xb5442ad9,0x12c550b053,57419,0x70298250f053,0x8c3d9d1,0xa04f5523247c9111983b,0xacbd1,0x2612c42935,0x461ecda885,0x72442959,0x52c15052444a2959,0xdc811,0x1b24cc945,0x4453321c40892c0b819,0xd646017e1485427911,49235,0x1cc945,0x3644616fb2811,0x36c9f9,0x5b5acd19,0x2528c5,521,0xb6414911,0x353322209682400085a,0x724369e5,0xa0058c5,0x85a317048c5,0x1088e8178d9,0xd120004e109425815,0x36c945,0xec885,0xcc959,0xd1256696885,0x204862865,0x4cd0001424d6504bc5,0x4464ab9,0x7c03c000886,0xd053800124c214e48c5,0x1114cc885,0x1986300023f8a28b9,0x5829999,0x11c5ac91d,0x1285b5d38d508a05,0x3c510a244000a4e,0x3263c9ed,1065,725,0x36442a51,0x3aa21704885,0x3cacc68ce99,0,0x1800f15073,0xd68c9,0x46488cc9,0x2094db8d42ebf9,0x2ec911,0x62851,0xc48c50b84b,0x64f2a31,0x6d4ac815,0x2e9d11308f,0x9d400087e1f03b,0x4012c0abc9,0x10a0546c919,0x144888d9,0x324acd95,0x5e2ce2896d0b8571c87b,0x2a214d8825,0,0x851602f02ab6464dc5,1157,0x4072d9,0x1597627b488959,0x1e6442a51,0x2d510883,0x365baa09,0xce508d89,0x109c514cc8c5,0x26789628ec4da9,429,2098,0x29991601f,0x2501e054fc999,0x1110e05f10a3148c86d,0x3168ca510e05f,61523,0x1953aa564dac15,0x2a89cc8ac07f89,0x36a2164c8c5],489)]
set_option maxRecDepth 16000 in
private theorem anchorok3 : rangeCases 20 (anchorrows3.map Prod.fst) :=
  records_sound (r:=16) (i:=20) (by decide) mask_valid anchorrows3 (by decide +kernel)

private def anchorrows4 : List ProgressionRecord := [(418,[77361,409,0x2703f,0xe6462999,0x22314f4911,0x224885,0x582b8c5,0x1a995,0x154811,0x314ac89c35a5112877,0x66514989,0xf14cc9c5,0xe8aa9,0x3013de29991804b,0x1990c05f,0x4459889d,0x42b5b4088a5,43729,197,0x4b704a51,0x6c50b047,0xad219478ad9,0x41b0f9,0x16918aa2434829,0x1111b21a4ca811,21,0xd28d4629c5,0x62b59,0x7c31885,0xa322a11e0004551742fad5,0xf01f9d1,0,0xcc2f800118c7a588ce9,0x2da825,0x152a5d,0x28942d811,401,0x8a5d48c5,86091,0x21128a217c48c5,0x42a051389b,0x16dd8a724000892,0x110b04f1a83f,0x294a2c09238f3,133,0xcc9590b04f,0x782d8c5,0x158915,0x2078c8995,0x4a916d000203812c29,0x10499d,0x34ae9,2306,0x29414911,197,0x22244b492c0b911,0xa7a47a935,0xca0004090a5,0xb023d29,0x288c5,0x18b0a4000a2a,0x62d69,0x62ae9,0x8e3154000982,0x2281528c51,0x1baa090d0470d047,0x2e2911,0x7243e16de4885,409,0x4a2054028c5,273,0,0x454e2f89,0xe823ab11e0cf,0x6029999,0x515e289827885,409,0xf4899],0),(494,[0x122899,0x850a04f,0x88a45,0x444e2825,0x3e4628c9,0xaa46cad1,197,1873,0x229553124888c5,47179,77947,0x1cc8551804b,0xba5c49110b04b,0x5825885,277,0x1c28c9,0x1d08e894e4ad1,0xe2a31462911,0x2b4a891304f,0xf2400084a,0x3290a847,0xaa508945,0,0x10a94462bc9,0x5aa094889991e033,0x42911,0x7ce39,0x8c62387b,0xaa16c5a8e5,0x8caa50f053,0x855088c5,0x3146292d,0x5142c13d6c911,0x1608e314da8c5,0x1128c5,0,0x5113863,0x3416ccca09,0xe488589276400085a,0x8c829,0x629b9,0x1c500020780008aa,5,0x6287c239d5,0x2e13d548c5,0x2150a04f,75973,0x18a365089a9,0x444cc8cc23805,0x12285d,0x4c25999,0x25185b464c8855,0x18a27400099a,0x13073000221a0ace9,0x42b59,0xdd400097a,1477,0x220be315e48c5,529,0x1a8a09,0x5427855,0x8a8cc45bc5,0x4440009161d047,2066,0x5ab11,0x4120004eb09827bd5],0x224805)]
set_option maxRecDepth 16000 in
private theorem anchorok4 : rangeCases 20 (anchorrows4.map Prod.fst) :=
  records_sound (r:=16) (i:=20) (by decide) mask_valid anchorrows4 (by decide +kernel)

private def anchorrows5 : List ProgressionRecord := [(510,[0xb32260af324caa2d,0x1a0ae79542cf510857,0x7926e42e12c32a09,0x3818ebc8c04fb890b04b,0x3c483518033,0x3899506a6243416c148d9,0x4646c0cdf693c4fa09,0x192370b6250ee8255c9182d995,0xf0775928248ca45,1193,0x330163c07e1c4cabc9,0x15ceb91983f,0x2159ea6246c18eccc6d,0x1487b48a1b4602cc000836,0x11a870258b83d919,0x682b8682da09,0x9ea0545413d04ac9,0x1983b38b15536a75,0x148651187b,0xc62914e29c91107f180ab,0x38bca40008321c83f1186b,0x3e17ce4e95,0x883ba451501b,0x5b50f0630e04b39315412c55,0x26a330777150a8a5,0x1048d40f8650535b516bc9,0x461ed0a84c25c49,0x4126e4e2c151104b,0x7e6bce15,0x1e0be72474ab11b01f,0x164c55ecb7168c9c5,0x1429c948b1b4eccc91981f,0x325eca0004690e469a091488b,0x4c22d04cc9,0x216d19,0xce44a12c5413c5c8e8178782ba39,0x3006e767d4a09,441,0x2e4d69f9,0x3923e01f15464f6d,0x441ade48d053c49,0xd5a72504c55,0x1800fa323011f8d40008921185f,0x2e12c5207e3ca45,0xe26fcf6d,0x3d9413a6400093a,0x1800f1c89f1989b,0x4db1b43e1cc8c8ec199ad,0x10a8294120004d5465,0xf2a45232000509519,0x21683c16c2c12e24a85,0x580be74c491384b1f03b,0x8aa2e6ca8782b800122c0004bd599,0x1048bc59b89,0x1602f40a9d45ceb9,0x407000155c6267cbc9,0x27084a17dd8a75,0x30066f650a865,0x5898aa2612e3245425c328c9,0x1e0cfd62260ae8274cab1,0x1fd5648942b9ad,0x28c8b853860279890e05f1e05b2400f1b8331280f,0x2090f86b,0x499258e31580f],489),(966,[0x230f6e14d88f9,201,0x2a5d6288e91800b0f053,0x1910f873108630d053,0x4012c2e12d6c851,0x441de4c86d,0x169b5262442829,0x6a43c12f649d9,0x36805,0x8ca59,0xec8883bc45,0x1910e0635b2724e2811,0x52ad2408a09,0x4514121445a03c5412dcc8c9,0x1b414e09,0x1593b26452c8c02fbf5,0x362dad,0x85200048b2d900021fa4c885,0x428114eaa14fc919,0x1c5508d2dc326e474ac9,0xd937440008c6,0x68259f9,0x1404b832fb4eaa35,0xa331144c03c5c25d2ce49,0xa140008121187f2da1e0a6000427289,0xcc07a091084f,0x3642813e8c989,0xca80500028180009260f86b,0x36414871,0x764000a2a,0xb44b899000212988bc5,0x574a9ad,0x7da1c0be1c09e1c0a6d5498e99],465),(1914,[0x4c89c278250e053,0x4521a0b600041b289,0x1485b7139d41296d,0xada054e4829,69739,521,0x5bb23b11e7e43c12cca865,0x1a4f45,0x70a250965a45412ee29c9,0xe2b55,0xb69c948a04428851,0x2d574db5,0x812044e4a45,0x27f83414c662ac8aa09,0x2638128d910a8240ac85,0x1e2fd46027cba92c17a45,0xe2bed],84055),(1110,[0xf24528ac2da09,0x441accaad91587b,0x38a09,0x8431c6d,0x3b22e48acb5,0x824c4bb5,0xcab892100fb1276574a15,0x330e68144211f3ca85,0x6ad8abdd664919,0x23c86d,0x1f687c2dee50e873c120d4000926,0x827f2b251983b1104f,0x1c515047,0x11057180370a847,0xac3da4500026383c1dcb4b29,0x94bc568c9388bb6d,0xb2b62400099e238f3,0x967882967282764e351385f,0x22287632e36919,0x5207e029c9,0x682b8cc39a09,0xe2b051106b,0x4b45c07d648a80dc6d,0x248bf0d0570d04b412a162a829,0x6b9270479d38d602b39,0x28a83c18d0492d,0x6248c8f01f8ec0d89c07a89,0x88358351608b,0x1c0d6f5772b391f80f],0x3923001e325049c5),(4030,[0x66536aa9,0x3159ca5d,0x5d1f07f,0x68259694baf2462e69,605,0x352860258c8519145db39,0xb03f99918033,0xa28bc3b8c5],77903)]
set_option maxRecDepth 16000 in
private theorem anchorok5 : rangeCases 20 (anchorrows5.map Prod.fst) :=
  records_sound (r:=16) (i:=20) (by decide) mask_valid anchorrows5 (by decide +kernel)

private def anchorrows6 : List ProgressionRecord := [(798,[0x368ec1b96d,0x108899170373da4b5f6a05,0x12c81138a144b68980796d,0x1a88429c55,0x52e646413dc286829e09,0xe485c259380bcb50f04b,0x4611c4c1ec6c8c9,0x661ac8c85111077,0x2b6ba9,0x1d902af2428bc918073,0x1987302a000419609,0x9d48ca89,0x1b27b4349e9,0x1a49ad11863,0x1154b6a11,0x52b465428f01db390e85b,0x412465828e5,0xc92a85b5b22140008c6,0x714eaa31,0x114b99,0x8c23e45,0x160470e0530002458eaa05,0x3c01e2148e3cc3e11dcca09,0x2169fcd89,0x1e0b6054329ed,0x2a10e724b68f807919,0x62704858298a5,0x74278f1b8b0648cd2d,0x407305a226543017c6c851,0x46508c51,0x160474db3d4000812,0x1c09f3e4c880012750a704815,0x2672c8c9,0x326289d5,0xb8a144648c90d047,0x3b100a280b60d43492d,0x3f13220004271d50a047,0xf540ad89,0x8c80014247246cd95562000557231,0xb1e623464ac9190e04f,0x421ec5025ccaa85],0),(374,[273,0x1b634a11,0,0x7925140a911,0x5535e5cc805160ab,197,0,0x3416c02945,249,0x33a5b5acbc9,0x19462a35128771085b,0x13a442945,0x29462b59,0x842d8582bca9,0x72462a51,0x3990f05f,0x1744a1cc62aa9,0x836732044749e9,0xa43d854258c5,0x62919,0x88f45,0x4c25a1104a00044f085,105,345,197,0x7017cf2b59,0x62a05,201,0x2148c5,0x1155148c5,0xda9451501b,0x1287031829,0x294c4878298c5,0x660ec7222d088c5,0xaa5049d9,0x2223150abc5,0x664acbb1,0x90218a000445069,0x128a51,0x76d1589725817,0xc51285b,0x1ac88c2da25,0x5b502ac9,0x1462c6d,553,0x4cf0c5,0xc2a094e2a51,0x5527c4629c9,0,0x4e16c02911,0x62b51,0x1d1408ad9,0x850f85f,201,0x889d1,0x3c17d98888358c9,521,0x1a95d3e5412f45,0xf685d,0x7a8c5,0x84528911,0x18a1a0a6314128c5,0x1989b,0x4a00052f1c5,0x1188c5,0x4d50e9,0xa4e4aa9,0,0x446b4c6912877,0x3143c16ce889d,0x1b20004c15691602f,0x28945,0x250c053,0x1442911178b3,36293,0x3e16c62bc9,0x250be2a11e944e4999,969,0x1b2f66548c5,0x428a5,0xc50ca0004272c9,0x2147833e8cb11,0x2249990c04b,0x9fa00020d89003d1a96d,0xdc8b853cc9,0xa29b50f86b,0x62c2d1580f],0x62b31),(5170,[0x1104b17033,0x28a220d6b6462945,0x1600f000222862ac9,0x3507ede40008fe,47191,0x6e5a32854a2b6d],77903)]
set_option maxRecDepth 16000 in
private theorem anchorok6 : rangeCases 20 (anchorrows6.map Prod.fst) :=
  records_sound (r:=16) (i:=20) (by decide) mask_valid anchorrows6 (by decide +kernel)

private def anchorrows7 : List ProgressionRecord := [(442,[0x1b579215516851,0x238d7,681,0xbf2d65e48c5,0x328c5,0x104bc5,0x887c318d9,0x8c96d,0xdc2d999,0x224c09,0x1a8ce9,0x582b8c5,0x3a28ac0ba51,197,0x1115ab5a46c18d08865,197,0,0x561fc88835,0,0x944628a827911,0x108c55,0xf28c5,0x48a00042d09c07e49,0xc512873,0x7110b057,0x1ac8c51602f,0x66412a51,0x5d1d85f,0xb8539c9,0x3320a4000926,0x10a19532bc5,0x22251414ae5,0x25128a824000902,0xa1509ed95e4885,273,0,0x62b59,0xc943e1ed2e999,325,0xa29c9,0x740bc628ac07999,0x4f21e145048c047bc9,85,0x1304f8923174496d,0x266954e95,0x1c9022230a6324889b9,77903,0x2248782fe09,0x3568d9,0x12940885d,0x8e400099e1ca8d40009fe,0,273,0x1548c007ead,0x44588911,0x82400089e,197,0x49d0c5,0x2e85825a11,0x12e9c9ad33a53a811,0xc0530002519ac919,521,0x325049e9,0x3d462dc5,0x112aa9,0x128f991285f,0xd442a865,0x109cce40009aa,201,90143,0x428f02d8c5,0x5215e64945,1045,0x3164cc2d],0x1a88c5),(4510,[0x1548c51401f13097,0x60a055128e00d931,0x104e0913047,0x1aceb90e85f,77899,0xaa462829,0x8aa09],0x1450f86b),(1518,[0x72412989,0x5d7a28c005805,0x1b402f65,0x180be3250a88025805,0x4493523264286d0c057,0x22a8976285829ac9,0x6c8290b84f,0x2c0fe1608e64436811,0xa47623ce4865,0x2bf540ab2412a09,0x5fdbae400085a,0x6829a111389b,0x52a626289b9,0x3c904a5a400088a,0x19122aea4148a025a35,0x8a800102472502a15,0x389a320a504ad1,0x11c4028d9,0x28a85622c32829,0x742592c179d9,0x3aa0a43813c0a815],465),(5830,[0xf54a29b5,0x94a290c69b59,0x5148ead5,0x20913087,0x1d0ae454629e5],0x5603d18ad5),(1938,[0x2110b85b,0x250ee6546c8a5,0x1983f2b34b62487825aa5,0x53a21b5d4c490a04f,0x55049d1,0x1c49c9,0x104c55,0x28cc09,0x1d14d2f140008d2180370a84f,0x19402a09,0x412160a63244622c7c03cdc8e5,0x3b6a091185f,0x9b4c4a051a087,0x130401674c15,0x7622b01f3e6e2c49,0x9223c19e6244c25ec4b51],0x35258e332a6a5aa919),(5642,[0x18a844b4e09,0x7142ea59,0xb484823825,0x1a4811,0x6b488c99],0x132514b4d91),(4730,[0x4c13ce4b59,0xf93526d414ca9,0xe4b5913097,0x1547caa91285b,0x11544c12f0ab310a847,0x1752286d],0x5aea5),(5510,[0x2e056465c2b6d,0x2c01e2609f5b4a2fc9,0x42a6652e9542dd31,0x627d8b85,0x2859748a80d86d],0x34bb1),(4466,[0xd05b0e053,0x2b6e75,0x17643c12c4c945,0x28a5a5baf45,0x388c5,0x6c800101c04412b59,0xbaa31],273),(5890,[0x7423b99,0x1a5028c5,37,0x28c87c35ec9,0xe04f5d200049d0c5],0x664a2995),(1794,[0x16d512a5522ca9,0xa96048dc2fbc5,0xa44214c2e12dc4f15,0xec8e819899,0x2252da8b412d11,0x9143287431bd9,0x2090cb064149c5,0x984782900023f85017c28c99,0x854e4bf5,0x13aaa51385b5b219544885,0x2171a8e9,0x1965e28f5,0x270c6967c29f9,0x1689c5,0xfa2b443e1adc4bd5,0x24515887,0x6954138545a25c32a09,0x7aa72504c45],43091),(5330,[0x6002c62ad5,0x6891c01b,0x46462bc90f05f1304f,0x1143191023c65,1385,0x36a09],1417),(7790,[43205,0x4646622c8a8c5,0x218ab,0x5511151b03b],0)]
set_option maxRecDepth 16000 in
private theorem anchorok7 : rangeCases 20 (anchorrows7.map Prod.fst) :=
  records_sound (r:=16) (i:=20) (by decide) mask_valid anchorrows7 (by decide +kernel)

private def anchorrows8 : List ProgressionRecord := [(3770,[0x12c07a89,0xa80d8c51980f,681,0x550b60004690682d89925033,0x9827c85,0x6428f56aad,0x8e43c4ec550e05f,0x250a71a8c3],98319),(6110,[0x55170a7,0x1648e5,0x2913696400081e,0xccb390f847170a70f85b,0x11873198470e84b],0x9827c85),(7670,[0x25d1b85b,0x174999,0xe01da09,0xaee28add41a8c50b84f],0),(4774,[0x1128c5,0x1ac815,0xab4ec869,0x6e43e1ccb4969,0xac911,0x1115731454abed],0x18a7a46c18c000a5e),(7930,[0x9a1dd04935,0x2d4000832,0x4551602f,0x1488f1105f1d02f],0)]
set_option maxRecDepth 16000 in
private theorem anchorok8 : rangeCases 20 (anchorrows8.map Prod.fst) :=
  records_sound (r:=16) (i:=20) (by decide) mask_valid anchorrows8 (by decide +kernel)

private def divisors_anchorok0_anchorok1 := (anchorrows0.map Prod.fst) ++ (anchorrows1.map Prod.fst)
private theorem anchorok0_anchorok1 : rangeCases 20 divisors_anchorok0_anchorok1 :=
  range_append _ _ anchorok0 anchorok1

private def divisors_anchorok2_anchorok3 := (anchorrows2.map Prod.fst) ++ (anchorrows3.map Prod.fst)
private theorem anchorok2_anchorok3 : rangeCases 20 divisors_anchorok2_anchorok3 :=
  range_append _ _ anchorok2 anchorok3

private def divisors_anchorok0_anchorok1_anchorok3 := divisors_anchorok0_anchorok1 ++ divisors_anchorok2_anchorok3
private theorem anchorok0_anchorok1_anchorok3 : rangeCases 20 divisors_anchorok0_anchorok1_anchorok3 :=
  range_append _ _ anchorok0_anchorok1 anchorok2_anchorok3

private def divisors_anchorok4_anchorok5 := (anchorrows4.map Prod.fst) ++ (anchorrows5.map Prod.fst)
private theorem anchorok4_anchorok5 : rangeCases 20 divisors_anchorok4_anchorok5 :=
  range_append _ _ anchorok4 anchorok5

private def divisors_anchorok7_anchorok8 := (anchorrows7.map Prod.fst) ++ (anchorrows8.map Prod.fst)
private theorem anchorok7_anchorok8 : rangeCases 20 divisors_anchorok7_anchorok8 :=
  range_append _ _ anchorok7 anchorok8

private def divisors_anchorok6_anchorok8 := (anchorrows6.map Prod.fst) ++ divisors_anchorok7_anchorok8
private theorem anchorok6_anchorok8 : rangeCases 20 divisors_anchorok6_anchorok8 :=
  range_append _ _ anchorok6 anchorok7_anchorok8

private def divisors_anchorok4_anchorok5_anchorok8 := divisors_anchorok4_anchorok5 ++ divisors_anchorok6_anchorok8
private theorem anchorok4_anchorok5_anchorok8 : rangeCases 20 divisors_anchorok4_anchorok5_anchorok8 :=
  range_append _ _ anchorok4_anchorok5 anchorok6_anchorok8

private def divisors_anchorok0_anchorok1_anchorok3_anchorok8 := divisors_anchorok0_anchorok1_anchorok3 ++ divisors_anchorok4_anchorok5_anchorok8
private theorem anchorok0_anchorok1_anchorok3_anchorok8 : rangeCases 20 divisors_anchorok0_anchorok1_anchorok3_anchorok8 :=
  range_append _ _ anchorok0_anchorok1_anchorok3 anchorok4_anchorok5_anchorok8

private def anchors : List ℕ := [210,230,286,238,418,494,510,966,1914,1110,4030,798,374,5170,442,4510,1518,5830,1938,5642,4730,5510,4466,5890,1794,5330,7790,3770,6110,7670,4774,7930]
private theorem anchorProof : rangeCases 20 anchors := by
  have eq : divisors_anchorok0_anchorok1_anchorok3_anchorok8 = anchors := by decide +kernel
  exact eq ▸ anchorok0_anchorok1_anchorok3_anchorok8

private def rows0 : List ProgressionRecord := [(210,[],0)]
set_option maxRecDepth 16000 in
private theorem ok0 : rangeCases 20 (rows0.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=20) (by decide) mask_valid anchorProof rows0 (by decide +kernel)

private def rows1 : List ProgressionRecord := [(330,[0x28c801d08b,0xf0f48b017801180b,0x412170ae6e43686d1602f,0xb05702a40e480,0xd1e08,0x1309640d480301b62480,0x1f1a0205802c00882f871,0xb24e2a09,0xd04b0b84b002b0be9084a9,0x542584,0x232d00209,0x209200a62aa09,0x94400,0xf11e2014ac6d,0xc3c0c05b40a824808,0x491ce81200,0x1806b008244131,0xe873208002c90c05b,0x2000882d835,0xf0e28d9,0x13ca98,0x88600455,0x7c3d8c938a40c00,0xe29104788c2d87435d19,0x3c2001eac2d,0x55a8d4c4880f8631300b,0x254b990f047,0x1003891489b,0xb12808115,0x3b2d6d01f24224,0xa44ba590d27c4005c23bc,0x3d1360001d9,0x22a841151a047,0x4495090a7c43a1ac800,0x22000002458018,0x10f54000,0x1060bf6634f95,0x200788152981a063,74368,0xdb45406c6c15c410,0x8a980c04f,0x4da0122a15,0x41240404,0x3893926a5a00,0x1171401c5,0xa45e0bc02c9,0x115cd28246ca89,0x1a931825048682d8a44780,0x315c4004,0x2080000020c8521fce2b4,0x4f5201076d,0xc04700725649c9,0x14877a3340dca4,0x334fe52000040f08,0x1648041200f480,0x5c11c0609,0x230e63805e007825dd4c29,0x8681b4d4bc9,0x2541200042504,0x812011245413dd4a4,0x2500021688209,0x1c90b047481a4420,0x6a60e4829,0x2038d0,0xb057d5b123488,0x3c1706b14877,0x21500d100290002708000886,0x12c82510005629c03f9,0x724ec84,17689,0x44a0a45e28c4602c4035,0x1486300024099498,0x1e0c68242411c2001f87f1b07b,0x72438ca9,0x2411c04f9300164d0,0x5827df880,0xa0210a8a827bc11873,0xb8570d04b,0x30d001e9,0x372a4307150245,0x2648ac23a75,0x22a210aa0,0x2080f05b,0x23b280,0x2809621a108279d9,0x83619200ca98,8,0x222391b2824008,57988,0x82701e00c245,0x1280f001b45812edcb79,0xf2a0484001d9,0x4553690412ce4008,0x1fb402440222ab4,0xc05c2580,0x600041384f,0x412270be600579,0x42a00421511057,0x8da630762002d9],32),(390,[0x3c0fe8b46c0ccc00,0x1c90e8472e0d7,0x9c07a8198ab,0xd441f917877,0x984b412017aa09,0xb91050009c47e6d,0xc8503011e2a89805a15,0x290efb04217c200,8681,0x900209,0xd82b8848a00218,0x10003c1dc9a80,0x3013c00ac3f86d,0x40602fe890a84b,0x5924309e002215,0xb24014,0x1ae4008,0x5e2ae8c8c9,0x104a40076761c5,0xc8795049c9,0x3a47cc2d,0x29506a60409c05c191801b,0x1401f30727fa8bc4f80,0x34a835,8725,0x10f2800f847,0x682b8cc078b02f80,0x8fea4b6e2a95,0x7f20971ac49,0x251b600,0x4c17c0141010c64,0x6c90984b0b047,0x14d2b9a400088a,0x914c08,0x1c0e2ec45a7644215d9294,0x11be4028,0x26087192600455,0x70008e4a6ad,0x41d39a4008,0x8d3f007476a82401c5,0x5001c2a6d11063,0xd9ae42e11d8294,0x18002f13e2182a4,0x1f104d55,0x101164a4,0x1ab6168042a0004431f9,0x1d05225c014,0xc80004fd14,0x208c27cf90b0471380b,0x29154008,0x1602f0071536c15,0x106120b9,0x4a02c00099e,0x20561eefc8f9,0x209302002f5,0x528cfc,0x7c27940f05f500a42239,0x504a16c4a02c20811057,0x203e1df86c,0x3e1dc02c91000b494,0x48aa25400,0x209e800042d09c2580,0x220b7f24028,68248,0x4001e03f11057,0x421dc3013d8280e8f25214,0xfd40181409f,0x4858aa90a1c5,0x409c27a8,0x135115550a84,0x634a801501b,0x209dca20008,0x6c413d9403d5,0x2f07620009c2b8810863,0x72422890091b6b39,0x26db32005023c5c80,521,0x40542784012943c15c01a9,0x52b9003d9,0x55d08,0x250f60005510428026498,112,0x702d88d92000419305,0x19032a48aa2002150002848dc9c5],20)]
set_option maxRecDepth 16000 in
private theorem ok1 : rangeCases 20 (rows1.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=20) (by decide) mask_valid anchorProof rows1 (by decide +kernel)

private def rows2 : List ProgressionRecord := [(510,[],0),(570,[0xbc0f84,0x41228045aed400942bb05,0x4a17d6499516047,0xe2941284779242a00,0x205122ad9,0xa552284,0x15080a80d80,0x5423a850e84f,0x541924104a85,0x1835a200449,0x7484a850826d,281,0x41c48000112298,0x491aee1504a4,0x7140a901488f,0x5315ea82405c,0x42032400089e,0x1897e350c00,0x48af249ae8,0x48120a90,0x1408b2400c9,0x602f8290040d480,0x4a1ec8141e21104989,0x8860f863000556494,0x2252000c4bed,0xa0b04f840c047,0x301d09e10c48782380,0x4794121708e82400b5,0x10a9a0a325,0x2090801218,0x20920724e2d4,0x2c91327c4014,0x2c11ee14,0x90228907c825,16,0,0x7c3dad9,0x2800c195180bf,0x472510480,0x182813eaa45,0x8500305,0xe2654f2d41e88b,0x2b10e0020cc3fc31,0x340a03fa4,0x10540140002078008c39d6d,36,0x43f14,0x23209400084a0002518006d,0x1a07c0ec4c1dce2dc,0xdf30a42c12cc00,0x22a82403c9,0x2e000118c0004a9579,0x2062602840002888012d,0x28da2a90,0x9041c5,0x35b126988b0178b900026a8014,3072],0x280136865),(690,[66052,0x810204,0x810204,0x102040010200,0x2040810204,516,0x800204,0,0x810204,0x40810004,66052,0x2040810204,0x40810204,0x8102040810200,0x102040810204,0x800004,4,0x40810200,0x100040810004,0x810204,66052,0x40010204,0x102000810204,66052,0x810200,0x40010204,0x40010204,0x810200,66052,0x40010204,0x2040810004,0x810200,0x40810204,65540,66052,0x800204,66052,66052,0x800204,0x40010204,0x810204,0x40010204,0x102040010204,0x40810204,0x810204,0x102040010200,0x810204],66052)]
set_option maxRecDepth 16000 in
private theorem ok2 : rangeCases 20 (rows2.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=20) (by decide) mask_valid anchorProof rows2 (by decide +kernel)

private def rows3 : List ProgressionRecord := [(870,[0x289d92ae42e13cec80,0xeb22908fa94dc98,0x8423f6d100214d4,0x1f10f86bd8100209,0x88258438a02a18,0x100f90150e2a4,0x38b5100582596cafcf5,405,0x8240000110c03600,0x49930e24005c23ead,0x1a0ae833c9c5,0x54220cb,0x22782c13cc4a4,0x40b2b76405,0x4572800119,0x1b0000,0x1384f1e2007402c7a35c00085a,533,0x36541800f,0xdb5001195ea00c20,0xe2420a4278ac0798,0x982d80,0x11555a8c50a80,65568,0x10a80f92605c89435bc9,0x2e45023c6006d420,0x13138bb00009d6,0x4d4e28b80dd4,0x1d847300358a4,0x1124000,0x260b661020,0x301f0c63e43415c02c9,0x45bb1d884,0x2090d2100485,0x882ba000714f280,0x4129667a80400005652b9,0x1608e3901f124000],0x40715200),(930,[0x502601e6264d19,0x10542765,0x904a11e928882f884359c9,0x42aa1522989,0x203e1ec3c16c988c9,0xf91400b,0x52608a80,0x7f20023c,0x4d48823c01c5,0xb84f38a8545adc,0x6951404b,0x624f880,0x45bbc67ca4,0x1000045d065,0x1086b38aa0004,0x47131b4b480,4608,0xd92a24c28,0x1c28b01780,0xb8000009d6,0x250164b0f6b246c80,0x9460000042d09c07a45,0x800636c9c9,0x24530a06480,0x325369d9,0x7c2f844126254469,91304,0x236803b200000982,0xa0024,0x1126e0f9,0x1c0b64b44a17d82865,0xb81f0b691400e01da39,0x1048011057d9200e298,0x32a00042518,0x3c56480],0),(1110,[],0),(1230,[0xb4a1e08e855e18,0x27abc,0x3b2220d69b7200,0x1e0782d80,0x1d48bc3580,0x21538a2308ef01480,0x1a25e20900097210,0x22a8984b84,0xb057002108fa1e1d9,0x19000842ba4,0xee36643c18c34bc,0xa479592054028,0x1000f01998,0x29519200c68,0x128c81436a45,0x1e0ae632025,0xdb2607c80,0x25e9e2450f05713857,0xc001186b,0x4635c764a09,0x1260938af345b5,521,0x1ab74080e2de43293c43b89,0x2080f,0xc9b2624899,0x60f280],0x192fc80),(1290,[0x352995,0x14000942f84,0x2209e108a06d369a9,0x10b504981085f8d21e0ee00043f1951809f10857,0x82500e9,0x247ea100065,0x5c1cc5e27ce280,0xb4a40018,0x563434aa4,0xa4c1c5,0xd93764018,0x32504ca9,0xce420050c150480,0x14d031a9414ca5,0x10714018,0x8241280,0x34abc00326807c35829,0x22a84,0x501287f0e863,0x89e4940000946,0x300242c191484f,0x202b25,0x8029886913857,0x672824e28e9,0x1504f38a094e298],0x854018),(1410,[0x9888427a6d,82612,0x9880691548ca09,0x1841200e4b05,0,0x9ea001486027829,0x802225,0x10b7d898,0x541fd0489c4d80,0x3820930100008c6,0x60278783180e0824fcb4,0xf1201a531,2122,0xc900022a9a00,0x20e930824e4815,0xe86316ad00141085f,0x1214c70,0x593ac624a15,0x18900d000c9,0x30d00195,0xf2614cc9,0x693a60280,0x1c10480],0)]
set_option maxRecDepth 16000 in
private theorem ok3 : rangeCases 20 (rows3.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=20) (by decide) mask_valid anchorProof rows3 (by decide +kernel)

private def rows4 : List ProgressionRecord := [(462,[0x4000e280,0xc140691,0xf5403d9,0x3643817cac851,0x2050041e2a89,0x7032805,0x21d140a80,0x326768c,0xac2f871,0x7035a00e04f01e2ccd71,0xf471a09007000081e,0x1daf451604f,0x6da3000802580,0x2140015,0x22487622c289c9,0xb52003280,0x1ec8702f9c,0x7829ad118400205,0xa005bf5,0x1e0e620561acfc989,25521,0x140966260c80,0xeea008011,0xc888002e02e708c8c,0,0x32280,0x8521f08e144620,0x10015fda00ac80,0x2daa2428871,0x40304415,0x6a0ac05d9,0xac0f88003304b29,0x2148d90021432e49,0xcc298c0020289c9,0x6000220a481c5,0xa22000099a00567a288,0x2501e40000,0xa80b80,0x3c3d5,0x10869bc900824008,0x10482976a01e2f99,0x22aeb5,0x1a0a6624640fc0000106c5b48051,0,0x25116327e49c9,0x100168851,0x1920004c11c,0x132006259,0xa40b80,0x3290a22028835,0xab6e28c9,0x10052010488,50312,0x2001c008081c9,84088,0x780115440291d8e7,0xec45e18ce0c,0x8000e04b1481f,0x728d02d8d9000270861c9,0x2d982a00e10,0xe12655f888,0x326748882f80,0x7db4c4000,0x1e04431,0x1c0c60028a0,0x1e3b280,0x11132710290,0xb6a7000a00780,0x1c4c880013ac200051,35941],0x1c0f8530ca01b688),(546,[0x16935a14400c,0xf5464cc,601,0x2800634915047,0x9819504a09,0x169464800b84b,0x7b2014480,0x491ce645a480,0x10b44c80,0xa0842ddc5,0x324016d,0x114808ca000209,0x708c80,0x2901e304413d4480,0x43f07c39dc5,0x32400c857865,0x2090a220a26d,0x440051,0x10a008c96d,0x38324e4b6d,0x7245614e6080e04b,0xc9275405c5,0xf156880,77907,1052,0x2951801c2811,0x40853d2e676280,0,0x16910019cf45,0x88123008e0000093a,0x20c8008,0x7007ce16d,0x700491,0x214c888,0x70a2e4a1c,0xc90032400c17073,0x1707b1401f0002408600,0xc998003a16c6011,0x2c8880c047,217,0x3223256c851,0x2e89c,0x500000002218400,0xf56600000207843c5,0x1c513200d6880f853,0x200209,0x80027036505802c0209,0x872331a80,0x232707011c4e14cec805,0x25b30d48e5,0x6489c2780,0x9d6752007007c008,0x131c04404b5,0x20661fc04c011546051,0x2749c,0x380064800f84f,0x9924615e30c880,0x86927b4600,0x5230a349,0x3220040c9],0),(714,[0x3060c,0x3000c,0x3060c,0x30600,0x1830600,0x3060c1800600,0x183060c,0x183060c,0x3060c,0x183060c,0x183060c,0x30600,0x60c003000c,0xc180060c,0x183060c,0x183000c,12,0x3060c003060c,12,0x600183060c,0x60c183060c,0x180060c,0x183060c,0x1830600,0x183060c,0x1830000,0x30600,0xc183060c,0x600183000c,0x183060c,0x6001830600,0,0xc003060c,0x1800600,0x60c180060c,1548,0xc183000c,0x600183060c,0x60c003060c,0x30608,0xc180060c,0x3060c,0xc183000c,0x3060c003060c,0x60c183000c],0x3000c)]
set_option maxRecDepth 16000 in
private theorem ok4 : rangeCases 20 (rows4.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=20) (by decide) mask_valid anchorProof rows4 (by decide +kernel)

private def rows5 : List ProgressionRecord := [(798,[],0),(966,[],0),(1218,[0x80600,0x220a60060e5,0x10a01616d,0x2000a24600,0x1440015,0x72401e51ca1b4e8801007f,0x2612c000,0x384ec9,5,0x14503c515853,0x9b401b940f546c80,0x18034c8001064818880,0x3274c805,0x192004289,0x1480feca19401c,0x4a1fec8a6d007643814c0565,0x32a005c1ec3814d600,0x21400c9b22300280,0x7296d,0x144e8c55,0x12a4824020,0x6090a0471801600,365,0x2b20000c9,0x421cc00c00625016d,0x16d00726480],0x4b3d94ea80),(1302,[0x4a21e61d9,0xdb43412c72899,0x2c00020c828cc,0x725fcf8,0x3017c00c9,0x93203048c,0x115172194ac8c,0xac400c9,0xb300691,0xb08c9d5,0x5a2210f600000812,1580,0x10b664648b5,0x1c0a7e17280,0xa24000,9728,0x180000c9,365,0xa2326519,0xf0003c11c078,0x64cc004001c9,0x7240280,0x64885f0026131,15360,0x11a403c5],2342),(858,[0x81020400,0x81020408,0x81020408,0x20408,1032,0x20408,0x80020408,0x20408,0x20408,1032,0x1020408,0x1020408,0x1020408,0x1020400,0x1020408,0x81020408,0x4081020408,0x81020408,0x1020408,0x81020408,0x1020408,1032,0x20408,0x81020408,0x1020408,8,0x204081020408,0x4081020408,0x4081000408,0x20408,0x20408,0x81020408,0x1020408,0x20408,1032,0x81020400,0x4081020408,0x10204081020408],8)]
set_option maxRecDepth 16000 in
private theorem ok5 : rangeCases 20 (rows5.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=20) (by decide) mask_valid anchorProof rows5 (by decide +kernel)

private def rows6 : List ProgressionRecord := [(1122,[6192,0x1860c0430,0x30030,0x6041830,0xc0418,0x1860c180c,0x6060c30,0x306031830,1544,1584,0xc3018c1818,0x1810c0030,0x10c0630,0x18c180c,0x306060618,0x60c1830,6192,0xc1830,0x2061830,0x3018c1830,0x30c1830,0x61830,0xc1830,0xc2060c0c,0x3010c0008,0x3010c1818,0x60c0c30,0x181860c0830,0x40030c0c08],0),(1254,[2064,0x40810,0x2040810,0x8101040810,0x2040808,0x40800,0x40810,0x100040810,0x2040810,0x40810,0x101040810,0x2040410,0x40810,0x8102040210,0x2000810,0x40810,0x102040810,2064,0x1040810,0x102040810,16,0x8102040810,0x40808,16,0x8082040810,16],0),(1518,[],0),(1914,[],0),(1326,[0xe0c0c,0x3870e0608,0x1800e1c14,0x10e0a38,0xe1c38,12,0xe0c18,0x3808e1c08,0x61c38,0x61c38,0xc0818e1c08,7224,3128,0xe0a387001c38,0xc70e0638,0x1c3818e0c14,0x3870e0c38,56,3128,0x7050618,0x3830e0438,0xc10e1c08,0x70e0a04,0x381030c0c],0x700040c),(1482,[0x2850a14,0xa142850a14,0x20a14,0x2820a00,0x50a14,0x2850a14,0x50a14,20,0x2850a14,0x504140050414,0x2850a04,20,0x50a142850a14,0x2850a14,0x2850a14,0xa142850a14,0x50a08,0x50a142850a14,8,0x50a14,0x1050a14,0x2850a14],2580),(1794,[],0),(1938,[],0)]
set_option maxRecDepth 16000 in
private theorem ok6 : rangeCases 20 (rows6.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=20) (by decide) mask_valid anchorProof rows6 (by decide +kernel)

private def rows7 : List ProgressionRecord := [(2346,[0xd5423c9,0x8624238,0xf17248602fbc5,0xa420c007c49,67076,0xc19211d4c09,0x40002048616d,0x324a1108000419209,524,0x3102aad,0xc000207821190a04f,0xe5000266823d1,0xc081028840e86b],0x1200209),(2622,[0x81210a591,0x732702211,0x41f21081c,0x39210e3c9,0x8702040b057,0x8402011,3588,0x1a8879,0x2042000041b001500f,0x754210,0x8147aa15,0x10240284],9236),(770,[0x13a4000,0x3320020d9,0x18000199,0x28a016c88,0,0x1510018e80,0xcc8682b80,0x314000,0x322359,0x95a4000,0x5d10314005d,0x314034,0x16000c,0x1000264000,0,0x18017480,0x1ac80,0x100080f10d057,0x88008ad8,0x264000,1024,0x33200000,0x25a80,0x5800230ae0003f1,0x174800,16581,76185,1024,12,0x6642ed8,0xaa64288,0,0x206280,0x22a801b5,0x18aaa400c0b047,0x800808,0x1400199,0xf00000c5,8704,0xc5a32001280,0x1608e314000,0x16a8016a00628b5],0),(910,[0x842f80,0xda899,0x11514004,0x79400882f80,0x1000000,0,0x5215c000,0x1bd400b01780,67675,0xd64008,0x280020009047,5120,0x36a0000c5,0x3a11ccc80,217,8,0xa3200000,0x8aa30008,0x4c9456b2006294,88191,0x28c8d9,0x8005140359,0x2ec8c514877,0x9621000000952,0,0x5a400010006280,0xe14000,0x122c00400,0x2803a0a83f80,8,0,0x39a80,0x28a000099,0x3850000070,0xa3e00,725],0),(1190,[0x3060c,0x30000,0xc000000c,0x1010000,0x3060c,0x1830600,0x3000c,0xc003000c,1536,0x1800600,0,1536,1548,0x30600,1548,0,1540,0x60c183000c,0xc1800600,0x30600,0x30000,0xc003000c,0x3000c,12,0x30600,0x3000c,12],0x1800600),(1330,[0x455000000c,405,0x7c3580,0,0x4072d9,0x2e001284f,0x30000,0x6b2314a00,16,0x33200000,0x1489b0000010,0x6d400c5,0x314014,0,0x3808e4001e5,0x6b20000c5,0x1c09e00600,65536,0,0x1992800600,0x400099,0x628018a00da80,0,0x1304f832002e13c000],0x1ac80),(1610,[516,0x40010004,0x40010204,65540,66052,4,0x800204,0x40000200,66048,0x800204,0,0,4,65536,0x40810004,0,65536,0x800204,0,0x800200],0)]
set_option maxRecDepth 16000 in
private theorem ok7 : rangeCases 20 (rows7.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=20) (by decide) mask_valid anchorProof rows7 (by decide +kernel)

private def rows8 : List ProgressionRecord := [(2030,[0x305a80,0x219928a01ba80,0x14641280,0x30000,11264,0x62aa9,0x58007c4000,0x6b200047f00,0x160000,0,0x18a00000,0x18a514058,0x6640359,0x79400c,0x2d50000000,0],0),(2170,[35468,4,0,0xa8470002e44,0x500000c5,437,0x2d60280,0x23501464a2880f057,217,52352,725,197,0xb84f00006280,0x514078,0xa0200],0),(2590,[305,0,0x60000290ae000199,0x41b2d00199,0xe84700664000,0x1802200,23168,0xc501464005d,0,1036,25216,0xa325140199],15872),(2870,[0x2d5006640195,409,0,0x940058258c5,25216,0xfc1d80,0x8c4000,1305,0xcc8082a8c460c5,0,0x8b544c80],0),(3010,[0x8c39c55,0x10148e84,0x37500b640199,86656,59463,0xdd40000b857,0x2d2514000,1536,0x1ba9b5,80],2518),(3290,[0xd65988c,0x332000145,0xd0000,0x552006199,0,0xd64000,0x14514847,409,63616],0x26a03800),(3710,[0xa28000100195,0x440000cc80,0x3590a84f,0x22005d2000015,52352,52352,0x314000,0xd646280],0x18a00044),(4130,[0xb646c9f1,30848,0x11740000c,0x33326400c5,0x28a00da80,0x8028c80,0x14062f4],0x4c13c03d5),(4270,[0xaa4011d0000004,93312,0x1b500316c00,0xda91d,0x6b200200,30848,0],0x1f0000),(4690,[0xcc4000,409,0x2c2d5000004a300,0x664000,197,1157,0xa50000000],0),(4970,[19584,325,0,0,0x174cc8542380,0x62ad5170ab],1305),(5110,[0x1314000,8921,0x170ae0060c5,0x2a01ac80b0006280,0x17401b5,93],40),(5530,[0xb540199,0x28000015,0x5195aa000199,0xb54da8c,0x264dad8],0),(5810,[305,52352,0x45400c5,197,1536],120),(6230,[0,93,0x2e13c000,0x1da8c500ba40025,0],165),(6790,[0x882f8782b999,12,361,0xdd4000],0x31403d5),(7070,[0xba008a80,0x400199,0x6ea00600,0x441dc000],92800),(7210,[0,0xc500664611d,0x3145211e8c945,0x19900314000],0x18037a80),(7490,[0x33210000,0x11fc00044f00,0,0x1150b057],0x5a8c5),(7630,[0x31400c5,1536,0x6b2000001f83b,532],0),(7910,[0x6b200400,0,0x52528a40000,0],0),(8890,[0xda8d9,55936,0x2b48c5],0x9ab59),(9170,[0x20000,437,0x40019952a006280],0)]
set_option maxRecDepth 16000 in
private theorem ok8 : rangeCases 20 (rows8.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=20) (by decide) mask_valid anchorProof rows8 (by decide +kernel)

private def rows9 : List ProgressionRecord := [(1430,[0x20400,0x1020408,0x1020408,0x20408,8,1032,0,8,1032,0x1020408,0x20408,0x1020408,8,0x20408,0x81020408,0x20408,0x820408,0x1020400,0x20408,0x10204001020408,1032,0x1020400],0x1020408),(1870,[0x3040430,0x600180c,0x18303020830,0xc181861804,0,6156,0x3031818,6168,0x1830c1810,6192,48,1560,3120,0x1860c1818,1560,0x3020818,0xc1860c0804],6168),(2090,[0x1040810,0x40810,0x2040410,0x8102000810,0x2000810,0x82040810,0x102010810,0x40810,2052,0x40810,12,0x40810,0x40810,2056,0x1040810],16),(2530,[66052,516,66052,0x2040810204,516,66052,516,0x40800204,512,66052,0x810200,0x810200],516),(3190,[8,0x8810231,0x402640569,0x4031554d8,2136,11296,0x8102a0,0x110458,0x1151585f4031010,0x18a81004],32),(3410,[0x48220be4062d19,0x44783144331,0xb49452208f,0x20f89b5,0x842d9810264004,0x2168050,0x76441c9,0x18a9082c9,0x1385e11c80],17321),(4070,[0x91548c5,87204,0xb04f106d5234,0xb56200,0x2448314024,0x66742855,0x515208,0x664a2a4a3290a280],85),(4510,[],0),(4730,[],0),(5170,[],0),(5830,[],0),(6490,[0xc02a12d6c901602f,23172,0x13b685d,0xc356a0,80],0),(6710,[87172,0x1e54858,0xe4999,0x1d0d6515018],0x882baa9),(7370,[0x4549a80,0x2c3a9,0x443501487f,0x627cc85],87168),(7810,[0x40934,18325,0x154bc1487f,0x1051930104115],0),(2210,[0x10e1c18,0x30a0014,0x7001c08,3128,536,0xc3870e0c38,0xe0c38,0x6020c,0x387050038,3096,56,0x382860c38,0xe0c38,520],7192),(2470,[2568,2580,0x50a08,2580,0x1050a14,0x140050a14,0x2850a04,0x50a14,0x50a14,0x2850a14,0x142850a14,2568,0x50414],20),(2990,[0x810204,0x102000810204,516,0x40810204,0,66052,4,0x810204,0,0x40810204],0x810204)]
set_option maxRecDepth 16000 in
private theorem ok9 : rangeCases 20 (rows9.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=20) (by decide) mask_valid anchorProof rows9 (by decide +kernel)

private def rows10 : List ProgressionRecord := [(3770,[],0),(4030,[],0),(4810,[0x51270,0xa2a414857,0x3a11c474,0x946520842da4,0xcc3fa4,0x91208],0x24f800040f24),(5330,[],0),(5590,[0x3c1dc8a84,0xb82f8bc4ff0,0xa000742398,1080,0x1215208],0x1413857),(6110,[],0),(6890,[0x1d0b611418,1028,0x20ab826087,0x21515887],0x42a000445209),(7670,[],0),(7930,[],0),(3230,[0x2831480c,0x314c10,0x28a306298,0xe64018,0x30400009160f86b,0x50a298,0x30c001305f,0x4eb18,0x2060a0c,0x5aaaa48041286b],24),(3910,[0x810204,0x810204,0x810204,0x810204,0x810204,66052,66052,0x2040810204],512),(4930,[0x18552006829cc0c,0x56930514604,0x1585f89c358c5,3096,3076,0x180860618],0),(5270,[0x282010618,0xaa4c2a9,79967,536,0x18a10c18,0x4d4c18],0),(6290,[0x31598b31,12,0x3030bc2bca280,0x606180b04f,0xaa56a8c5],0),(6970,[0x275ac98,325,0x3060c18,0x314618],0x6154999),(7310,[0xc040b04f,0x1831154c0c5,0x2b07730e0c10,3084],3096),(7990,[0x1800aa4728c,0x2a960603e1ac618,0x606298,536],0),(4370,[66052,66048,0x2040810204,0x2040810204,0,0x2040810204,66052],4),(5510,[],0),(5890,[],0),(7030,[20,0xca84d090024,0x48814005423a4,0x26a175224],74409),(7790,[],0),(8170,[0x942fc55,0x4014901d0af,1205,3092],0)]
set_option maxRecDepth 16000 in
private theorem ok10 : rangeCases 20 (rows10.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=20) (by decide) mask_valid anchorProof rows10 (by decide +kernel)

private def rows11 : List ProgressionRecord := [(230,[],0),(2002,[0x1020400,0x20408,0x1000408,1032,0x20408,8,0x20408,0x4081020408,0x20408,1032,0x1020408,0x81020408,0x81020008,1032,0x20400,0x1020400],8),(2618,[1548,0x1030600,0x3060c,0xc183060c,0x3060c,0x3060c,1548,0,0x3060c,12,0x8180060c,0x3040c],0x3000c),(2926,[0x40810,1040,0x40010,0x2040010,0x1040010,0x2040810,0x2040010,0x2040610,0x2040810,0x101040810,0x40610],0)]
set_option maxRecDepth 16000 in
private theorem ok11 : rangeCases 20 (rows11.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=20) (by decide) mask_valid anchorProof rows11 (by decide +kernel)

private def rows12 : List ProgressionRecord := [(3542,[0x3800208,28,540,28,8,0,0x384001c,0x870e00,0x70e00],28),(4466,[],0),(4774,[],0),(5698,[0x1d14ec8c,0xc568fd4078,0x856b311000,0x1d23175a80,0x5b20447639c458],0x428c80),(3094,[1548,1024,0x30600,12,0x3060c,12,0x3060c,1536,1548,0x1820608],1548),(3458,[20,0x2850008,0x50a14,0x20a14,0x50a00,0x50a14,0x30a14,0x50a14,8],2580),(4186,[0x214208,3584,0x854e04,0x2222061c,0x70e1c,28,25244],0x2168e1c),(5278,[0x1320260c5,41845,0x60015853,0x2e0f6004288,0x18825acd91,0x992000894],529),(5642,[],0)]
set_option maxRecDepth 16000 in
private theorem ok12 : rangeCases 20 (rows12.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=20) (by decide) mask_valid anchorProof rows12 (by decide +kernel)

private def rows13 : List ProgressionRecord := [(238,[],0)]
set_option maxRecDepth 16000 in
private theorem ok13 : rangeCases 20 (rows13.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=20) (by decide) mask_valid anchorProof rows13 (by decide +kernel)

private def rows14 : List ProgressionRecord := [(266,[0x4160c5,0x30cc819,197,0x2b20162c,0x22aac,0xc222b1610,0x5800caac,0x20454a2c,0x7c44280,133,75948,2092,0x2c38b656085,0x3e1ad600,0x18b062911,0xb0608,0x3156199,17068,5676,0x454014,0x207842ad9,28,0x2c585000080e,5648,0,34956,0x5c18a09400c51284f,0x58b000c,0x58b088885,2604,16,0,44,12,0x444e14,0x4160c5,0x3323002c,0x584440894,0x4d480c5,41817,0x10a56482c,0xb16215,497,0x5826560c,0x18b464800,0x583150880,5632,0x474e14,0x4a66562c,325,0x416199,0xb06288,0xb54600,0x160542380,0x160a44dac,0x1c28c5,533,0xda8c5,0x6640085,0x664814,90837,0x214a199,33177,16,0x20314e2c,0xb160b5,0x4162c,0x580128ac,1536,34988,0x5001e5,0x512c90,1580,2092,0xe023885,25260,0x2c28b04280,46224,0x26560c,0x1ac8c,90793,0x3162c,0x1607027ac,5648,0xb161d1,0xb002c,5632,0x5082c,0x8b0a115,0x42911,1552,0x2144280,0x2148890,0x2b2b16199,0x50010,44,0x128a51,0x10580062c,0x6646294,90521,0x508099,0x10000267800c5,0xb08199,90841,0x10a216019,0x58b08880,437,0x44462ac,5648,0x10a31562c,0x31562c,12,593,23168,5676,0x2c58244010,0xb160c,0xb84f58306280,0x1064800,0x4c13d614,0x30a00,0x1ac885,0x10a016111],0)]
set_option maxRecDepth 16000 in
private theorem ok14 : rangeCases 20 (rows14.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=20) (by decide) mask_valid anchorProof rows14 (by decide +kernel)

private def rows15 : List ProgressionRecord := [(322,[57617,0x33210e08,0x264e1c,0x6646284,197,0x10429c,0x4000004191c,0x700011,0x38314e0c5,8601,0x1c10a10e145,0x3844421c,0x21421c,28,0x10a70200,0x702199,0x5a915,57689,0xb44e251,0x1c18a00e04,28,3612,0x10e251,0x10889c,4,12,0x387088891,4,0x3866400c5,0,1540,0x704284,27776,0xcc8038704284,0,0x4386640215,0,0x30e1c,28,0x866401c,0x3810e00,0x3866461c,57501,0x106199,197,0x2408404,1540,0x1c38708884,133,817,28,0x18a00e1c,273,0x70e1c,0x7128885,0xe0c53831401c,28,3584,0x44a7000c5,3596,0x702199,28,28,465,0,0,0x30ac9c,0x13200e1c,0x18a10ca80,28,540,0xc3810e00,0x3810e0c5,0x111387021c,0x10a708085,273,0x66401c,0,12,0x31528911,0x705a9c,197,0x7001c,0xc53800047f1c,0xe111086640085,4,57617,197,0x302091,0x70200,0x70e199,0x45d1c,25244,133,3596,17052,0x21c007000085a,0x70e015,28,0x11ac885,325],0x70000b32)]
set_option maxRecDepth 16000 in
private theorem ok15 : rangeCases 20 (rows15.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=20) (by decide) mask_valid anchorProof rows15 (by decide +kernel)

private def rows16 : List ProgressionRecord := [(286,[],0)]
set_option maxRecDepth 16000 in
private theorem ok16 : rangeCases 20 (rows16.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=20) (by decide) mask_valid anchorProof rows16 (by decide +kernel)

private def rows17 : List ProgressionRecord := [(374,[],0),(418,[],0)]
set_option maxRecDepth 16000 in
private theorem ok17 : rangeCases 20 (rows17.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=20) (by decide) mask_valid anchorProof rows17 (by decide +kernel)

private def rows18 : List ProgressionRecord := [(506,[8,73732,73792,0x6823c0,0x3152880,69184,0x803151284,0,75968,0x2271840,25280,2112,8196,0x100240,0x100e04,0x200c58020240,0x10416884,576,516,0x22200044304,17088,0x6100629c,0x10200c5,0x18a10a2c0,0x80208,4,0x20091,0x8010404,0x8031528c0,0x408888,0x20111,0x80c02111,64,2180,75968,576,8389,0x40240,576,0x294440,6208,8256,28,0x203152880,0x801088c0,0x200c5,0x1200c5,0x80402085,3592,576,8192,0x10e111,529,71744,73756,0x7c2d8c5,64,66112,34948,465,0x4000022a8e04,3592,8196,0],3592),(442,[],0)]
set_option maxRecDepth 16000 in
private theorem ok18 : rangeCases 20 (rows18.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=20) (by decide) mask_valid anchorProof rows18 (by decide +kernel)

private def rows19 : List ProgressionRecord := [(494,[],0),(598,[0x1050260,0x1802111,0x18062e0,4,0x10a2b8,0x8214260,77828,0xc0100211,96,0x28314260,0,28,0xc020260,12384,0x104139,0x981288c5,0x107a1fc260,37,0x8543a16c21c,608,12296,0x709ce0,0x1810ae0,0x33380608,12296,34948,157,0xc013060,25244,0x1c553804c84,0,540,35040,0xe0460,96,0x180000a2a1705f,0x10888c5,0x870238,0x5a70145,8389,0x30111,16517,133,12384,0xc15a701c,0x6028106284,7172,0xcc8c5,0x8aa4260,0xe0e111,0x3810cce0,0x800042d60,0x106288,0x28130111],0x317008),(646,[9228,0xa2a11,0x406331,0x22320628c5,9236,2060,0x50648,52424,3144,0x12240c5,0x18b20c0c,0x90664ea8c,72,0x18cc6414,0x24145,3084,0x40acc8,2572,25216,0x24399,17,0xc0f86b,2326,0x30444848,72,0x2418000213a408,9288,0xa28c5,0x90506111,12,0xa0982fc8,0xc590946400,0x4060c,0x10b20618,0x62b59,24,0x2b20004eb48,0x33320648,0,16,0x905240c,0x982790,0x24145,0x40c08,0x2220052c8,0x60943594,0x18b2020c5,0x18aa6410,0x1216a8c,1608],9240)]
set_option maxRecDepth 16000 in
private theorem ok19 : rangeCases 20 (rows19.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=20) (by decide) mask_valid anchorProof rows19 (by decide +kernel)

private def rows20 : List ProgressionRecord := [(782,[0,0xc56aa11e4911,0x4442359,0x31210238,0,0xc0204,0x1e284,0x40c05f,0x78a31724911,1097,0x6003c20c,5252,67076,0x1c89b,48,0xc3320004a3409,0x181042ba9,0x306484,0x6296d,0x11288001024106199,48,0x20c90484,0,0x99250884,524,7172,0x422c06284,0x33a1060a5,0x81556b8,0x446111,0x21190a04f,2078,0x8946199,0x45e88c5,0xc0204,0x381ca0004cd04,0x1446040e86b,0x4a16c204,0x830238,0x62a09,0],9220)]
set_option maxRecDepth 16000 in
private theorem ok20 : rangeCases 20 (rows20.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=20) (by decide) mask_valid anchorProof rows20 (by decide +kernel)

private def divisors_ok0_ok1 := (rows0.map Prod.fst) ++ (rows1.map Prod.fst)
private theorem ok0_ok1 : rangeCases 20 divisors_ok0_ok1 :=
  range_append _ _ ok0 ok1

private def divisors_ok3_ok4 := (rows3.map Prod.fst) ++ (rows4.map Prod.fst)
private theorem ok3_ok4 : rangeCases 20 divisors_ok3_ok4 :=
  range_append _ _ ok3 ok4

private def divisors_ok2_ok4 := (rows2.map Prod.fst) ++ divisors_ok3_ok4
private theorem ok2_ok4 : rangeCases 20 divisors_ok2_ok4 :=
  range_append _ _ ok2 ok3_ok4

private def divisors_ok0_ok1_ok4 := divisors_ok0_ok1 ++ divisors_ok2_ok4
private theorem ok0_ok1_ok4 : rangeCases 20 divisors_ok0_ok1_ok4 :=
  range_append _ _ ok0_ok1 ok2_ok4

private def divisors_ok5_ok6 := (rows5.map Prod.fst) ++ (rows6.map Prod.fst)
private theorem ok5_ok6 : rangeCases 20 divisors_ok5_ok6 :=
  range_append _ _ ok5 ok6

private def divisors_ok8_ok9 := (rows8.map Prod.fst) ++ (rows9.map Prod.fst)
private theorem ok8_ok9 : rangeCases 20 divisors_ok8_ok9 :=
  range_append _ _ ok8 ok9

private def divisors_ok7_ok9 := (rows7.map Prod.fst) ++ divisors_ok8_ok9
private theorem ok7_ok9 : rangeCases 20 divisors_ok7_ok9 :=
  range_append _ _ ok7 ok8_ok9

private def divisors_ok5_ok6_ok9 := divisors_ok5_ok6 ++ divisors_ok7_ok9
private theorem ok5_ok6_ok9 : rangeCases 20 divisors_ok5_ok6_ok9 :=
  range_append _ _ ok5_ok6 ok7_ok9

private def divisors_ok0_ok1_ok4_ok9 := divisors_ok0_ok1_ok4 ++ divisors_ok5_ok6_ok9
private theorem ok0_ok1_ok4_ok9 : rangeCases 20 divisors_ok0_ok1_ok4_ok9 :=
  range_append _ _ ok0_ok1_ok4 ok5_ok6_ok9

private def divisors_ok10_ok11 := (rows10.map Prod.fst) ++ (rows11.map Prod.fst)
private theorem ok10_ok11 : rangeCases 20 divisors_ok10_ok11 :=
  range_append _ _ ok10 ok11

private def divisors_ok13_ok14 := (rows13.map Prod.fst) ++ (rows14.map Prod.fst)
private theorem ok13_ok14 : rangeCases 20 divisors_ok13_ok14 :=
  range_append _ _ ok13 ok14

private def divisors_ok12_ok14 := (rows12.map Prod.fst) ++ divisors_ok13_ok14
private theorem ok12_ok14 : rangeCases 20 divisors_ok12_ok14 :=
  range_append _ _ ok12 ok13_ok14

private def divisors_ok10_ok11_ok14 := divisors_ok10_ok11 ++ divisors_ok12_ok14
private theorem ok10_ok11_ok14 : rangeCases 20 divisors_ok10_ok11_ok14 :=
  range_append _ _ ok10_ok11 ok12_ok14

private def divisors_ok16_ok17 := (rows16.map Prod.fst) ++ (rows17.map Prod.fst)
private theorem ok16_ok17 : rangeCases 20 divisors_ok16_ok17 :=
  range_append _ _ ok16 ok17

private def divisors_ok15_ok17 := (rows15.map Prod.fst) ++ divisors_ok16_ok17
private theorem ok15_ok17 : rangeCases 20 divisors_ok15_ok17 :=
  range_append _ _ ok15 ok16_ok17

private def divisors_ok19_ok20 := (rows19.map Prod.fst) ++ (rows20.map Prod.fst)
private theorem ok19_ok20 : rangeCases 20 divisors_ok19_ok20 :=
  range_append _ _ ok19 ok20

private def divisors_ok18_ok20 := (rows18.map Prod.fst) ++ divisors_ok19_ok20
private theorem ok18_ok20 : rangeCases 20 divisors_ok18_ok20 :=
  range_append _ _ ok18 ok19_ok20

private def divisors_ok15_ok17_ok20 := divisors_ok15_ok17 ++ divisors_ok18_ok20
private theorem ok15_ok17_ok20 : rangeCases 20 divisors_ok15_ok17_ok20 :=
  range_append _ _ ok15_ok17 ok18_ok20

private def divisors_ok10_ok11_ok14_ok20 := divisors_ok10_ok11_ok14 ++ divisors_ok15_ok17_ok20
private theorem ok10_ok11_ok14_ok20 : rangeCases 20 divisors_ok10_ok11_ok14_ok20 :=
  range_append _ _ ok10_ok11_ok14 ok15_ok17_ok20

private def divisors_ok0_ok1_ok4_ok9_ok20 := divisors_ok0_ok1_ok4_ok9 ++ divisors_ok10_ok11_ok14_ok20
private theorem ok0_ok1_ok4_ok9_ok20 : rangeCases 20 divisors_ok0_ok1_ok4_ok9_ok20 :=
  range_append _ _ ok0_ok1_ok4_ok9 ok10_ok11_ok14_ok20

set_option maxRecDepth 16000 in
theorem indexed_20 : indexedBandData 20 124 := by
  have eq : divisors_ok0_ok1_ok4_ok9_ok20 = [210,330,390,510,570,690,870,930,1110,1230,1290,1410,462,546,714,798,966,1218,1302,858,1122,1254,1518,1914,1326,1482,1794,1938,2346,2622,770,910,1190,1330,1610,2030,2170,2590,2870,3010,3290,3710,4130,4270,4690,4970,5110,5530,5810,6230,6790,7070,7210,7490,7630,7910,8890,9170,1430,1870,2090,2530,3190,3410,4070,4510,4730,5170,5830,6490,6710,7370,7810,2210,2470,2990,3770,4030,4810,5330,5590,6110,6890,7670,7930,3230,3910,4930,5270,6290,6970,7310,7990,4370,5510,5890,7030,7790,8170,230,2002,2618,2926,3542,4466,4774,5698,3094,3458,4186,5278,5642,238,266,322,286,374,418,506,442,494,598,646,782] := by decide +kernel
  exact indexed_from (by decide) (by decide +kernel) (by decide +kernel) (fun h lo hi => PrimitiveRootSums.Cert20.cover_20 h lo hi) (eq ▸ ok0_ok1_ok4_ok9_ok20)
end PrimitiveRootSums.Witness.Cert20


namespace PrimitiveRootSums.Cert21

private def s := CoverTree.split
private def r := CoverTree.residual
private def j := CoverTree.prune

set_option maxRecDepth 64000 in
private def tree : CoverTree := (s 5 (s 7 (s 11 (s 13 (r 2310) (s 17 (r 2730) (s 19 (r 3570) (s 23 (r 3990) (s 29 (r 4830) (s 31 (r 6090) (s 37 (r 6510) (s 41 (r 7770) (s 43 (r 8610) (s 47 (r 9030) (s 53 (r 9870) (s 59 (r 11130) (s 61 (r 12390) (s 67 (r 12810) (s 71 (r 14070) (s 73 (r 14910) (s 79 (r 15330) (s 83 (r 16590) (s 89 (r 17430) (s 97 (r 18690) (s 101 (r 20370) (s 103 (r 21210) (s 107 (r 21630) (s 109 (r 22470) (s 113 (r 22890) (s 127 (r 23730) (s 131 (r 26670) (s 137 (r 27510) (s 139 (r 28770) (s 149 (r 29190) (s 151 (r 31290) (s 157 (r 31710) (s 163 (r 32970) (s 167 (r 34230) (s 173 (r 35070) (s 179 (r 36330) (s 181 (r 37590) (s 191 (r 38010) (s 193 (r 40110) (s 197 (r 40530) (s 199 (r 41370) (s 211 (r 41790) (s 223 (r 44310) (s 227 (r 46830) (s 229 (r 47670) (s 233 (r 48090) (s 239 (r 48930) (s 241 (r 50190) (s 251 (r 50610) (s 257 (r 52710) (s 263 (r 53970) (s 269 (r 55230) (s 271 (r 56490) (s 277 (r 56910) (s 281 (r 58170) (s 283 (r 59010) (s 293 (r 59430) (s 307 (r 61530) (s 311 (r 64470) (s 313 (r 65310) (s 317 (r 65730) (s 331 (r 66570) (s 337 (r 69510) (s 347 (r 70770) (s 349 (r 72870) (s 353 (r 73290) (s 359 (r 74130) (s 367 (r 75390) (s 373 (r 77070) (s 379 (r 78330) (s 383 (r 79590) (s 389 (r 80430) (s 397 (r 81690) (s 401 (r 83370) (s 409 (r 84210) (s 419 (r 85890) (s 421 (r 87990) (s 431 (r 88410) (s 433 (r 90510) (s 439 (r 90930) (s 443 (r 92190) (s 449 (r 93030) (s 457 (r 94290) (s 461 (r 95970) (s 463 (r 96810) (s 467 (r 97230) (s 479 (r 98070) (s 487 (r 100590) (s 491 (r 102270) (s 499 (r 103110) (s 503 (r 104790) (s 509 (r 105630) (s 521 (r 106890) (s 523 (r 109410) (s 541 (r 109830) (s 547 (r 113610) (s 557 (r 114870) (s 563 (r 116970) (s 569 (r 118230) (s 571 (r 119490) (s 577 (r 119910) (s 587 (r 121170) (s 593 (r 123270) (s 599 (r 124530) (s 601 (r 125790) (s 607 (r 126210) (s 613 (r 127470) (s 617 (r 128730) (s 619 (r 129570) (s 631 (r 129990) (s 641 (r 132510) (s 643 (r 134610) (s 647 (r 135030) (s 653 (r 135870) (s 659 (r 137130) (s 661 (r 138390) (s 673 (r 138810) (s 677 (r 141330) (s 683 (r 142170) (s 691 (r 143430) (s 701 (r 145110) (s 709 (r 147210) (s 719 (r 148890) (s 727 (r 150990) (s 733 (r 152670) (s 739 (r 153930) (s 743 (r 155190) (s 751 (r 156030) (s 757 (r 157710) (s 761 (r 158970) (s 769 (r 159810) (s 773 (r 161490) (s 787 (r 162330) (s 797 (r 165270) (s 809 (r 167370) (s 811 (r 169890) (s 821 (r 170310) (s 823 (r 172410) (s 827 (r 172830) (s 829 (r 173670) (s 839 (r 174090) (s 853 (r 176190) (s 857 (r 179130) (s 859 (r 179970) (s 863 (r 180390) (s 877 (r 181230) (s 881 (r 184170) (s 883 (r 185010) (s 887 (r 185430) (s 907 (r 186270) (s 911 (r 190470) (s 919 (r 191310) (s 929 (r 192990) (s 937 (r 195090) (s 941 (r 196770) (s 947 (r 197610) (s 953 (r 198870) (s 967 (r 200130) (s 971 (r 203070) (s 977 (r 203910) (s 983 (r 205170) (s 991 (r 206430) (s 997 (r 208110) (s 1009 (r 209370) (r 210))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (s 13 (s 17 (r 4290) (s 19 (r 5610) (s 23 (r 6270) (s 29 (r 7590) (s 31 (r 9570) (s 37 (r 10230) (s 41 (r 12210) (s 43 (r 13530) (s 47 (r 14190) (s 53 (r 15510) (s 59 (r 17490) (s 61 (r 19470) (s 67 (r 20130) (s 71 (r 22110) (s 73 (r 23430) (s 79 (r 24090) (s 83 (r 26070) (s 89 (r 27390) (s 97 (r 29370) (s 101 (r 32010) (s 103 (r 33330) (s 107 (r 33990) (s 109 (r 35310) (s 113 (r 35970) (s 127 (r 37290) (s 131 (r 41910) (s 137 (r 43230) (s 139 (r 45210) (s 149 (r 45870) (s 151 (r 49170) (s 157 (r 49830) (s 163 (r 51810) (s 167 (r 53790) (s 173 (r 55110) (s 179 (r 57090) (s 181 (r 59070) (s 191 (r 59730) (s 193 (r 63030) (s 197 (r 63690) (s 199 (r 65010) (s 211 (r 65670) (s 223 (r 69630) (s 227 (r 73590) (s 229 (r 74910) (s 233 (r 75570) (s 239 (r 76890) (s 241 (r 78870) (s 251 (r 79530) (s 257 (r 82830) (s 263 (r 84810) (s 269 (r 86790) (s 271 (r 88770) (s 277 (r 89430) (s 281 (r 91410) (s 283 (r 92730) (s 293 (r 93390) (s 307 (r 96690) (s 311 (r 101310) (s 313 (r 102630) (s 317 (r 103290) (s 331 (r 104610) (s 337 (r 109230) (s 347 (r 111210) (s 349 (r 114510) (s 353 (r 115170) (s 359 (r 116490) (s 367 (r 118470) (s 373 (r 121110) (s 379 (r 123090) (s 383 (r 125070) (s 389 (r 126390) (s 397 (r 128370) (s 401 (r 131010) (s 409 (r 132330) (s 419 (r 134970) (s 421 (r 138270) (s 431 (r 138930) (s 433 (r 142230) (s 439 (r 142890) (s 443 (r 144870) (s 449 (r 146190) (s 457 (r 148170) (s 461 (r 150810) (s 463 (r 152130) (s 467 (r 152790) (s 479 (r 154110) (s 487 (r 158070) (s 491 (r 160710) (s 499 (r 162030) (s 503 (r 164670) (s 509 (r 165990) (s 521 (r 167970) (s 523 (r 171930) (s 541 (r 172590) (s 547 (r 178530) (s 557 (r 180510) (s 563 (r 183810) (s 569 (r 185790) (s 571 (r 187770) (s 577 (r 188430) (s 587 (r 190410) (s 593 (r 193710) (s 599 (r 195690) (s 601 (r 197670) (s 607 (r 198330) (s 613 (r 200310) (s 617 (r 202290) (s 619 (r 203610) (s 631 (r 204270) (s 641 (r 208230) (s 643 (r 211530) (s 647 (r 212190) (s 653 (r 213510) (s 659 (r 215490) (s 661 (r 217470) (s 673 (r 218130) (s 677 (r 222090) (s 683 (r 223410) (s 691 (r 225390) (s 701 (r 228030) (s 709 (r 231330) (s 719 (r 233970) (s 727 (r 237270) (s 733 (r 239910) (s 739 (r 241890) (s 743 (r 243870) (s 751 (r 245190) (s 757 (r 247830) (s 761 (r 249810) (s 769 (r 251130) (s 773 (r 253770) (s 787 (r 255090) (s 797 (r 259710) (s 809 (r 263010) (s 811 (r 266970) (s 821 (r 267630) (s 823 (r 270930) (s 827 (r 271590) (s 829 (r 272910) (s 839 (r 273570) (s 853 (r 276870) (s 857 (r 281490) (s 859 (r 282810) (s 863 (r 283470) (s 877 (r 284790) (s 881 (r 289410) (s 883 (r 290730) (s 887 (r 291390) (s 907 (r 292710) (s 911 (r 299310) (s 919 (r 300630) (s 929 (r 303270) (s 937 (r 306570) (s 941 (r 309210) (s 947 (r 310530) (s 953 (r 312510) (s 967 (r 314490) (s 971 (r 319110) (s 977 (r 320430) (s 983 (r 322410) (s 991 (r 324390) (s 997 (r 327030) (s 1009 (r 329010) (r 330)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (s 17 (s 19 (r 6630) (s 23 (r 7410) (s 29 (r 8970) (s 31 (r 11310) (s 37 (r 12090) (s 41 (r 14430) (s 43 (r 15990) (s 47 (r 16770) (s 53 (r 18330) (s 59 (r 20670) (s 61 (r 23010) (s 67 (r 23790) (s 71 (r 26130) (s 73 (r 27690) (s 79 (r 28470) (s 83 (r 30810) (s 89 (r 32370) (s 97 (r 34710) (s 101 (r 37830) (s 103 (r 39390) (s 107 (r 40170) (s 109 (r 41730) (s 113 (r 42510) (s 127 (r 44070) (s 131 (r 49530) (s 137 (r 51090) (s 139 (r 53430) (s 149 (r 54210) (s 151 (r 58110) (s 157 (r 58890) (s 163 (r 61230) (s 167 (r 63570) (s 173 (r 65130) (s 179 (r 67470) (s 181 (r 69810) (s 191 (r 70590) (s 193 (r 74490) (s 197 (r 75270) (s 199 (r 76830) (s 211 (r 77610) (s 223 (r 82290) (s 227 (r 86970) (s 229 (r 88530) (s 233 (r 89310) (s 239 (r 90870) (s 241 (r 93210) (s 251 (r 93990) (s 257 (r 97890) (s 263 (r 100230) (s 269 (r 102570) (s 271 (r 104910) (s 277 (r 105690) (s 281 (r 108030) (s 283 (r 109590) (s 293 (r 110370) (s 307 (r 114270) (s 311 (r 119730) (s 313 (r 121290) (s 317 (r 122070) (s 331 (r 123630) (s 337 (r 129090) (s 347 (r 131430) (s 349 (r 135330) (s 353 (r 136110) (s 359 (r 137670) (s 367 (r 140010) (s 373 (r 143130) (s 379 (r 145470) (s 383 (r 147810) (s 389 (r 149370) (s 397 (r 151710) (s 401 (r 154830) (s 409 (r 156390) (s 419 (r 159510) (s 421 (r 163410) (s 431 (r 164190) (s 433 (r 168090) (s 439 (r 168870) (s 443 (r 171210) (s 449 (r 172770) (s 457 (r 175110) (s 461 (r 178230) (s 463 (r 179790) (s 467 (r 180570) (s 479 (r 182130) (s 487 (r 186810) (s 491 (r 189930) (s 499 (r 191490) (s 503 (r 194610) (s 509 (r 196170) (s 521 (r 198510) (s 523 (r 203190) (s 541 (r 203970) (s 547 (r 210990) (s 557 (r 213330) (s 563 (r 217230) (s 569 (r 219570) (s 571 (r 221910) (s 577 (r 222690) (s 587 (r 225030) (s 593 (r 228930) (s 599 (r 231270) (s 601 (r 233610) (s 607 (r 234390) (s 613 (r 236730) (s 617 (r 239070) (s 619 (r 240630) (s 631 (r 241410) (s 641 (r 246090) (s 643 (r 249990) (s 647 (r 250770) (s 653 (r 252330) (s 659 (r 254670) (s 661 (r 257010) (s 673 (r 257790) (s 677 (r 262470) (s 683 (r 264030) (s 691 (r 266370) (s 701 (r 269490) (s 709 (r 273390) (s 719 (r 276510) (s 727 (r 280410) (s 733 (r 283530) (s 739 (r 285870) (s 743 (r 288210) (s 751 (r 289770) (s 757 (r 292890) (s 761 (r 295230) (s 769 (r 296790) (s 773 (r 299910) (s 787 (r 301470) (s 797 (r 306930) (s 809 (r 310830) (s 811 (r 315510) (s 821 (r 316290) (s 823 (r 320190) (s 827 (r 320970) (s 829 (r 322530) (s 839 (r 323310) (s 853 (r 327210) (s 857 (r 332670) (s 859 (r 334230) (s 863 (r 335010) (s 877 (r 336570) (s 881 (r 342030) (s 883 (r 343590) (s 887 (r 344370) (s 907 (r 345930) (s 911 (r 353730) (s 919 (r 355290) (s 929 (r 358410) (s 937 (r 362310) (s 941 (r 365430) (s 947 (r 366990) (s 953 (r 369330) (s 967 (r 371670) (s 971 (r 377130) (s 977 (r 378690) (s 983 (r 381030) (s 991 (r 383370) (s 997 (r 386490) (s 1009 (r 388830) (r 390))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (s 19 (r 510) (s 23 (r 570) (s 29 (r 690) (s 31 (r 870) (s 37 (r 930) (s 41 (r 1110) (s 43 (r 1230) (s 47 (r 1290) (j [53,59] [3,5])))))))))))) (s 11 (s 13 (r 462) (s 17 (r 546) (s 19 (r 714) (s 23 (r 798) (s 29 (r 966) (s 31 (r 1218) (s 37 (r 1302) (j [41,43,47] [3,7])))))))) (s 13 (s 17 (r 858) (s 19 (r 1122) (s 23 (r 1254) (s 29 (r 1518) (s 31 (r 1914) (s 37 (r 2046) (j [41,43] [3,11]))))))) (s 17 (s 19 (r 1326) (s 23 (r 1482) (s 29 (r 1794) (s 31 (r 2262) (s 37 (r 2418) (j [41,43] [3,13])))))) (s 19 (s 23 (r 1938) (s 29 (r 2346) (s 31 (r 2958) (j [37,41] [3,17])))) (s 23 (s 29 (r 2622) (s 31 (r 3306) (j [37,41] [3]))) (j [29,31,37] [3]))))))) (s 7 (s 11 (s 13 (r 770) (s 17 (r 910) (s 19 (r 1190) (s 23 (r 1330) (s 29 (r 1610) (s 31 (r 2030) (s 37 (r 2170) (s 41 (r 2590) (s 43 (r 2870) (s 47 (r 3010) (j [53,59] [5,7]))))))))))) (s 13 (s 17 (r 1430) (s 19 (r 1870) (s 23 (r 2090) (s 29 (r 2530) (s 31 (r 3190) (s 37 (r 3410) (j [41,43] [5,11]))))))) (s 17 (s 19 (r 2210) (s 23 (r 2470) (s 29 (r 2990) (s 31 (r 3770) (s 37 (r 4030) (j [41,43] [5,13])))))) (s 19 (s 23 (r 3230) (s 29 (r 3910) (s 31 (r 4930) (s 37 (r 5270) (j [41,43] [5,17]))))) (s 23 (s 29 (r 4370) (s 31 (r 5510) (s 37 (r 5890) (j [41,43] [5,19])))) (s 29 (s 31 (r 6670) (j [37,41] [5])) (j [31,37,41] [5]))))))) (s 11 (s 13 (s 17 (r 2002) (s 19 (r 2618) (s 23 (r 2926) (s 29 (r 3542) (j [31,37] [7,11]))))) (s 17 (s 19 (r 3094) (s 23 (r 3458) (s 29 (r 4186) (j [31,37] [7,13])))) (s 19 (s 23 (r 4522) (s 29 (r 5474) (j [31,37] [7,17]))) (s 23 (s 29 (r 6118) (j [31,37] [7,19])) (j [29,31,37] [7,23]))))) (s 13 (s 17 (s 19 (r 4862) (s 23 (r 5434) (s 29 (r 6578) (j [31,37] [11,13])))) (s 19 (s 23 (r 7106) (j [29,31] [11,17])) (j [23,29,31] [11,19]))) (s 17 (s 19 (r 442) (j [23,29,31] [13,19])) (j [19,23,29,31] [17,19]))))))

set_option maxRecDepth 64000 in
private theorem checked : tree.checked 21 1449 3 {2} = true := by decide +kernel

set_option maxRecDepth 64000 in
theorem cover_21 {N : ℕ} (even : 2 ∣ N) (lo : 2^21 ≤ N) (hi : N < 2^(21+1)) :
    sieveWins N ∨ ∃ d ∈ ([2310,2730,3570,3990,4830,6090,6510,7770,8610,9030,9870,11130,12390,12810,14070,14910,15330,16590,17430,18690,20370,21210,21630,22470,22890,23730,26670,27510,28770,29190,31290,31710,32970,34230,35070,36330,37590,38010,40110,40530,41370,41790,44310,46830,47670,48090,48930,50190,50610,52710,53970,55230,56490,56910,58170,59010,59430,61530,64470,65310,65730,66570,69510,70770,72870,73290,74130,75390,77070,78330,79590,80430,81690,83370,84210,85890,87990,88410,90510,90930,92190,93030,94290,95970,96810,97230,98070,100590,102270,103110,104790,105630,106890,109410,109830,113610,114870,116970,118230,119490,119910,121170,123270,124530,125790,126210,127470,128730,129570,129990,132510,134610,135030,135870,137130,138390,138810,141330,142170,143430,145110,147210,148890,150990,152670,153930,155190,156030,157710,158970,159810,161490,162330,165270,167370,169890,170310,172410,172830,173670,174090,176190,179130,179970,180390,181230,184170,185010,185430,186270,190470,191310,192990,195090,196770,197610,198870,200130,203070,203910,205170,206430,208110,209370,210,4290,5610,6270,7590,9570,10230,12210,13530,14190,15510,17490,19470,20130,22110,23430,24090,26070,27390,29370,32010,33330,33990,35310,35970,37290,41910,43230,45210,45870,49170,49830,51810,53790,55110,57090,59070,59730,63030,63690,65010,65670,69630,73590,74910,75570,76890,78870,79530,82830,84810,86790,88770,89430,91410,92730,93390,96690,101310,102630,103290,104610,109230,111210,114510,115170,116490,118470,121110,123090,125070,126390,128370,131010,132330,134970,138270,138930,142230,142890,144870,146190,148170,150810,152130,152790,154110,158070,160710,162030,164670,165990,167970,171930,172590,178530,180510,183810,185790,187770,188430,190410,193710,195690,197670,198330,200310,202290,203610,204270,208230,211530,212190,213510,215490,217470,218130,222090,223410,225390,228030,231330,233970,237270,239910,241890,243870,245190,247830,249810,251130,253770,255090,259710,263010,266970,267630,270930,271590,272910,273570,276870,281490,282810,283470,284790,289410,290730,291390,292710,299310,300630,303270,306570,309210,310530,312510,314490,319110,320430,322410,324390,327030,329010,330,6630,7410,8970,11310,12090,14430,15990,16770,18330,20670,23010,23790,26130,27690,28470,30810,32370,34710,37830,39390,40170,41730,42510,44070,49530,51090,53430,54210,58110,58890,61230,63570,65130,67470,69810,70590,74490,75270,76830,77610,82290,86970,88530,89310,90870,93210,93990,97890,100230,102570,104910,105690,108030,109590,110370,114270,119730,121290,122070,123630,129090,131430,135330,136110,137670,140010,143130,145470,147810,149370,151710,154830,156390,159510,163410,164190,168090,168870,171210,172770,175110,178230,179790,180570,182130,186810,189930,191490,194610,196170,198510,203190,203970,210990,213330,217230,219570,221910,222690,225030,228930,231270,233610,234390,236730,239070,240630,241410,246090,249990,250770,252330,254670,257010,257790,262470,264030,266370,269490,273390,276510,280410,283530,285870,288210,289770,292890,295230,296790,299910,301470,306930,310830,315510,316290,320190,320970,322530,323310,327210,332670,334230,335010,336570,342030,343590,344370,345930,353730,355290,358410,362310,365430,366990,369330,371670,377130,378690,381030,383370,386490,388830,390,510,570,690,870,930,1110,1230,1290,462,546,714,798,966,1218,1302,858,1122,1254,1518,1914,2046,1326,1482,1794,2262,2418,1938,2346,2958,2622,3306,770,910,1190,1330,1610,2030,2170,2590,2870,3010,1430,1870,2090,2530,3190,3410,2210,2470,2990,3770,4030,3230,3910,4930,5270,4370,5510,5890,6670,2002,2618,2926,3542,3094,3458,4186,4522,5474,6118,4862,5434,6578,7106,442] : List ℕ), d ∣ N := by
  have result := CoverTree.band_sound tree even lo hi checked
  have eq : tree.leaves = [2310,2730,3570,3990,4830,6090,6510,7770,8610,9030,9870,11130,12390,12810,14070,14910,15330,16590,17430,18690,20370,21210,21630,22470,22890,23730,26670,27510,28770,29190,31290,31710,32970,34230,35070,36330,37590,38010,40110,40530,41370,41790,44310,46830,47670,48090,48930,50190,50610,52710,53970,55230,56490,56910,58170,59010,59430,61530,64470,65310,65730,66570,69510,70770,72870,73290,74130,75390,77070,78330,79590,80430,81690,83370,84210,85890,87990,88410,90510,90930,92190,93030,94290,95970,96810,97230,98070,100590,102270,103110,104790,105630,106890,109410,109830,113610,114870,116970,118230,119490,119910,121170,123270,124530,125790,126210,127470,128730,129570,129990,132510,134610,135030,135870,137130,138390,138810,141330,142170,143430,145110,147210,148890,150990,152670,153930,155190,156030,157710,158970,159810,161490,162330,165270,167370,169890,170310,172410,172830,173670,174090,176190,179130,179970,180390,181230,184170,185010,185430,186270,190470,191310,192990,195090,196770,197610,198870,200130,203070,203910,205170,206430,208110,209370,210,4290,5610,6270,7590,9570,10230,12210,13530,14190,15510,17490,19470,20130,22110,23430,24090,26070,27390,29370,32010,33330,33990,35310,35970,37290,41910,43230,45210,45870,49170,49830,51810,53790,55110,57090,59070,59730,63030,63690,65010,65670,69630,73590,74910,75570,76890,78870,79530,82830,84810,86790,88770,89430,91410,92730,93390,96690,101310,102630,103290,104610,109230,111210,114510,115170,116490,118470,121110,123090,125070,126390,128370,131010,132330,134970,138270,138930,142230,142890,144870,146190,148170,150810,152130,152790,154110,158070,160710,162030,164670,165990,167970,171930,172590,178530,180510,183810,185790,187770,188430,190410,193710,195690,197670,198330,200310,202290,203610,204270,208230,211530,212190,213510,215490,217470,218130,222090,223410,225390,228030,231330,233970,237270,239910,241890,243870,245190,247830,249810,251130,253770,255090,259710,263010,266970,267630,270930,271590,272910,273570,276870,281490,282810,283470,284790,289410,290730,291390,292710,299310,300630,303270,306570,309210,310530,312510,314490,319110,320430,322410,324390,327030,329010,330,6630,7410,8970,11310,12090,14430,15990,16770,18330,20670,23010,23790,26130,27690,28470,30810,32370,34710,37830,39390,40170,41730,42510,44070,49530,51090,53430,54210,58110,58890,61230,63570,65130,67470,69810,70590,74490,75270,76830,77610,82290,86970,88530,89310,90870,93210,93990,97890,100230,102570,104910,105690,108030,109590,110370,114270,119730,121290,122070,123630,129090,131430,135330,136110,137670,140010,143130,145470,147810,149370,151710,154830,156390,159510,163410,164190,168090,168870,171210,172770,175110,178230,179790,180570,182130,186810,189930,191490,194610,196170,198510,203190,203970,210990,213330,217230,219570,221910,222690,225030,228930,231270,233610,234390,236730,239070,240630,241410,246090,249990,250770,252330,254670,257010,257790,262470,264030,266370,269490,273390,276510,280410,283530,285870,288210,289770,292890,295230,296790,299910,301470,306930,310830,315510,316290,320190,320970,322530,323310,327210,332670,334230,335010,336570,342030,343590,344370,345930,353730,355290,358410,362310,365430,366990,369330,371670,377130,378690,381030,383370,386490,388830,390,510,570,690,870,930,1110,1230,1290,462,546,714,798,966,1218,1302,858,1122,1254,1518,1914,2046,1326,1482,1794,2262,2418,1938,2346,2958,2622,3306,770,910,1190,1330,1610,2030,2170,2590,2870,3010,1430,1870,2090,2530,3190,3410,2210,2470,2990,3770,4030,3230,3910,4930,5270,4370,5510,5890,6670,2002,2618,2926,3542,3094,3458,4186,4522,5474,6118,4862,5434,6578,7106,442] := by decide +kernel
  rwa [eq] at result

end PrimitiveRootSums.Cert21

namespace PrimitiveRootSums.Witness.Cert21

private def mask : ℕ := 0xb7d179681be0a7a10ce608f14cffea50afd39a59245bffbdf693d70b90e9f5290e3f3207dfbb1a846ae30dd5a0d15624eb7bbf2afbd475edd69edb0e5ddc2aeb5527f60251e309b8ca6954052ecebde40c7f814e7a8e177184db0f824bcfa569b61e9feb556ac85cb3f9603d84d4027d5e50e4d87eea836597d939d5a417eb50cd1f89b1edad20531561e05ee10dfbd68f9888c7ec39e79b3ad7114ce5331fa90a6f89ab8848a2d994923d086ba0b993c32
set_option maxRecDepth 64000 in
private theorem mask_valid : mask ∣ Nat.factorial 1021 := by decide +kernel

private def anchorrows0 : List ProgressionRecord := [(210,[0xe3a5436eb9,0x1d91489b1307700028d84e03d42de9,0xdc89c27904159c5,0x2803e0004e10717320004bd609,0x9921c4e2a09,0x9fe0b8477aa1c4000b32,0x3ca82594848239e5,0xaa27c000b56232fd6c48c9,0x5117053b2325948d01589c07c55,0x1951d0e7,0x7953688c27969,0x22ae3952a230fe0005b33d5,0x2603f1b200048b0b04f8d423a35,0x3d016230bf6e42411c4417d04ad9,0x8d2000455289,0x5e1ece4800113c0004190b03d919,0x22ad991e86b,0x14a800164d155749d9,0x4c90d05b,0x138877aa7e4fca85,0x1a66cc8151188b1084f,0xa851fd91d22508e7256487c2dde50c05b,0x1780f0002bb8582bc000a161787f1986b1481b,0x16480011a43806ef55928c92282b,0x1484f3b3a64e2904679ad,0xb268c800128c1d08e3b1cefd464f95,0x38a4b504888399ac678b5,0xf91f887,0x4cf0843dec90002ae944ee91d83b,0x3813d368711801b,0x5002c6607d048943bbf5,0xe27143816c6a1dd5cdc5,0xb1265704fd5,0x2fcdad,0x27ca09,0x1186b0d04b10863192000443209,0xab55c89843e89,0x3d91801f0f063132715ccc2d,0x189fd22b03ea2464cc91380f1187f,0x6992309f,0x1a096b64000aae1104b108471106b,0x7c2d80013acc1704cad0d04b,0x7817fb2dad7e2ce782d71,0x19c89c3189423e69,0xbaa8ab0a7828d02d8b805d95,0x3c07e2944c22f4cfd91389b,0x22aa146ce09,0x7240009620e06350aae582e09,0x9880010243e46006c6002dda92d,0x1480b463155f6fc9,0x795d48b91a88f,0x1ca4000c1a17037170871388f232a268cb29,0x36d1d21709755542c55,0x1285bb327144421df6ab1,0xaa20c0470e2000449069,0x542e13db6c15,0x19cec9270f71400b1c0cf,0xb93b23652c8991785b,0x180b300021fafcd711a03f,0x17a4660cc3c11c648702f8702fe85,0x4cd1e5fb2ce48af05,0x28a964a851e00f0f847,0x9d22210e3003e0006234a5,0xa7449150f047,0x44a824000aca,0x843d8bc1588c39b050002d388c8c805969,0x9655ce890e04b,0x1fa88835a091408f,0x1a8870d04bcda000607305118471480f,0x3cbab4000bb6,0x3d91981b1b21a4328a42d88c2f835,0x2d245496a0917087,0x6591d00b1e2364e48b9,0x4602c2c11fb2835,0x2f385c2ad1892d0f87b09047,0x34cb256da2c0bf1c664c19,0x1602f1609f,0xa26ec868259890f063,0x22a300165319e7149a88c058b5,0x27e83c17c6e30c000a2e,0x11556c8715923e01f264000b961c86b,0x9405995b12ab5648b9,0x20900030f85807c0008361184b,0xf900022aacaa09,0x13073413264841fc00089e2401f1c89f1b863,0x6a23e0a80013fc00048b1d9,0x238a0932a794820acec8742fa89,0x8f2220eeca414d25,0x2508efe6bc8c9118731104f,0x28884c02c7a26c4c21c6ca39,0x1128dc47d99,153,0x1288f562267728c9,0x52f23113087,0xb321104f,0x1803f4136b4561cefceb51087b1485b,0x104d8909047,0xf06b1607741200063d67914077,0x6721c0bf464000b561405f0c05b,0xf64501cc6002cc48c9,0x3243813ce289c23dad0002e48000946,0x192800109c1d0b62c03e0a4441ad82c55,0x4413c700ed64e09,0x420662e4000a16,0x290b84744a0005d17b1,0x4cf0f1118732901f1084b0e873,0x2c98000a52a324640008fe,0x823dc3816cf2a59,0x30500020383c18c6a02c98d19,0x1a142a017a243416d44a09,0xe06b138731f0bf6520005775b5,0x31200049d3f9000240ad6c29,0x40f07c238c9,0x2e11cca95c5d9891a83b000204a74b6d,0xc22218330da00055d5892c95b,0x84a57239056b243c1cc000a06,0x1734678a92d,0x5929643e13e7c8dc2f92d,0x8aa1c0d60004452b1,0x41538b4644612c368f0618e9,0x274db5572056c480013ac00042d209,0x1e146817f049e91584f1787f,0x2e08e0004490f847ab9,0x1191927245223ecc919,0x1b27944e11c968883b9c9,0x290002ab85c1acb4858258cc1d935,0x23276400087e1087300026a91c9890e063,0x68258d0238711b897,0x582389439c71,0x4e16dcc9c51b88b1f8b3,0x1401fc122611e270163d07e32166824000c5e,0xec8e843d190f05f0d04b,0x232370977c67c928438ac559c5,0x45d209158471588f1405f,0x164f65,0x38bf952ca25,0x1197e200050908c27c291c03b,0x266b648a00786d,0x210960005d5209,0x52ba6564bd5,0xca43817d0480017cc1f08e0006173d9,0xc007bedeca9643c11d1ca09,0xfe48c8e019b991805b,0x719323603e764000a2a,0x640ac6c06efc8702daad,0x323b8287027bd5,0x20c8662ece28c03f8e91e0a7,0x8ca230c62903e8c77692d,0xec4561cc000d8a0003068ec868259d9,0x5ce85ae24648ca09,0xe8737b20005655551305b,0x30017466c48982db05,0x7817c5e0ddbce69,0xcc27800113da240008aa,0x5a4e4874238c90e85f,0x1e4d991d8cf192a24649e5,0xb648c2bc000dbe21073,0x1b31544c8602d8a5,0x20cb292d2714441deb6dad0c047,0x648001384210e76b704a31,0x1a87700028baec8a40f9d9,0x1895128245c2ae3cbed,0x5db4551588f,0x46525a2811efc438cc9,0xf2ba9,0x1d96fc8fc3b869,0x1803f38b76582a09,0x216bed3124556c8b03bd19,0x1b400084e128630f063,0x210c63d137824721ac000bce,0x4e13c8cf651104f46200065b519,0x119392714000a22,0x59246504bf511873140731982f,0x589832794000caa,0x36c8388c9eca0004a3071,0x9eab240008c61b8c3,0x2d2ac4000a5e,0x23f800081e00020483818c2411e4c829,0x2a0960007091191580f,0xe232564dc5,0xe4800187c0a5429c9,0xe2888438c019e09,0x16d5b68001ae41b40aa09,0x4e03c5e13d1cc550002409428843d969,0x12a68c8c01b878239c91d8cb,0x5191408b1280b85a6241a9d91701f,0x8c3f8001114624000ca6,0x11288c35a31,0xecfd91800b00034ebb28b025a09,0x3416c6803c000a520e863,0x173db246022c749c9,0x1ad1f8f30002c780008921987f,0x16262a8e86b835,0x28c8d9412a24700ff0abb516063,0x3dcdc511073,0x742380016b4000503119,0x1508f4ea4b4600cc000b261187b,0x11547480012c4210be00063d1e5,0x1048c9392624721cee28983fb85,0x4e02d1cbb518033bd31540009d61801f,0x1d98aa7e4000a4e,0xc1346632915,0x209f2a9b674ac9,0x2ec80013542e44c23ec4a09,0x1b2210c6391562a14682502a09,0x164ac91922f03e0006bb029,0x7496909047,0x512ca4148bc07835,0x294000d42852327568bc3ff65,0x2301679502cb5,0x5823c6003c381aebc86d,0xe0698001844325048843b935,0xc817d71b8b2b43c18c0008320f84f,0x41b08c458582587439871,0x342d1900026685221ce4a09,0x119412a24441ac388291087b,0x13d4000cfe7da3b05e824000d46,0x56d462e64000e9e,0x2093531547ccad,0x230162c03efb62aa59,0xe2cad0e22909f5e4ec8c9,0x7f20006d365960a0005fb3f5,0x5b51b200044f455,0xecbb1933c543c17d648c9,0xff37c4000c92,0x8c8982d8dc0fc15,0x57160aab400098e,0x15893c691284b,0x1300b251071107f,0x4c25c602bd048d01fc69de21208e464000c5e,0x48b0943da757b20007375e5,0x48239d90002ea84a1dd5cbf5,0x1a9542fd9,0x2aa8a44b88c2f8c03bfb1,0x280eef56f2800109c4662afe50f85f,0x3a0e60005f30d80d80011a40004c12c91604f,0x1a0c00056558938a714f49c5,0x144d198620004073d5,0x7945802ce4a09,0x16fc0004fd0a00f9207f915,0xfc1987027f1538b8243e11c000d9a,0xa2e7e35b60a865,0x339108773920004094c9,0xf5a724441cc6607ef2d89,0x1c0470f0471b232504ef913873,0x11a4000c8e110730e04f1187f,0x342e894b237036c14000b4e,0x3049d90003aa96c9c919863,0x23c92d,0x130971486b3b2290e60a4000c56,0x3f289425fd9,0x5921808e2612fb945cb051e03f,0xa27dcbd9,0x1ec800160427136b64721cef28b017dad,0x455173f54421ec00085a,0x11a44e1cc0009021087b,0x7607edc800176c7e48c9d9,0xa407bd93128243e1ec000d8a,0xa8058bc5d91900031184c89845a95,0x267852835e5a82400093a1481f,0x34aab955a0006fb0f06189447871,0xf3a298378aaf55649c5,0x3e0ee1e0c60006412d91981b,2342,0xef21b87b65200050b419,0x3c9aaab244618c000b961803b1784b,0x12453f891936d632f89,0xf29c9,0x2cca5964a1c0960a4000dfa,0x648983f848238f9,0xfb43c1ccb4fed,0x29487490c73ef9,0x18243a18c000962,0x7921b50492d,0x12d7aab26ca8a8358f0178c90e847,0x23938ab24000cf2,0xe04f1e81f,0x3b08000832f93a56e2f15,0xb8a1b4e4ad90f87b,0x1048710002d583a1cc64a75,0x194c551587b3ca1d0b600058f2d9,0x7156cab9193264389c9,0x964000d5a8532d4581fc5226f3c8c9,0xb9e350af31245464d89,0x16cc7944412c000db2462ae41aa59,0x1574b24600ec3e1dcb626c000b92,0x260160005ad789,0x1300b2c05b3ca367ecab1,0xc0471405f,47179,0x6a44c03c6a0fc000ba27da794000d72,0x6500022a800089e0002668000e1211863,0x441dc000952c136249afd5,0x1c82f06a8d4720ec3a11c5221c000e4e,0xce464b850c04f238b30b04f,0x826da89c2d835,0x1f9e6ae1504899,0x5b26255ca75,0x14645223decac91286b,0x118bd91184b1f83b132054648c039a59,0x5823a391380b,0x4070c93b20004275b91781f,0x1e8d35921c56481515047,0xd900024586e0cc000f16,0xdd2a160a9c9,0xf85b00028a8f2a09,0x204a8c8f0719891400b,0x9a8151106b1f863,0x611071e2a260b6000443189,0x1568602d8f065a09278ff,0x1d91b2a2544f651489b1803b,0xb322d5648f9],0)]
set_option maxRecDepth 16000 in
private theorem anchorok0 : rangeCases 21 (anchorrows0.map Prod.fst) :=
  records_sound (r:=16) (i:=21) (by decide) mask_valid anchorrows0 (by decide +kernel)

private def anchorrows1 : List ProgressionRecord := [(330,[0x3056da3c07f654601ddc4815,0x3851800f0f84757200056510415829,0x46d5ea230f68250a915,0x202b05,0xf0637ea814600cd82fed,0x209160af,0x1389b85a05412969,0x34076160ae260172a54af29,0xf242411c000916,0x581ee64e39,0x30a92d0002038649c9,0x7891489b1602f000260a42fa9,0x180b7156da9a9,0x1600f5923a43016cb4c05,0x1d09f5e48a0ae169c51602f31200050b025,0x1902b352a940008d2,0x6b54128240009461a037,0xd92624e2a15,0x592300367143e11f64919,0x7e94ea260ee0005933051602f,0x38a8250afd504a3c5c28b5,0x5d2f24e2de90b857,0x2e15c5622d02db9,0x1e0c61e0c78e5569d9,0x8243a13c682fc6cc05,0x541fc3e1ec602ec000812,0x1e9f12724eca251104b0d04b,0x3416c782ac7027d82a39,0x6ca6d04a1a400085a,0x5723a42612c6c30d56b99,0x8827ba91f22b09682634a0911057,0x16ccb250a919,0x4c70c9,0x4e25c8a80015751c4748e04bf29,0xa24788001545fa4349890e06b,0x4122b08e2509f9a400089e,0xda1c46e0be24b39,0x37280017cc00043f0a5,0x782b894258ac2d89c4bbb1,0x4551d2000595285,0x19a434ce9,0x2b056ba4461ce649c9,0x3c979226504825,0x5db0742dae900027eb36a3516077,0x349893ca00052f205,0x3933d4000b9e,0xc221581f1d00b,0x4c99924b4c4ac91180b,0x3207e4b5128782b8b04fa85,0x78ae911873,0x20900030686e30c3c18c3016c8aa05,521,0x4640009aa3d200041b731,0x512370c671544c49,0x104159151105782b5b40008c613073,0x1c50d04b2c0d7,0x2ab800088a3b209582ead,0xa32324000c461600f1e89b,0x1cc4e2a45,0xce4c4ac91809b1b03f,0x124c3e06fad582800133c0a4000b32,0x7143c18d0ae791384f1803f,0x3721508e220ae00065b6c90b857,0x2b938a6b4501ffc4829,0x39a8702786d,0x195d0ae243c15c14c49,0xae3ec6248c057fe9,0x1014b4b7911873,0x6a02ce290c2d888399c5,0x7160ca091186b,0x4bd0cc1786027c29218b3,0x36d1480f3d2454000962,0x21833dcb3a42e13c0008aa,0x22a8c05fa890002668dc919,0x782b800101c2f156370be0005a7029,0xf0618c91800f0e06b,0x6d992ae42c15d04b39,0x94318d9,0x230be260be1508f467ea9c5,0xe86340a5a6f29ad,0x7023cec870319c5,0x89414a8900020c8000cfe0f057,0xc8598782f85423ba91c03f,0x4126e5588cc27cc9,0x280be7a44e1cc4a11c149c9,0x7140008d21287b0b847,0x542588c278d97122a08e7175ca09,0x983fa1538aba4c4bed220c3,0x84e8aa8c5bc915,0x824000a4e5ea00058f26d,0x39c8783ba9538a0005290c02dd89,0x5a87031bd5,0x104a0513857,0x22a17096714920bdb6ead,0xcaac97629149e2bf1c9c9,0x6d91f35c4000a06,0xe447a89732714000c0e,0x10a8e9,0x12c9e50d0470e847,0x14ac91308b0e86b,0xf84f7eb5c46c8602f8dc1dab9,0x4120005092891481b,0x19542a5a504ead,0x113d15542d190e04f,0x250ee82636b29,0x14642a13c4e1dc5002c00087e,0x18e46425ef8eb90f85b,0x42bee47c9c5,0x464000b261600b1f863,0x94078257ea6a42c15c00098e,0x765118732a03b1a81b,0x2151284f,0x4c03c6e0bc788602d89407ab1,0x234df57f20005d55250e063,0x9c23b05cf315464c2d,0x1e4bc9,0x24082e15db69e5,0x20d8c4870278c01b8943be311380f,0xe91d8e30a84f,0x8d33d45e16c000aba0e04f0f063,0xe4ca5faa3401e3006600064d7d9,0x3a4000b02,0x9c2d92ac57a9c5,0x10b6e2874358bc1982900027e8761ec7a16c000d9a,0x7a26e0aab14120004635c5,0x2586b1d2631661b4000e3e0984b,0x600cfea9f91c8731400b,0x4552287831800194c00052f239,0xf9bb21f0af825e4b89,0x1d86300026aa92915,0xf06300028884c02fb48a851899,0xb017a8552a0005c92c9,0x21480017ccfd504ab9,0xc005a09,0x6a2ec3412c0009261800f160a3,0xe6e1188b128571f81f5b37145c13e2a9f1,0x2a09e0005ab0b017e6d,0x9b4760bcc49e51106b1185f,0x7cc5504ae64000b9e,0x20afa54b2000407259,0xc906b5e4000dfa,0x372bf90b857,0x782bbd9312ec4000aae,0x412ce46e07e2487025bd5,0x209412b24582be0cb05,0x11a45429ce486825c49,0x28cd31,0xc9bd296564c29,0x54278710002078e2fed,0x11535a360363f0bf794000dbe,0xd06000266bea9c5,0x3c939282474d19,0x11567c8c01ba09,0xfc7048c0198a0358b00787c27a45,0xd737943e17d3aa85000204b1ae39,0x7ad1f20006230d9000213a248e0059c9,0xdc0d894279c900032385412c0008d2,0x17a474e0938b157b6a6d,0x824000c56,0x413b94c4ae9,0x5cb1a9,0x3a50a80010b5ce4461fc580bfb48e9,0x1d93931a4000eae11057,0x3e1ed048943fd19,0x854000e961308b,0xca624c6914a00078d189,0x3208e2a15,0x6027a853921a742969,0x38b2b45e12c000c3e8d3064000d3a,0x4eb46535bec6aad89,0x39aec9a627a62abc9,0x814000886,0x113c431ce1508f154000a4e,0xb5a0e863170a300021f8000a52,0xb24000aca,0x110570002859049c5,0x3e1ec14ab9f920005e7305,0x2fc874398f91a8b3,0x329a3200058f209,0x18f59e44617c8aab9,0x2b90003698d42bc4a03c000f6a,0x3c59c48e9,0x2648cc59e3904a0005090c9,0x1691387b0e04f,0xd5a3507f824c485c25a091980f,0x2f28ac07e150003848000cfe,0x22e83c1dd04c15,0x4121e08fbb43817ce28c0059ad1c82f,0x952e1400090211057,0x13d51c894358c059815,0x1b90d05b1800b,0x22b5b4e4989,0x2e0f63d1a60006070e41f969,0x464e4ca92287b2584f,0x22a800118ca2504ee9,0x3b05f32704bf113857,0x7e50488c398d02b8982da45,0x59f0c01988c2f8602d92d],0x24286023ca9)]
set_option maxRecDepth 16000 in
private theorem anchorok1 : rangeCases 21 (anchorrows1.map Prod.fst) :=
  records_sound (r:=16) (i:=21) (by decide) mask_valid anchorrows1 (by decide +kernel)

private def anchorrows2 : List ProgressionRecord := [(390,[0x9b45828c000b4e,0x1608e3001e1608e2709eae6aa8bc5d9d9,0x21500026a83c1dc7ca39,0xf64f29083f8682df652284b,0x4122701e0004eb1c5,0xdc89c318602de99,0x1609f5128b5ecf05,0xf82b8702d8cc1fa09170631105f,0x1c8b31800b393324e4c69,0xec8682da35,0x1d965489c4389805a091085f,0x2f0fe0a7b68001094824e2c05,0x2209f2282b150631d88b,0x291d8e73b23a45213e3cb05,0x2c945a2901e32146250af124000b1e,0xa4421ec0009fe,0x2e28a40d89c25829,0x224800145df54e29e9,0x2e99f33a6348ec43df9,0x36800128c2610e8e4000aee,0x8544c02c4cc05278cf,0x6b9eca250b62d5ec9b9,0x22af658aa7a45ab890d04b,0x224884238f055aa5,0x239d2a271369b4000836,0x76a824dc9d9,0x7b2e250489c39ba9,0x138577322711e2708e0d5d4a15,0x344fc9,0xc05f89c07a451781f1285b,0x4491e04f4722509ea54000b26,0x783b80010fd125828b5a33ba4000a5e,0x3e11c1a89c4b800146d9b43c11c000b56,0x455000203a52f6d1800b,0x3d2e2504c6d,0x251f83f1585f,0x2090d04b8abb2504ca91285b,0x290b65a4600cd82cc90f063,0x8260c9ad1a89f17087,0x2c97b27245e0cc2c11c5421c000be6,0x10b41a92d,0x328c85186d,0x95a726ca9c5,0x2ad8aa8e40009fa,0x13847412324000b7e,0x122800175526400099e,0x652290ae79522c15,0x7144a11c4e16d049c50b04b,0x7c15f4289843b89,0x37166b274a86548afe54492d,0xb329f20a53a8c04da951288f,0x56d00024980008febf2a2400098e,0xdb44e03c4a18ce2a09,0xb92ecaa244212c3e1ec64858238c90e05f,0x84e0002b2ae2ae9,0xc02fb2504a0004492c90b857,1657,0x220e7b65229147de35,0x700ec3416c000c920f063,0x1809ee644e1cdbc9c50d04b,0x1024b244e26c4602c00093a,0x4e11ec4a39,0x380bf1545406c720ad04915,0x3e1ddeacf91308b,0x5893cb7946012d44a150f85f,0x210963607f214000c1a,0xa44617c8cac9,0x580be7c89c239b9,0x4c10c9,0x16ca951b81b,0x10a9b95ea00064d2c90b047190b3,0x34a80012f4270e6824e4c55,0x51289624b05,0x82414b251c03b1607b,0x38a71400099a,0xca57a800185d1550aa09,0x150471c03395a2701e0005b3449,0x12b43c18c6629d16829,0x7148a8982f8651988f1902b,0xa120003208000a222482f,0x60a8b44e12c0009aa,0x982d8001575b65ecb89,0xa521984f1323b12e714000902,0x3a1ac7633c5221d44d890a847,0x4450c01786023b39,0x4122a1162e42411d94f6d,0x5c2ad04f65,0x1a2764800176c3e7429c5,0x9504bd50002e787ccc91384f,0x57200041b2451980f1b01b1404b,0x2b938a2813f155f6eb9,0x4123f0c62809e0005e70b9,0x11545213deac791384f,0x421860004a32092a03b38a00044f275,0x9b45411f42db9,0x2b01e8e63689807c998532a4e2969,0x3e11d12dc5,0x824000886,0x220be0005170251087b48a170aef5400080e,0xc16549b91385f1380f,0xb0478928e4000ca60f047,0x46a00048b0cc0da890e04f,0x58f0f938bdb4e48c9,0x430b66e47435e648e9,0xf05ff724d43a1cc6cc651481b,0x984b150632d28e40008c6,0x7a11c12a891508f,0x18245c16c000cb618033,0x60a160af826b692c2d865,0x300662d6c489807a6d,0x7c2d85c2b8001aecb243a13c36899,0x18d57a8001ab400042d209,0x12d2187f41282504cc9,0x28d8000c7a1800f0c0471284b13847,0x3f03e325368783186d,0x13c73ac9,0x1d0d6000679289,0x3303e1c09f2b56cc2d,0x30513047,0x45abd4d4fd91285f,0x264a090002ab88abf5,1893,0x27e84e03c3812d6490c3f9c5,0x150870002818000d0a1802b,0xe140009261c88f8539a44e16c000892,0x8547c80010242a0c63240008aa,0x8da380d6464968d9,0xa328544a02ec4fd5,0x228df9207fa097920006f11c51389b,0x60906a0004194f9000366b1aa59,0x3179648e9,0x1c2c490d05b,0x6e06e169151c047,0x5f900024e83a15ce288c27ad912847,0x412f24000be6,0x2e28984bf2d,0x42a0005811e51607f,0x234bc9,0x209a320006c509c07a09,0x10483538a454968bc5dbed,0x8a80015940005996951288f,0x78399c5,0x260f62310fbe60cac918033,0xd48a8c02fd89,0x11544618f648001304b2400084a,0x81e1384b,0x4a0004b10290c05f8323a504ac9,0x7e41ab250f063270d7,0xf40f86538ac1504e89,0x5b28e74aab9,0x5f9e72270963253a9690a847,0x6790003bca0c8c90b84f,0x17144a03c3c18c6a2aee2a15,0x13246002f649e50a847,0x356fd990bcb4ec8c9,0x13c47898258f90f0771300b,0x1c24371960005d12c9,0x220e6464441de0a8001bed717ea9c5,0xb6a2e12ee14861dc5822d1aac9,0x39a8999d2000649325,0x1800b00028883817ee29e9,0x60d0843ba090f063,0x19200040756d,0x2500032ab049c51e03f,0x144e89,0x110cc14441ae4cf9513857,0x1305b2320007272091280f,0x4a304c2588c2780010fc00071f22d18033],0)]
set_option maxRecDepth 16000 in
private theorem anchorok2 : rangeCases 21 (anchorrows2.map Prod.fst) :=
  records_sound (r:=16) (i:=21) (by decide) mask_valid anchorrows2 (by decide +kernel)

private def anchorrows3 : List ProgressionRecord := [(442,[0x24ca09,0x4655c911,0xf053422000565055218bf,0x1240f8c5,273,0xb04f88025885,0x82622911,0x722cd228c5198a7,197,0x9827885,0x812664000962,0x2228c5,0x28a764000aa2,0x7c39b29,0xc9c2a31414911,0x889d5,0x62c69,0x236885,0x3a18c4288c2d93c67911,0,0x892314e2811,1109,0xb561304f,0x46900028d8000ba2,0x138570a04f,0x4a16deaa51,0x1450002c988c8c5,0xbbba4888602f911,0x4444e96d,0xc005c99,0xa44da09,0x45a855a8911,84103,0,0xaa44e1ee42999,0x29192944d68c5,0x1f0c6e240008ba1d077,0x95a000577145,0x1569e90b84f,0x1e28a82f8c5,0xca0005950c5,0x62811,0xb54b6911,0x1548e9,0xcca11,0x52237e4000b3e,3202,0x14400099a0f87b,0xc91c87c49,0x444b69111380f,0,0x3416cecbc51705f,0x3013c00081e,0x1648c5,0x28c8c855829,0x2ab84c22c662cd08935,0x5415c3e17c429c5,0x332160a600060d005,0x18a46464811,0x1110f873,0x894288c5,197,0x88ac9,0x5270c513873,0x22227624885,0x254a248c5,0x888c5,0x19915057,0x2090a84b,0x2692502b,0x1309728a0004d5111,0x1ec885,0xda638ba2400098e,0x4c1211,0x325549c9,0x174a5100020cb628f5,0x3aa3144218d08df9,0,0x629b5,96383,0x33f9649351409f,0x601dc88999,0x8430c148c5,0x39532939,0x5603c000cf2,0x4ca210e6000449265,0x3a1cde2999,0x62885,0x5148c8dc3fb51,0x1064000a22,0x447b6885,0x3147435c000b9218033,0x1110e053,0x7029911,0x914cc95d,0xbd442858278f443e09,0x2c0fe0005a7199,0x3909e464000aa2,0xc6af5402945,0x10fc66462aa5,521,0x1548ca45,2966,0x10b43017c000a16,0xa2a65,681,0x2b4911,1477,0x851e8e70e04b,0x3110002038000a06,0xc51185f,0x1d09e4440009c2,0x6644417c62811,0x9cb11,0x5b554e09,0x164c1a0b67a400088a,0x1e28f83f8c5,0x41b2d93b200040f359,0x1450002f98000886,1653,0xeacf9,0x1e4e89,1305,0x16c9c5,0x2259320004eb0c5,605,0x1846cabc5,0x2e0be714ea8b0438c5,0xb40b85d,197,0x1508f3d20005e7145,0x25159200049d0c5,0x1ac8bc178c5,0x888c5,0x8920006c50ac15945b8a00078b16d,133,1157,0x1bdc4442edd9,0x1b8cb,0x1714a2a11,0x14b45226c128c5,0x1049111f07f,67703,0x6285427c09,0x20489d,0x1fad2946c89c2ba65,0x3d20006a10c513817,0x1605b1b017],677)]
set_option maxRecDepth 16000 in
private theorem anchorok3 : rangeCases 21 (anchorrows3.map Prod.fst) :=
  records_sound (r:=16) (i:=21) (by decide) mask_valid anchorrows3 (by decide +kernel)

private def anchorrows4 : List ProgressionRecord := [(462,[0x564fcbc5,0x1b2754860bc461cdf688835904158e5,721,0x7a4b48001424825fab492481f,0x2b2d952d24653a8c9,0x1b21b40009169523c13f3260aa95,0xc4a0909047,0x3014deaf451481f1607b,0x106402c09,0xc120004ff1d10c05b1600f2904f,0x1e280011a4365689e52282b00a00050b2f5,0xe00f800128c3f05e0005811c9,0x6c913817,0x2e88000aca1801b1686b,0x3ea899,0x9aa0e053,0x11b556d11,0xa464ac91500b0f063,0x3412cf696d,0x29787c29c000b9e,0x413ca6cc9c9,0x14428ab9,0x40995a1b48a8f9,0x3a574f29,0x1190002a88348e80f919,0x1eab391005f15017,0x3280010fc724000aee,0x50a1f0b61448a9c9,0x7825a25180339d2824000c2e,0x759118731585f3b2144560ac00097a,0x194904599910f863,0x2853ca0005db66d,0x3a016170b6145a4869,0x96a251180b,0x4f900022185827e649ad190ab17873,0xa24545006c3016dc2ca5,0x325ea8151b8c3,0x22324000836,0x82a260e600058f0dc31874398e9,0x88b05390415bd5,0xa3d136a54148b045a11,2458,0x16641a574829,0x1ca3007e1975af09,0xa0610ab44f48e9,0xe04f40a0004091190a04b,0x2d05e0a4369e5,0x461cc000ca61b3ec4f4a35,0x6e900020c8c4989,0xc1a022825048d4058b027e09,0x4130a502a05,0x50002609b6851,0x10a7b5d48c921833,0xe06b762f54089c91b85f0e053,0x572264e8a091e0c3,0x1924028c9,0x8a4ea851,0x5193b271616969,84741,0x3d25b5828c8599ed,0x6114550d05b192280bef5400088a,0xe2800172d3d414c29,0x1cb428a091184f,0x1648b04d8bc0fa09,0x2ab8000b262d32a46016cb6ec5,0x8acf900027e828919,0x7829c29,0x15c5d887431871,0x56408878299ad,0x230e645400081e,0x232794f287423e09,0x321463648c9c9,0x4a90220005ad6c5,0x45500022ea54a31,0x1cb3a4e4c09,0x85000293a1492d,0x7aa7446813c00099e,0x1e0e6467229c5,0xa2624648c90002459faeed,0x237c7b2811,0x10243818d0280011248d45a0cd58a95,0xf0531b2324089d5,0x36d0002589ea805000213b64c31,0x600dcb489c078001aec000481005,0x1cc9d1312014000a12,0x128df651a851,0x17e4e48d007c19,0x37d8501fcb496d,0x131c824289c5,0x1691d20004ff64511053,0x4721409e0542812c00080e1c873,0xc1201504915,0xa851c7100026a8089c9,0x19392564ca9,0x21480010fc2c09e9b4649d9,0xc0078d9,0x19e4366e2bd5,0x220d62e05e1a46c18f048351188b,0x39900023183412cac8ec17805,0x12ca110002c087cc2d,0x697f2146bc851,0x1d8c19,0x305652014000d721b81f,0x6459cab9,0x22888500024ea34c29,0x69e52814e4811,0xbca194000ba2,0x1466c48001a0cfb4e28111b01b,0x260e74947026ce4b85,0x7e22d01ee1512dc5,0x72564de5132000409119,0x6c800191c324461ec2411c6cab1,0x3048651b81b,0x1064461cc000c56,0xfe5c2ee5,0x3002e00042d675228af1602f2189b,0x1280fc323a4ecc69,0x294029c51308b0f87b,0x8e272428fa9,0x1d3cf24648001b64000641119,0x15545e12e0c811,0x325dac65,0x39213096c14000aba,0xe8633aa814000a5278b8248639c000eaa,0xb2674b29,0xf05302aae45405c000bb6,0x146c1f0f61409e847e4865,0x5722a01eca40a800163d714000d460e873,0x350af0a0470ca1473c9d5,0x4655c915,0x1d2724000f3a,0x3d50b84b0220007796b9,0x3ab8521ac000e120e85f1a83f,0x2da3905e01588bc9,0x325c2a89c128252ca09,0xd320007cf09435e45,0x649c9,0x1f88f469bd9,0x1ba44e1cc000e3e3920006ad119,0x74506029a89,0x180b7765048b4198982d805],0x1a45188d80b811),(2622,[0x1428bc9000216b4a9f1,0xe25649c5,0xc8800155c4644c15d888710f8631287f,2362,0x95a4991270f70f053,0x742fa09090470ca81764a89,0x2113123e4ac8a00d851,0x1ec8f81bc55,0x441ac348c9,0xf85f1400f,0x32685629c4e13c02c09,0x288a5,0x289e9,0x5013c32b11,0x4853a28b436a09,0x3c500020383415c7a16e48a45,0x625e29191981f,0x32a170a6714129c9180b3,0x31232452bc9,0x893125e49d5,3574,0x1e4bd1,0x5037ad4121c474b51,0x4b48cc09148772320004bd285,0x164e85],0)]
set_option maxRecDepth 16000 in
private theorem anchorok4 : rangeCases 21 (anchorrows4.map Prod.fst) :=
  records_sound (r:=16) (i:=21) (by decide) mask_valid anchorrows4 (by decide +kernel)

private def anchorrows5 : List ProgressionRecord := [(1938,[0x74b89,0x1368742d86d,0x4a15c0880012c4180b6f24000aba,0x2e13de4885,0x4498aa65656805,0xabc90002668fc989,0x10486027854279e9,0x6231c91585f,0x2ad2b27c56c9ad,0x12a4000926,0x2a451085f,0x824d4851,0x2d90f85f,0xe242e13e54f85,0x64a0005e720948a000527351,0x19514a2c016e64000b961084f,0x1f0af144088984b9c9,0x79200041b3d9,0x564ca8a445d79,0x32616a45,0x64d065c1246414c85,0x5ea000407189,0x6a2ee248001bf405400093a,0x1958d2d4508989,0x2ca84421d56805,0x260fe654000aa2,0x2701600040f20902b794e2b6d,0x1d10002c09088c9,0x1c08b1184f,0x2c900020c922b55,0x892ea664b51,0x1ca0a47aa45,1453],0x1f26c4800142c0004a909c2b8c9),(2346,[0x1c0be6a4e4c99,0x702f96d,0x7251a87427975,0x712ce522c6d00020d8000a2a,0x8c88431825,0xcabd1,0x3629f97a3124e4ff5,0x2a0bf19504959,0x1b2556c85,0x19472805,0x1f0be7143015d649951500b,0x3aaea43c15cc4c51,0x5418c02bd91587f,0x2e14d16870278782f8a5,0x4c90002dfa288c9,0x2988290b057,0xeca4590af160acc9,0x4070050a85318033,0,0x58258001ae4626048110e873,0xa80790c85bc51501b,0x746428711105f,0x108bc9,0x72412ad90002408b6c85,0xd444a1cce2ad91a063,0xcb2714000f16,0x210eec9556b990b84f],0x1f2a14f2805),(3458,[0x215e48d9,0x78a3144c9351388722913,0x4a13c628b9,0x1489b13246504ba9,0x55a2645006ccc8c023d69,1305,0x62850278dc27885,0x8860b84f,0x3508000a4e,0x19485829851,0x7829a5900025189ab05,0x10a6648c911,0x6494220006bb0c5,0x1190f053,197,0x50278984b8b5,0x148870f873,0xb547a33c0ce79],0x11c2fdd90a847),(3306,[0x1e4805,0x851980f312a248c9c5,0xd24e2800131c6453ab89,0x8dad4464915,0x4a03c000a061501b,0x2c932200059f1358920005950f9413014000a12,0x824000b32,0xada014f2995,0x3a28850f0471384f0a84f,0x1c50a04f1e05f3d272564a95,0x1709e6c474b49,61523,0x21a87c2b8682b85c23e15,0x2508e0142813d3a989,0xe2969,0x826368d9,0x3013f889d9,0x5d107c39b85,0x20286823d551c07f],0x7d90003c6994989),(2958,[0x31c8a51806bea2ae4e2959,0x32a0005517311501b,0xe50002ed91c885,0x56d0002e885403de4b39,0x236bd564b8240009c2,0x1028a82f8a83fa29,429,0x10819f89,0x45100028880009261308b,0x724028652105f,0x78a7268c8e5,0x6bb085bf33245812ce28290f057,0x625a8908619c5,493,0x39b8000c2e0d0571084f0e053,0xf1432a091006b,0xe8a09fa20006410e9,0x1b94b6c09,0x228245203c000c3e,0x98078f500028180008c6,0x106c745049b9,0x745d720140ae95],677),(4186,[0x11a400088a79244544b9d,0x46dbf2314ec885,0x6d512e75,0x1401b7b22e10e514cc885,0x4c21cb4911,61539,0x28b84c85c27811,0xe9000231828911,0x94402aa9,0x10a944088843d8c5,0xc04f10a000565609,0x2e2945,0xa2800110c145cc899240ff,0x7a07c000b56,0x16d48abd5],0x30b92c9e5),(5890,[0x1308387831829,0x84278a43b8c00f945,0x882392d000281bb48c5,197,0x22ac05,3442,0x466168e44d899,0x1384f228fb,0x20919200062b209,0xa14a2ac9,0x412ed472dd9],0),(5434,[0x852aa664a11,0x104b85,0x19055a400089e,0x1111401b,0x3e4000b66,0x7ea000581229,0x3c14d0493500030b904911,0x62a75,0x27582a51,0xa574945,0x33c8c51600f,0x9c2ba89],0),(6578,[0x852ba4149c9,0x36a00060d0c504b1b4000b92,0x3645006dcc865,0,0x1e491118a0005170c5,0xa2944000d46,0x3415f04829,0x2644417e14cad,0x36414945],0x4e999),(5270,[0x4e1ae2a9c90f06b,0x22ac15,0x1e54681ac00081e1105b0b857,2037,0x3755926d40008ba,0x3887c2d8c5,1529,0xad2624000b9e4628d616945,0x6629150289c27e35198af,0x3f2dd704df51e8e7,0x882f8c5,0x4eacc42eaa9],0x372fe9)]
set_option maxRecDepth 16000 in
private theorem anchorok5 : rangeCases 21 (anchorrows5.map Prod.fst) :=
  records_sound (r:=16) (i:=21) (by decide) mask_valid anchorrows5 (by decide +kernel)

private def anchorrows6 : List ProgressionRecord := [(6670,[0xf90baa145c21c5aeb9,0x5a48ab39,0x44f0f9,0xa2a45,0,661,0x602d8c50d057,0xce2cc43c11c000e12,0xda88c3186023b3114863],0),(2262,[0x1a6400081e192ae400093a,0x2150b85b1800b,0x7a6248001544000581029,0x692a54e28051784f,0xb84f0002e884e26d1c865,0x1e8bd5148731307f,0x220fe2c11e2a10ee24b49e9,0xa82f805,0x2e2a7514857,0x2e48d6a09,0x9845a39,0x4e13cdc86d,0x1ea8a400085a,0xdb31b44414c42a95,0x39400088a0c057,0x4e13c8cbf9,0x5b43c14e56a29210c3,0x45b6443813cdc8c9,0x1b43814c0287029fb9,0x4eb09c3dc51,0x8c878238a407fd92d219656bd9,0x1409e0004fd1ed0c057,0x1a88b48a195749c5,0x1f6f11,0x8c31800173c8b628c51,0x4c03c2a11c00084e0f873,0x1ad78a30016f24000ef2,0x132300168d642dc50b85b],0xa94c8805)]
set_option maxRecDepth 16000 in
private theorem anchorok6 : rangeCases 21 (anchorrows6.map Prod.fst) :=
  records_sound (r:=16) (i:=21) (by decide) mask_valid anchorrows6 (by decide +kernel)

private def divisors_anchorok1_anchorok2 := (anchorrows1.map Prod.fst) ++ (anchorrows2.map Prod.fst)
private theorem anchorok1_anchorok2 : rangeCases 21 divisors_anchorok1_anchorok2 :=
  range_append _ _ anchorok1 anchorok2

private def divisors_anchorok0_anchorok2 := (anchorrows0.map Prod.fst) ++ divisors_anchorok1_anchorok2
private theorem anchorok0_anchorok2 : rangeCases 21 divisors_anchorok0_anchorok2 :=
  range_append _ _ anchorok0 anchorok1_anchorok2

private def divisors_anchorok3_anchorok4 := (anchorrows3.map Prod.fst) ++ (anchorrows4.map Prod.fst)
private theorem anchorok3_anchorok4 : rangeCases 21 divisors_anchorok3_anchorok4 :=
  range_append _ _ anchorok3 anchorok4

private def divisors_anchorok5_anchorok6 := (anchorrows5.map Prod.fst) ++ (anchorrows6.map Prod.fst)
private theorem anchorok5_anchorok6 : rangeCases 21 divisors_anchorok5_anchorok6 :=
  range_append _ _ anchorok5 anchorok6

private def divisors_anchorok3_anchorok4_anchorok6 := divisors_anchorok3_anchorok4 ++ divisors_anchorok5_anchorok6
private theorem anchorok3_anchorok4_anchorok6 : rangeCases 21 divisors_anchorok3_anchorok4_anchorok6 :=
  range_append _ _ anchorok3_anchorok4 anchorok5_anchorok6

private def divisors_anchorok0_anchorok2_anchorok6 := divisors_anchorok0_anchorok2 ++ divisors_anchorok3_anchorok4_anchorok6
private theorem anchorok0_anchorok2_anchorok6 : rangeCases 21 divisors_anchorok0_anchorok2_anchorok6 :=
  range_append _ _ anchorok0_anchorok2 anchorok3_anchorok4_anchorok6

private def anchors : List ℕ := [210,330,390,442,462,2622,1938,2346,3458,3306,2958,4186,5890,5434,6578,5270,6670,2262]
private theorem anchorProof : rangeCases 21 anchors := by
  have eq : divisors_anchorok0_anchorok2_anchorok6 = anchors := by decide +kernel
  exact eq ▸ anchorok0_anchorok2_anchorok6

private def rows0 : List ProgressionRecord := [(2310,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0),(2730,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0),(3570,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0),(3990,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0),(4830,[0,0,0,0,0,0,0,0,0,0,0,0,0],0),(6090,[0,0,0,0,0,0,0,0,0,0],0),(6510,[0,0,0,0,0,0,0,0,0,0],0),(7770,[0,0,0,0,0,0,0,0],0),(8610,[0,0,0,0,0,0,0],0),(9030,[0,0,0,0,0,0,0],0),(9870,[0,0,0,0,0,0],0),(11130,[0,0,0,0,0],0),(12390,[0,0,0,0,0],0),(12810,[0,0,0,0,0],0),(14070,[0,0,0,0],0),(14910,[0,0,0,0],0),(15330,[0,0,0,0],0),(16590,[0,0,0],0)]
set_option maxRecDepth 16000 in
private theorem ok0 : rangeCases 21 (rows0.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=21) (by decide) mask_valid anchorProof rows0 (by decide +kernel)

private def rows1 : List ProgressionRecord := [(17430,[0,0,0],0),(18690,[0,0,0],0),(20370,[0,0,0],0),(21210,[0,0,0],0),(21630,[0,0,0],0),(22470,[0,0],0),(22890,[0,0],0),(23730,[0,0],0),(26670,[0,0],0),(27510,[0,0],0),(28770,[0,0],0),(29190,[0,0],0),(31290,[0,0],0),(31710,[0,0],0),(32970,[0,0],0),(34230,[0],0),(35070,[0],0),(36330,[0],0),(37590,[0],0),(38010,[0],0),(40110,[0],0),(40530,[0],0),(41370,[0],0),(41790,[0],0),(44310,[0],0),(46830,[0],0),(47670,[0],0),(48090,[0],0),(48930,[0],0),(50190,[0],0),(50610,[0],0),(52710,[0],0),(53970,[0],0),(55230,[0],0),(56490,[0],0),(56910,[0],0),(58170,[0],0),(59010,[0],0),(59430,[0],0),(61530,[0],0),(64470,[0],0),(65310,[0],0),(65730,[0],0),(66570,[0],0),(69510,[],0),(70770,[],0),(72870,[],0),(73290,[],0),(74130,[],0),(75390,[],0),(77070,[],0),(78330,[],0),(79590,[],0),(80430,[],0),(81690,[],0),(83370,[],0),(84210,[],0),(85890,[],0),(87990,[],0),(88410,[],0),(90510,[],0),(90930,[],0),(92190,[],0),(93030,[],0),(94290,[],0),(95970,[],0),(96810,[],0),(97230,[],0),(98070,[],0),(100590,[],0),(102270,[],0),(103110,[],0),(104790,[],0),(105630,[],0),(106890,[],0),(109410,[],0),(109830,[],0),(113610,[],0),(114870,[],0),(116970,[],0),(118230,[],0),(119490,[],0),(119910,[],0),(121170,[],0),(123270,[],0),(124530,[],0),(125790,[],0),(126210,[],0),(127470,[],0),(128730,[],0),(129570,[],0),(129990,[],0),(132510,[],0),(134610,[],0),(135030,[],0),(135870,[],0),(137130,[],0),(138390,[],0),(138810,[],0),(141330,[],0),(142170,[],0),(143430,[],0),(145110,[],0),(147210,[],0),(148890,[],0),(150990,[],0),(152670,[],0),(153930,[],0),(155190,[],0),(156030,[],0),(157710,[],0),(158970,[],0),(159810,[],0),(161490,[],0),(162330,[],0),(165270,[],0),(167370,[],0),(169890,[],0),(170310,[],0),(172410,[],0),(172830,[],0),(173670,[],0),(174090,[],0),(176190,[],0),(179130,[],0),(179970,[],0),(180390,[],0),(181230,[],0),(184170,[],0),(185010,[],0),(185430,[],0),(186270,[],0),(190470,[],0),(191310,[],0),(192990,[],0),(195090,[],0),(196770,[],0),(197610,[],0),(198870,[],0),(200130,[],0),(203070,[],0),(203910,[],0),(205170,[],0),(206430,[],0),(208110,[],0),(209370,[],0)]
set_option maxRecDepth 16000 in
private theorem ok1 : rangeCases 21 (rows1.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=21) (by decide) mask_valid anchorProof rows1 (by decide +kernel)

private def rows2 : List ProgressionRecord := [(210,[],0)]
set_option maxRecDepth 16000 in
private theorem ok2 : rangeCases 21 (rows2.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=21) (by decide) mask_valid anchorProof rows2 (by decide +kernel)

private def rows3 : List ProgressionRecord := [(4290,[516,0x40800004,0x20008102040810200,66052,0x2040010200,0x810204,0x2040810004,0x40810204,0x102040810204,0x2040810200,0x40800204,0x408102000810204,66048,0x40010204,0x40810004],65540),(5610,[0x40810204,0x40810204,0x810204,516,0x102040800204,0x408002040810204,66052,0x40810204,0x40810204,0x40810004,0x810004],66052),(6270,[0x8002040810204,0x2040010204,516,66052,0x102040810200,0x40810204,0x100040810204,0x102040810204,0x2040800200,65540],516),(7590,[0x810204,516,66048,66052,0x102040010204,0x40810004,0x810200,0x40800204],0x810004),(9570,[66052,0x8102040810004,0x2040810204,0x100040810204,0x100040810204,0x2040010200],66052),(10230,[0x102040810204,0x800204,0x102040810204,0x2000810204,66052,66052],66048),(12210,[0x810204,0x2040810200,0x40810004,0x102040810004,0x2040810200],516),(13530,[66052,0x40810200,0x40810204,0x8100040810204],0x8102000810200),(14190,[0x102040810204,0x810204,0x40810204,65540],66048),(15510,[0x810204,0x810204,0x40800204,65540],4),(17490,[0x8002040810204,0x2040810204,0x102000810004],516),(19470,[4,0x2040010204,0x40800204],516),(20130,[0x2040810200,0x810204,0x800204],516),(22110,[0x40800204,0x800204],0x2040810200),(23430,[0x2040010204,0x40810204],0x800200),(24090,[0x40810204,0x102040810204],65540),(26070,[0x8002040810200,0x40010200],65540),(27390,[0x810004,0x2040810204],4),(29370,[0x2040010204,0x2040810204],0),(32010,[0x102040810004,0x810204],0),(33330,[516],0x408002040010204),(33990,[0x2040810204],66048),(35310,[0x810204],0x810204),(35970,[0x2040810204],0x810204),(37290,[0x102040800204],66052),(41910,[0x102040810204],65540),(43230,[66052],66052),(45210,[0x8102040810204],0x810204),(45870,[66048],516),(49170,[0x2000810204],66048),(49830,[0x40800204],0),(51810,[0x102040010204],4),(53790,[66052],0),(55110,[512],4),(57090,[0x810004],0),(59070,[0x100040810004],516),(59730,[0x100040810204],0),(63030,[66052],0),(63690,[0x2040810204],0),(65010,[0x810204],0),(65670,[0x2040810204],0),(69630,[],4),(73590,[],0x810204),(74910,[],516),(75570,[],0x40810204),(76890,[],66052),(78870,[],66052),(79530,[],4),(82830,[],0x810004),(84810,[],516),(86790,[],66052),(88770,[],66052),(89430,[],0x810204),(91410,[],0x810204),(92730,[],0x40800204),(93390,[],66052),(96690,[],4),(101310,[],65540),(102630,[],516),(103290,[],0x810204),(104610,[],0),(109230,[],0x810200),(111210,[],0x40810204),(114510,[],66052),(115170,[],516),(116490,[],4),(118470,[],4),(121110,[],0),(123090,[],66048),(125070,[],0x800204),(126390,[],4),(128370,[],516),(131010,[],516),(132330,[],0),(134970,[],516),(138270,[],4),(138930,[],516),(142230,[],66052),(142890,[],4),(144870,[],66052),(146190,[],0x810204),(148170,[],4),(150810,[],4),(152130,[],516),(152790,[],516),(154110,[],66052),(158070,[],516),(160710,[],0),(162030,[],0x40810204),(164670,[],516),(165990,[],4),(167970,[],512),(171930,[],66052),(172590,[],516),(178530,[],4),(180510,[],516),(183810,[],516),(185790,[],516),(187770,[],4),(188430,[],0),(190410,[],4),(193710,[],516),(195690,[],4),(197670,[],4),(198330,[],0),(200310,[],0),(202290,[],4),(203610,[],516),(204270,[],66052),(208230,[],0),(211530,[],4),(212190,[],516),(213510,[],4),(215490,[],4),(217470,[],0),(218130,[],516),(222090,[],0),(223410,[],0),(225390,[],4),(228030,[],0),(231330,[],4),(233970,[],516),(237270,[],516),(239910,[],4),(241890,[],66052),(243870,[],4),(245190,[],516),(247830,[],516),(249810,[],66052),(251130,[],516),(253770,[],0),(255090,[],0),(259710,[],0),(263010,[],4),(266970,[],516),(267630,[],4),(270930,[],516),(271590,[],516),(272910,[],516),(273570,[],4),(276870,[],516),(281490,[],516),(282810,[],0),(283470,[],4),(284790,[],4),(289410,[],516),(290730,[],4),(291390,[],516),(292710,[],4),(299310,[],516),(300630,[],0),(303270,[],4),(306570,[],0),(309210,[],66048),(310530,[],512),(312510,[],512),(314490,[],0),(319110,[],4),(320430,[],4),(322410,[],0),(324390,[],512),(327030,[],0),(329010,[],0)]
set_option maxRecDepth 16000 in
private theorem ok3 : rangeCases 21 (rows3.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=21) (by decide) mask_valid anchorProof rows3 (by decide +kernel)

private def rows4 : List ProgressionRecord := [(330,[],0)]
set_option maxRecDepth 16000 in
private theorem ok4 : rangeCases 21 (rows4.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=21) (by decide) mask_valid anchorProof rows4 (by decide +kernel)

private def rows5 : List ProgressionRecord := [(6630,[0x81020004,0x10204001020408,8,0x10204080800400,0x80020404,1032,0x81020008,0x4001010408,0x20408],0x820408),(7410,[0x1000208,0x81020008,0x204081000408,0x1020408,0x80800408,0x4001020408,0x1020408,0x1020400],0x820408),(8970,[0x200081020008,0x20408,0x4001020400,0x20408,0x20008,0x80010408,0x20408],0x1020408),(11310,[0x81020404,0x1020408,0x20208,0x4000820400,0x4081020400],0x41020408),(12090,[0x81020408,0x81020008,0x1000408,0x4081020200,0x1020408],520),(14430,[0x80800408,0x20408,0x4080020400,0x204081020208],0x20408),(15990,[0x1020408,66568,0x204081020008,0x20400],0),(16770,[0x80800408,0x204080020400,0x1000408],0x1020400),(18330,[0x81000400,0x4080820400,0x1000408],0x20408),(20670,[65544,0x410004081000408,0x81020408],0),(23010,[0x1000408,0x4001010408],0x80020008),(23790,[0x4001010408,0x4081000404],0x1020408),(26130,[0x204081020408,0x800400],0x1020400),(27690,[0x820408,1024],8),(28470,[0x1010008,0x4001020008],8),(30810,[0x4081000408,0x1020400],0),(32370,[0x4080020408,0x81020004],0),(34710,[1024],0x20404),(37830,[0x20008],0x80020408),(39390,[0x20408],66568),(40170,[0x20408],520),(41730,[8],0x20408),(42510,[0x20008],0x1020408),(44070,[1028],0x1000408),(49530,[66568],0),(51090,[0x81020408],8),(53430,[1032],8),(54210,[0x4080820408],8),(58110,[0x80020408],0),(58890,[0x10004041020008],0),(61230,[0x20400],8),(63570,[0x10204041000408],0),(65130,[0x4080020408],0),(67470,[],0x41020408),(69810,[],0x204001020008),(70590,[],0x4040020404),(74490,[],0x20408),(75270,[],0x81020004),(76830,[],0x20408),(77610,[],8),(82290,[],0x20208),(86970,[],0x1020008),(88530,[],0x20408),(89310,[],0x81020408),(90870,[],8),(93210,[],0x1020408),(93990,[],0x1020008),(97890,[],0x1010408),(100230,[],0x81020408),(102570,[],0x80820408),(104910,[],0x20000),(105690,[],0x20400),(108030,[],0x20400),(109590,[],8),(110370,[],1032),(114270,[],0),(119730,[],0x20400),(121290,[],66568),(122070,[],8),(123630,[],1032),(129090,[],1032),(131430,[],8),(135330,[],0x1020008),(136110,[],1024),(137670,[],0x20408),(140010,[],0x20408),(143130,[],0x20008),(145470,[],0x81000408),(147810,[],1032),(149370,[],1032),(151710,[],1032),(154830,[],0x20408),(156390,[],0),(159510,[],8),(163410,[],0x20408),(164190,[],1032),(168090,[],8),(168870,[],0x20008),(171210,[],1032),(172770,[],8),(175110,[],1032),(178230,[],8),(179790,[],0x1020408),(180570,[],0x20408),(182130,[],0x1000408),(186810,[],0),(189930,[],8),(191490,[],1032),(194610,[],8),(196170,[],0),(198510,[],0x20408),(203190,[],0x20404),(203970,[],8),(210990,[],1032),(213330,[],1032),(217230,[],4),(219570,[],0x20404),(221910,[],8),(222690,[],8),(225030,[],0x20404),(228930,[],1028),(231270,[],1028),(233610,[],8),(234390,[],8),(236730,[],0x20408),(239070,[],8),(240630,[],1032),(241410,[],0),(246090,[],1032),(249990,[],0x20208),(250770,[],8),(252330,[],0),(254670,[],8),(257010,[],8),(257790,[],520),(262470,[],8),(264030,[],8),(266370,[],520),(269490,[],8),(273390,[],8),(276510,[],1028),(280410,[],1028),(283530,[],0),(285870,[],4),(288210,[],520),(289770,[],8),(292890,[],4),(295230,[],1032),(296790,[],4),(299910,[],0),(301470,[],0),(306930,[],8),(310830,[],4),(315510,[],4),(316290,[],0),(320190,[],0),(320970,[],512),(322530,[],8),(323310,[],0),(327210,[],66560),(332670,[],66560),(334230,[],0),(335010,[],4),(336570,[],4),(342030,[],4),(343590,[],8),(344370,[],8),(345930,[],512),(353730,[],0),(355290,[],8),(358410,[],0),(362310,[],8),(365430,[],512),(366990,[],0),(369330,[],4),(371670,[],0),(377130,[],0),(378690,[],0),(381030,[],0),(383370,[],0),(386490,[],8),(388830,[],0)]
set_option maxRecDepth 16000 in
private theorem ok5 : rangeCases 21 (rows5.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=21) (by decide) mask_valid anchorProof rows5 (by decide +kernel)

private def rows6 : List ProgressionRecord := [(390,[],0)]
set_option maxRecDepth 16000 in
private theorem ok6 : rangeCases 21 (rows6.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=21) (by decide) mask_valid anchorProof rows6 (by decide +kernel)

private def rows7 : List ProgressionRecord := [(510,[0x3e1ac00742f8c9,0x131884,0x140442af04412d0480,0x2701f15426d9,0x8c800f05f38aac5e239,0x109d404790060000926,0xe28808a0007c3d8b9,0x3b20a62abf9,0x412700209,0x7e261f69d915063,0x4c91f26b4dc9c5,0,0x86a4404,0xa160002d594379,0xe05b08003c18ce0682b88,0xe080010000b660b84f,0x81642a2d,0x6957862403c9,0x1384f0002e78600cc1488,0x88b43298180b3,49253,0x76400083278194400,0x28140971c8c30800045d00,0x21e0943d88,0x189000004251c9,0x29106a504841307f,0x8b247c80,0x882f8f90002a88ca8b9,0x6a4e2391984b00a0000946,60,0,0x5070e280,0x14288007145284,0x1648048af0e00,0x7246480,0xb921b063,2762,0x2853cabd44218c0009521507f,0xe000149c00c0bc3f8bc4fc79,0xab43a16c05a5,0x208128738920005d50415087,0x41203eaf89,0x81201464000aba,0x5c9e900290fe1f0ae8240239,0x130838980584,0x82e12e210be600215,17081,0x2a51a07f009145807c01c515863,0x40002d68400,0x10006422c3c18c00783188,0xe2bc00123280,0x70c209,0xc221387b0002c08000cf245b015bc9e5,0x508242715,0x8aa0800049d0c02b801804b,0x809ab564e09,0x130730d05778854e04,0x35006001c5,0x800561ecfc84,0x372010aa0915097,0x1000091645bd940040f057,0x99e00ac4000a2e100004fd215,0x88929b400a83180,28,0xb8519c6daa08c841105b,0x8da110480,0x38ba5541c,0xe21e0ae7140245,0x8c8008000008c6,0x28001e0b620c209,0x5ea82403d5,0x102f06e00ec8c02b8e9,0xd728b63c8c9,0x103c15c01f1017e4000d06,0x13e43c15c20842591917837,0x2e885221c000b3e,0x6b90052f280,0x412f0070530105c1ac000cfe,0xa04588,0x3801e0020c01980,0xdf61d2327ec8b035ab919873,0x28116e2406ad,0x3412c20d80da318aa200239,0x254bc0e8631104f,0xda61084b8f2002071,0x209113c4f28682da85,0x27583013c000d9a,0x22d008256484,0x1ad6daae45828c018,0x31221e209,0x7a57120004250c845ac9,0x4eaba4000c56,0xf7226016122a9c,0x410db5cc80,0xdc93108204421c0455,0x6b3255c9c,0x8601abc9,0x40a05423c,0x603a13c04c9,0x209a32727b484390b4036d,0x4a3262a801000043f00,24,0x10a0c04,0x1e0ae82423c,0x3c1920005ab07439865,0x81501b,0x41091404f1,0x592a14000812,1305,49797,0x6402ce289c3f995,0x60000a2a0002e79648743584,0x250070000b26,66716,113,0x47f1800a0000892,0x2a0be1a4466d,0x41787b0f0771902b7622c05e0145f9,0x4853794e488,0x368010710480,0x824e2bf918057,0x10afe50000052700,0x2b2820001ab4a0004,0x60400,0xa80d81571200045522d,0x2c78c49c,0x156800003849e04,0x4e03cc6b9],0xf02e13c0455)]
set_option maxRecDepth 16000 in
private theorem ok7 : rangeCases 21 (rows7.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=21) (by decide) mask_valid anchorProof rows7 (by decide +kernel)

private def rows8 : List ProgressionRecord := [(570,[0x32422c9,0x120bc2d84,0x3d550a464a00,0x893ca43a13c007025881180b,0x4412624290c83b0,0x17087091574494,0x11e420c005b0,0x209001e0af5e4004,0x41808724030,0x192522aa4,0x2400230fe2b13eb663c915,0x1000c807a39,0x6b4a00,0x65452f31,0x9c27800172c006c80,0x4b32c0762ac20018033,0x39200050b3c90091d488,0xd2a250c600c215,0x19500606484,0x5003d800,0x101a9c5,0x848c0ca88,0x4190a5412a14a119,0xa2400990d047,0x10000aba,0x96a40002df842d9,0xf85745a005c1dc20582780,0x8000227a8c8f1,0x1809b000005d108,0x715805827a4,0x852a006c80,0x35106546003de4a85,0x23c94,0x2389c5,0x98208ce4c08,0x4c631542225,0x3205e654400,0x1554d6a6d,0x22ea2494,0x104878319e913057,0xf0570b04b31154149c5,0x6b4000baa,0x209232500008d2,0x91440cc0792d7920d54488,0x5807c400,0x600225180331789f,0x600104a4532a00056500,773,0x102c11c00c03d84,0x10a06823bc90f06b,0x12b52110078012887,0x8294c08,0x96248002e13db69c5,0xe84d84106274a80,0x3f236421c5,0x12d1804f,0x1454b2441c90000061f765,0x3a45e1fc9416c03c9,0x52a10000,0x8920010000aee,0x24e9449891400f,0x605e23d829c90882400097a,0x192f244000a84b,0x164a408009aa8911057,0x256800002ab8004,38528,0x30b8000b4e7930144e25c20a5,0x3a13d36c8500b64f488,14484,0x9ac40181900b,0x41f20041e90f063,0x60194f287427a25,0xb04b28824208,0x1f202d688,0x3a9d12106494,0x180400f240205,0x3207e90000b66,0x8081709f324e280,0xf0633010149c5270bb,0x28002209,0x91423c9,0x22514847,0x2082b00000527729,1072,0x1aa09192fc45c84,0x1e09728824200,0x20a42ba09002803e60cab89,0x2104b85,0xb84f41200418,0x50c4806000049300,0x63e4881609b,0x30714000c0e,0x6815c0248aa100135,0x22a801000061130,0x26d232ac400f91784f,0x16a4d400099a0a847,0xf244c25c4449,0x8001a84,0x40003419e498,0x20702da091404b,0x13f4714e28ac3598,0xcfe1700b1000074b0782bb0,0x41200069d195,0x2a037a242612cc00,84628,0x56d1f200a080090000b3e,0x11951221c280,0x99e1084b002c05e794000c82,0x2800f48482384,0xa0a00f8c81f8f90d04b,0xc2400210480,281,0x35080005ab09c078008724000b02,0x603817c0639],0x16e40009d6)]
set_option maxRecDepth 16000 in
private theorem ok8 : rangeCases 21 (rows8.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=21) (by decide) mask_valid anchorProof rows8 (by decide +kernel)

private def rows9 : List ProgressionRecord := [(690,[0x24790002c08600ac200,0x200028010a815,0x144989892324008,0xb662480,0x962003e74a94,0x20938b004c02c34c55,0x42b90072bc88,0x41250040,0x182829412b255680,0x8b4208c3f8dc4b88801156865,0xb5382909e00a765,0x10709a829,0x10780ecfc9c5,57984,0x260be8141aa45,0x20a9c538a0543688,0x1c90112602150f05f,0xa4e0002ea8861ae5680,0x1f09fa24a40,0x2001f9138771400b,0x410000509305,0x42a005e03ce2a5,0xc2a0004ff6ed,0x94600195049c,0x2098079c1d80f,0x7920005fb0005200063d119,0x180be5104a15,0x7816c0295,0x8394643880,0x964404,0,0x1048a528824442d,0x602dc0b321c45015c6480,0x1b402c90b84f,0xe2e150002f98000a220f05b,0xc815800122c10014,0x390363201600400,0x1a8b051c29,0x3c4854278c81f84000266bb29c,0x213821306b80,0x281f0d600000cca,0x7000c9,0x12155c9f1,0x8263c8bc2780,0x10484002c0c600043f04,0x4000c05b,0xe0882f800172410000d72,0x3810780fc000d0a,0xe000002e5840c9,0x2ca820b03f989198c3,0x4994128240009d6,0x6d11e544c17e36d25,0x1508e1708f01f6800c04f,8713,68232,0xa83b9d900896faae9,0x455592280b71e4a189,0x194004,0x2224a2d,0x14e6a0164ac9,71296,0x857368001154f24000b5600000425141801b,0x412002c15c2609,0x46a7140a80,0x250ae10000d8a,0x50208572000481295,0x562270b6ab4400150870e85b,0x843ba0938a0005ad4013887,0xb2434bf13b270000c2e,0x724040,0x201464a12429c2109b,0x38a115c80,0x16a00047f00,0x800128742d9c0c05f,0x5406c6a30c7617db694,0x290360004cf00019042224989,0x340ff82402c9,0xb82bef900037880135,0x8b24b4c0,0x800000d46000207896800b84f,0x200074278a02faf5,0xe2888aa6e4200,0x389150480,25736,0x220902a62401c,0xd01d80002e6da80,0x40714,0xa07823989,0x3c4000b020070000982,0x502305,0x24c9400020498280,0x30541200400,0x155402093810407c3d80,0x2095d200404],0xa500028b8e488000005db209),(870,[0x10988d82b80,0xa80da88028016910a8582780,0x1602f001944205,0x4281324f1be1b40008fe,0x20499,0x2000000293822c9,0x12a420024,0x12b6024,0x2501e280ae11400,0x2a2940239,0x900325,0x4660288,0x164ae91104b,0x1500a2004,0x5825808011200,0x1ec80,0x1091404,0x7144065,0x2e540882b8bc3980,0x800224,0x8012b40245,0x4472a25048982d84,0x25908200609,0x9047001a0b6194f4a09,65540,0x245800098e3120005a700,0x8270aff24cac0,0x1b680,0x1064600ec5288,0xa25e48f9,0x400030b982c79,0x140d45386d,0x992100a80,0x15742b13e928cdf5,0x5929020010863,0x412260be10e29d9,50308,0x280010000a36,0xa03013ce288,0x64a0941200ec871,0x10000c92,0x4048a905406c006027a8,0x571006e56488,0x803b29c9,17433,0x6d89245420c91705b,0xd4208f574a80,0xa3a90f06b,0xbca824200,0x922a88,0x138570010ca80,0x170ae00882fc0008ba086240519,0x21f9015e400c9,0x3e22201c5,0x4018033,0xab60c88,0x104c01187b,0x23768001b4c00055100,0x413124e28d40fa09,21,0xe2a432a1344a80e04b,0x40992005e1cd048702d84228af,0x2e13c40783180,0x4076890f847,0x2022c91380f,0x9154000c5e1488710857,0x607001400f,0x2802a22ec8a007d6d,0x120851154e488,0xb84f1c09bd5a000409001087b,0x58f083e23241484,0x23680508562aa091505f,0x44801f684,0x600cc0009fe,0x34a8983f8017037],473)]
set_option maxRecDepth 16000 in
private theorem ok9 : rangeCases 21 (rows9.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=21) (by decide) mask_valid anchorProof rows9 (by decide +kernel)

private def rows10 : List ProgressionRecord := [(930,[0x1f08e1032869,0x80e0021e215,0x23052a210d6f04289,0x10c1e4d25,0x1809c078801195189c5,0x1f106a3c44c1fd42a05,0x40b85745a230e60a421c5,0x116800115410e480,0x8548c8060a134480,0x312f180f01d8ac539c5,0x800d4bc9,0xf12288,0x7800230,0x160960181c5,0x20a800124c00058f0a5,0x2e14e90580bc404,0x8545c8a027bc,6144,0xf05f1107f00f036825,0x98c4cc2bc5c1fd0aa45,0x44f500020c80285,521,0x3a15c208412964000cf2,0x14bc8240009c2228bf,0x41c90e05b,0x245001104a09,0x8210a84,0x715e0004a0004a900,0x1d95800,0x1000084e16057,0x3c083c542815,0x4710800061f305,0x20901154000da6,0x264880d057118730d05b,0x1448ec1580,0x18908222aac9,0xd68001a0c3318626016012c8b81b80,0xbb28242612c0209,0xcd28266480,0x104218c000b7e,0x7b2100289,0x1b42131,0x3578003e11c00097a0c047,0x22c9104b47480,0x1e0c6c00008d2,0xf0be58c2245,0x20030,0xa04bac91046504ec9,0x1f9082b0b600045d2c9,0x9c2d88d2a0116bc,0x146c0006f72b9,0x144ac9602d4000d8a,0x1f90b0470020a6ad0e84f,0xdda1a08e21e0842fa45,0x301983faaa00074b04,0x10000aab91480f,0x122cf02065,0xb057c12f186f1,0x323bfa870359b9,0x7960280,0x1488742a1376c55,48,0xcca06a3c0bef244e03e56919,0x40c980ab24000c2e,0x3e15c200,0x814148b9,0x893465048000038f80225,0x16254a80d922002c9,66692,0x25a00069d209001003c],60),(1110,[521,0x40a0034a09,0x72d0538d6aa8980580,0x101004008200009aa,773,0xa8a5290ab0e85b,0x11a406e5,0x83c07671504fe545a100239,489,0x5206c000b4e002182cc9,0x3411c0415,0x220ae855f88dc1980,0xf9148871a05f,0x102801000000b32,0xec078ac07915,0x542586576a00149c5,0x59504,0xc121942215,0x2c9178570076401c9,0x4e26cc484000207a1680,0x100004a30150002ed841e9,0x46d081c0960005d504,0x1a0b64b4000b5a,0x140c00581ffb2bc15077,0x96bc9084c78a8d9,0x14bab47e0ec9417c0a80,0x8c801106b,0x45920006d324,0xf06304a2f15671414800a847,0x59318982a03b480,0x6c800002249c4a851307b,0x324c080f047,0x208c358a80d880002e883684,0,0x393ab60284,0x5c278b5091e4000aee,0x87245c80,0x1801b412103e15c74865,0x19508200000191c03d488,0x2090b047,0x2e54280,0x38a00c498913863,0x455504a00061700,0x8921000001ae400074500,0x601cc4217c02e9,0x196c121688,0x57b8989,0x101e0ae6242e15c022d,0x5c9555002020582b8f91c82b13047,0x109d824000d46,0x2e15c208,0x324208,0x1db62abb1,0x1f9002122a45,0x107c8843d8b91787b,0x2128400012c41208e0078ac9,0x10ab891f0f30820000,0x7245a825,0x7643884],0),(1230,[0xa8f4239f1,0x1602f60fc42209,0xb8179c51904f,0x74b99019a44479,0x30541200d6b05,512,0x2c78000962,0x4640080a847,0x10341560005150743188,0x2a11c2e13c040,0x21d91400b0d24645e0bc000c22,0x3c18c00b01780,0x2f0e66252280,0x209008249884,0x50000b2a10ac52c80000224864d89,0x414057,0x1828001094000463231,0x3a16de4e890002c0824c9,0xe24409805801800f,0x7e5048ac318001444814000c7a,0x3903610026d,0x1215bcaa5,0x1049f1083509e824c4c79,0x20932a0020f1,0x47976a0102d19,0x5418c0a84,0x170a3113e400080e,0x85421b9,0x454648048a1e0c60000093a,0x81700b00a240215,83072,0x1715028ac39ec9,0x4aaaa54400,0x6a9b432a151606b1e03b,0x90470f04738a111c88,0x886100d4000e96,0x8e4000c5e00024082029,0x80005c9134318782d84,0x1385700c0f288,0xe2421c590a00051700,453,0x101280010b40004eb0c9,0x8b422c9,0xbc398982dba90b047,0x1ae400b51105f,0x2248d81980,0x22a84220fb1920004d504,0x73708,4,0x43f1f1,0x906405b9,0x9d48a840000047f08,0x4120026ad],0)]
set_option maxRecDepth 16000 in
private theorem ok10 : rangeCases 21 (rows10.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=21) (by decide) mask_valid anchorProof rows10 (by decide +kernel)

private def rows11 : List ProgressionRecord := [(1290,[0x48205611c0041783b,0x194004,0xb9e00208ace9,0x7e21b43411c004,0x1ad43488439f650002d68d680,281,0x2c48ec558f923200f286d,0x200014a400e484,512,0x405423cc90b04b,0x54a1e08e106817c8a899,0xa3600a1400084a,0x2b14e0940245,0x1311104f,0x5724540209330af,0x122801d20005150742da15,0x45a10caa59,0xa4413083840f05f,0x814200,0x4a90002a104449,0x5920136c6d,0xa143e1ac3017c5a88,0x1000055d04,0x264a75100004b14491587b,0xbca4b401d9,0x104800106dfd51880,0x25e800860b8254449,0x1107f083001f32636a450e863,0xab5048bc1b80,0x40002848989190820000c56,0x2e0d715401d9,153,0x21508222480,0x2cc8682dc31,0x24508022480,0x224a2d,0x842bd89,0x6a0242a09,0x1922940115,0x189000007510b5,0x2150002678018,0x2a10e002000163d7c4030,0x2138000b26,0x9fe82a1a54280,0x648a02bc551384f,0x10fc203480,0x28c8ac3d80,0x800026488,0xb12824206825e99,0x64995],0x27582e13c20a80da45)]
set_option maxRecDepth 16000 in
private theorem ok11 : rangeCases 21 (rows11.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=21) (by decide) mask_valid anchorProof rows11 (by decide +kernel)

private def rows12 : List ProgressionRecord := [(462,[],0)]
set_option maxRecDepth 16000 in
private theorem ok12 : rangeCases 21 (rows12.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=21) (by decide) mask_valid anchorProof rows12 (by decide +kernel)

private def rows13 : List ProgressionRecord := [(546,[0x2200ea89c23fd9,0x270c631610,0x14922300051,0x2548089c9,16,0x1305f0f05300024980051,0x32146804e1ec02e5,35968,81,0x25a40008509047,34793,0x4b40379,0x1682b67280000,0x3220042cc90110b690,4108,0x58012cc4,0x1690a2400511,0x14540228915,0x12f4300419,0x180005030000027093696d,0x827c9ad,0x8209930b4e490,0x1824005829c4,0x3da007290,0x55b240000a2e,0x4666490,0x1cc800106c00000b5a,0x8104c290000044f00,0x4c05c82c8a2b2400c,0x14000962,0x194042d20001a805,0x119b13a54000,0x11148051,0x1424000169,0x164c00000aa2,41,0x88004e1cc0619,0x4c10942390c7d90,0x1010863,0xc1d200010,0xc05f0d05311873,0xa003e14f56b11,0x940789900f15000,0x3812c02c9,0xa201e28c,0x85a824800,0x187d46400c,0x98059000464ea9d5,0x103c000481209,0x36496b49,0x410480540b0005823991,0x101c33429d9,0x1440008d21584f0040d680,0x7a3ac8cc45,0x8800800,0x46d1b0a3,0x5b46ca09,0xe290d2a500008fe,0xc900034280085,0x200041ea80,0x1443812d60c,0x1e0a7ab4600,0xc14c8b510030ea80,0x393b148005,0xf6800c05f,0x3001e9,0x9925b4807029ac,0x1a16f480,0x832016c8000802890,0x6454490,0x607000000055d0842f90,0xf2460069200000b7e,0xc1381b,0x2aa96d5b20160a439c4,0x3944c800f87b,0x1448023200067f4b5,0xe15148a03b805,0x1f2009a8c,0x1124b96210000004a90c,0x80dc1d8c9,0x220e600062b2590d04f,0x2c001309631000,0x1ec8c,0x403083c5,0x14464ac9,0x880006412ad,0x16d18145620,0x4131002c09,0x3088761cc6101704f,0x2d10d04b,0x5920004d500,1769,0x2c12f648a03f9c90000041b00,0x16643811c80c,0x2c005d70490,0,0x8000e0471e0eb,0xe5aaa0080c,0x80000028a8029f91800e496d,0x214bd50000068320,0x7d55842200,0x3068010,0x745392324c8c9,0x8081910f853,0x322008209,0x110b685827a0,0x5112da016880,0x160001bc48d4000,0xc2db14402d90a20000085a,0x4003248c9,0x58014052d,0x45581201a8969,0x10005b400582380,0x26080000167c019280,0x62200000a16,0x45d20,0x2c0002e78b680,0x1400f3b25b4000b5a,0xd94032900466200,0x464ea8c400004450c9],0)]
set_option maxRecDepth 16000 in
private theorem ok13 : rangeCases 21 (rows13.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=21) (by decide) mask_valid anchorProof rows13 (by decide +kernel)

private def rows14 : List ProgressionRecord := [(714,[0x106c40009445ad9,0x50a00728c10053,0x94438c93800059f0c,2048,0x3001400a00be09,0x16d5ea0004e110,0x100002cc87280,2048,0x1d148c80,0x30700009fa,0x1803828c9,0x601efa280,0x1ab400c00d80,0xa200056500,0x685218246499,0x2548010307000c,0x2758b6815,0x3c9f2a003414c8011,0x7240205,0x2d4a8b221948455,0x406c80,0x1c9592309ab99,0x53120004412c00099e,0x7000702980,0x31200029082a03ccdc5,0x2e89ed,0x18bc194010,0,0x42c480,0x518a200e2935,0x110030c4959,0x19319480743580,0x10640001385b,0x6d6a2300195,0x5e27c03c5,0x28c6a00088d900214600,0x10a0543280,0x1e2815,0x514120081c1300b,60556,0x300a688d91,0x4000b84ba8192400085,0xc0e0000059500,0x7da0162a8b43580,0xaca0080039201149c,0x180004251c13073,0x28186002ad,0x1800061f211,0x592002880,0x60041200060d0d900025880008aa,0x115428850258783180,0x6001e9,0xdc8038002890,0xe28c9,0xcb320064800f04b,0x2c13c0008ba1800ea815,0x17153a80,0x4643680,0x18b9403c520021480,24941,0x31144421cc800,0xa04fe49,0xc0003628000caa001b42e13c00c,0xce8b915128a44180,0x19298,0x385b40290,0x10b46000c,0xcc178c1d00f0040000aae,5148,0x19fc00063d0d40b90,0x103da00000e8a,0xba202768c,0xb69c0001410,0x21138b6668c8012873,0xf05356230000d3a,0xa8b40b8c,0,0x16d2624008f450002c780419,0xbb2e646000220004c1639,0x1d1c6a00062b10,0,0xd065920002a6d3800043f10,0x1587b31202e2869,12,0x36f800084e0b04f,0xa5e2032428807b21c400c9,2048,0x101f05f19200289c,0x1920004631746f80,2918,0x11947200c015],0x16d1087b00302e16d1880),(798,[33733,0x1423264400ac2f815,0x42500,0xcb22b01fa248079,0x1c291930832280,0x2b2210f6010480,0x10001456490,0xc04f0000045500,0x7298009d5000,0x11a401214,0x12d4020,36,0x144ca80,0x2884400a825d55,0x4000600bc8004000048118,0x2c09e8442e13de2a11,0x794648010873,0x2000800,0x5b40011,0x51983200051120,0xa013c80010a9064a11,0xf1022008209,0x373024000,0x100e04f,0x40ea90,0x3408e0042cc9,0x8cbc5,35968,0x816c96d,0x10480016049d414991,0x2900e06b,0xbe61d88b00a1440051,0x9c3180,0x4e10513921c0a600ac80,0x8005b9,0x3d3054610,0x24304562280,0x400051,0x16096294c880,0x4452da1a4a00,0x8000001a0cd240419,0xc8803000000b66,0x40a028c80,0x104b11,0x36400c92b200ec90,0x3000000,0x164c01014c326b44280,0x5db10,0x1b1442800b04b,0x59f0c,0x2908325c401690002e594a8c9,0x4e1cc36ad9,0xa51928140100a047,0x983db850a2324000916,0x928c98,0x7aa808c80,0x764a0c9,0xf24c19100022e90051,0x41da4000a520f84f,0x18281440119,0x2800000ec2,0x48009aad9,0x8088398f1,0x38a000159,0x20894728001274654000a06,0x172a11,0x602996d000145005c2880,0x8cbc54032401d1,0x782fbc5,0x2da008351,0x10a00e4ad9,0xb22807ca0,0x40ec815,0xa0a43d80,0x8142880,0xf1400041250020,0x1440209,0x19c80592006c829,0xd44014,0x2bb8020,0x1800023f836ec90003668024,0x19291000],0)]
set_option maxRecDepth 16000 in
private theorem ok14 : rangeCases 21 (rows14.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=21) (by decide) mask_valid anchorProof rows14 (by decide +kernel)

private def rows15 : List ProgressionRecord := [(966,[0x192b0c480,0x70014312000305,0x2090b84b000004eb0c9,0x39400602780,0x101084b,0x1e302400c9,0x8a30640005,0x1381b2801401c,0x58a54d68c,41,0x144664b99,0x4190c938f14a189,0x40ca80,217,0x28c800146c454b680,0x193b15a480,0x1a8803b2b0028d9,0x1538144800,0x9640119,0x1b2144046d,0x21682e14c0195,0x80050002e5802b99,0x14969202642880,0x3017c4280,0x3a914a0004e1035,0x1307300024c885,0x600fdf88682780,0x38485100029788355,0x4218d61c1585b,0x8502a008189,0x49d0f1000004bd4e9,0x693b665a805,0x1448038536c80,0x964e00,0xf5482c,0x843590ba28c47017e88851,76944,0x6aa41600,0x38008c96d280a428bc5,0x180be644010,0x10292d,0x45138ab000d9,0x2090041ec92d,0x3240070298c90003328010,0,0x6027bc5,0xa28900b00280,0x2621c428800e05f,0xb0029c8d20005bf10,0xb68022a00a351,0xfe4e14,0x357b27540209,0x40005c2980,0x192716100e05f,0x7545405c0175,0xb3200040900,0x59a440001287f,0,465,0x10892d,0x58006a1dc000b3e38024cbc5,0x824014,0x2c90002129614,0x3d900a9b40051,0x2320006231400700169,0x8a2b0039900324800,0xe1401d500144000c1a],0),(1218,[0,0x13248c86825995,21,0x800832014000a36,0xf6d910040c880,0x880064c450f8470f05b,0x8800024,0x103124643013d200,0x1193124060c9,0x111e48002b1166499511887,0x754000,0x50ea46a0ac00fc4790,0x36811,0x8003127252351,0x1897aa02cc80,51856,0xa3130480,0x4000a853b55,16,0x18d400001954000683001801f,0x201c46c8cc61a11,0x192220a60005ad28,0x1c0b600000aee,0x1201100624000cfe,0x220e710028,0x7aaf1436ec5,0x99005b400e5,0x2daa1ea9d9,0x5110a047004000c9,0x940780,0xf646029c0280,0x20014010,0x2da02200018bcca6e2851,0x5b404c9,0x3814e0c80,0x824da200844,0x278800101d0240071,0x20003817f6280,0x351322022609,0x1985f2ea4223d5,4648,0xb40bd19,0x3c14c64a8,12928,0x440b84b0a04f00364f680,0x1592000064d06d,0x1450085,0x16d0e04f8800000a2a,0xd05b0b84f,0x25988a5640209,0x11aaa014000832,0x34480,0x2679210],0x48003e1cc844),(1302,[0x1591922b0fe26564bc5,0x100000000a16,0x89752a09,0x756228000023180005,0x3e11ec8a95,0x88a000004e10b41580,0x517b2894b680,0x2888e500000565015,133,0x1a0a61709e00ca80,0x3ecce9148738520004fd0991004f,0x6000142400000b5a,0xe053004104b51,0x12d3720008d6d,0x23200c8989,0x654000982,0x2d4f6a11132008c90,0x1c50ca014000bb6,0x3d5201d0e600010,0x100d04f,0x401ccd680,0x2811c8c900e05b,0x107333a48205,0x304801b0a311073,0x312715e2b85,12,0x702fc2d004c40085,0xa522b20005ab00,0xf14780fc029d5,0x60700013341440078398c9,0x1c50000000952,0x12040072971,0x406480,0x7268c80,0xbe6513d14000a06,0x52f548000e053,521,0xb6a09,0x1f88f1,0x6540065,0x35a1c0d7024783ac00084e,0x6540ad2d,0x7da1f08e000880,0x8115792044000b26,0x8fe4da2e442d91,0x702d94,0x3d90003e68000c560002248f480,0x1764000,0x15dc0a40119,0x64803aa46442a11],0x1aa85c2da0)]
set_option maxRecDepth 16000 in
private theorem ok15 : rangeCases 21 (rows15.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=21) (by decide) mask_valid anchorProof rows15 (by decide +kernel)

private def rows16 : List ProgressionRecord := [(858,[0x2011c589,0x7030e4b4,0x2168051285b,0x10d490,0x7045432825,0x1951484,0x21924000a22622845a10,0x71625e28c,0x22d0210,0x95a10748c,0x204b8a40200,0x280e61021ad,0x6222209e31a38,0x10098d4844,0x402000002848f484,0xb8a40600018ac014244,0x22ae0210,0x2e11c36a09,0x1607f1b240234,0x91618914c890,16,0x156d89,0x103284,0xb68413240200,0x20f24844,0x96b05118630d053,0x44126e5a04,0x392264fc84,0x2014421c5,0x68180ae724000946,0x80004c710,0xb9e6920005db405,0x3684572402455,0x11c48582b901c00f,0x40206825825,0x4190a46e26dc2c4,0x51b0420e0e4991,0x115522b4,0xc38a8a42e14c210,0x102410e484,0x400a108011,0x1a07829841187b00027e82209,0xf14000b2a1321080c,0x25ad24210,0x1c908416890,72704,0x8846da82463a9,0x3808d2c4bc91487f,0x11508394b684,0x40600,0x21019200048104,25728,0x80001574e021d9,0x340c057,0x6d42349,0x379712102813e2ab8,0x20001d44914210,0x221032cad,0x9b424408f546a06c00c,0x1008d002905920004eb04,0x1bdc1000c,0x68430add1,0x8011001b4210,0x854806829811,0x3a16c81c9,0x7ad00038f8204,0x3470410890,0x32e2bd1,8841,512,0xca1f0ee0a40884,0x89008d2200,721,0x220922a645e484,0x305000297808a45,0x4472000455001d20007610982f84],12),(1122,[0x2000131c108011,0x7442005187024c9,0x112290,16,0x1010a0448399,66060,0x302389,66692,0x1008805,0xc4a1a4610,0x24520150a6100290,0xca3021c,0x95e28a52000042d04,0x2d68d490,0x421714e3c5,2060,0x63b490,0x406ce19,0x105003e2484,0xcc4598,66064,0x1c0a6194000d0a83200e4050c053,0x8215404,0xa94000c56,0x420324218,0x14000c5e08602611,0x26484210242100b04f,0xa21020c,60048,0x202918a17484,0xac8d91188b,0x914c04,0x44a703a16e488c,0x8014210,0x307240005,0x6aabd4604,0x1c904a00071304,0x18103690,0x16d504021c5,0x25182355,0x42a6141c,0x4134c29,0x108042ea5b5404,0x102e13fa898,0x17486829c4918108051,0x610232005a03c210,0x48a5d4f484,0x1839200052f04,0x4e06c2025,0x1824001189200065310,0xb681108e6481c,0x39230828,0x35262d680,0x89a68c840b84b,0x11206b40069,0x80a407841ea108419,41039,0x2935a6b42051],0x98478c),(1254,[0x1a11908644804,0x1a8a45168a70c05f,0x442210210,0x41e4840a2002884,0x65250834,0xa3408014f4c55,0x2289812764c4c85,0x1ad0050216d,0x52ad02355,528,33333,0x800040f1448a408c84,0x48a4b4acb4,0x122d1200a4f490,0x201e0a6500211,0x20108180003038000b92,0x1890ca914204,49673,0x34932a3c654b4,0x2c15c8051,0x7442e14da1911685b,0x861200,0x1498081509e402209,4,0xcf208114490,0xf0570a2715a025,0x1021e9,0x602275,0x11a00010640556890,0x40a003c14da484,0x13096413684,536,0x468404a03c224,0x8624e290,0xb847281006c5,0x72420582b84,0x4ad02181d2624a04,0,0x22a1064800169c602329,0x200a426c5,6656,0x8724f890,0x30d0000ef2,0x4668cb49,0x402a10804,0x1ad68121aa29,0x9481911587f,0x55a014a21100032a8018,0x341a09b,0xa9400085a22a000884,0xa46c825,0x682da2500250ae21420702784],1097)]
set_option maxRecDepth 16000 in
private theorem ok16 : rangeCases 21 (rows16.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=21) (by decide) mask_valid anchorProof rows16 (by decide +kernel)

private def rows17 : List ProgressionRecord := [(1518,[0x1cc1211c04,74424,0x1070824000a5e,0x36294,0x144522703611c04,0x80004bd0c,0xe00294,0x402a13c28969,28,0xa52811c245,0x5b310052700245,0x3642449,0x312d241494,0x403284,0x2004400087e,0x324e0e9,0x1055ec84,0x20290ca122490,0x4002ba9,0x412725ec989,0x70014204,0x1000022a820001354020a84,0x106c4023c5,0x805105200058f10,0x4021c,0x2ed9c2ad,0x65b04,0x402813dc10,0x512284,0x5021c701b4e484,0x28904be54800,0x2000146c0006cd38,0x3020dc5fc09,0x402115,0x110003698010,2180,0x8002245,0x701b4e29c,0xb7e0002e58004,0x2b2644a2e9,4,0x1136989200a60480,4],0),(1914,[0x521000090209047,0x19110a170ae00044f029,0x745214a4210,0x32a294121012d71,0x203640280,0x1102169201a40008d2,0x1ec623d508755b280,0x43920004c110,0x652010e4a45,0x10804052825204,0x9110a84,0x20794210,0x6b52331242011,0x480947015c828,0x106484,0x44085b5ec995160a7,0x408150a610b6a05,40,0x1b4210,0x2101800f0220440191,0x48105822c8305,0xea43284,0x1008a0804,5124,0x144a87927144c05c804,0x3e16c0890,0x191392766216d,0x810000c92,0x40e480,0x100008ba00028b824c9,0x1ea400097a05200040f28,0x4471210000916,0x90243414c0009fa,0xd8a20814760cc804],1529),(2046,[0x102d27242589,0x5c2b84,0x194843d20a512a15,0x8101484,0x8e64f4a69,0x122c1104fb1,0x10528d9,0x204b4c88c9,0xa08548a0036a45,4,0x150a6794210,0x8044221080f1,0x231164023c90e053,0x802508a2616c05,0x349008714521cc804,2614,0x42282400093a18100008aa,0x2702e1455cad1,66052,0x432291b680,0x215201072805,11093,0x625349000022283014c2029,0x4c13c90b847,0x45420c9,0xa5e45210e4805,0x464e48b5,0x40216d,0x5f52a9514bc5,0x1204a11,0x12847330240389,0x43908e24000b9e],0),(1326,[0x3060c181060c,1548,0x8183040c,0x3060c,0x30608183060c,1544,0x81830608,1548,0x40c003040c,0x8183040c,0x3060c,0x183060c,0x182060c,0x183060c,1548,0xc103000c,0x3060c,0x101000c,0x40c103060c,0x600183040c,1548,0x1820604,1548,0x182060c,0x3060c182060c,0x60c183060c,0x3040c,0x2060c,0xc183000c,0x183060c,0x1800608,0xc182060c,0x40c183060c,0xc183060c,1036,12,0xc1830408,0x183060c,0xc1030604,0xc100060c,0x103060c,1544,0xc183060c,0x3060c,0x60c103060c,0x30608,0x1830608,0x3040c,0xc183020c],1548)]
set_option maxRecDepth 16000 in
private theorem ok17 : rangeCases 21 (rows17.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=21) (by decide) mask_valid anchorProof rows17 (by decide +kernel)

private def rows18 : List ProgressionRecord := [(1482,[0x1b95a245,0x41223f694,0xf15004,0x892d040c,0x1a000169c80561ede29d9,0x915a4a0,0x344120004250983b88,0x195000,0x34a99110f44420,17353,0x81031a20,0x202a13c010,0x845a488,0xf68c422a946488,0xc02f88,0x2954051a275,0x1354204625,0xd04415,0x18822494,16517,0x2008a4,0x43c568506099,0x48b04b2a009427e04a0,0x5c29a89,0x3013da08,0x87925b4000cca20503ca0,0x4646209,0xb05348a21a08,0xf14608,0x42000026394480,0x7da803c11d72c49,0x2042200071334,0x5db3c935a00065508,0x1000065b5ad,0x609910d03288,0x4340124696e89,4132,0x35a0004ff0982d88,0x40d3c4a0,0x38a724608,0x102100c,0x180bf0002cc9a1c9,0x10080c04f,0x14b500743184],0),(1794,[0xe0a0888b1c0c,0xa40011,0x88821c389,0x1c080a847,0x5871440c,1080,0xaa21801428bf9,0x1c080b847,0x559a540009020000042505c2788,0x30b690,0,0x48b10408,0xa0078b024416d,16857,0xe03f8a02bc49,5652,0x28912857,0x828e0000952,1068,0x5220521de368602ba89,0x1111462c,0x117000614,0x381031609c27c09,0x45200e2bc5,5700,0x20438,0x58279d91eae160b5,0x181c08e00062304,0x42c201b5a480,0x6070b83f991,44,0x701409f654408,0x58824008,0x14096b1568c,0x19113201a4a25,0x1021608],8),(2262,[],0),(2418,[0x204589,0x2888105a6528c,0x1682b0b84f,0x82428811,0x308844c9,0xb5a10015568c,0x104a4500c446085,457,0x6d1100004c108,0xa5a2002b25,8,0x11222c05,0x3614632400099e,0x3040350000051b08,0x6c9593b24000b3e,0x181c3020542380,0x72880f8536da000593119,0xf17ca8e5,0x8052214408,3242,0x32c451220426d,0x4cd0f07588,5,0x2d10ca4122c49,0x17ec20000b66,0xc886d103017f295128b5,0x811484],0),(1938,[],0)]
set_option maxRecDepth 16000 in
private theorem ok18 : rangeCases 21 (rows18.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=21) (by decide) mask_valid anchorProof rows18 (by decide +kernel)

private def rows19 : List ProgressionRecord := [(2346,[],0),(2958,[],0),(2622,[],0),(3306,[],0),(770,[0,0xcc9e500021296aaa9,0,0x364000,0,0x6a4000926,25216,0x1185b000004fd00,0x2a928a00cc89d,0x6451187f,52352,485,197,0x58278011857,0xaa400d9,0x2e15d4a80,0x2f07600b480,0x2c13c01990ba7c400d9,0x132000145,0,0x4490000814000,0x3140001085b,0x665cc80,0x4e90001ba80,41600,0x16a8c5,0xd646280,0x194800d04b,0x31574800f057,0x1ac800d057,0x39918a2d403c,0x2c15c6c80,0,0x16a8582bb59,0,0x1cc80,0xb542c15d600,0xb54000cf20000064d00,25216,0x1695acf05,0xdea00005d,0x34e8cc915,0xa94000,0,0x3140569,0x5c2bb59,0x20c8c,0x862bc628582380,0x4a4d4000,0x1185b0000067f00,0x359000000c5,0x36402a9,3142,0x375005155289d,70272,0x314000,0xaa46c80,0x5140359,0x255b2314000,0x6b2006a21c000,0x20c8001d14894000,0x33880,0xc500314000a4e,0x445145,0x1ec8000054000,0xe6400c5,0x3164c8000664000,0,0x5140399,0x2a900664000,1781,0x3663880,0xe86b0000000,0x2050d057,0x3a11c00c53e201ac80,0x454000,0,0x2e13c3e1ec4c1cc00001274000008d2,0x6cb59,0x54238c500005a80,0x4a00521cc0145,0x10641755480,0x1eec00000b7e,0x10fca95ba80,19584],309)]
set_option maxRecDepth 16000 in
private theorem ok19 : rangeCases 21 (rows19.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=21) (by decide) mask_valid anchorProof rows19 (by decide +kernel)

private def rows20 : List ProgressionRecord := [(910,[0xb00545,0x1b280,45135,19584,0xdd40199,0x882380,0x40005a85d,0x1507300006280,0x41900,57423,0x230ae1e08e8000c,41600,0x98ad646280,0xa320000c50e847,0xe2a005e0ec020,0x6280118870b84f,0xc9d2000199,0x200e873,0x2950000000,0x174945,0x1e500036c80,0x6b25140359,0,0x7940199000004d500,0xea500682b8d9,0x2d500314000,0x2d200000,0x2a500dd42e80,0xad2016a80,0xa3230000836,5632,0x2000006280,0x18a30000,0xc22000004490011077,52352,44,2582,0x4617c128011047,0x12e80000341800085a,0x1b500b000c,409,0x14500022e8000,0xa8a00059500000061b5,0x1ac80,0,0x2a11c3a11c02a5,0xe00f945,0,25260,0x250fe006280,181,0x18000745169,0xb55acdd9,0x6d4a2899,25216,0xaa400010873,90437,0xf64cc8fc2b80,0x2d98000,0x18a00000eda,45135,0x3a1af6c80,0x36400a847ad5,0,0x66460018a005a80,0x1f0f6004a13c031d,3326,0x521cc00c000000e01d80,0x314005d0066400d9,0x3dd802c,24985,0],309),(1190,[0x10940005f5,0x1188c5,0,0x4e91c057,0x2d936a000009aa,71771,0xc500aa400c5,0x62d91b20001e5,0x308a428743980,0x49918a015480,325,0x1cd42e80,1536,0,0x6b200000,0,0x230e6004c13c0465,409,0x5e7003320000d9,0x6eaf0000,0x1309600000,0x35900011a80,12,0,0x180002d9,0,729,0x152ad5,0x58f569,0x18038280,0x664000017ccaa40555,60,0x1ac8002a006359,437,0x3208000,0x1664000,0x6066400c5,0,409,24773,2638,409,0x1ac806ea006280,0x62aa90001ac80,0,0x1b50002e880405,0x23880,87168,0x8146280,0x4855aa00600,0xda85c2780,0x1b4c0064050000000fa6,0x27f8000,0x1bafa9,0x30000a22],0),(1330,[0x1cc8c50e04f,0x2e13c00c5,0x18a00a2945,0x1386b00002e80,0x2000664000,0x3850002cc8000,0,0xb640001b201000,0x13500006c80,66053,0x145006640259,0x1f0d6000195,0x2bb8461cc020,0x5b2005a80,197,0xc00199,0x80cc8782b80,0x332314000916,0xbc2d8582b999,0xa82b802d200da80,92800,0x40006cb1d0a847,0x2d5000005032d5,0x4743e15c00b5,52352,0,1536,0x1d08e01800,0x67f0984780,0x7c3980,0,0,0x5b2314000,0x6b2664030,92800,0,0,0x58278942780,0x332006280,0x1e873003140359,0x199003140015,0,1305,0xca9f1,0x60006280,0x1cd4000,0x33200000,0x2e800000041900,0],0)]
set_option maxRecDepth 16000 in
private theorem ok20 : rangeCases 21 (rows20.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=21) (by decide) mask_valid anchorProof rows20 (by decide +kernel)

private def rows21 : List ProgressionRecord := [(1610,[0xcc8018a01600,0x2d9008c5c280,0x314000,0x1000000a847,0x122cd646280,0xa321740375,565,0x174000,0x5b251400c5,0x1548703580,0x2678f880,0x5145c17c00b5,0xb82b80,0x32a00cc80,0x100000,0x3298000,2688,5632,0xb64000,0x2c002d40145,0xa82b80,0,0xd6402c,0x16c80000062b75,52352,0x6b200000a36,197,5632,0x8e200dada5,1029,0x8000f29b5,3254,0x4b20002c,0x5140a80,0x33200000,0x1990003da800c51a847,0,43087,0xad200f280,0xb0000],0x555280),(2030,[0x2fa80,0x2d928a264da80,0x8000000,0x20c8007c3980,0xd64000,857,0x80000,0x33201baa05,0x5d201ac80,0xda945,0x14500514000,0x17402d9010003a9,0,197,0x2d500964cc80,0x1acef500030f800084e,437,0x1064b480,0x3140519,0x6d40359,0x664000,0x2d4000,0x6b200000,0x17648e80,0x3e2316000,0x154b75,0x12c8000039386280,0x28c8c5,0xd65ac80,27776,93,0x28c825],25216),(2170,[0x1ac80132aa462aa9,885,0x8c2b80,0x122c01ac80,0x128c26400c11073,0x8320000d9,0x20500664000c5e,197,0x582385d,0x36ac198999,60,0x1ba80,817,0,0x34e8000892,0x14511047,0x5823b05801ae80,55996,0x54a0002d5,0x314000,0x1695ccb0,0x5a46280,3578,497,0x18a514cc815,0x6d4000,0xa28a84780,48,0xba00000,0x7c2d815],0),(2590,[0x6d52e80,0x1990000058100,1753,27776,0x14500000a80,0,0x664a280,857,0x36ae14cc80,0x8c40169,0x31d00019880,0x84e000006551b5,0xe04f00016a80,0xd6400a5,0x9847999,0,0x7c4000,0x28c80,0xd64000,0x19900033c88e80,0x202800d057,0x102888278c5,0x449359,0x14873000062ad9,0x1b6400743980],0),(2870,[0x1ac8c5,0x2942e13c2e80,0x274000,0x6656c80,0xc5005a46280,0x814000,0x31180295,0x3324d400c5,0xbc2d80,2688,0x84e01c149880,0,601,0x4c806b26d4a280,0,0xcc969,0x1bf4000405,0x33c8cc80,0x12c8fc2bd69,0x4c4000,0x9839b1d00664000d76,0x75251400c50a84f],0x1ba80),(3010,[0x664000,325,0x6640099,0x6d4541cc0000e873,0x314b4931,0,0x18ad663280,0x44f199,1881,729,0,0xd640199,0x306280,0x18a00000,0x582b805b200042500,0x5a825,0x6b2314000,0x1354002e13c0499,95360,0xfc400c5,0x794000],0)]
set_option maxRecDepth 16000 in
private theorem ok21 : rangeCases 21 (rows21.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=21) (by decide) mask_valid anchorProof rows21 (by decide +kernel)

private def rows22 : List ProgressionRecord := [(1430,[0xb84384,0x10149aad5,0x365c04,0x1156800b484,0x62999,0x20982384,0x8e020422a12b480,0x210b6aa46284,0x6045d200204,0x400028a89a841783b,7172,1013,35456,0x1022a9,0x4216c204,0x481040d057,0x314204,0x1ba84,0xb542569,0x5810200,0x314204,0x10ccb40b04f,0x428ab54cc841401b,0x4095a4000b92,0x41810204,0x2908e100008d20f06b,0x86646284,0x11ac80,0x8a94204,4,0x10a284,0x18a3142115,0x28a10000e8a,0x8aa5d484,0x2b48008302145,0x4d5046810204,0x2888200,4,0x51b0c5,0xaa420743584,1385,0xf87b0801c04,0x40000042d04,0x10628ec718a4398c5,0xc5e0003ddab484],0x26a10004),(1870,[0xb03b84080004250402a1154a5d,0x10000b7e,0x842d80,0x25e82041185b,0x794204,0x1548c5662106caa9,0x830d484,0x11c4205d,8517,0,0x10a2825,4,0x8f2f484,0x46b20955484,0x22d508d6400089e,0x95a44c13c204,0x1450010204,0x8a942499,0x302145,0xc51782f,0x982f800002168204,0x1020c5,0x83155484,0x20dc43945,0x47f07435bc,0x102000149caa420e5,0x8aa420c,0x9260803b484,4,0x23884,0x3142199,0x8941287c2d80,0x2040b84f,0x18ac10205c27ce5,0x6bb04],0),(2090,[0x5b2294204,0x422a10204,0x332d0200,0x8a840e85f,0xaa4200ce210211d,8409,8601,0xba4a284,13488,66052,0x1548782b825,0x2c15c000a5e,0x15a4000b3e,0x3590811ac84,0x2d50811a04,0x205423ae9,0x6047533a67884,0x1022d5,0x800067f04,0xc50810000a16,65540,0x2040002128204,0x55210000ea2,0xba4204,0x274034,0x582384,0x8102199,0x7c46284,27776,0x1950b84f0051422a9,0x2a90810000832],0),(2530,[0x131c664204,0x315c0c5,0x831422a9,0xe0205d,0x1e90b047,4,0x200010b401c205,0x41605b,0,95364,0x812b4945,52396,0x32508ba4204,516,4,4,0x80062945,0x2041085b,0x3a1ac00c5,0x81709e2d42325,9077,0x2c05e110284,0x1a1412000,0xc1a00e022a9,0x2c05e002e13c2145],0x54a127484),(3190,[0x842d84,4,0x10000962,0x20040a10000b1e,0x5d2109a8d9,0x214508314204,0x811fa84,25220,0x99c422a9,0x4dea12ec84,0x4114e5155484,0x41b2005211e0c84,0x2c10e113a84,0x100a84,65540,0x11c4000952,516,0x21450900000b3e,0,0x10000b9608aa420d9],53347),(3410,[0x13fc115484,0x810000b4e,0x428a260be115484,66180,4,0x270be11800,0x478cc4cc84,0xba4204,0xbb210204,0x18a10000d3a,0x102c11d54915,0x42d2002c11c204,0x31422a5,0x580bc23c,0x10000952,0x6625142331,0x4b104,25220,0x23884083140259],0)]
set_option maxRecDepth 16000 in
private theorem ok22 : rangeCases 21 (rows22.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=21) (by decide) mask_valid anchorProof rows22 (by decide +kernel)

private def rows23 : List ProgressionRecord := [(2210,[4,0x20400,8,1032,0x1030608,0x40c1030400,12,8,0x3060c,0x30400,0x81810600,0x1800608103040c,0x182020c,1548,0x1820008,1548,0x20608,1548,8,0x81830608,1036,0x103040c,524,0x608180040c,0x30408,1548,0x103060c,0x1820608,1036],0x1830604),(2470,[0x80b04f,0x3418a00a284,0xdea806288,4104,0x20600,0x8bb2395008,0x21008,0xc102040c5,0x52908,0x216aa0,0xe6a20425d,1056,1076,65544,0x18a0040c,1072,0x81021ccad5,0x10300405,325,16709,0x868204216c405d,0x104d40199,25224,8,0x115a44199,0x2c7840a44d899],4),(2990,[1068,0x1705f1021c00,0x104d4008,0x3591605b0002498438,0x664408,35512,0x10203a11c040,8,0xad23646288,0xd42fac,0xb04199,0x2c102e0be2000093a,8,8,0x2c00039b80145,0x20a288,0x2e8ac3f84,0x66442c,0x1020cc8c5,0xe0008,1385],0x40c51021608),(3770,[0x813220a28cc2384,0x3149a88,0x20000832,0x209aa0,0x8021748582588,0xaa4008,0xe6a31440702fba9,93,0x40983f84,0x5211c400,0xc500b54208,0x81988b,0x45d9106640115,8,0x208822c4135,0x81ca2040c,0x81755488],2582),(4030,[0x20408,0x4a1fc4375,0x100005090c,0x66440c5,0x11015480,1032,0x4c13dba88,0x100004490c5,0x2c552514400,0x6b210030,0x202c13d5288,0xc0aa5a4408,0x204216c408,0x314000ec2,0x81508f,0x8202e8c],0),(3230,[24,0x664c00,0x4002105b,0x184d4c18,0x1451602f,0x1ac80,0x169cb54618,0x40d42f98,0xb640a98,0x66210018,0x30c09d,0x1062999,3092,0x301180c,3194,0x1801394c0982798,0x314c519,0x1014c0984798,41624,0x209c27980b84f],24),(3910,[561,0x70629c,0x5b231401c,0x3e1ace0c5,3612,0x6d56a9c1304f,0x438d643e1ac400,0x18a00e199,0x18a70e1c,41157,0,0x3a1ac6280,0x70e1c,0x7c3dbc,0x70e00,0x2e13d6a9c],0x18a704325),(4930,[0x2800a025f5,0x1082da8,5160,0x15541b5,0x10006284,0x2d500021f9405d,0x28aa1404,0x35928a21400,0x514da945,0x2a91a0bf,82601,0xa1548c,0xa0a2a8],0),(5270,[],0)]
set_option maxRecDepth 16000 in
private theorem ok23 : rangeCases 21 (rows23.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=21) (by decide) mask_valid anchorProof rows23 (by decide +kernel)

private def rows24 : List ProgressionRecord := [(4370,[2580,0x50014,0x291540145,0x5d2cc44145,0x145aa10a00,0xad220a2d5,11924,0x5cf0b5,2568,0x51da94,0xb82f94,0x502e94,4,0xad250a09445a5d,0x2609e00a05c2794],0),(5510,[0x919888823a4,0x90629082da4,0x5d291024,0x8000aa4,0x1cd4ccaa9,0x18a11224,25252,0x1104b4810a2d5,0x51511d0b04f,0x9aa41587f,0x28a90cad19],74409),(5890,[],0),(6670,[],0),(2002,[0x18c948211,52368,0x20400251,0x30800,0x406280,0x1020b4560c5,0x20405e0ec800,0x4088a0,0x4080c,153,0x135204083dd,0x1288c0d057,2064,0x2c2000ccad5,0x18a403a11c610,52368,0x60582b90,1552,0x1042241610,0xc6b2012890,677,0x1010a41000,0x203155480,0x745025,41616,0x2038810,0x105800810,2064,0x5a48100e86b,0x1f0f66d40215,0x521cc800,0x7bb519],0x4d4600),(2618,[0x80251800042510,0x2000cc90,0x304616c4290,33253,0x4082a9,0x2a40805d,0x8000128c00610,0x10a404290,0x3c184088945,0xd640880,0xd650890,0x4080c,0x6b2315290,25228,16,0x40428c,32965,0x2044462885,0x1002240000a4e,0x10332000a90,133,0x6290003148471,0x2e13d0a800196c00cc90,0x1004a40800,24709],0),(2926,[0x204d48211,0x10200108a05,17,0x203640251,0x104040cca15,0x15200004a310,0x2040800,61527,0x128582b90,0x3428800,0x4a5640c90,0x16c89d,0x8000003158610,0x40000cfe,0x808890,0x42959,921,0x10a40010,0x412880,0x40f8999,0x3140211,0x20c80135],38987),(3542,[0xcc911,0x2223148199,0xe0a2146145,0x13294482c,0x400015,0x40000a22,52368,5648,16,0x2040800,0x20665610,0xb54810,729,16,0x103c408169,0x4402c,529,0x44800],0x88aa5),(3094,[0x3060c,0,1548,0x183060c,0x183060c,1548,0,0x180060c,0x60c003060c,0xc183060c,0xc183000c,1548,0x60c1830600,0x1830600,0x183060c,0x3060c,0xc003060c,0x3060c,0x3060c,1548,1548],12),(3458,[],0)]
set_option maxRecDepth 16000 in
private theorem ok24 : rangeCases 21 (rows24.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=21) (by decide) mask_valid anchorProof rows24 (by decide +kernel)

private def rows25 : List ProgressionRecord := [(4186,[],0),(4522,[0x606485,0x2b26088999,0x30c0c5,0xc5000004a310,0xb64000b56,43087,0x902006060c5,1560,0x294618,0x10ac0c10,0x3d2611a98,25216,0xcc8c5,0x4cd1e9],24),(5474,[0x10a665189c,0xe0c50030629c,21,25244,0x3830cc80,0x38706280,0x70ecb75,0x3428800,0x1c388551a80,0x1871288c5,3584],28),(6118,[68244,0x28314a00,0x403a17ca2a65,0x1088c5,0x43f20,0x564a0b5,0x20804294,0x2850a0c5,413,0x33250a211],0x117400a085),(4862,[1540,0xc183060c,0x3060c,0x3060c,67084,1540,0x183060c,0x3060c,0x183060c,12,0x181060c,12,1548],0x3020c),(5434,[],0),(6578,[],0),(7106,[273,32853,0x300004a3145,0x18305644e98,0x30c0982784,0x20611884,0x18302142111,0x605280,0x2e13d6c98],4)]
set_option maxRecDepth 16000 in
private theorem ok25 : rangeCases 21 (rows25.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=21) (by decide) mask_valid anchorProof rows25 (by decide +kernel)

private def rows26 : List ProgressionRecord := [(442,[],0)]
set_option maxRecDepth 16000 in
private theorem ok26 : rangeCases 21 (rows26.map Prod.fst) :=
  sharedRecords_sound (r:=16) (i:=21) (by decide) mask_valid anchorProof rows26 (by decide +kernel)

private def divisors_ok1_ok2 := (rows1.map Prod.fst) ++ (rows2.map Prod.fst)
private theorem ok1_ok2 : rangeCases 21 divisors_ok1_ok2 :=
  range_append _ _ ok1 ok2

private def divisors_ok0_ok2 := (rows0.map Prod.fst) ++ divisors_ok1_ok2
private theorem ok0_ok2 : rangeCases 21 divisors_ok0_ok2 :=
  range_append _ _ ok0 ok1_ok2

private def divisors_ok4_ok5 := (rows4.map Prod.fst) ++ (rows5.map Prod.fst)
private theorem ok4_ok5 : rangeCases 21 divisors_ok4_ok5 :=
  range_append _ _ ok4 ok5

private def divisors_ok3_ok5 := (rows3.map Prod.fst) ++ divisors_ok4_ok5
private theorem ok3_ok5 : rangeCases 21 divisors_ok3_ok5 :=
  range_append _ _ ok3 ok4_ok5

private def divisors_ok0_ok2_ok5 := divisors_ok0_ok2 ++ divisors_ok3_ok5
private theorem ok0_ok2_ok5 : rangeCases 21 divisors_ok0_ok2_ok5 :=
  range_append _ _ ok0_ok2 ok3_ok5

private def divisors_ok7_ok8 := (rows7.map Prod.fst) ++ (rows8.map Prod.fst)
private theorem ok7_ok8 : rangeCases 21 divisors_ok7_ok8 :=
  range_append _ _ ok7 ok8

private def divisors_ok6_ok8 := (rows6.map Prod.fst) ++ divisors_ok7_ok8
private theorem ok6_ok8 : rangeCases 21 divisors_ok6_ok8 :=
  range_append _ _ ok6 ok7_ok8

private def divisors_ok9_ok10 := (rows9.map Prod.fst) ++ (rows10.map Prod.fst)
private theorem ok9_ok10 : rangeCases 21 divisors_ok9_ok10 :=
  range_append _ _ ok9 ok10

private def divisors_ok11_ok12 := (rows11.map Prod.fst) ++ (rows12.map Prod.fst)
private theorem ok11_ok12 : rangeCases 21 divisors_ok11_ok12 :=
  range_append _ _ ok11 ok12

private def divisors_ok9_ok10_ok12 := divisors_ok9_ok10 ++ divisors_ok11_ok12
private theorem ok9_ok10_ok12 : rangeCases 21 divisors_ok9_ok10_ok12 :=
  range_append _ _ ok9_ok10 ok11_ok12

private def divisors_ok6_ok8_ok12 := divisors_ok6_ok8 ++ divisors_ok9_ok10_ok12
private theorem ok6_ok8_ok12 : rangeCases 21 divisors_ok6_ok8_ok12 :=
  range_append _ _ ok6_ok8 ok9_ok10_ok12

private def divisors_ok0_ok2_ok5_ok12 := divisors_ok0_ok2_ok5 ++ divisors_ok6_ok8_ok12
private theorem ok0_ok2_ok5_ok12 : rangeCases 21 divisors_ok0_ok2_ok5_ok12 :=
  range_append _ _ ok0_ok2_ok5 ok6_ok8_ok12

private def divisors_ok14_ok15 := (rows14.map Prod.fst) ++ (rows15.map Prod.fst)
private theorem ok14_ok15 : rangeCases 21 divisors_ok14_ok15 :=
  range_append _ _ ok14 ok15

private def divisors_ok13_ok15 := (rows13.map Prod.fst) ++ divisors_ok14_ok15
private theorem ok13_ok15 : rangeCases 21 divisors_ok13_ok15 :=
  range_append _ _ ok13 ok14_ok15

private def divisors_ok16_ok17 := (rows16.map Prod.fst) ++ (rows17.map Prod.fst)
private theorem ok16_ok17 : rangeCases 21 divisors_ok16_ok17 :=
  range_append _ _ ok16 ok17

private def divisors_ok18_ok19 := (rows18.map Prod.fst) ++ (rows19.map Prod.fst)
private theorem ok18_ok19 : rangeCases 21 divisors_ok18_ok19 :=
  range_append _ _ ok18 ok19

private def divisors_ok16_ok17_ok19 := divisors_ok16_ok17 ++ divisors_ok18_ok19
private theorem ok16_ok17_ok19 : rangeCases 21 divisors_ok16_ok17_ok19 :=
  range_append _ _ ok16_ok17 ok18_ok19

private def divisors_ok13_ok15_ok19 := divisors_ok13_ok15 ++ divisors_ok16_ok17_ok19
private theorem ok13_ok15_ok19 : rangeCases 21 divisors_ok13_ok15_ok19 :=
  range_append _ _ ok13_ok15 ok16_ok17_ok19

private def divisors_ok21_ok22 := (rows21.map Prod.fst) ++ (rows22.map Prod.fst)
private theorem ok21_ok22 : rangeCases 21 divisors_ok21_ok22 :=
  range_append _ _ ok21 ok22

private def divisors_ok20_ok22 := (rows20.map Prod.fst) ++ divisors_ok21_ok22
private theorem ok20_ok22 : rangeCases 21 divisors_ok20_ok22 :=
  range_append _ _ ok20 ok21_ok22

private def divisors_ok23_ok24 := (rows23.map Prod.fst) ++ (rows24.map Prod.fst)
private theorem ok23_ok24 : rangeCases 21 divisors_ok23_ok24 :=
  range_append _ _ ok23 ok24

private def divisors_ok25_ok26 := (rows25.map Prod.fst) ++ (rows26.map Prod.fst)
private theorem ok25_ok26 : rangeCases 21 divisors_ok25_ok26 :=
  range_append _ _ ok25 ok26

private def divisors_ok23_ok24_ok26 := divisors_ok23_ok24 ++ divisors_ok25_ok26
private theorem ok23_ok24_ok26 : rangeCases 21 divisors_ok23_ok24_ok26 :=
  range_append _ _ ok23_ok24 ok25_ok26

private def divisors_ok20_ok22_ok26 := divisors_ok20_ok22 ++ divisors_ok23_ok24_ok26
private theorem ok20_ok22_ok26 : rangeCases 21 divisors_ok20_ok22_ok26 :=
  range_append _ _ ok20_ok22 ok23_ok24_ok26

private def divisors_ok13_ok15_ok19_ok26 := divisors_ok13_ok15_ok19 ++ divisors_ok20_ok22_ok26
private theorem ok13_ok15_ok19_ok26 : rangeCases 21 divisors_ok13_ok15_ok19_ok26 :=
  range_append _ _ ok13_ok15_ok19 ok20_ok22_ok26

private def divisors_ok0_ok2_ok5_ok12_ok26 := divisors_ok0_ok2_ok5_ok12 ++ divisors_ok13_ok15_ok19_ok26
private theorem ok0_ok2_ok5_ok12_ok26 : rangeCases 21 divisors_ok0_ok2_ok5_ok12_ok26 :=
  range_append _ _ ok0_ok2_ok5_ok12 ok13_ok15_ok19_ok26

set_option maxRecDepth 16000 in
theorem indexed_21 : indexedBandData 21 567 := by
  have eq : divisors_ok0_ok2_ok5_ok12_ok26 = [2310,2730,3570,3990,4830,6090,6510,7770,8610,9030,9870,11130,12390,12810,14070,14910,15330,16590,17430,18690,20370,21210,21630,22470,22890,23730,26670,27510,28770,29190,31290,31710,32970,34230,35070,36330,37590,38010,40110,40530,41370,41790,44310,46830,47670,48090,48930,50190,50610,52710,53970,55230,56490,56910,58170,59010,59430,61530,64470,65310,65730,66570,69510,70770,72870,73290,74130,75390,77070,78330,79590,80430,81690,83370,84210,85890,87990,88410,90510,90930,92190,93030,94290,95970,96810,97230,98070,100590,102270,103110,104790,105630,106890,109410,109830,113610,114870,116970,118230,119490,119910,121170,123270,124530,125790,126210,127470,128730,129570,129990,132510,134610,135030,135870,137130,138390,138810,141330,142170,143430,145110,147210,148890,150990,152670,153930,155190,156030,157710,158970,159810,161490,162330,165270,167370,169890,170310,172410,172830,173670,174090,176190,179130,179970,180390,181230,184170,185010,185430,186270,190470,191310,192990,195090,196770,197610,198870,200130,203070,203910,205170,206430,208110,209370,210,4290,5610,6270,7590,9570,10230,12210,13530,14190,15510,17490,19470,20130,22110,23430,24090,26070,27390,29370,32010,33330,33990,35310,35970,37290,41910,43230,45210,45870,49170,49830,51810,53790,55110,57090,59070,59730,63030,63690,65010,65670,69630,73590,74910,75570,76890,78870,79530,82830,84810,86790,88770,89430,91410,92730,93390,96690,101310,102630,103290,104610,109230,111210,114510,115170,116490,118470,121110,123090,125070,126390,128370,131010,132330,134970,138270,138930,142230,142890,144870,146190,148170,150810,152130,152790,154110,158070,160710,162030,164670,165990,167970,171930,172590,178530,180510,183810,185790,187770,188430,190410,193710,195690,197670,198330,200310,202290,203610,204270,208230,211530,212190,213510,215490,217470,218130,222090,223410,225390,228030,231330,233970,237270,239910,241890,243870,245190,247830,249810,251130,253770,255090,259710,263010,266970,267630,270930,271590,272910,273570,276870,281490,282810,283470,284790,289410,290730,291390,292710,299310,300630,303270,306570,309210,310530,312510,314490,319110,320430,322410,324390,327030,329010,330,6630,7410,8970,11310,12090,14430,15990,16770,18330,20670,23010,23790,26130,27690,28470,30810,32370,34710,37830,39390,40170,41730,42510,44070,49530,51090,53430,54210,58110,58890,61230,63570,65130,67470,69810,70590,74490,75270,76830,77610,82290,86970,88530,89310,90870,93210,93990,97890,100230,102570,104910,105690,108030,109590,110370,114270,119730,121290,122070,123630,129090,131430,135330,136110,137670,140010,143130,145470,147810,149370,151710,154830,156390,159510,163410,164190,168090,168870,171210,172770,175110,178230,179790,180570,182130,186810,189930,191490,194610,196170,198510,203190,203970,210990,213330,217230,219570,221910,222690,225030,228930,231270,233610,234390,236730,239070,240630,241410,246090,249990,250770,252330,254670,257010,257790,262470,264030,266370,269490,273390,276510,280410,283530,285870,288210,289770,292890,295230,296790,299910,301470,306930,310830,315510,316290,320190,320970,322530,323310,327210,332670,334230,335010,336570,342030,343590,344370,345930,353730,355290,358410,362310,365430,366990,369330,371670,377130,378690,381030,383370,386490,388830,390,510,570,690,870,930,1110,1230,1290,462,546,714,798,966,1218,1302,858,1122,1254,1518,1914,2046,1326,1482,1794,2262,2418,1938,2346,2958,2622,3306,770,910,1190,1330,1610,2030,2170,2590,2870,3010,1430,1870,2090,2530,3190,3410,2210,2470,2990,3770,4030,3230,3910,4930,5270,4370,5510,5890,6670,2002,2618,2926,3542,3094,3458,4186,4522,5474,6118,4862,5434,6578,7106,442] := by decide +kernel
  exact indexed_from (by decide) (by decide +kernel) (by decide +kernel) (fun h lo hi => PrimitiveRootSums.Cert21.cover_21 h lo hi) (eq ▸ ok0_ok2_ok5_ok12_ok26)
end PrimitiveRootSums.Witness.Cert21


theorem OMA.solution : OMA.R_oeis_a260947_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro i n mem
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact PrimitiveRootSums.Witness.Cert20.indexed_20
  · exact PrimitiveRootSums.Witness.Cert21.indexed_21
