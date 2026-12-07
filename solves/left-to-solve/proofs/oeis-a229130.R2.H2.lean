import OMAReductions.R_oeis_a229130_R2
import Mathlib


namespace SunPath

/-- The forbidden-label bound per omitted prime is exactly
`floor(n/(M*p))+1`, since labels range from zero through n inclusive. -/
def cost (n M : ℕ) (T : Finset ℕ) := ∑ p ∈ T, (n / (M*p) + 1)

theorem cost_le {n M Q : ℕ} (T : Finset ℕ) (hQ : 0<Q) (low : ∀ p ∈ T, Q ≤ p) :
    cost n M T ≤ T.card * ((n/M)/Q + 1) := by
  calc
    _ ≤ ∑ _p ∈ T, ((n/M)/Q + 1) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [← Nat.div_div_eq_div_mul]
      exact Nat.add_le_add_right (Nat.div_le_div_left (low p hp) hQ) 1
    _ = _ := by simp

/-- A primorial prefix that just crosses the cap forces its last prime to be large. -/
theorem cutoff_prime_large {b k Q M : ℕ} (hk : k=b/8)
    (cap : 2^(b-k) < M*Q) (primes : M*Q ≤ primorial Q) : 7*b ≤ 16*Q := by
  have hp : 2^(b-k) < 2^(2*Q) := by
    calc
      _ < M*Q := cap
      _ ≤ primorial Q := primes
      _ ≤ 4^Q := primorial_le_four_pow Q
      _ = (2 : ℕ)^(2*Q) := by rw [pow_mul]; norm_num
  have lt : b-k < 2*Q := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hp
  omega

theorem large_prime_density {b k Q r : ℕ} (hb : 2048 ≤ b) (hk : k=b/8)
    (hQ : 7*b ≤ 16*Q) (hr : 9*r ≤ 9+b+k+2) : 10*r ≤ 3*Q := by omega

theorem exponential_room (k : ℕ) (hk : 256 ≤ k) : 480*k + 650 < 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

/-- Turn the geometric estimate on r/Q into the exact integer lift test. -/
theorem slots_of_density {u Q r D q : ℕ} (hr : 10*r ≤ 3*Q)
    (hD : D ≤ r * (u/Q+1)) (room : 30*r+100 < u) (tail : u ≤ q+4) :
    3*D+6 < q := by
  have count := Nat.mul_le_mul_right (u/Q) hr
  have clipped := Nat.div_mul_le_self u Q
  have factor : 10*(r*(u/Q)) ≤ 3*((u/Q)*Q) := by nlinarith only [count]
  rw [Nat.mul_add, Nat.mul_one] at hD
  omega

theorem large_slots {b k Q r D q u : ℕ} (hb : 2048 ≤ b) (hk : k=b/8)
    (hQ : 7*b ≤ 16*Q) (hr : 9*r ≤ 9+b+k+2)
    (hD : D ≤ r * (u/Q+1)) (hu : 2^k ≤ u) (tail : u ≤ q+4) :
    3*D+6 < q := by
  have big := exponential_room k (by omega)
  exact slots_of_density (large_prime_density hb hk hQ hr) hD (by omega) tail

end SunPath

namespace SunPath

open Finset

/-- The prefix up to the last prime before the cap and the suffix of primes
strictly above the first omitted one. No factorization algorithm is required. -/
theorem split_prime_prefix (P : Finset ℕ) (good : ∀ p ∈ P, Nat.Prime p) {C : ℕ}
    (hc : 1 ≤ C) (big : C < ∏ p ∈ P, p) :
    ∃ (A B : Finset ℕ) (Q : ℕ),
      A ⊆ P ∧ Q ∈ P ∧ (∀ a ∈ A, a<Q) ∧ (∀ t ∈ B, Q<t) ∧
      P = A ∪ insert Q B ∧ (∏ p ∈ A, p) ≤ C ∧
      C < (∏ p ∈ A, p)*Q ∧ (∏ p ∈ A, p)*Q ≤ primorial Q := by
  classical
  let below (t : ℕ) := P.filter (· ≤ t)
  have ex : ∃ t, C < ∏ p ∈ below t, p := by
    use P.sup id
    have all : below (P.sup id) = P := by
      ext p
      simp only [below, mem_filter, and_iff_left_iff_imp]
      exact fun hp => le_sup (f := id) hp
    rwa [all]
  let Q := Nat.find ex
  have cross : C < ∏ p ∈ below Q, p := Nat.find_spec ex
  have pos : 0<Q := by
    by_contra! h
    have hz : Q=0 := by omega
    have em : below Q = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨mem,bound⟩ := mem_filter.mp hp
      have := (good p mem).two_le
      omega
    simp [em] at cross
    omega
  let A := P.filter (· < Q)
  let B := P.filter (Q < ·)
  have prev : A = below (Q-1) := by
    ext p
    simp only [A, below, mem_filter]
    exact and_congr_right (fun _ => by omega)
  have small : (∏ p ∈ A, p) ≤ C := by
    rw [prev]
    exact Nat.le_of_not_gt (Nat.find_min ex (show Q-1<Q by omega))
  have member : Q ∈ P := by
    by_contra hn
    have eq : below Q = A := by
      ext p
      simp only [below, A, mem_filter]
      constructor
      · rintro ⟨hp, h⟩
        exact ⟨hp, lt_of_le_of_ne h (fun eq => hn (eq ▸ hp))⟩
      · exact fun h => ⟨h.1,h.2.le⟩
    rw [eq] at cross
    omega
  have na : Q ∉ A := by simp [A]
  have eq : below Q = insert Q A := by
    ext p
    simp only [below, A, mem_filter, mem_insert]
    constructor
    · rintro ⟨hp, h⟩
      exact (eq_or_lt_of_le h).imp_right (fun lt => ⟨hp,lt⟩)
    · rintro (rfl | ⟨hp,lt⟩)
      · exact ⟨member,le_rfl⟩
      · exact ⟨hp,lt.le⟩
  have product : (∏ p ∈ below Q, p) = (∏ p ∈ A, p)*Q := by
    rw [eq, prod_insert na, mul_comm]
  have prime_le : below Q ⊆ Nat.primesLE Q := by
    intro p hp
    obtain ⟨mem,h⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨h,good p mem⟩
  refine ⟨A,B,Q,filter_subset ..,member,fun a ha => (mem_filter.mp ha).2,
    fun t ht => (mem_filter.mp ht).2, ?_,small,product ▸ cross,?_⟩
  · ext p
    simp only [A,B,mem_union,mem_insert,mem_filter]
    by_cases h : p=Q
    · subst p; simp [member]
    · by_cases less : p<Q
      · simp [h,less,not_lt_of_ge less.le]
      · have gt : Q<p := by omega
        simp [h,less,gt]
  · rw [← product, primorial_eq_prod_primesLE]
    exact prod_le_prod_of_subset_of_one_le' prime_le
      (fun p hp _ => (Nat.prime_of_mem_primesLE hp).one_le)

/-- Counting the tail by its product of primes, with the prefix removed. -/
theorem count_suffix {b k M Q : ℕ} (B : Finset ℕ)
    (hk : k ≤ b) (large : 2^(b-k) < M*Q)
    (bound : (M*Q)*(∏ p ∈ B, p) < 2^(2*b+2))
    (lower : ∀ p ∈ B, 2^9 ≤ p) :
    9*(B.card+1) ≤ 9+b+k+2 := by
  have hpow : (2:ℕ)^(9*B.card) ≤ ∏ p ∈ B, p := by
    rw [pow_mul, ← prod_const]
    exact prod_le_prod' lower
  have cmp : (2:ℕ)^(b-k+9*B.card) < 2^(2*b+2) := by
    rw [pow_add]
    exact (Nat.mul_le_mul large.le hpow).trans_lt bound
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp cmp
  omega

/-- Produce the filled prefix explicitly when there is no omitted prime. -/
theorem prefix_factors {N : ℕ} (A : Finset ℕ) (sub : A ⊆ N.primeFactors) :
    0 < (∏ p ∈ A, p) ∧ Squarefree (∏ p ∈ A, p) ∧
    (∏ p ∈ A, p) ∣ N ∧ (∏ p ∈ A, p).primeFactors = A := by
  have pr (p : ℕ) (hp : p ∈ A) : Nat.Prime p := (Nat.mem_primeFactors.mp (sub hp)).1
  refine ⟨prod_pos (fun p hp => (pr p hp).pos), ?_,
    (prod_dvd_prod_of_subset A _ id sub).trans (Nat.prod_primeFactors_dvd N),
    Nat.primeFactors_prod pr⟩
  exact Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq ne => Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (pr p hp) (pr q hq)).mpr ne))
    (fun p hp => (pr p hp).squarefree)

end SunPath

namespace SunPath

def eligible (n : ℕ) := 1 ≤ n ∧ n ≠ 2 ∧ n ≠ 5 ∧ n ≠ 11

theorem small_base (n M : ℕ) (hM : 0<M) :
    ∃ m, eligible m ∧ m%M=n%M ∧ m<4*M := by
  let a := n%M
  have small : a<M := Nat.mod_lt _ hM
  by_cases z : a=0
  · by_cases e : eligible M
    · exact ⟨M,e,by simp [← show a=n%M from rfl, z],by omega⟩
    · refine ⟨2*M,?_,?_,by omega⟩
      · unfold eligible at *; omega
      · simp [← show a=n%M from rfl, z]
  · have choices : eligible a ∨ eligible (a+M) ∨ eligible (a+2*M) ∨ eligible (a+3*M) := by
      unfold eligible; omega
    rcases choices with h | h | h | h
    · exact ⟨a,h,Nat.mod_eq_of_lt small,by omega⟩
    · exact ⟨a+M,h,by simp [Nat.mod_eq_of_lt small,a],by omega⟩
    · exact ⟨a+2*M,h,by simp [Nat.mod_eq_of_lt small,a],by omega⟩
    · exact ⟨a+3*M,h,by simp [Nat.mod_eq_of_lt small,a],by omega⟩

theorem tail_room {n m M : ℕ} (hm : m<4*M) : n/M ≤ (n-m)/M+4 := by
  have sub : n-M*4 ≤ n-m := by omega
  have bound : (n-M*4)/M ≤ (n-m)/M := Nat.div_le_div_right sub
  rw [Nat.sub_mul_div] at bound
  omega

theorem prefix_room {n b k M : ℕ} (hk : k ≤ b) (hm : 0 < M)
    (small : M ≤ 2^(b-k)) (lower : 2^b ≤ n) : 2^k ≤ n/M := by
  apply (Nat.le_div_iff_mul_le hm).mpr
  calc
    2^k*M ≤ 2^k * 2^(b-k) := Nat.mul_le_mul_left _ small
    _ = 2^b := by rw [← pow_add]; congr 1; omega
    _ ≤ n := lower

end SunPath

namespace SunPath

open Finset

def liftAt (n m M : ℕ) : Prop :=
  let T := ((n-1)*(n+1)).primeFactors.filter (fun p => ¬ p ∣ M)
  eligible m ∧ m<n ∧ 0<M ∧ Squarefree M ∧ M ∣ (n-1)*(n+1) ∧
    m%M=n%M ∧ m<4*M ∧ 3*cost n M T+6 < (n-m)/M

theorem large_lift_certificate (n : ℕ) (hb : 2048 ≤ n.log2) : ∃ m M, liftAt n m M := by
  classical
  let b := n.log2
  let k := b/8
  let C := 2^(b-k)
  let N := (n-1)*(n+1)
  let P := N.primeFactors
  have hn : 2 ≤ n := by
    by_contra! h
    interval_cases n <;> contradiction
  have posN : 0<N := Nat.mul_pos (by omega) (by omega)
  have pl (p : ℕ) (h : p ∈ P) : p.Prime := (Nat.mem_primeFactors.mp h).1
  have prle : (∏ p ∈ P, p) ≤ N := Nat.le_of_dvd posN (Nat.prod_primeFactors_dvd N)
  have high : N < 2^(2*b+2) := by
    have ht := Nat.lt_log2_self (n:=n)
    change n<2^(b+1) at ht
    have pow : (2:ℕ)^(2*b+2) = (2^(b+1))^2 := by
      rw [← pow_mul]; congr 1; omega
    rw [pow]
    dsimp [N]
    have l : n-1<n := by omega
    nlinarith [Nat.sub_add_cancel (show 1≤n by omega)]
  have cap (A : Finset ℕ) (sub : A ⊆ P) (small : (∏ p ∈ A, p) ≤ C)
      (room : ∀ m, m < 4*(∏ p ∈ A, p) →
        3*cost n (∏ p ∈ A, p) (P \ A)+6 < (n-m)/(∏ p ∈ A, p)) :
      ∃ m M, liftAt n m M := by
    let M := ∏ p ∈ A, p
    obtain ⟨pos,sq,dvd,fac⟩ := prefix_factors A sub
    obtain ⟨m,hm,congr,limit⟩ := small_base n M pos
    have slots := prefix_room (n:=n) (b:=b) (k:=k) (by dsimp [k]; omega)
      pos small (Nat.log2_self_le (by omega))
    have extra := exponential_room k (by dsimp [k,b]; omega)
    have four : 4 ≤ n/M := by dsimp [M]; omega
    have before : m<n := limit.trans_le ((Nat.le_div_iff_mul_le pos).mp four)
    have outside : P.filter (fun p => ¬p ∣ M) = P \ A := by
      ext p
      simp only [mem_filter,mem_sdiff]
      apply and_congr_right
      intro hp
      have equiv : p ∈ A ↔ p ∣ M := by
        rw [← fac, Nat.mem_primeFactors_of_ne_zero pos.ne']
        exact and_iff_right (pl p hp)
      exact not_congr equiv.symm
    refine ⟨m,M,hm,before,pos,sq,dvd,congr,limit,?_⟩
    change 3*cost n M (P.filter _) + 6 < (n-m)/M
    rw [outside]
    exact room m limit
  by_cases all : (∏ p ∈ P, p) ≤ C
  · apply cap P (by rfl) all
    intro m hm
    have pos := (prefix_factors P (show P ⊆ N.primeFactors from fun _ h => h)).1
    have slots := prefix_room (n:=n) (b:=b) (k:=k) (by dsimp [k]; omega)
      pos all (Nat.log2_self_le (by omega))
    have extra := exponential_room k (by dsimp [k,b]; omega)
    have tail := tail_room (n:=n) hm
    simp [cost]
    omega
  obtain ⟨A,B,Q,sub,member,low,above,split,small,cross,pr⟩ :=
    split_prime_prefix P pl (C:=C) (Nat.one_le_two_pow) (by omega)
  apply cap A sub small
  intro m hm
  let M := ∏ p ∈ A, p
  have pos := (prefix_factors A sub).1
  have hQ := cutoff_prime_large (b:=b) (k:=k) rfl cross pr
  have qpos : 0<Q := (pl Q member).pos
  have out : P \ A = insert Q B := by
    rw [split, union_sdiff_left]
    apply sdiff_eq_self_of_disjoint
    exact disjoint_left.mpr (by
      intro p hp ha
      have h := low p ha
      rcases mem_insert.mp hp with rfl | hB
      · omega
      · have := above p hB; omega)
  have nb : Q ∉ B := fun h => (Nat.lt_irrefl Q) (above Q h)
  have dis : Disjoint A (insert Q B) := by
    apply disjoint_left.mpr
    intro p hp hy
    have h := low p hp
    rcases mem_insert.mp hy with rfl | hB
    · omega
    · have := above p hB; omega
  have eq : (∏ p ∈ P, p) = (M*Q)*(∏ p ∈ B, p) := by
    rw [split, prod_union dis, prod_insert nb, mul_assoc]
  have bd : (M*Q)*(∏ p ∈ B, p) < 2^(2*b+2) := eq ▸ prle.trans_lt high
  have hr := count_suffix (b:=b) (k:=k) B (by dsimp [k]; omega) cross bd
    (fun p hp => by have := above p hp; dsimp [b] at hQ; omega)
  have hD := cost_le (n:=n) (M:=M) (insert Q B) qpos (fun p hp => by
    rcases mem_insert.mp hp with rfl | h; exact le_rfl; exact (above p h).le)
  have slots := prefix_room (n:=n) (b:=b) (k:=k) (by dsimp [k]; omega)
    pos small (Nat.log2_self_le (by omega))
  rw [out]
  exact large_slots (b:=b) (k:=k) (Q:=Q) (r:=(insert Q B).card) hb rfl hQ
    (by rwa [card_insert_of_notMem nb]) hD slots (tail_room hm)

end SunPath

namespace SunPath

open Finset

private theorem delta_card {s t : Finset ℕ} (h : s.card ≤ t.card) :
    (s \ t).card ≤ (t \ s).card := by
  have hs := card_sdiff_add_card_inter s t
  have ht := card_sdiff_add_card_inter t s
  rw [inter_comm t s] at ht
  omega

theorem compare_prime_products {F B : Finset ℕ} {z : ℕ} (hz : 0<z)
    (lo : ∀ x ∈ F, x ≤ z) (hi : ∀ x ∈ B \ F, z ≤ x) (hc : F.card ≤ B.card) :
    (∏ x ∈ F, x) ≤ ∏ x ∈ B, x := by
  have small : (∏ x ∈ F \ B, x) ≤ z^(F \ B).card := by
    rw [← prod_const]
    exact prod_le_prod' (fun x hx => lo x (mem_sdiff.mp hx).1)
  have big : z^(B \ F).card ≤ ∏ x ∈ B \ F, x := by
    rw [← prod_const]
    exact prod_le_prod' hi
  have bounds := small.trans ((Nat.pow_le_pow_right hz (delta_card hc)).trans big)
  rw [← prod_inter_mul_prod_sdiff F B (fun x => x), ← prod_inter_mul_prod_sdiff B F (fun x => x), inter_comm B F]
  exact Nat.mul_le_mul_left _ bounds

def weight (s p : ℕ) := s/p+1

theorem compare_prime_weights {B F : Finset ℕ} {z : ℕ} (s : ℕ) (hz : 0<z)
    (lo : ∀ x ∈ F, 0<x ∧ x ≤ z) (hi : ∀ x ∈ B \ F, z ≤ x) (hc : B.card ≤ F.card) :
    (∑ x ∈ B, weight s x) ≤ ∑ x ∈ F, weight s x := by
  have small : (∑ x ∈ B \ F, weight s x) ≤ (B \ F).card * weight s z := by
    simpa [weight] using (sum_le_sum (s:=B \ F) (g:=fun _ => weight s z)
      (fun x hx => Nat.add_le_add_right (Nat.div_le_div_left (hi x hx) hz) 1))
  have big : (F \ B).card * weight s z ≤ ∑ x ∈ F \ B, weight s x := by
    have le (x : ℕ) (hx : x ∈ F \ B) : weight s z ≤ weight s x := by
      obtain ⟨pos,lim⟩ := lo x (mem_sdiff.mp hx).1
      exact Nat.add_le_add_right (Nat.div_le_div_left lim pos) 1
    simpa using sum_le_sum le
  have bounds := small.trans ((Nat.mul_le_mul_right _ (delta_card hc)).trans big)
  rw [← sum_inter_add_sum_sdiff B F (weight s), ← sum_inter_add_sum_sdiff F B (weight s),
    inter_comm F B]
  omega

theorem cost_scaled (n M s : ℕ) (T : Finset ℕ) (pos : ∀ p∈T, 0<p) :
    s*cost n M T ≤ (n/M)*(∑ p ∈ T, weight s p) + s*T.card := by
  have term (p : ℕ) (hp : p ∈ T) : s*(n/(M*p)+1) ≤ (n/M)*weight s p + s := by
    rw [← Nat.div_div_eq_div_mul, Nat.mul_add, Nat.mul_one]
    apply Nat.add_le_add_right
    have up : s ≤ p * weight s p := (Nat.lt_mul_div_succ s (pos p hp)).le
    have a := Nat.mul_le_mul_right ((n/M)/p) up
    have b := Nat.mul_le_mul_right (weight s p) (Nat.div_mul_le_self (n/M) p)
    nlinarith only [a,b]
  unfold cost
  rw [Finset.mul_sum, Finset.mul_sum, Nat.mul_comm s T.card]
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul]
    using (Finset.sum_le_sum term)

theorem scaled_room {s u v w r D q : ℕ} (hs : 0<s) (hv : v ≤ u)
    (test : 3*w*(v+1)+(3*r+16)*s < v*s)
    (bound : s*D ≤ u*w+s*r) (hroom : u ≤ q+4) : 3*D+6 < q := by
  have density : 3*w < s := by
    by_contra! no
    have := Nat.mul_le_mul_left v no
    nlinarith
  have mono := Nat.mul_le_mul_right (u-v) density.le
  have split : u=v+(u-v) := by omega
  have far : 3*w*(u+1)+(3*r+16)*s < u*s := by
    conv_lhs => rw [split]
    conv_rhs => rw [split]
    nlinarith only [mono,test]
  by_contra! fail
  have := Nat.mul_le_mul_left s (show u ≤ 3*D+10 by omega)
  nlinarith

end SunPath

namespace SunPath

open Finset

def band (p y : ℕ) := y.primesLE.filter (fun x => p<x)

def bandTest (lo hi k p y : ℕ) : Prop :=
  let F := band p y
  let s := 2^40
  let w := weight s p + ∑ x ∈ F, weight s x
  let r := F.card+1
  let v := 2^k
  4 ≤ k ∧ k ≤ lo ∧ 0<p ∧ p ≤ y ∧
  primorial (p-1) ≤ 2^(lo-k) ∧
  2^(2*hi+2) ≤ 2^(lo-k)*((y+1)*(∏ x ∈ F, x)) ∧
  3*w*(v+1)+(3*r+16)*s < v*s

instance (lo hi k p y : ℕ) : Decidable (bandTest lo hi k p y) := by
  unfold bandTest
  infer_instance

theorem by_band (n lo hi k p y : ℕ) (hn : 2 ≤ n) (ll : lo ≤ n.log2)
    (hh : n.log2 ≤ hi) (test : bandTest lo hi k p y) : ∃ m M, liftAt n m M := by
  classical
  let N := (n-1)*(n+1)
  let P := N.primeFactors
  let C := 2^(lo-k)
  let F := band p y
  let s : ℕ := 2^40
  obtain ⟨klo,khi,p0,py,prim,exp,slack⟩ := test
  have pl (x : ℕ) (h : x ∈ P) : x.Prime := (Nat.mem_primeFactors.mp h).1
  have pres (x : ℕ) (h : x ∈ F) : 0<x ∧ x≤y := by
    obtain ⟨h,_⟩ := mem_filter.mp h
    exact ⟨(Nat.prime_of_mem_primesLE h).pos,Nat.le_of_mem_primesLE h⟩
  have nb (x : ℕ) (prime : Nat.Prime x) (hx : p<x) (no : x ∉ F) : y<x := by
    by_contra! h
    exact no (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨h,prime⟩,hx⟩)
  have top : (∏ x ∈ P, x) < 2^(2*hi+2) := by
    have h : n < 2^(hi+1) := (Nat.lt_log2_self (n:=n)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
    have e : (2:ℕ)^(2*hi+2) = (2^(hi+1))^2 := by
      rw [← pow_mul]; congr 1; omega
    rw [e]
    have bd := Nat.le_of_dvd (show 0<N from Nat.mul_pos (by omega) (by omega))
      (Nat.prod_primeFactors_dvd N)
    apply bd.trans_lt
    dsimp [N]
    nlinarith [Nat.sub_add_cancel (show 1≤n by omega)]
  have lower : 2^lo ≤ n := (Nat.pow_le_pow_right (by decide) ll).trans (Nat.log2_self_le (by omega))
  have cap (A : Finset ℕ) (sub : A ⊆ P) (small : (∏ x ∈ A, x) ≤ C)
      (room : ∀ m, m<4*(∏ x ∈ A, x) → 2^k ≤ n/(∏ x ∈ A, x) →
        3*cost n (∏ x ∈ A, x) (P \ A)+6 < (n-m)/(∏ x ∈ A, x)) :
      ∃ m M, liftAt n m M := by
    let M := ∏ x ∈ A, x
    obtain ⟨pos,sq,dvd,fac⟩ := prefix_factors A sub
    obtain ⟨m,hm,congr,limit⟩ := small_base n M pos
    have slots := prefix_room khi pos small lower
    have big : 16 ≤ 2^k := Nat.pow_le_pow_right (n:=2) (by decide) klo
    have four : 4≤n/M := by dsimp [M]; omega
    have before : m<n := limit.trans_le ((Nat.le_div_iff_mul_le pos).mp four)
    have outside : P.filter (fun p => ¬p ∣ M) = P \ A := by
      ext x
      simp only [mem_filter,mem_sdiff]
      apply and_congr_right
      intro hx
      have equiv : x ∈ A ↔ x ∣ M := by
        rw [← fac,Nat.mem_primeFactors_of_ne_zero pos.ne']
        exact and_iff_right (pl x hx)
      exact not_congr equiv.symm
    refine ⟨m,M,hm,before,pos,sq,dvd,congr,limit,?_⟩
    change 3*cost n M (P.filter _) + 6 < (n-m)/M
    rw [outside]
    exact room m limit slots
  by_cases all : (∏ x ∈ P, x) ≤ C
  · apply cap P (by rfl) all
    intro m hm slots
    have ht := tail_room (n:=n) hm
    have big : 16 ≤ 2^k := Nat.pow_le_pow_right (n:=2) (by decide) klo
    simp [cost]
    omega
  obtain ⟨A,B,Q,sub,memQ,low,above,split,small,cross,pr⟩ :=
    split_prime_prefix P pl (C:=C) Nat.one_le_two_pow (by omega)
  let M := ∏ x ∈ A, x
  have pq : p≤Q := by
    by_contra! h
    have le := primorial_mono (show Q≤p-1 by omega)
    exact (Nat.not_lt_of_ge (pr.trans (le.trans prim))) cross
  have pB (x : ℕ) (hx : x ∈ B) : x.Prime := by
    apply pl x
    rw [split]
    exact mem_union_right _ (mem_insert_of_mem hx)
  have dis : Disjoint A (insert Q B) := by
    apply disjoint_left.mpr
    intro x hx hy
    have lt := low x hx
    rcases mem_insert.mp hy with rfl | h
    · omega
    · have := above x h; omega
  have qnot : Q ∉ B := fun h => (Nat.lt_irrefl Q) (above Q h)
  have eq : (∏ x ∈ P, x) = (M*Q)*(∏ x ∈ B, x) := by
    rw [split, prod_union dis, prod_insert qnot, mul_assoc]
  have card : B.card ≤ F.card := by
    by_contra! bigger
    have yn : y+1 ∉ F := fun h => by have := (pres _ h).2; omega
    have large : (insert (y+1) F).card ≤ B.card := by rw [card_insert_of_notMem yn]; omega
    have mul := compare_prime_products (F:=insert (y+1) F) (B:=B) (z:=y+1) (by omega)
      (fun x hx => by rcases mem_insert.mp hx with rfl | h; exact le_rfl; have := (pres x h).2; omega)
      (fun x hx => by
        obtain ⟨xb,no⟩ := mem_sdiff.mp hx
        exact nb x (pB x xb) (pq.trans_lt (above x xb)) (fun h => no (mem_insert_of_mem h))) large
    rw [prod_insert yn] at mul
    have both := Nat.mul_le_mul cross.le mul
    rw [eq] at top
    exact (Nat.not_lt_of_ge (exp.trans both)) top
  have weights := compare_prime_weights (B:=B) (F:=F) (z:=y) s (by omega) pres
    (fun x hx => by
      obtain ⟨xb,no⟩ := mem_sdiff.mp hx
      exact (nb x (pB x xb) (pq.trans_lt (above x xb)) no).le) card
  have one : weight s Q ≤ weight s p := Nat.add_le_add_right (Nat.div_le_div_left pq p0) 1
  have out : P \ A = insert Q B := by
    rw [split,union_sdiff_left]
    exact sdiff_eq_self_of_disjoint dis.symm
  apply cap A sub small
  intro m hm slots
  rw [out]
  have h := cost_scaled n M s (insert Q B) (fun x hx => by
    rcases mem_insert.mp hx with rfl | h; exact (pl _ memQ).pos; exact (pB _ h).pos)
  rw [sum_insert qnot,card_insert_of_notMem qnot] at h
  have weighted := Nat.mul_le_mul_left (n/M) (Nat.add_le_add one weights)
  have counts := Nat.mul_le_mul_left s (Nat.add_le_add_right card 1)
  exact scaled_room (s:=s) (by decide) slots slack (h.trans (Nat.add_le_add weighted counts))
    (tail_room hm)

end SunPath

namespace SunPath

open Finset

def trial (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range ((if p≤4096 then 64 else p)+1)).all
    fun m => decide (m<2 ∨ p < m * m ∨ p%m ≠ 0)

theorem trial_iff (p : ℕ) : trial p = true ↔ p.Prime := by
  have enough : p.sqrt ≤ (if p≤4096 then 64 else p) := by
    split_ifs with small
    · have := Nat.sqrt_le_sqrt small
      exact this.trans (show (4096:ℕ).sqrt ≤ 64 by norm_num)
    · exact Nat.sqrt_le_self _
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.prime_def_le_sqrt, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨hp,div⟩
    refine ⟨hp,fun m low high => ?_⟩
    have h := div m (Nat.lt_succ_of_le (high.trans enough))
    have sq := Nat.le_sqrt.mp high
    omega
  · rintro ⟨hp,div⟩
    refine ⟨hp,fun m _ => ?_⟩
    by_cases low : m<2
    · exact Or.inl low
    by_cases big : p < m * m
    · exact Or.inr (Or.inl big)
    exact Or.inr (Or.inr (div m (by omega) (Nat.le_sqrt.mpr (by omega))))

/-- A structurally recursive product, weight sum, and count of primes in (p,y]. -/
def replay (s p : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (1,0,0)
  | y+1 =>
    let prev := replay s p y
    if p<y+1 ∧ trial (y+1) then
      ((y+1)*prev.1, weight s (y+1)+prev.2.1, prev.2.2+1)
    else prev

theorem replay_ok (s p y : ℕ) :
    replay s p y = (∏ x ∈ band p y, x, ∑ x ∈ band p y, weight s x, (band p y).card) := by
  induction y with
  | zero =>
    have zero : band p 0 = ∅ := eq_empty_iff_forall_notMem.mpr (fun x h => by
      obtain ⟨mem,gt⟩ := mem_filter.mp h
      have le := Nat.le_of_mem_primesLE mem
      omega)
    simp [replay,zero]
  | succ y ih =>
    have no : y+1 ∉ band p y := fun hy => by
      have le := Nat.le_of_mem_primesLE (mem_filter.mp hy).1
      omega
    by_cases h : (y+1).Prime
    · by_cases lo : p<y+1
      · have add : band p (y+1)= insert (y+1) (band p y) := by
          simp [band,Nat.primesLE_succ,h,lo,Finset.filter_insert]
        simp [replay, add, h, lo, trial_iff, ih, no]
      · have same : band p (y+1) = band p y := by
          simp [band,Nat.primesLE_succ,h,lo,Finset.filter_insert]
        simp [replay,same,lo,ih]
    · have same : band p (y+1)=band p y := by simp [band,Nat.primesLE_succ,h]
      simp [replay,same,trial_iff,h,ih]

theorem replay_primorial (z : ℕ) : (replay 0 0 z).1 = primorial z := by
  rw [replay_ok,primorial_eq_prod_primesLE]
  have eq : band 0 z = z.primesLE := by
    ext x
    simp only [band,mem_filter,and_iff_left_iff_imp]
    exact fun h => (Nat.prime_of_mem_primesLE h).pos
  rw [eq]

def numericalTest (lo hi k p y : ℕ) : Bool :=
  let s := 2^40
  let (product,total,count) := replay s p y
  let w := weight s p + total
  let r := count+1
  let v := 2^k
  decide (4≤k ∧ k≤lo ∧ 0<p ∧ p≤y ∧ (replay 0 0 (p-1)).1 ≤ 2^(lo-k) ∧
    2^(2*hi+2) ≤ 2^(lo-k)*((y+1)*product) ∧ 3*w*(v+1)+(3*r+16)*s<v*s)

theorem replay_pass {lo hi k p y : ℕ} (h : numericalTest lo hi k p y = true) :
    bandTest lo hi k p y := by
  have prod0 : (∏ x ∈ band 0 (p-1), x) = primorial (p-1) := by
    simpa only [replay_ok] using replay_primorial (p-1)
  simpa only [numericalTest,replay_ok,prod0,decide_eq_true_eq,bandTest] using h

end SunPath

namespace SunPath

open Finset

/-- Conditional bound for the primes that remain after testing known divisors.
This certificate covers every integer in its bit interval with that pattern. -/
theorem remaining_prime_bounds (B : Finset ℕ) {K top p y : ℕ}
    (p0 : 0<p) (py : p ≤ y) (hp : ∀ x∈B, x.Prime ∧ p<x)
    (size : K*(∏ x ∈ B, x) < top)
    (stop : top ≤ K*((y+1)*∏ x ∈ band p y, x)) (s : ℕ) :
    B.card ≤ (band p y).card ∧ (∑ x ∈ B, weight s x) ≤ ∑ x ∈ band p y, weight s x := by
  let F := band p y
  have pres (x : ℕ) (h : x ∈ F) : 0<x ∧ x≤y := by
    obtain ⟨h,_⟩ := mem_filter.mp h
    exact ⟨(Nat.prime_of_mem_primesLE h).pos,Nat.le_of_mem_primesLE h⟩
  have missing {x : ℕ} (mem : x ∈ B) (abs : x ∉ F) : y<x := by
    by_contra! h
    obtain ⟨pr,lt⟩ := hp x mem
    exact abs (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨h,pr⟩,lt⟩)
  have card : B.card ≤ F.card := by
    by_contra! bigger
    have yn : y+1 ∉ F := fun h => by have := (pres _ h).2; omega
    have large : (insert (y+1) F).card ≤ B.card := by rw [card_insert_of_notMem yn]; omega
    have mul := compare_prime_products (F:=insert (y+1) F) (B:=B) (z:=y+1) (by omega)
      (fun x hx => by rcases mem_insert.mp hx with rfl | h; exact le_rfl; have := (pres x h).2; omega)
      (fun _ hx => by
        obtain ⟨xb,no⟩ := mem_sdiff.mp hx
        exact missing xb (fun h => no (mem_insert_of_mem h))) large
    rw [prod_insert yn] at mul
    exact (Nat.not_lt_of_ge (stop.trans (Nat.mul_le_mul_left K mul))) size
  exact ⟨card,compare_prime_weights (B:=B) (F:=F) (z:=y) s (by omega) pres
    (fun _ hx => (missing (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2).le) card⟩

end SunPath

namespace SunPath

open Finset

/-- A prefix-tree leaf covers every n with the prescribed small prime support.
Its numerical data are independent of the still-unknown prime factors. -/
theorem uniform_leaf (n lo hi p y scale : ℕ) (S A : Finset ℕ)
    (hscale : 0<scale) (hn : 2≤n) (low : lo≤n) (high : n≤hi)
    (p0 : 0<p) (py : p≤y) (sub : A ⊆ S)
    (known : S ⊆ ((n-1)*(n+1)).primeFactors)
    (more : ∀ x ∈ ((n-1)*(n+1)).primeFactors \ S, p<x)
    (prod_bound : hi^2 ≤ (∏ x ∈ S,x)*((y+1)*∏ x ∈ band p y, x))
    (test : let v := lo/(∏ x ∈ A,x)
            let w := (∑ x ∈ S \ A, weight scale x) + ∑ x ∈ band p y, weight scale x
            let r := (S \ A).card+(band p y).card
            3*w*(v+1)+(3*r+16)*scale < v*scale) : ∃ m M, liftAt n m M := by
  let N := (n-1)*(n+1)
  let P := N.primeFactors
  let B := P \ S
  let M := ∏ x ∈ A,x
  have prime (x : ℕ) (h : x ∈ P) : x.Prime := (Nat.mem_primeFactors.mp h).1
  have pB (x : ℕ) (h : x∈B) : x.Prime ∧ p<x := ⟨prime _ (mem_sdiff.mp h).1,more x h⟩
  have prle : (∏ x ∈ P,x) ≤ N :=
    Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.prod_primeFactors_dvd _)
  have sn : N < hi^2 := by
    dsimp [N]
    nlinarith [Nat.sub_add_cancel (show 1≤n by omega)]
  have pprod : (∏ x ∈ S,x)*(∏ x ∈ B,x) < hi^2 := by
    have z := Finset.prod_sdiff (f:=fun x : ℕ => x) known
    rw [mul_comm,z]
    exact prle.trans_lt sn
  obtain ⟨count,weights⟩ := remaining_prime_bounds B p0 py pB pprod prod_bound scale
  have across : P \ A = (S \ A) ∪ B := by
    ext x
    simp only [B,mem_sdiff,mem_union]
    by_cases s : x ∈ S
    · have mem : x ∈ P := known s; simp [s,mem]
    · have a : x ∉ A := fun h => s (sub h)
      simp [s,a]
  have dis : Disjoint (S \ A) B :=
    disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 (mem_sdiff.mp hx).1)
  have scaled := cost_scaled n M scale (P \ A) (fun x hx => (prime x (mem_sdiff.mp hx).1).pos)
  have W := Nat.add_le_add_left weights (∑ x ∈ S \ A, weight scale x)
  have C := Nat.add_le_add_left count (S \ A).card
  rw [across,sum_union dis,card_union_of_disjoint dis] at scaled
  have bound := scaled.trans (Nat.add_le_add (Nat.mul_le_mul_left (n/M) W)
    (Nat.mul_le_mul_left scale C))
  obtain ⟨pos,sq,dvd,fac⟩ := prefix_factors A (sub.trans known)
  obtain ⟨m,elig,cong,limit⟩ := small_base n M pos
  have vlow : lo/M ≤ n/M := Nat.div_le_div_right low
  have budget := scaled_room hscale vlow test bound (tail_room limit)
  have before : m<n := by
    by_contra! hm
    simp [Nat.sub_eq_zero_of_le hm] at budget
  have eq : P.filter (fun x => ¬ x ∣ M) = P \ A := by
    ext x
    simp only [mem_filter,mem_sdiff]
    apply and_congr_right
    intro hx
    have equiv : x ∈ A ↔ x ∣ M := by
      rw [← fac, Nat.mem_primeFactors_of_ne_zero pos.ne']
      exact and_iff_right (prime x hx)
    exact not_congr equiv.symm
  refine ⟨m,M,elig,before,pos,sq,dvd,cong,limit,?_⟩
  change 3*cost n M (P.filter _)+6 < (n-m)/M
  rw [eq,across]
  exact budget

end SunPath

namespace SunPath

/-- Recover the actual prime support from a product certificate. -/
theorem factor_support {N : ℕ} (l : List ℕ) (eq : l.prod=N)
    (pr : ∀ p ∈ l, p.Prime) : l.toFinset = N.primeFactors := by
  rw [← Nat.toFinset_factors]
  exact List.toFinset_eq_of_perm _ _ (Nat.primeFactorsList_unique eq pr)

/-- A single index can be certified by giving its prime factors with multiplicity
and the prefix used as modulus. It suffices to validate primality once for each
member of a shared prime table. -/
def rowOK (n m : ℕ) (l taken : List ℕ) : Bool :=
  let M := taken.prod
  let P := l.toFinset
  let T := P.filter fun p => ¬p ∣ M
  decide (l.prod=(n-1)*(n+1) ∧ taken.Nodup ∧ taken.toFinset ⊆ P ∧
    1 ≤ m ∧ m ≠ 2 ∧ m ≠ 5 ∧ m ≠ 11 ∧ m < n ∧ m%M = n%M ∧ m < 4*M ∧
    3*cost n M T+6 < (n-m)/M)

theorem row_lift {n m : ℕ} {l taken : List ℕ} (pr : ∀ p ∈ l, p.Prime)
    (ok : rowOK n m l taken = true) : liftAt n m taken.prod := by
  simp only [rowOK, decide_eq_true_eq] at ok
  obtain ⟨prod,nd,subset,a,b,c,d,lt,cong,hi,slots⟩ := ok
  have support := factor_support l prod pr
  rw [support] at subset slots
  obtain ⟨pos,sq,dvd,_⟩ := prefix_factors _ subset
  have same : (∏ x ∈ taken.toFinset, x)=taken.prod := by simpa using List.prod_toFinset (fun x : ℕ => x) nd
  rw [same] at pos sq dvd
  exact ⟨⟨a,b,c,d⟩,lt,pos,sq,dvd,cong,hi,slots⟩

end SunPath

namespace SunPath

/-- The table records no primality hypotheses; every entry is checked by
trial division up to a supplied square-root bound. -/
def trialBound (bound p : ℕ) : Bool :=
  decide (2≤p ∧ p<(bound+1)^2) && (List.range (bound+1)).all fun m =>
    decide (m<2 ∨ p < m*m ∨ p%m ≠ 0)

theorem prime_of_trialBound {bound p : ℕ} (h : trialBound bound p = true) : p.Prime := by
  simp only [trialBound, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨lo,top⟩,good⟩ := h
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨lo,fun m hm hsq => ?_⟩
  have bound' := Nat.sqrt_lt'.mpr top
  have sq := Nat.le_sqrt.mp hsq
  have ok := good m (hsq.trans_lt bound')
  rw [Nat.dvd_iff_mod_eq_zero]
  omega

abbrev ArithmeticRow := ℕ × ℕ × List ℕ × List ℕ

def rowPass (table : List ℕ) (r : ArithmeticRow) : Bool :=
  let (n,m,l,taken) := r
  rowOK n m l taken && l.all (fun p => table.contains p)

theorem block_pass {table : List ℕ} (pr : ∀ p ∈ table, p.Prime)
    (rows : List ArithmeticRow) (ok : rows.all (rowPass table) = true) :
    ∀ n ∈ rows.map Prod.fst, ∃ m M, liftAt n m M := by
  intro n hn
  obtain ⟨⟨x,m,l,taken⟩,mem,rfl⟩ := List.mem_map.mp hn
  have h := List.all_eq_true.mp ok _ mem
  simp only [rowPass,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at h
  exact ⟨m,taken.prod,row_lift (fun p hp => pr p (h.2 p hp)) h.1⟩

end SunPath

namespace SunPath

def nextResidues (K p : ℕ) (R : List ℕ) : List ℕ :=
  R.flatMap fun r => ((List.range p).map (fun j => r+K*j)).filter
    (fun t => t^2%p=1%p)

theorem mem_nextResidues {n K p : ℕ} (R : List ℕ) (pos : 0<p)
    (hn : 1 ≤ n) (mem : n%K ∈ R) (div : p ∣ (n-1)*(n+1)) :
    n%(K*p) ∈ nextResidues K p R := by
  unfold nextResidues
  apply List.mem_flatMap.mpr
  refine ⟨n%K,mem,List.mem_filter.mpr ⟨?_,?_⟩⟩
  · exact List.mem_map.mpr ⟨n/K%p,List.mem_range.mpr (Nat.mod_lt _ pos),Nat.mod_mul.symm⟩
  · simp only [decide_eq_true_eq]
    have eq : n^2=(n-1)*(n+1)+1 := by nlinarith [Nat.sub_add_cancel hn]
    have cong : n%(K*p) ≡ n [MOD p] := Nat.mod_mul_left_mod n K p
    have h := (cong.pow 2)
    change _%p=_%p at h
    rw [h,eq,Nat.add_mod,Nat.mod_eq_zero_of_dvd div,Nat.zero_add,Nat.mod_mod]

def intervalCases (K lo hi : ℕ) (R : List ℕ) : List ℕ :=
  R.flatMap fun r => ((List.range (hi/K-lo/K+1)).map
    (fun j => r+K*(lo/K+j))).filter (fun n => lo≤n ∧ n≤hi)

theorem mem_intervalCases {n K lo hi : ℕ} (R : List ℕ) (low : lo≤n) (high : n≤hi)
    (mem : n%K ∈ R) : n ∈ intervalCases K lo hi R := by
  unfold intervalCases
  apply List.mem_flatMap.mpr
  refine ⟨n%K,mem,List.mem_filter.mpr ⟨?_,by simpa using And.intro low high⟩⟩
  have h₁ : lo/K ≤ n/K := Nat.div_le_div_right low
  have h₂ : n/K ≤ hi/K := Nat.div_le_div_right high
  refine List.mem_map.mpr ⟨n/K-lo/K,List.mem_range.mpr (by omega),?_⟩
  rw [show lo/K+(n/K-lo/K)=n/K by omega, Nat.mod_add_div]

end SunPath

namespace SunPath
open Finset

structure SearchState where
  p : ℕ
  chosen : List ℕ
  absent : List ℕ
  modulus : ℕ
  residues : List ℕ

def startState : SearchState := ⟨1,[],[],1,[0]⟩

def SearchState.skip (s : SearchState) (q : ℕ) : SearchState :=
  {s with p := q, absent := q :: s.absent}

def SearchState.takePrime (s : SearchState) (q : ℕ) : SearchState :=
  ⟨q,s.chosen ++ [q],s.absent,s.modulus*q,nextResidues s.modulus q s.residues⟩

structure Describes (n : ℕ) (s : SearchState) : Prop where
  known : s.chosen.toFinset ⊆ ((n-1)*(n+1)).primeFactors
  above : ∀ x ∈ ((n-1)*(n+1)).primeFactors \ s.chosen.toFinset, s.p<x
  absent : ∀ x ∈ s.absent, ¬x ∣ (n-1)*(n+1)
  residue : n%s.modulus ∈ s.residues

theorem start_describes (n : ℕ) : Describes n startState := by
  refine ⟨by simp [startState],?_,by simp [startState],by simp [startState,Nat.mod_one]⟩
  intro x hx
  exact (Nat.mem_primeFactors.mp (mem_sdiff.mp hx).1).1.one_lt

def gapTest (p q : ℕ) : Bool :=
  trial q && (List.range q).all (fun x => decide (x≤p) || !(trial x))

theorem classify_prime {n : ℕ} {s : SearchState} {q : ℕ} (hn : 2≤n)
    (obs : Describes n s) (gap : gapTest s.p q = true) :
    Describes n (s.skip q) ∨ Describes n (s.takePrime q) := by
  simp only [gapTest,Bool.and_eq_true,trial_iff,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at gap
  have large {x : ℕ} (old : x ∈ ((n-1)*(n+1)).primeFactors \ s.chosen.toFinset)
      (ne : x ≠ q) : q<x := by
    by_contra! h
    have a := obs.above x old
    have b := (Nat.mem_primeFactors.mp (mem_sdiff.mp old).1).1
    have flag := (trial_iff x).2 b
    rcases gap.2 x (lt_of_le_of_ne h ne) with h | h
    · omega
    · simp [flag] at h
  by_cases div : q ∣ (n-1)*(n+1)
  · right
    have mem : q ∈ ((n-1)*(n+1)).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨gap.1,div,Nat.mul_ne_zero (by omega) (by omega)⟩
    refine ⟨?_,?_,obs.absent,mem_nextResidues _ gap.1.pos (by omega) obs.residue div⟩
    · intro x hx
      simp only [SearchState.takePrime,List.toFinset_append,List.toFinset_cons,
        List.toFinset_nil,insert_empty,mem_union,mem_singleton] at hx
      rcases hx with old | rfl
      · exact obs.known old
      · exact mem
    · intro x hx
      obtain ⟨mem',no⟩ := mem_sdiff.mp hx
      have absent : x ∉ s.chosen.toFinset ∧ x ≠ q := by
        simpa [SearchState.takePrime,and_comm] using no
      exact large (mem_sdiff.mpr ⟨mem',absent.1⟩) absent.2
  · left
    refine ⟨obs.known,?_,?_,obs.residue⟩
    · intro x hx
      apply large hx
      rintro rfl
      exact div (Nat.mem_primeFactors.mp (mem_sdiff.mp hx).1).2.1
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact div
      · exact obs.absent x h

inductive CoverageTree where
  | uniform (takeCount cutoff : ℕ)
  | explicitRows (rows : List ArithmeticRow)
  | branch (q : ℕ) (skip takePrime : CoverageTree)

def uniformTest (lo hi : ℕ) (s : SearchState) (k y : ℕ) : Bool :=
  let S := s.chosen.toFinset
  let A := (s.chosen.take k).toFinset
  let scale := 2^32
  let (product, w0, r0) := replay scale s.p y
  let v := lo / (∏ x ∈ A,x)
  let w := (∑ x ∈ S \ A, weight scale x) + w0
  let r := (S \ A).card + r0
  decide (0<s.p ∧ s.p≤y ∧ hi^2≤(∏ x ∈ S,x)*((y+1)*product) ∧
          3*w*(v+1)+(3*r+16)*scale<v*scale)

def coveredIndex (seeds : List ℕ) (s : SearchState) (ns : List ℕ) (n : ℕ) : Bool :=
  decide (n=0 ∨ n=2 ∨ n=5 ∨ n=11) || seeds.contains n ||
    s.absent.any (fun p => decide (p ∣ (n-1)*(n+1))) || ns.contains n

def coveragePass (table seeds : List ℕ) (lo hi : ℕ) : CoverageTree → SearchState → Bool
  | .uniform k y, s => uniformTest lo hi s k y
  | .explicitRows rows, s =>
    rows.all (rowPass table) && (intervalCases s.modulus lo hi s.residues).all
      (coveredIndex seeds s (rows.map Prod.fst))
  | .branch q a b, s =>
    gapTest s.p q && coveragePass table seeds lo hi a (s.skip q) &&
      coveragePass table seeds lo hi b (s.takePrime q)

theorem coverage_sound (table seeds : List ℕ) (ptable : ∀ p ∈ table, p.Prime)
    (lo hi n : ℕ) (hn : 2≤n) (eligibleN : eligible n) (nonseed : n ∉ seeds)
    (low : lo≤n) (high : n≤hi) (tree : CoverageTree) (s : SearchState)
    (obs : Describes n s) (pass : coveragePass table seeds lo hi tree s = true) :
    ∃ m M, liftAt n m M := by
  induction tree generalizing s with
  | uniform k y =>
    simp only [coveragePass,uniformTest,replay_ok,decide_eq_true_eq] at pass
    refine uniform_leaf n lo hi s.p y (2^32) s.chosen.toFinset (s.chosen.take k).toFinset
      (by decide) hn low high pass.1 pass.2.1 ?_ obs.known obs.above pass.2.2.1 pass.2.2.2
    intro x hx
    exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  | explicitRows rows =>
    simp only [coveragePass,Bool.and_eq_true] at pass
    have ok := List.all_eq_true.mp pass.2 n (mem_intervalCases _ low high obs.residue)
    simp only [coveredIndex,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem,
      List.any_eq_true] at ok
    rcases ok with (((bad | seed) | ⟨p,hp,dvd⟩) | yes)
    · unfold eligible at eligibleN; omega
    · exact False.elim (nonseed seed)
    · exact False.elim (obs.absent p hp dvd)
    · exact block_pass ptable rows pass.1 n yes
  | branch q a b ha hb =>
    simp only [coveragePass,Bool.and_eq_true] at pass
    rcases classify_prime hn obs pass.1.1 with left | right
    · exact ha _ left pass.1.2
    · exact hb _ right pass.2

end SunPath

namespace SunCoverage
open SunPath
def seeds : List ℕ := [1, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 46, 47, 49, 50, 51, 53, 54, 55, 56, 59, 61, 62, 64, 65, 66, 67, 69, 71, 74, 76, 77, 79, 83, 85, 86, 89, 91, 92, 94, 99, 101, 103, 104, 106, 109, 111, 113, 116, 118, 119, 121, 125, 131, 134, 139, 141, 146, 149, 151, 154, 155, 161, 164, 166, 169, 176, 179, 181, 188, 191, 194, 196, 197, 199, 209, 211, 221, 229, 239, 241, 246, 251, 254, 259, 265, 271, 274, 281, 286, 307, 309, 311, 316, 329, 331, 341, 349, 351, 356, 379, 386, 389, 391, 419, 421, 428, 439, 449, 454, 461, 469, 491, 496, 526, 559, 571, 631, 659, 664, 671, 701, 727, 769, 781, 881, 911, 1079, 1091, 1121, 1156, 1189, 1231, 1301, 1429, 1574, 1616, 2276, 2311, 2729, 3191, 3431, 3739, 4369, 5851]
def table : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 887, 907, 911, 919, 929, 937, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1129, 1153, 1171, 1181, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1277, 1283, 1289, 1291, 1303, 1307, 1319, 1321, 1361, 1367, 1373, 1423, 1427, 1429, 1447, 1451, 1459, 1471, 1481, 1483, 1487, 1489, 1499, 1511, 1549, 1553, 1559, 1571, 1583, 1597, 1601, 1609, 1613, 1619, 1621, 1637, 1667, 1669, 1693, 1699, 1733, 1753, 1759, 1777, 1783, 1787, 1789, 1823, 1847, 1877, 1907, 1913, 1931, 1949, 1951, 1973, 1979, 1993, 1997, 2003, 2027, 2039, 2053, 2063, 2069, 2081, 2131, 2143, 2221, 2239, 2269, 2273, 2281, 2309, 2311, 2381, 2383, 2399, 2411, 2473, 2477, 2503, 2521, 2579, 2621, 2633, 2659, 2677, 2687, 2693, 2719, 2729, 2731, 2749, 2791, 2803, 2861, 2887, 2897, 2903, 2909, 2917, 2969, 2971, 3001, 3019, 3079, 3089, 3187, 3203, 3217, 3299, 3319, 3323, 3347, 3371, 3413, 3433, 3463, 3467, 3469, 3533, 3571, 3671, 3677, 3779, 3797, 3823, 3851, 3863, 3907, 3929, 3989, 4003, 4007, 4051, 4093, 4157, 4219, 4229, 4289, 4337, 4363, 4621, 4877, 4909, 5003, 5209, 5431, 5569, 5623, 5741, 5743, 5801, 5867, 5927, 5987, 6007, 6367, 6469, 6521, 6563, 6653, 6673, 6823, 6827, 7151, 7213, 7507, 7853, 7867, 7949, 7951, 8009, 8087, 8191, 8581, 8693, 9007, 9011, 9323, 9431, 9817, 10009, 10313, 10723, 10909, 11251, 12011, 12157, 12479, 12763, 14767, 15013, 15017, 15383, 17107, 17117, 18329, 19853, 20021, 20809, 21523, 21817, 22453, 23203, 28279, 29453, 30029, 30631, 31699, 31907, 32141, 32797, 40841, 63397, 102101, 102103, 255253, 296929, 538871]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem table_ok : ∀ p ∈ table, p.Prime := by
  have h : table.all (trialBound 735) = true := by decide
  exact fun p hp => prime_of_trialBound (List.all_eq_true.mp h p hp)

private def tree1 : CoverageTree :=
(.explicitRows [])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem pass1 : coveragePass table seeds 2 3 tree1 startState = true := by decide

private def tree2 : CoverageTree :=
(.explicitRows [])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem pass2 : coveragePass table seeds 4 7 tree2 startState = true := by decide

private def tree3 : CoverageTree :=
(.explicitRows [])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem pass3 : coveragePass table seeds 8 15 tree3 startState = true := by decide

private def tree4 : CoverageTree :=
(.explicitRows [(18,1,[17, 19],[]),
(30,1,[29, 31],[])])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem pass4 : coveragePass table seeds 16 31 tree4 startState = true := by decide

private def tree5 : CoverageTree :=
(.explicitRows [(33,1,[2, 2, 2, 2, 2, 2, 17],[2]),
(42,1,[41, 43],[]),
(45,1,[2, 2, 2, 11, 23],[2]),
(48,1,[7, 7, 47],[]),
(52,1,[3, 17, 53],[3]),
(57,1,[2, 2, 2, 2, 7, 29],[2]),
(58,1,[3, 19, 59],[3]),
(60,1,[59, 61],[]),
(63,1,[2, 2, 2, 2, 2, 2, 2, 31],[2])])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem pass5 : coveragePass table seeds 32 63 tree5 startState = true := by decide

private def tree6 : CoverageTree :=
(.explicitRows [(68,8,[3, 23, 67],[3]),
(70,1,[3, 23, 71],[3]),
(72,1,[71, 73],[]),
(73,1,[2, 2, 2, 2, 3, 3, 37],[2, 3]),
(75,1,[2, 2, 2, 19, 37],[2]),
(78,1,[7, 11, 79],[]),
(80,8,[3, 3, 3, 3, 79],[3]),
(81,1,[2, 2, 2, 2, 2, 5, 41],[2]),
(82,1,[3, 3, 3, 3, 83],[3]),
(84,1,[5, 17, 83],[]),
(87,1,[2, 2, 2, 2, 11, 43],[2]),
(88,1,[3, 29, 89],[3]),
(90,1,[7, 13, 89],[]),
(93,1,[2, 2, 2, 23, 47],[2]),
(95,17,[2, 2, 2, 2, 2, 2, 3, 47],[2, 3]),
(96,1,[5, 19, 97],[]),
(97,1,[2, 2, 2, 2, 2, 2, 3, 7, 7],[2, 3]),
(98,8,[3, 3, 11, 97],[3]),
(100,1,[3, 3, 11, 101],[3]),
(102,1,[101, 103],[]),
(105,1,[2, 2, 2, 2, 13, 53],[2]),
(107,17,[2, 2, 2, 3, 3, 3, 53],[2, 3]),
(108,1,[107, 109],[]),
(110,8,[3, 37, 109],[3]),
(112,1,[3, 37, 113],[3]),
(114,1,[5, 23, 113],[]),
(115,1,[2, 2, 2, 3, 19, 29],[2, 3]),
(117,1,[2, 2, 2, 29, 59],[2]),
(120,1,[7, 11, 11, 17],[]),
(122,8,[3, 11, 11, 41],[3]),
(123,1,[2, 2, 2, 31, 61],[2]),
(124,1,[3, 5, 5, 5, 41],[3]),
(126,1,[5, 5, 5, 127],[]),
(127,1,[2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7],[2, 3])])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem pass6 : coveragePass table seeds 64 127 tree6 startState = true := by decide

private def tree7 : CoverageTree :=
(.branch 2
(.branch 3
(.branch 5
(.branch 7
(.branch 11
(.uniform 0 22)
(.explicitRows [(210,1,[11, 19, 211],[]),
(252,1,[11, 23, 251],[])]))
(.explicitRows [(162,1,[7, 23, 163],[]),
(132,1,[7, 19, 131],[])]))
(.explicitRows [(156,1,[5, 31, 157],[]),
(186,1,[5, 11, 17, 37],[5]),
(216,1,[5, 7, 31, 43],[5]),
(144,4,[5, 11, 13, 29],[5]),
(174,4,[5, 5, 7, 173],[5]),
(204,4,[5, 7, 29, 41],[5]),
(234,1,[5, 47, 233],[])]))
(.branch 5
(.branch 7
(.branch 11
(.branch 13
(.branch 17
(.uniform 1 30)
(.explicitRows [(152,8,[3, 3, 17, 151],[3])]))
(.explicitRows [(220,1,[3, 13, 17, 73],[3]),
(170,8,[3, 3, 13, 13, 19],[3]),
(248,8,[3, 13, 19, 83],[3])]))
(.explicitRows [(142,1,[3, 11, 13, 47],[3]),
(208,1,[3, 3, 11, 19, 23],[3])]))
(.explicitRows [(148,1,[3, 7, 7, 149],[3]),
(190,1,[3, 3, 3, 7, 191],[3]),
(232,1,[3, 7, 11, 233],[3]),
(160,1,[3, 7, 23, 53],[3]),
(202,1,[3, 7, 29, 67],[3]),
(218,8,[3, 7, 31, 73],[3]),
(230,8,[3, 7, 11, 229],[3])]))
(.explicitRows [(136,1,[3, 3, 3, 5, 137],[3]),
(226,1,[3, 3, 5, 5, 227],[3]),
(184,1,[3, 5, 37, 61],[3]),
(214,1,[3, 5, 43, 71],[3]),
(244,4,[3, 3, 3, 3, 3, 5, 7, 7],[3, 5]),
(206,8,[3, 3, 5, 23, 41],[3]),
(236,8,[3, 5, 47, 79],[3]),
(224,8,[3, 3, 5, 5, 223],[3])])))
(.explicitRows [(129,1,[2, 2, 2, 2, 2, 2, 2, 2, 5, 13],[2]),
(133,1,[2, 2, 2, 3, 11, 67],[2, 3]),
(135,1,[2, 2, 2, 2, 17, 67],[2]),
(137,17,[2, 2, 2, 2, 3, 17, 23],[2, 3]),
(143,17,[2, 2, 2, 2, 2, 3, 3, 71],[2, 3]),
(145,1,[2, 2, 2, 2, 2, 3, 3, 73],[2, 3]),
(147,1,[2, 2, 2, 37, 73],[2]),
(153,1,[2, 2, 2, 2, 7, 11, 19],[2]),
(157,1,[2, 2, 2, 3, 13, 79],[2, 3]),
(159,1,[2, 2, 2, 2, 2, 2, 5, 79],[2]),
(163,1,[2, 2, 2, 3, 3, 3, 3, 41],[2, 3]),
(165,1,[2, 2, 2, 41, 83],[2]),
(167,17,[2, 2, 2, 2, 3, 7, 83],[2, 3]),
(171,1,[2, 2, 2, 5, 17, 43],[2]),
(173,17,[2, 2, 2, 3, 29, 43],[2, 3]),
(175,1,[2, 2, 2, 2, 2, 3, 11, 29],[2, 3]),
(177,1,[2, 2, 2, 2, 2, 11, 89],[2]),
(183,1,[2, 2, 2, 2, 7, 13, 23],[2]),
(185,17,[2, 2, 2, 2, 3, 23, 31],[2, 3]),
(187,1,[2, 2, 2, 3, 31, 47],[2, 3]),
(189,1,[2, 2, 2, 5, 19, 47],[2]),
(193,1,[2, 2, 2, 2, 2, 2, 2, 3, 97],[2, 3]),
(195,1,[2, 2, 2, 7, 7, 97],[2]),
(201,1,[2, 2, 2, 2, 5, 5, 101],[2]),
(203,17,[2, 2, 2, 3, 17, 101],[2, 3]),
(205,1,[2, 2, 2, 3, 17, 103],[2, 3]),
(207,1,[2, 2, 2, 2, 2, 13, 103],[2]),
(213,1,[2, 2, 2, 53, 107],[2]),
(215,17,[2, 2, 2, 2, 3, 3, 3, 107],[2, 3]),
(217,1,[2, 2, 2, 2, 3, 3, 3, 109],[2, 3]),
(219,1,[2, 2, 2, 5, 11, 109],[2]),
(223,1,[2, 2, 2, 2, 2, 2, 3, 7, 37],[2, 3]),
(225,1,[2, 2, 2, 2, 2, 2, 7, 113],[2]),
(227,17,[2, 2, 2, 3, 19, 113],[2, 3]),
(231,1,[2, 2, 2, 2, 5, 23, 29],[2]),
(233,17,[2, 2, 2, 2, 3, 3, 13, 29],[2, 3]),
(235,1,[2, 2, 2, 3, 3, 13, 59],[2, 3]),
(237,1,[2, 2, 2, 7, 17, 59],[2]),
(243,1,[2, 2, 2, 11, 11, 61],[2]),
(245,17,[2, 2, 2, 3, 41, 61],[2, 3]),
(247,1,[2, 2, 2, 2, 3, 31, 41],[2, 3]),
(249,1,[2, 2, 2, 2, 5, 5, 5, 31],[2]),
(253,1,[2, 2, 2, 3, 3, 7, 127],[2, 3]),
(255,1,[2, 2, 2, 2, 2, 2, 2, 2, 2, 127],[2])]))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem pass7 : coveragePass table seeds 128 255 tree7 startState = true := by decide

private def tree8 : CoverageTree :=
(.branch 2
(.branch 3
(.branch 5
(.branch 7
(.uniform 0 22)
(.branch 11
(.branch 13
(.branch 17
(.uniform 0 30)
(.explicitRows [(288,1,[7, 17, 17, 41],[])]))
(.explicitRows [(300,1,[7, 13, 23, 43],[])]))
(.explicitRows [(342,1,[7, 7, 7, 11, 31],[])])))
(.branch 7
(.branch 11
(.branch 13
(.uniform 1 28)
(.explicitRows [(324,4,[5, 5, 13, 17, 19],[5])]))
(.explicitRows [(276,1,[5, 5, 11, 277],[]),
(474,4,[5, 5, 11, 19, 43],[5])]))
(.explicitRows [(456,1,[5, 7, 13, 457],[5]),
(426,1,[5, 5, 7, 17, 61],[5]),
(414,4,[5, 7, 59, 83],[5]),
(384,4,[5, 7, 11, 383],[5])])))
(.branch 5
(.branch 7
(.branch 11
(.uniform 1 22)
(.explicitRows [(298,1,[3, 3, 3, 11, 13, 23],[3]),
(430,1,[3, 11, 13, 431],[3]),
(340,1,[3, 11, 31, 113],[3]),
(472,1,[3, 11, 43, 157],[3]),
(320,8,[3, 11, 29, 107],[3]),
(452,8,[3, 11, 41, 151],[3]),
(362,8,[3, 11, 11, 19, 19],[3])]))
(.explicitRows [(358,1,[3, 7, 17, 359],[3]),
(400,1,[3, 7, 19, 401],[3]),
(442,1,[3, 3, 7, 7, 443],[3]),
(328,1,[3, 7, 47, 109],[3]),
(370,1,[3, 3, 7, 41, 53],[3]),
(412,1,[3, 7, 59, 137],[3]),
(260,8,[3, 3, 7, 29, 37],[3]),
(302,8,[3, 7, 43, 101],[3]),
(470,8,[3, 7, 67, 157],[3]),
(272,8,[3, 7, 13, 271],[3]),
(398,8,[3, 7, 19, 397],[3]),
(440,8,[3, 3, 7, 7, 439],[3]),
(482,8,[3, 7, 13, 23, 37],[3])]))
(.branch 7
(.branch 11
(.branch 13
(.branch 17
(.branch 19
(.branch 23
(.branch 29
(.branch 31
(.branch 37
(.branch 41
(.branch 43
(.branch 47
(.branch 53
(.branch 59
(.uniform 1 70)
(.explicitRows []))
(.explicitRows [(266,8,[3, 5, 53, 89],[3])]))
(.explicitRows []))
(.explicitRows []))
(.explicitRows []))
(.explicitRows [(334,1,[3, 3, 5, 37, 67],[3])]))
(.explicitRows [(466,1,[3, 5, 31, 467],[3]),
(464,8,[3, 5, 31, 463],[3])]))
(.explicitRows [(434,8,[3, 5, 29, 433],[3])]))
(.explicitRows [(346,1,[3, 5, 23, 347],[3])]))
(.explicitRows [(436,1,[3, 5, 19, 23, 29],[3, 5]),
(476,8,[3, 3, 5, 5, 19, 53],[3]),
(284,8,[3, 5, 19, 283],[3])]))
(.explicitRows [(256,1,[3, 5, 17, 257],[3]),
(424,1,[3, 3, 5, 5, 17, 47],[3])]))
(.explicitRows [(376,1,[3, 5, 5, 5, 13, 29],[3, 5]),
(326,8,[3, 5, 5, 13, 109],[3]),
(506,8,[3, 5, 13, 13, 101],[3]),
(404,14,[3, 3, 3, 3, 5, 13, 31],[3, 5])]))
(.explicitRows [(406,1,[3, 3, 3, 3, 5, 11, 37],[3, 5]),
(364,4,[3, 5, 11, 11, 73],[3, 5]),
(296,26,[3, 3, 3, 5, 11, 59],[3, 5]),
(494,14,[3, 3, 5, 11, 17, 29],[3, 5])]))
(.explicitRows [(484,4,[3, 5, 7, 23, 97],[3, 5]),
(344,14,[3, 5, 7, 7, 7, 23],[3, 5]),
(314,14,[3, 3, 5, 7, 313],[3, 5])]))))
(.branch 3
(.branch 5
(.branch 7
(.branch 11
(.uniform 1 28)
(.explicitRows [(375,1,[2, 2, 2, 2, 11, 17, 47],[2]),
(507,1,[2, 2, 2, 11, 23, 127],[2]),
(285,1,[2, 2, 2, 11, 13, 71],[2]),
(417,1,[2, 2, 2, 2, 2, 2, 11, 13, 19],[2]),
(483,1,[2, 2, 2, 11, 11, 241],[2])]))
(.explicitRows [(267,1,[2, 2, 2, 7, 19, 67],[2]),
(393,1,[2, 2, 2, 2, 7, 7, 197],[2]),
(435,1,[2, 2, 2, 7, 31, 109],[2]),
(477,1,[2, 2, 2, 7, 17, 239],[2]),
(363,1,[2, 2, 2, 7, 13, 181],[2]),
(405,1,[2, 2, 2, 7, 29, 101],[2]),
(447,1,[2, 2, 2, 2, 2, 2, 2, 7, 223],[2])]))
(.explicitRows [(261,1,[2, 2, 2, 5, 13, 131],[2]),
(291,1,[2, 2, 2, 5, 29, 73],[2]),
(321,1,[2, 2, 2, 2, 2, 2, 2, 5, 7, 23],[2, 5]),
(381,1,[2, 2, 2, 5, 19, 191],[2]),
(411,1,[2, 2, 2, 5, 41, 103],[2]),
(441,1,[2, 2, 2, 2, 5, 11, 13, 17],[2, 5]),
(471,1,[2, 2, 2, 2, 5, 47, 59],[2]),
(501,1,[2, 2, 2, 5, 5, 5, 251],[2]),
(279,9,[2, 2, 2, 2, 5, 7, 139],[2, 5]),
(339,9,[2, 2, 2, 5, 13, 13, 17],[2, 5]),
(369,1,[2, 2, 2, 2, 2, 5, 23, 37],[2]),
(399,1,[2, 2, 2, 2, 2, 5, 5, 199],[2]),
(429,1,[2, 2, 2, 5, 43, 107],[2]),
(459,1,[2, 2, 2, 5, 23, 229],[2]),
(489,9,[2, 2, 2, 2, 5, 7, 7, 61],[2, 5])]))
(.branch 5
(.branch 7
(.branch 11
(.branch 13
(.branch 17
(.uniform 2 30)
(.explicitRows [(305,17,[2, 2, 2, 2, 2, 3, 3, 17, 19],[2, 3])]))
(.explicitRows [(313,1,[2, 2, 2, 2, 3, 13, 157],[2, 3]),
(415,1,[2, 2, 2, 2, 2, 2, 3, 3, 13, 23],[2, 3]),
(493,1,[2, 2, 2, 3, 13, 19, 41],[2, 3]),
(443,17,[2, 2, 2, 3, 13, 17, 37],[2, 3]),
(467,17,[2, 2, 2, 3, 3, 13, 233],[2, 3])]))
(.explicitRows [(397,1,[2, 2, 2, 3, 3, 11, 199],[2, 3]),
(373,1,[2, 2, 2, 3, 11, 17, 31],[2, 3]),
(287,17,[2, 2, 2, 2, 2, 2, 3, 3, 11, 13],[2, 3]),
(353,17,[2, 2, 2, 2, 2, 2, 3, 11, 59],[2, 3]),
(485,17,[2, 2, 2, 3, 3, 3, 3, 3, 11, 11],[2, 3]),
(263,17,[2, 2, 2, 2, 3, 11, 131],[2, 3]),
(395,17,[2, 2, 2, 3, 3, 11, 197],[2, 3])]))
(.explicitRows [(295,1,[2, 2, 2, 2, 3, 7, 7, 37],[2, 3]),
(337,1,[2, 2, 2, 2, 2, 3, 7, 13, 13],[2, 3]),
(463,1,[2, 2, 2, 2, 2, 3, 7, 11, 29],[2, 3]),
(505,1,[2, 2, 2, 2, 3, 3, 7, 11, 23],[2, 3]),
(433,1,[2, 2, 2, 2, 2, 3, 3, 3, 7, 31],[2, 3]),
(475,1,[2, 2, 2, 3, 7, 17, 79],[2, 3]),
(323,17,[2, 2, 2, 3, 3, 3, 3, 7, 23],[2, 3]),
(365,17,[2, 2, 2, 3, 7, 13, 61],[2, 3]),
(407,17,[2, 2, 2, 2, 3, 7, 17, 29],[2, 3]),
(293,17,[2, 2, 2, 3, 7, 7, 73],[2, 3]),
(335,17,[2, 2, 2, 2, 2, 3, 7, 167],[2, 3]),
(377,17,[2, 2, 2, 2, 3, 3, 3, 7, 47],[2, 3]),
(503,17,[2, 2, 2, 2, 3, 3, 7, 251],[2, 3])]))
(.explicitRows [(301,1,[2, 2, 2, 3, 5, 5, 151],[2, 3]),
(361,1,[2, 2, 2, 2, 3, 3, 5, 181],[2, 3]),
(451,1,[2, 2, 2, 3, 3, 5, 5, 113],[2, 3]),
(481,1,[2, 2, 2, 2, 2, 2, 3, 5, 241],[2, 3]),
(511,1,[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 17],[2, 3]),
(289,1,[2, 2, 2, 2, 2, 2, 3, 3, 5, 29],[2, 3]),
(319,1,[2, 2, 2, 2, 2, 2, 2, 3, 5, 53],[2, 3]),
(409,19,[2, 2, 2, 2, 3, 5, 17, 41],[2, 3, 5]),
(499,1,[2, 2, 2, 3, 5, 5, 5, 83],[2, 3]),
(371,17,[2, 2, 2, 3, 5, 31, 37],[2, 3]),
(401,17,[2, 2, 2, 2, 2, 3, 5, 5, 67],[2, 3]),
(431,17,[2, 2, 2, 2, 2, 3, 3, 3, 5, 43],[2, 3]),
(269,17,[2, 2, 2, 3, 3, 3, 5, 67],[2, 3]),
(299,17,[2, 2, 2, 3, 5, 5, 149],[2, 3]),
(359,17,[2, 2, 2, 2, 3, 3, 5, 179],[2, 3]),
(479,17,[2, 2, 2, 2, 2, 2, 3, 5, 239],[2, 3]),
(509,17,[2, 2, 2, 3, 5, 17, 127],[2, 3])]))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem pass8 : coveragePass table seeds 256 511 tree8 startState = true := by decide

private def tree9 : CoverageTree :=
(.branch 2
(.branch 3
(.branch 5
(.branch 7
(.uniform 0 22)
(.branch 11
(.branch 13
(.uniform 0 28)
(.explicitRows [(792,1,[7, 13, 61, 113],[])]))
(.explicitRows [(540,1,[7, 7, 11, 541],[]),
(1002,1,[7, 11, 13, 17, 59],[7]),
(582,1,[7, 11, 53, 83],[])])))
(.branch 7
(.branch 11
(.uniform 1 28)
(.explicitRows [(606,1,[5, 11, 11, 607],[]),
(936,1,[5, 11, 17, 937],[5]),
(516,1,[5, 11, 47, 103],[]),
(714,4,[5, 11, 13, 23, 31],[5])]))
(.explicitRows [(666,1,[5, 7, 19, 23, 29],[5]),
(876,1,[5, 5, 5, 7, 877],[5]),
(636,1,[5, 7, 7, 13, 127],[5]),
(846,6,[5, 7, 11, 11, 13, 13],[5, 7]),
(624,4,[5, 5, 5, 5, 7, 89],[5]),
(834,4,[5, 7, 7, 17, 167],[5]),
(594,4,[5, 7, 17, 593],[5]),
(804,4,[5, 7, 11, 23, 73],[5]),
(1014,4,[5, 7, 29, 1013],[5])])))
(.branch 5
(.branch 7
(.branch 11
(.uniform 1 28)
(.explicitRows [(562,1,[3, 11, 17, 563],[3]),
(628,1,[3, 11, 17, 19, 37],[3]),
(760,1,[3, 11, 23, 761],[3]),
(892,1,[3, 3, 3, 3, 11, 19, 47],[3]),
(670,1,[3, 11, 61, 223],[3]),
(802,1,[3, 3, 11, 73, 89],[3]),
(868,1,[3, 11, 17, 17, 79],[3]),
(518,8,[3, 11, 47, 173],[3]),
(782,8,[3, 3, 3, 11, 29, 71],[3]),
(980,8,[3, 3, 11, 89, 109],[3]),
(560,8,[3, 11, 13, 17, 43],[3]),
(758,8,[3, 11, 23, 757],[3]),
(1022,8,[3, 11, 31, 1021],[3])]))
(.branch 11
(.branch 13
(.branch 17
(.uniform 1 30)
(.explicitRows [(832,1,[3, 7, 7, 17, 277],[3]),
(902,8,[3, 7, 17, 43, 53],[3])]))
(.explicitRows [(820,1,[3, 3, 7, 13, 821],[3]),
(610,1,[3, 7, 13, 29, 47],[3]),
(638,8,[3, 3, 7, 7, 13, 71],[3]),
(818,8,[3, 3, 7, 13, 19, 43],[3])]))
(.explicitRows [(958,1,[3, 7, 11, 29, 137],[3]),
(538,1,[3, 7, 7, 11, 179],[3]),
(1000,13,[3, 3, 3, 7, 11, 13, 37],[3, 7]),
(848,8,[3, 7, 11, 11, 283],[3]),
(890,8,[3, 3, 3, 3, 7, 11, 127],[3]),
(650,8,[3, 7, 11, 31, 59],[3]),
(692,8,[3, 3, 7, 11, 691],[3])])))
(.branch 7
(.branch 11
(.branch 13
(.branch 17
(.branch 19
(.branch 23
(.branch 29
(.uniform 2 42)
(.explicitRows [(784,1,[3, 3, 3, 5, 29, 157],[3]),
(724,1,[3, 5, 5, 29, 241],[3])]))
(.explicitRows [(574,1,[3, 5, 5, 23, 191],[3])]))
(.explicitRows [(856,1,[3, 3, 5, 19, 857],[3]),
(1006,1,[3, 5, 19, 53, 67],[3]),
(514,1,[3, 3, 3, 5, 19, 103],[3]),
(704,8,[3, 5, 19, 37, 47],[3]),
(854,8,[3, 3, 5, 19, 853],[3])]))
(.explicitRows [(866,8,[3, 5, 17, 17, 173],[3]),
(1004,8,[3, 5, 17, 59, 67],[3])]))
(.explicitRows [(586,1,[3, 3, 5, 13, 587],[3]),
(976,1,[3, 5, 5, 13, 977],[3]),
(766,1,[3, 3, 5, 13, 17, 59],[3, 5]),
(844,1,[3, 5, 13, 13, 281],[3]),
(896,26,[3, 5, 13, 23, 179],[3, 5]),
(794,8,[3, 5, 13, 53, 61],[3])]))
(.explicitRows [(826,1,[3, 5, 5, 11, 827],[3]),
(604,1,[3, 3, 5, 11, 11, 67],[3]),
(934,4,[3, 5, 11, 17, 311],[3, 5]),
(716,26,[3, 5, 11, 13, 239],[3, 5]),
(626,26,[3, 5, 5, 5, 5, 11, 19],[3, 5]),
(956,26,[3, 5, 11, 29, 191],[3, 5]),
(584,14,[3, 3, 5, 11, 13, 53],[3, 5]),
(914,8,[3, 5, 11, 61, 83],[3]),
(824,8,[3, 5, 5, 11, 823],[3])]))
(.explicitRows [(736,1,[3, 5, 7, 7, 11, 67],[3, 5]),
(946,1,[3, 3, 3, 5, 7, 947],[3, 5]),
(706,1,[3, 5, 7, 47, 101],[3, 5]),
(916,1,[3, 5, 7, 61, 131],[3, 5]),
(694,4,[3, 3, 5, 7, 11, 139],[3, 5]),
(904,4,[3, 5, 7, 43, 181],[3, 5]),
(874,4,[3, 3, 5, 5, 5, 7, 97],[3, 5]),
(596,26,[3, 5, 7, 17, 199],[3, 5]),
(806,26,[3, 5, 7, 23, 269],[3, 5]),
(1016,26,[3, 3, 5, 7, 29, 113],[3, 5]),
(566,26,[3, 3, 3, 3, 5, 7, 113],[3, 5]),
(776,26,[3, 5, 5, 7, 31, 37],[3, 5]),
(986,26,[3, 5, 7, 47, 197],[3, 5]),
(554,14,[3, 5, 7, 37, 79],[3, 5]),
(764,14,[3, 3, 5, 7, 17, 109],[3, 5]),
(974,14,[3, 5, 5, 7, 13, 139],[3, 5]),
(524,14,[3, 5, 5, 7, 523],[3, 5]),
(734,14,[3, 5, 7, 7, 733],[3, 5]),
(944,14,[3, 3, 3, 5, 7, 23, 41],[3, 5])]))))
(.branch 3
(.branch 5
(.branch 7
(.uniform 1 22)
(.branch 11
(.branch 13
(.branch 17
(.uniform 1 30)
(.explicitRows [(645,1,[2, 2, 2, 7, 17, 19, 23],[2]),
(783,1,[2, 2, 2, 2, 2, 7, 7, 17, 23],[2])]))
(.explicitRows []))
(.explicitRows [(813,1,[2, 2, 2, 7, 11, 29, 37],[2]),
(573,13,[2, 2, 2, 7, 11, 13, 41],[2, 7]),
(615,1,[2, 2, 2, 2, 7, 11, 307],[2])])))
(.branch 7
(.branch 11
(.branch 13
(.uniform 2 28)
(.explicitRows [(651,1,[2, 2, 2, 5, 5, 13, 163],[2]),
(831,1,[2, 2, 2, 2, 2, 2, 2, 5, 13, 83],[2])]))
(.explicitRows [(681,1,[2, 2, 2, 2, 5, 11, 17, 31],[2, 5]),
(1011,1,[2, 2, 2, 5, 11, 23, 101],[2, 5]),
(639,9,[2, 2, 2, 2, 2, 2, 2, 2, 5, 11, 29],[2, 5]),
(969,1,[2, 2, 2, 2, 5, 11, 11, 97],[2]),
(549,1,[2, 2, 2, 5, 5, 11, 137],[2]),
(879,1,[2, 2, 2, 2, 2, 5, 11, 439],[2])]))
(.explicitRows [(561,1,[2, 2, 2, 2, 2, 5, 7, 281],[2, 5]),
(771,1,[2, 2, 2, 5, 7, 11, 193],[2, 5]),
(981,1,[2, 2, 2, 5, 7, 7, 491],[2, 5]),
(531,1,[2, 2, 2, 5, 7, 19, 53],[2, 5]),
(741,1,[2, 2, 2, 5, 7, 37, 53],[2, 5]),
(951,1,[2, 2, 2, 2, 5, 5, 7, 17, 19],[2, 5]),
(519,9,[2, 2, 2, 2, 5, 7, 13, 37],[2, 5]),
(729,9,[2, 2, 2, 2, 5, 7, 13, 73],[2, 5]),
(939,9,[2, 2, 2, 5, 7, 47, 67],[2, 5]),
(699,9,[2, 2, 2, 5, 5, 7, 349],[2, 5]),
(909,9,[2, 2, 2, 5, 7, 13, 227],[2, 5])])))
(.branch 5
(.branch 7
(.branch 11
(.branch 13
(.uniform 2 28)
(.explicitRows [(625,1,[2, 2, 2, 2, 2, 3, 13, 313],[2, 3]),
(1015,1,[2, 2, 2, 2, 3, 13, 13, 127],[2, 3]),
(805,1,[2, 2, 2, 3, 13, 31, 67],[2, 3]),
(677,17,[2, 2, 2, 3, 13, 13, 113],[2, 3]),
(833,17,[2, 2, 2, 2, 2, 2, 2, 3, 13, 139],[2, 3]),
(623,17,[2, 2, 2, 2, 2, 3, 13, 311],[2, 3]),
(935,17,[2, 2, 2, 2, 3, 3, 13, 467],[2, 3])]))
(.explicitRows [(595,1,[2, 2, 2, 3, 3, 3, 11, 149],[2, 3]),
(793,1,[2, 2, 2, 2, 3, 3, 11, 397],[2, 3]),
(637,1,[2, 2, 2, 3, 11, 29, 53],[2, 3]),
(703,1,[2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 11, 13],[2, 3]),
(835,1,[2, 2, 2, 3, 11, 19, 139],[2, 3]),
(683,17,[2, 2, 2, 3, 3, 11, 19, 31],[2, 3]),
(815,17,[2, 2, 2, 2, 2, 3, 11, 17, 37],[2, 3]),
(947,17,[2, 2, 2, 3, 11, 43, 79],[2, 3]),
(1013,17,[2, 2, 2, 3, 11, 13, 13, 23],[2, 3]),
(527,17,[2, 2, 2, 2, 2, 3, 11, 263],[2, 3]),
(593,17,[2, 2, 2, 2, 2, 3, 3, 3, 11, 37],[2, 3]),
(725,17,[2, 2, 2, 3, 11, 11, 181],[2, 3]),
(857,17,[2, 2, 2, 2, 3, 11, 13, 107],[2, 3])]))
(.explicitRows [(547,1,[2, 2, 2, 3, 7, 13, 137],[2, 3]),
(673,1,[2, 2, 2, 2, 2, 2, 3, 7, 337],[2, 3]),
(715,1,[2, 2, 2, 3, 7, 17, 179],[2, 3]),
(757,1,[2, 2, 2, 3, 3, 3, 7, 379],[2, 3]),
(883,1,[2, 2, 2, 3, 3, 7, 7, 13, 17],[2, 3]),
(925,1,[2, 2, 2, 3, 7, 11, 463],[2, 3]),
(967,1,[2, 2, 2, 2, 3, 7, 11, 11, 23],[2, 3]),
(517,1,[2, 2, 2, 3, 7, 37, 43],[2, 3]),
(643,1,[2, 2, 2, 3, 7, 23, 107],[2, 3]),
(685,1,[2, 2, 2, 3, 3, 7, 7, 7, 19],[2, 3]),
(853,1,[2, 2, 2, 3, 7, 61, 71],[2, 3]),
(895,1,[2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 149],[2, 3]),
(937,1,[2, 2, 2, 2, 3, 3, 7, 13, 67],[2, 3]),
(533,17,[2, 2, 2, 3, 7, 19, 89],[2, 3]),
(575,17,[2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 41],[2, 3]),
(617,17,[2, 2, 2, 2, 3, 7, 11, 103],[2, 3]),
(743,17,[2, 2, 2, 2, 3, 7, 31, 53],[2, 3]),
(785,17,[2, 2, 2, 2, 2, 3, 7, 7, 131],[2, 3]),
(827,17,[2, 2, 2, 3, 3, 7, 23, 59],[2, 3]),
(953,17,[2, 2, 2, 2, 3, 3, 7, 17, 53],[2, 3]),
(995,17,[2, 2, 2, 3, 7, 71, 83],[2, 3]),
(545,17,[2, 2, 2, 2, 2, 2, 3, 7, 13, 17],[2, 3]),
(587,17,[2, 2, 2, 3, 7, 7, 293],[2, 3]),
(713,17,[2, 2, 2, 2, 3, 7, 17, 89],[2, 3]),
(755,17,[2, 2, 2, 3, 3, 3, 7, 13, 29],[2, 3]),
(797,17,[2, 2, 2, 3, 7, 19, 199],[2, 3]),
(923,17,[2, 2, 2, 3, 7, 11, 461],[2, 3]),
(965,17,[2, 2, 2, 3, 7, 23, 241],[2, 3]),
(1007,17,[2, 2, 2, 2, 2, 3, 3, 7, 503],[2, 3])]))
(.branch 7
(.branch 11
(.branch 13
(.branch 17
(.branch 19
(.branch 23
(.branch 29
(.branch 31
(.branch 37
(.branch 41
(.branch 43
(.branch 47
(.branch 53
(.branch 59
(.uniform 2 70)
(.explicitRows [(709,1,[2, 2, 2, 3, 5, 59, 71],[2, 3])]))
(.explicitRows []))
(.explicitRows [(751,1,[2, 2, 2, 2, 2, 3, 5, 5, 5, 47],[2, 3]),
(941,17,[2, 2, 2, 3, 5, 47, 157],[2, 3])]))
(.explicitRows []))
(.explicitRows [(821,17,[2, 2, 2, 3, 5, 41, 137],[2, 3])]))
(.explicitRows [(889,1,[2, 2, 2, 2, 3, 5, 37, 89],[2, 3]),
(739,1,[2, 2, 2, 3, 3, 5, 37, 41],[2, 3])]))
(.explicitRows [(931,1,[2, 2, 2, 3, 5, 31, 233],[2, 3]),
(619,1,[2, 2, 2, 3, 5, 31, 103],[2, 3])]))
(.explicitRows [(871,1,[2, 2, 2, 2, 3, 5, 29, 109],[2, 3]),
(581,17,[2, 2, 2, 3, 5, 29, 97],[2, 3]),
(929,17,[2, 2, 2, 2, 2, 2, 3, 5, 29, 31],[2, 3])]))
(.explicitRows [(691,1,[2, 2, 2, 3, 5, 23, 173],[2, 3]),
(829,1,[2, 2, 2, 3, 3, 5, 23, 83],[2, 3]),
(689,17,[2, 2, 2, 2, 2, 3, 5, 23, 43],[2, 3])]))
(.explicitRows [(721,1,[2, 2, 2, 2, 2, 3, 3, 5, 19, 19],[2, 3]),
(949,1,[2, 2, 2, 3, 5, 5, 19, 79],[2, 3]),
(761,17,[2, 2, 2, 2, 3, 5, 19, 127],[2, 3]),
(569,17,[2, 2, 2, 2, 3, 5, 19, 71],[2, 3])]))
(.explicitRows [(919,1,[2, 2, 2, 2, 3, 3, 3, 5, 17, 23],[2, 3]),
(679,1,[2, 2, 2, 2, 3, 5, 17, 113],[2, 3]),
(851,17,[2, 2, 2, 3, 5, 5, 17, 71],[2, 3]),
(611,17,[2, 2, 2, 3, 3, 5, 17, 61],[2, 3]),
(1019,17,[2, 2, 2, 3, 5, 17, 509],[2, 3])]))
(.explicitRows [(961,1,[2, 2, 2, 2, 2, 2, 2, 3, 5, 13, 37],[2, 3]),
(649,1,[2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 13],[2, 3]),
(521,41,[2, 2, 2, 2, 3, 3, 5, 13, 29],[2, 3, 5]),
(599,29,[2, 2, 2, 2, 3, 5, 5, 13, 23],[2, 3, 5]),
(779,17,[2, 2, 2, 3, 5, 13, 389],[2, 3])]))
(.explicitRows [(661,1,[2, 2, 2, 3, 5, 11, 331],[2, 3, 5]),
(991,1,[2, 2, 2, 2, 2, 2, 3, 3, 5, 11, 31],[2, 3, 5]),
(901,1,[2, 2, 2, 3, 3, 5, 5, 11, 41],[2, 3, 5]),
(529,19,[2, 2, 2, 2, 2, 3, 5, 11, 53],[2, 3, 5]),
(859,19,[2, 2, 2, 3, 5, 11, 13, 43],[2, 3, 5]),
(551,41,[2, 2, 2, 2, 3, 5, 5, 11, 23],[2, 3, 5]),
(791,41,[2, 2, 2, 2, 3, 3, 5, 11, 79],[2, 3, 5]),
(749,29,[2, 2, 2, 3, 5, 5, 5, 11, 17],[2, 3, 5]),
(989,29,[2, 2, 2, 3, 3, 5, 11, 13, 19],[2, 3, 5])]))
(.explicitRows [(841,1,[2, 2, 2, 2, 3, 5, 7, 421],[2, 3, 5]),
(601,1,[2, 2, 2, 2, 3, 5, 5, 7, 43],[2, 3, 5]),
(811,1,[2, 2, 2, 3, 3, 3, 3, 5, 7, 29],[2, 3, 5]),
(1021,1,[2, 2, 2, 3, 5, 7, 17, 73],[2, 3, 5]),
(589,19,[2, 2, 2, 3, 5, 7, 7, 59],[2, 3, 5]),
(799,19,[2, 2, 2, 2, 2, 2, 3, 5, 5, 7, 19],[2, 3, 5]),
(1009,19,[2, 2, 2, 2, 2, 3, 3, 5, 7, 101],[2, 3, 5]),
(979,19,[2, 2, 2, 3, 5, 7, 7, 163],[2, 3, 5]),
(869,29,[2, 2, 2, 3, 5, 7, 29, 31],[2, 3, 5]),
(629,29,[2, 2, 2, 3, 3, 5, 7, 157],[2, 3, 5]),
(839,29,[2, 2, 2, 2, 3, 5, 7, 419],[2, 3, 5])])))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem pass9 : coveragePass table seeds 512 1023 tree9 startState = true := by decide

private def tree10 : CoverageTree :=
(.branch 2
(.branch 3
(.branch 5
(.branch 7
(.uniform 0 28)
(.branch 11
(.uniform 1 28)
(.explicitRows [(1968,1,[7, 11, 179, 281],[]),
(1728,6,[7, 11, 13, 19, 157],[7]),
(1308,1,[7, 11, 17, 1307],[]),
(1770,1,[7, 11, 23, 29, 61],[])])))
(.branch 7
(.uniform 1 22)
(.branch 11
(.branch 13
(.branch 17
(.uniform 1 30)
(.explicitRows [(1716,1,[5, 7, 7, 7, 17, 101],[5]),
(1854,4,[5, 7, 17, 53, 109],[5])]))
(.explicitRows [(1884,4,[5, 7, 13, 29, 269],[5])]))
(.explicitRows [(1926,1,[5, 5, 7, 11, 41, 47],[5]),
(1506,1,[5, 7, 11, 43, 137],[5]),
(1266,1,[5, 7, 11, 23, 181],[5]),
(1464,4,[5, 7, 11, 19, 293],[5]),
(1044,4,[5, 7, 11, 19, 149],[5])]))))
(.branch 5
(.branch 7
(.branch 11
(.uniform 1 28)
(.branch 13
(.uniform 1 28)
(.explicitRows [(1288,1,[3, 3, 11, 13, 1289],[3]),
(1132,1,[3, 11, 13, 29, 103],[3]),
(1990,1,[3, 3, 11, 13, 17, 181],[3]),
(1858,1,[3, 11, 13, 13, 619],[3]),
(1442,8,[3, 11, 13, 37, 131],[3]),
(1418,8,[3, 11, 13, 43, 109],[3])])))
(.branch 11
(.branch 13
(.uniform 1 28)
(.explicitRows [(1912,1,[3, 7, 7, 13, 1913],[3]),
(1702,1,[3, 3, 3, 3, 3, 7, 13, 131],[3]),
(1210,1,[3, 7, 13, 31, 173],[3]),
(1730,8,[3, 7, 13, 19, 577],[3]),
(1520,8,[3, 3, 7, 7, 13, 13, 31],[3]),
(1028,8,[3, 7, 7, 7, 13, 79],[3]),
(1910,8,[3, 7, 7, 13, 23, 83],[3])]))
(.explicitRows [(1618,1,[3, 7, 7, 11, 1619],[3]),
(1198,1,[3, 3, 7, 11, 19, 109],[3]),
(1660,1,[3, 7, 11, 79, 151],[3]),
(1420,1,[3, 7, 7, 11, 29, 43],[3]),
(1882,1,[3, 3, 7, 11, 19, 269],[3]),
(1462,1,[3, 7, 11, 19, 487],[3]),
(1310,8,[3, 7, 11, 17, 19, 23],[3, 7]),
(1772,8,[3, 3, 7, 11, 23, 197],[3]),
(1352,8,[3, 7, 11, 41, 193],[3]),
(1112,8,[3, 7, 11, 53, 101],[3])])))
(.branch 7
(.branch 11
(.branch 13
(.uniform 2 30)
(.explicitRows [(1936,1,[3, 3, 5, 13, 43, 149],[3]),
(1054,1,[3, 3, 3, 3, 5, 13, 211],[3]),
(1444,4,[3, 5, 13, 17, 17, 37],[3, 5]),
(1834,1,[3, 5, 13, 47, 367],[3]),
(1234,4,[3, 3, 5, 13, 19, 137],[3, 5]),
(1624,1,[3, 5, 5, 5, 13, 541],[3]),
(1106,26,[3, 3, 3, 5, 13, 17, 41],[3, 5]),
(1496,8,[3, 5, 13, 23, 499],[3]),
(1886,26,[3, 5, 13, 17, 29, 37],[3, 5]),
(1676,8,[3, 5, 5, 13, 43, 67],[3]),
(1964,8,[3, 5, 13, 131, 151],[3]),
(1754,8,[3, 3, 3, 5, 13, 1753],[3])]))
(.explicitRows [(1486,1,[3, 3, 3, 5, 11, 1487],[3]),
(1816,1,[3, 5, 11, 11, 23, 79],[3, 5]),
(1066,1,[3, 5, 11, 71, 97],[3]),
(1396,1,[3, 3, 5, 11, 31, 127],[3, 5]),
(1726,1,[3, 5, 5, 11, 23, 157],[3, 5]),
(1024,4,[3, 5, 5, 11, 31, 41],[3, 5]),
(1354,1,[3, 5, 11, 41, 271],[3]),
(1684,4,[3, 3, 5, 11, 17, 337],[3, 5]),
(2014,4,[3, 5, 11, 13, 31, 61],[3, 5]),
(1264,4,[3, 5, 11, 23, 421],[3, 5]),
(1594,4,[3, 3, 3, 5, 11, 29, 59],[3, 5]),
(1046,26,[3, 5, 11, 19, 349],[3, 5]),
(1376,26,[3, 3, 3, 3, 5, 5, 5, 11, 17],[3, 5]),
(1706,8,[3, 5, 11, 31, 569],[3]),
(1286,26,[3, 3, 5, 11, 13, 257],[3, 5]),
(1946,8,[3, 5, 11, 59, 389],[3]),
(1244,8,[3, 5, 11, 83, 113],[3]),
(1904,8,[3, 5, 11, 127, 173],[3]),
(1484,8,[3, 3, 3, 5, 11, 1483],[3])]))
(.branch 11
(.branch 13
(.branch 17
(.branch 19
(.branch 23
(.branch 29
(.uniform 2 40)
(.explicitRows [(1826,26,[3, 3, 5, 5, 7, 29, 73],[3, 5])]))
(.explicitRows [(1126,1,[3, 3, 5, 5, 5, 7, 7, 23],[3, 5])]))
(.explicitRows [(1996,1,[3, 5, 7, 19, 1997],[3, 5]),
(1576,1,[3, 3, 5, 5, 7, 19, 83],[3, 5]),
(1084,4,[3, 5, 7, 19, 19, 31],[3, 5]),
(1196,26,[3, 3, 5, 7, 19, 239],[3, 5]),
(1994,14,[3, 5, 7, 19, 1993],[3, 5])]))
(.explicitRows [(1786,1,[3, 5, 7, 17, 1787],[3, 5]),
(1954,4,[3, 3, 5, 7, 17, 23, 31],[3, 5]),
(2024,14,[3, 3, 3, 3, 5, 5, 7, 17, 17],[3, 5]),
(1784,14,[3, 5, 7, 17, 1783],[3, 5])]))
(.explicitRows [(1366,1,[3, 5, 7, 13, 1367],[3, 5]),
(1756,1,[3, 3, 3, 5, 7, 13, 251],[3, 5]),
(1546,1,[3, 5, 7, 13, 17, 103],[3, 5]),
(1184,14,[3, 5, 7, 13, 13, 79],[3, 5]),
(1364,14,[3, 5, 7, 13, 29, 47],[3, 5])]))
(.explicitRows [(1924,4,[3, 5, 5, 7, 11, 641],[3, 5]),
(2036,26,[3, 5, 7, 11, 37, 97],[3, 5]),
(1814,14,[3, 5, 7, 7, 11, 11, 37],[3, 5]),
(1154,14,[3, 5, 7, 11, 1153],[3, 5])])))))
(.branch 3
(.branch 5
(.branch 7
(.branch 11
(.uniform 1 28)
(.branch 13
(.uniform 1 28)
(.explicitRows [(1143,1,[2, 2, 2, 2, 11, 13, 571],[2])])))
(.branch 11
(.branch 13
(.uniform 2 30)
(.explicitRows [(1065,1,[2, 2, 2, 2, 7, 13, 19, 41],[2]),
(1665,1,[2, 2, 2, 2, 2, 2, 2, 2, 7, 7, 13, 17],[2]),
(1455,1,[2, 2, 2, 2, 2, 7, 13, 727],[2])]))
(.explicitRows [(1233,1,[2, 2, 2, 2, 2, 7, 11, 617],[2]),
(1695,1,[2, 2, 2, 2, 2, 2, 7, 11, 11, 53],[2]),
(1275,1,[2, 2, 2, 7, 7, 11, 13, 29],[2, 7]),
(1737,1,[2, 2, 2, 2, 7, 11, 31, 79],[2]),
(1035,1,[2, 2, 2, 7, 11, 37, 47],[2]),
(1497,1,[2, 2, 2, 2, 7, 11, 17, 107],[2]),
(1077,1,[2, 2, 2, 7, 7, 11, 269],[2])])))
(.branch 7
(.branch 11
(.uniform 2 28)
(.explicitRows [(1101,1,[2, 2, 2, 5, 5, 11, 19, 29],[2, 5]),
(1431,1,[2, 2, 2, 2, 5, 11, 13, 179],[2, 5]),
(1761,1,[2, 2, 2, 2, 2, 2, 5, 11, 881],[2]),
(1341,1,[2, 2, 2, 5, 11, 61, 67],[2]),
(1671,1,[2, 2, 2, 2, 5, 11, 19, 167],[2, 5]),
(1299,9,[2, 2, 2, 5, 5, 11, 13, 59],[2, 5]),
(1629,1,[2, 2, 2, 5, 11, 37, 163],[2]),
(1209,1,[2, 2, 2, 2, 5, 11, 11, 151],[2]),
(1869,9,[2, 2, 2, 5, 11, 17, 467],[2, 5])]))
(.explicitRows [(1191,1,[2, 2, 2, 2, 5, 7, 17, 149],[2, 5]),
(1401,1,[2, 2, 2, 2, 5, 5, 7, 701],[2, 5]),
(1611,1,[2, 2, 2, 5, 7, 13, 23, 31],[2, 5]),
(1821,1,[2, 2, 2, 5, 7, 13, 911],[2, 5]),
(2031,1,[2, 2, 2, 2, 2, 5, 7, 29, 127],[2, 5]),
(1161,1,[2, 2, 2, 2, 5, 7, 29, 83],[2, 5]),
(1371,1,[2, 2, 2, 5, 7, 7, 7, 137],[2, 5]),
(1581,1,[2, 2, 2, 5, 7, 79, 113],[2, 5]),
(1791,1,[2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 7, 179],[2, 5]),
(2001,1,[2, 2, 2, 2, 2, 5, 5, 5, 7, 11, 13],[2, 5]),
(1149,9,[2, 2, 2, 5, 5, 7, 23, 41],[2, 5]),
(1359,9,[2, 2, 2, 2, 2, 5, 7, 17, 97],[2, 5]),
(1569,9,[2, 2, 2, 2, 2, 2, 5, 7, 7, 157],[2, 5]),
(1779,9,[2, 2, 2, 5, 7, 89, 127],[2, 5]),
(1989,9,[2, 2, 2, 5, 7, 71, 199],[2, 5]),
(1119,9,[2, 2, 2, 2, 2, 2, 5, 7, 13, 43],[2, 5]),
(1329,9,[2, 2, 2, 2, 2, 5, 7, 19, 83],[2, 5]),
(1539,9,[2, 2, 2, 5, 7, 11, 769],[2, 5]),
(1749,9,[2, 2, 2, 5, 5, 5, 7, 19, 23],[2, 5]),
(1959,9,[2, 2, 2, 2, 5, 7, 7, 11, 89],[2, 5])])))
(.branch 5
(.branch 7
(.branch 11
(.uniform 2 28)
(.explicitRows [(1057,1,[2, 2, 2, 2, 2, 2, 3, 11, 23, 23],[2, 3]),
(1123,1,[2, 2, 2, 3, 11, 17, 281],[2, 3]),
(1255,1,[2, 2, 2, 2, 3, 11, 19, 157],[2, 3]),
(1453,1,[2, 2, 2, 3, 11, 11, 727],[2, 3]),
(1585,1,[2, 2, 2, 2, 2, 3, 3, 11, 13, 61],[2, 3]),
(1717,1,[2, 2, 2, 3, 11, 13, 859],[2, 3]),
(1783,1,[2, 2, 2, 2, 3, 3, 3, 3, 11, 223],[2, 3]),
(1915,1,[2, 2, 2, 3, 11, 29, 479],[2, 3]),
(2047,1,[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 11, 31],[2, 3]),
(1033,1,[2, 2, 2, 2, 3, 11, 43, 47],[2, 3]),
(1165,1,[2, 2, 2, 3, 11, 53, 97],[2, 3]),
(1297,1,[2, 2, 2, 2, 2, 3, 3, 3, 3, 11, 59],[2, 3]),
(1363,1,[2, 2, 2, 3, 11, 31, 227],[2, 3]),
(1495,1,[2, 2, 2, 2, 3, 3, 11, 17, 83],[2, 3]),
(1627,1,[2, 2, 2, 3, 11, 37, 271],[2, 3]),
(1825,1,[2, 2, 2, 2, 2, 2, 3, 11, 19, 83],[2, 3]),
(1957,1,[2, 2, 2, 3, 11, 89, 163],[2, 3]),
(2023,1,[2, 2, 2, 2, 3, 11, 23, 337],[2, 3]),
(1145,17,[2, 2, 2, 2, 3, 11, 13, 191],[2, 3]),
(1277,17,[2, 2, 2, 3, 3, 11, 29, 71],[2, 3]),
(1475,17,[2, 2, 2, 3, 3, 11, 41, 67],[2, 3]),
(1607,17,[2, 2, 2, 2, 3, 11, 67, 73],[2, 3]),
(1673,17,[2, 2, 2, 2, 3, 3, 3, 11, 19, 31],[2, 3]),
(1937,17,[2, 2, 2, 2, 2, 3, 11, 11, 17, 19],[2, 3]),
(1055,17,[2, 2, 2, 2, 2, 2, 3, 11, 17, 31],[2, 3]),
(1187,17,[2, 2, 2, 3, 3, 3, 11, 593],[2, 3]),
(1253,17,[2, 2, 2, 3, 11, 19, 313],[2, 3]),
(1517,17,[2, 2, 2, 3, 11, 23, 379],[2, 3]),
(1715,17,[2, 2, 2, 3, 11, 13, 857],[2, 3]),
(1913,17,[2, 2, 2, 2, 3, 11, 29, 239],[2, 3])]))
(.branch 11
(.branch 13
(.branch 17
(.uniform 2 30)
(.explicitRows [(1597,1,[2, 2, 2, 3, 7, 17, 19, 47],[2, 3]),
(1735,1,[2, 2, 2, 2, 3, 7, 17, 17, 31],[2, 3]),
(1903,1,[2, 2, 2, 2, 2, 3, 7, 17, 317],[2, 3]),
(1667,17,[2, 2, 2, 3, 7, 7, 17, 139],[2, 3]),
(1835,17,[2, 2, 2, 3, 3, 3, 7, 17, 131],[2, 3]),
(1973,17,[2, 2, 2, 3, 7, 17, 29, 47],[2, 3]),
(1427,17,[2, 2, 2, 3, 7, 17, 23, 31],[2, 3])]))
(.explicitRows [(1093,1,[2, 2, 2, 3, 7, 13, 547],[2, 3]),
(1975,1,[2, 2, 2, 2, 3, 7, 13, 19, 47],[2, 3]),
(1483,1,[2, 2, 2, 3, 7, 13, 19, 53],[2, 3]),
(1273,1,[2, 2, 2, 2, 3, 7, 7, 13, 53],[2, 3]),
(1457,17,[2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 7, 13],[2, 3]),
(1247,17,[2, 2, 2, 2, 2, 2, 3, 7, 13, 89],[2, 3]),
(1793,17,[2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 13, 23],[2, 3]),
(1637,17,[2, 2, 2, 3, 3, 7, 13, 409],[2, 3])]))
(.explicitRows [(1387,1,[2, 2, 2, 3, 3, 7, 11, 347],[2, 3]),
(1693,1,[2, 2, 2, 3, 3, 7, 11, 11, 47],[2, 3]),
(2003,17,[2, 2, 2, 3, 7, 11, 13, 167],[2, 3]),
(1583,17,[2, 2, 2, 2, 2, 3, 3, 7, 11, 113],[2, 3]),
(2045,17,[2, 2, 2, 3, 7, 11, 31, 73],[2, 3]),
(1343,17,[2, 2, 2, 2, 2, 2, 2, 3, 7, 11, 61],[2, 3]),
(1805,17,[2, 2, 2, 3, 7, 11, 41, 43],[2, 3]),
(1385,17,[2, 2, 2, 2, 3, 3, 7, 11, 173],[2, 3]),
(1847,41,[2, 2, 2, 2, 3, 7, 11, 13, 71],[2, 3, 7])])))
(.branch 7
(.branch 11
(.branch 13
(.branch 17
(.branch 19
(.branch 23
(.branch 29
(.uniform 3 42)
(.explicitRows [(1159,1,[2, 2, 2, 2, 3, 5, 29, 193],[2, 3]),
(1391,17,[2, 2, 2, 2, 2, 3, 5, 29, 139],[2, 3]),
(1799,17,[2, 2, 2, 2, 3, 3, 5, 5, 29, 31],[2, 3])]))
(.explicitRows [(1381,1,[2, 2, 2, 3, 5, 23, 691],[2, 3]),
(1151,17,[2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 23],[2, 3]),
(1841,17,[2, 2, 2, 2, 2, 3, 5, 23, 307],[2, 3]),
(1241,17,[2, 2, 2, 2, 3, 3, 3, 5, 23, 31],[2, 3])]))
(.explicitRows [(1141,1,[2, 2, 2, 3, 5, 19, 571],[2, 3]),
(1711,1,[2, 2, 2, 2, 2, 3, 3, 5, 19, 107],[2, 3]),
(1369,1,[2, 2, 2, 2, 3, 3, 5, 19, 137],[2, 3]),
(1901,17,[2, 2, 2, 3, 5, 5, 19, 317],[2, 3]),
(1139,17,[2, 2, 2, 3, 5, 19, 569],[2, 3])]))
(.explicitRows [(1531,1,[2, 2, 2, 3, 3, 5, 17, 383],[2, 3]),
(2041,1,[2, 2, 2, 2, 3, 5, 17, 1021],[2, 3]),
(1291,1,[2, 2, 2, 3, 5, 17, 19, 43],[2, 3, 5]),
(1801,1,[2, 2, 2, 2, 3, 3, 5, 5, 17, 53],[2, 3]),
(1939,19,[2, 2, 2, 3, 5, 17, 19, 97],[2, 3, 5]),
(1699,1,[2, 2, 2, 3, 5, 5, 17, 283],[2, 3]),
(1361,17,[2, 2, 2, 2, 2, 3, 5, 17, 227],[2, 3]),
(1631,17,[2, 2, 2, 2, 2, 2, 3, 5, 17, 163],[2, 3]),
(1529,17,[2, 2, 2, 2, 3, 3, 5, 17, 191],[2, 3]),
(2039,17,[2, 2, 2, 2, 3, 5, 17, 1019],[2, 3])]))
(.explicitRows [(1171,1,[2, 2, 2, 3, 3, 5, 13, 293],[2, 3]),
(1951,1,[2, 2, 2, 2, 2, 2, 3, 5, 5, 13, 61],[2, 3]),
(1351,1,[2, 2, 2, 2, 3, 3, 3, 5, 5, 13, 13],[2, 3]),
(1741,1,[2, 2, 2, 3, 5, 13, 29, 67],[2, 3, 5]),
(1249,1,[2, 2, 2, 2, 2, 2, 3, 5, 5, 5, 5, 13],[2, 3]),
(1039,1,[2, 2, 2, 2, 2, 3, 5, 13, 173],[2, 3]),
(1691,17,[2, 2, 2, 3, 3, 5, 13, 13, 47],[2, 3]),
(1481,41,[2, 2, 2, 2, 3, 5, 13, 19, 37],[2, 3, 5]),
(1379,29,[2, 2, 2, 3, 5, 13, 23, 53],[2, 3, 5]),
(1769,29,[2, 2, 2, 2, 3, 5, 13, 17, 59],[2, 3, 5]),
(1169,17,[2, 2, 2, 2, 2, 3, 3, 5, 13, 73],[2, 3]),
(1559,29,[2, 2, 2, 2, 3, 5, 13, 19, 41],[2, 3, 5]),
(1949,17,[2, 2, 2, 3, 5, 5, 13, 487],[2, 3])]))
(.explicitRows [(1321,1,[2, 2, 2, 2, 3, 5, 11, 661],[2, 3]),
(1981,1,[2, 2, 2, 3, 3, 5, 11, 991],[2, 3]),
(1561,1,[2, 2, 2, 2, 3, 5, 11, 13, 71],[2, 3, 5]),
(1519,19,[2, 2, 2, 2, 2, 3, 5, 11, 19, 23],[2, 3, 5]),
(1099,1,[2, 2, 2, 3, 3, 5, 5, 11, 61],[2, 3]),
(1759,1,[2, 2, 2, 2, 2, 2, 3, 5, 11, 293],[2, 3]),
(1211,17,[2, 2, 2, 3, 5, 11, 11, 101],[2, 3]),
(1871,41,[2, 2, 2, 2, 2, 3, 3, 5, 11, 13, 17],[2, 3, 5]),
(1451,41,[2, 2, 2, 3, 5, 5, 11, 11, 29],[2, 3, 5]),
(1781,17,[2, 2, 2, 3, 3, 3, 3, 5, 11, 89],[2, 3]),
(1409,17,[2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 47],[2, 3]),
(1739,29,[2, 2, 2, 3, 5, 11, 29, 79],[2, 3, 5]),
(1319,17,[2, 2, 2, 2, 3, 5, 11, 659],[2, 3]),
(1649,17,[2, 2, 2, 2, 2, 3, 5, 5, 11, 103],[2, 3]),
(1979,29,[2, 2, 2, 3, 3, 5, 11, 23, 43],[2, 3, 5])]))
(.explicitRows [(1051,1,[2, 2, 2, 3, 5, 5, 7, 263],[2, 3, 5]),
(1261,1,[2, 2, 2, 3, 3, 5, 7, 631],[2, 3, 5]),
(1471,1,[2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 7, 23],[2, 3, 5]),
(1681,1,[2, 2, 2, 2, 2, 3, 5, 7, 29, 29],[2, 3, 5]),
(1891,1,[2, 2, 2, 3, 3, 3, 5, 7, 11, 43],[2, 3, 5]),
(1441,1,[2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 103],[2, 3, 5]),
(1651,1,[2, 2, 2, 3, 5, 5, 7, 11, 59],[2, 3, 5]),
(1861,1,[2, 2, 2, 3, 5, 7, 7, 19, 31],[2, 3, 5]),
(1219,19,[2, 2, 2, 3, 5, 7, 29, 61],[2, 3, 5]),
(1639,19,[2, 2, 2, 2, 3, 3, 5, 7, 13, 41],[2, 3, 5]),
(1849,19,[2, 2, 2, 2, 3, 5, 5, 7, 11, 37],[2, 3, 5]),
(1399,19,[2, 2, 2, 2, 3, 5, 5, 7, 233],[2, 3, 5]),
(1609,19,[2, 2, 2, 2, 3, 5, 7, 23, 67],[2, 3, 5]),
(1819,19,[2, 2, 2, 3, 3, 5, 7, 13, 101],[2, 3, 5]),
(2029,19,[2, 2, 2, 3, 5, 7, 13, 13, 29],[2, 3, 5]),
(1331,41,[2, 2, 2, 3, 3, 5, 7, 19, 37],[2, 3, 5]),
(1541,41,[2, 2, 2, 3, 5, 7, 11, 257],[2, 3, 5]),
(1751,41,[2, 2, 2, 2, 3, 5, 5, 5, 7, 73],[2, 3, 5]),
(1961,41,[2, 2, 2, 2, 3, 3, 5, 7, 7, 109],[2, 3, 5]),
(1511,41,[2, 2, 2, 2, 3, 3, 3, 5, 7, 151],[2, 3, 5]),
(1721,41,[2, 2, 2, 2, 3, 5, 7, 41, 43],[2, 3, 5]),
(1931,41,[2, 2, 2, 3, 5, 7, 23, 193],[2, 3, 5]),
(1289,29,[2, 2, 2, 2, 3, 5, 7, 23, 43],[2, 3, 5]),
(1499,29,[2, 2, 2, 3, 5, 5, 5, 7, 107],[2, 3, 5]),
(1709,29,[2, 2, 2, 3, 3, 5, 7, 19, 61],[2, 3, 5]),
(1919,29,[2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 137],[2, 3, 5]),
(1049,29,[2, 2, 2, 2, 3, 5, 5, 7, 131],[2, 3, 5]),
(1259,29,[2, 2, 2, 3, 3, 5, 7, 17, 37],[2, 3, 5]),
(1469,29,[2, 2, 2, 3, 5, 7, 7, 367],[2, 3, 5]),
(1679,29,[2, 2, 2, 2, 2, 3, 5, 7, 839],[2, 3, 5]),
(1889,29,[2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 59],[2, 3, 5])])))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem pass10 : coveragePass table seeds 1024 2047 tree10 startState = true := by decide

private def tree11 : CoverageTree :=
(.branch 2
(.branch 3
(.branch 5
(.branch 7
(.uniform 0 28)
(.branch 11
(.uniform 1 28)
(.branch 13
(.uniform 1 30)
(.explicitRows [(2430,1,[7, 11, 13, 17, 347],[7])]))))
(.branch 7
(.branch 11
(.uniform 1 30)
(.branch 13
(.uniform 1 30)
(.explicitRows [(2586,1,[5, 11, 13, 47, 199],[5]),
(3444,4,[5, 11, 13, 53, 313],[5])])))
(.branch 11
(.branch 13
(.branch 17
(.uniform 1 36)
(.explicitRows [(3996,1,[5, 7, 17, 47, 571],[5]),
(2736,1,[5, 7, 17, 23, 547],[5]),
(3144,4,[5, 7, 17, 37, 449],[5])]))
(.explicitRows [(3186,1,[5, 7, 7, 13, 3187],[5]),
(2976,1,[5, 5, 7, 13, 17, 229],[5]),
(3366,1,[5, 7, 13, 37, 673],[5]),
(2094,4,[5, 7, 13, 23, 419],[5]),
(2484,4,[5, 7, 13, 71, 191],[5]),
(2274,4,[5, 5, 7, 13, 2273],[5])]))
(.explicitRows [(3816,1,[5, 7, 11, 109, 347],[5]),
(3576,1,[5, 5, 7, 7, 11, 13, 73],[5]),
(3156,1,[5, 7, 11, 41, 631],[5]),
(3774,4,[5, 5, 7, 7, 7, 11, 151],[5]),
(3354,4,[5, 7, 11, 61, 479],[5]),
(3114,4,[5, 7, 11, 89, 283],[5]),
(2694,4,[5, 7, 7, 11, 2693],[5])]))))
(.branch 5
(.branch 7
(.branch 11
(.uniform 1 30)
(.branch 13
(.uniform 1 30)
(.explicitRows [(3862,1,[3, 3, 3, 11, 13, 3863],[3]),
(2872,1,[3, 3, 11, 13, 13, 17, 29],[3]),
(2432,8,[3, 11, 13, 17, 811],[3]),
(3290,8,[3, 11, 13, 23, 1097],[3]),
(2300,8,[3, 11, 11, 13, 19, 59],[3]),
(3992,8,[3, 11, 11, 11, 13, 307],[3]),
(3860,8,[3, 3, 3, 11, 13, 17, 227],[3])])))
(.branch 11
(.uniform 2 28)
(.branch 13
(.branch 17
(.uniform 2 30)
(.explicitRows [(3928,1,[3, 7, 11, 17, 3929],[3]),
(3620,8,[3, 7, 11, 17, 47, 71],[3]),
(2738,8,[3, 7, 11, 17, 23, 83],[3, 7]),
(2498,8,[3, 7, 7, 11, 17, 227],[3])]))
(.explicitRows [(3730,13,[3, 7, 11, 13, 41, 113],[3, 7]),
(2848,13,[3, 7, 11, 13, 37, 73],[3, 7]),
(3158,8,[3, 3, 3, 3, 3, 7, 11, 13, 41],[3, 7]),
(3002,8,[3, 7, 11, 13, 3001],[3])]))))
(.branch 7
(.branch 11
(.uniform 2 28)
(.branch 13
(.uniform 2 28)
(.explicitRows [(2146,1,[3, 5, 11, 13, 19, 113],[3, 5]),
(3706,1,[3, 5, 11, 13, 19, 337],[3, 5]),
(2716,1,[3, 5, 11, 13, 19, 181],[3, 5]),
(3574,4,[3, 3, 5, 5, 11, 13, 397],[3, 5]),
(4016,26,[3, 5, 11, 13, 73, 103],[3, 5]),
(3134,14,[3, 5, 11, 13, 19, 241],[3, 5]),
(2144,14,[3, 5, 11, 13, 2143],[3, 5])])))
(.branch 11
(.branch 13
(.branch 17
(.branch 19
(.uniform 2 36)
(.explicitRows [(3856,1,[3, 5, 7, 19, 29, 257],[3, 5]),
(2374,4,[3, 5, 5, 5, 7, 19, 113],[3, 5]),
(3326,26,[3, 5, 5, 7, 19, 1109],[3, 5]),
(2414,14,[3, 5, 7, 19, 23, 127],[3, 5])]))
(.explicitRows [(3214,4,[3, 3, 3, 5, 7, 17, 643],[3, 5]),
(2974,4,[3, 5, 5, 7, 17, 991],[3, 5]),
(2906,26,[3, 3, 5, 7, 17, 19, 83],[3, 5]),
(3044,14,[3, 5, 7, 17, 29, 179],[3, 5])]))
(.explicitRows [(3886,1,[3, 5, 7, 13, 13, 23, 37],[3, 5]),
(2794,4,[3, 5, 7, 7, 13, 19, 43],[3, 5]),
(3394,4,[3, 3, 5, 7, 13, 29, 97],[3, 5]),
(3184,4,[3, 5, 7, 7, 13, 1061],[3, 5]),
(2066,26,[3, 5, 7, 13, 53, 59],[3, 5]),
(2666,26,[3, 5, 7, 13, 41, 127],[3, 5]),
(2456,26,[3, 3, 3, 5, 7, 13, 491],[3, 5]),
(3914,14,[3, 3, 3, 5, 7, 13, 29, 43],[3, 5]),
(3704,14,[3, 5, 7, 13, 19, 23, 23],[3, 5]),
(4094,14,[3, 3, 5, 7, 13, 4093],[3, 5])]))
(.explicitRows [(3466,1,[3, 3, 5, 7, 11, 3467],[3, 5]),
(3046,1,[3, 5, 7, 11, 29, 277],[3, 5]),
(2806,1,[3, 5, 7, 11, 17, 401],[3, 5]),
(2386,1,[3, 3, 5, 7, 11, 31, 53],[3, 5]),
(3004,64,[3, 5, 7, 11, 13, 601],[3, 5, 7]),
(2584,4,[3, 3, 5, 7, 11, 41, 47],[3, 5]),
(2344,4,[3, 5, 7, 11, 67, 71],[3, 5]),
(2696,26,[3, 5, 7, 7, 11, 29, 31],[3, 5]),
(3926,26,[3, 5, 5, 7, 11, 17, 157],[3, 5]),
(2234,14,[3, 5, 7, 11, 29, 149],[3, 5]),
(3884,14,[3, 5, 7, 11, 37, 353],[3, 5]),
(3464,14,[3, 3, 5, 7, 11, 3463],[3, 5])])))))
(.branch 3
(.branch 5
(.branch 7
(.uniform 1 28)
(.branch 11
(.uniform 2 28)
(.explicitRows [(2157,1,[2, 2, 2, 7, 7, 11, 13, 83],[2]),
(3543,1,[2, 2, 2, 2, 7, 11, 23, 443],[2]),
(4005,1,[2, 2, 2, 7, 11, 13, 2003],[2]),
(3123,1,[2, 2, 2, 7, 11, 71, 223],[2]),
(3585,1,[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 11, 163],[2]),
(4047,1,[2, 2, 2, 2, 2, 7, 11, 17, 17, 23],[2, 7]),
(2883,1,[2, 2, 2, 7, 11, 103, 131],[2]),
(3345,1,[2, 2, 2, 2, 2, 7, 11, 19, 239],[2]),
(3807,1,[2, 2, 2, 2, 2, 2, 7, 11, 17, 173],[2]),
(2463,1,[2, 2, 2, 2, 2, 2, 7, 11, 1231],[2]),
(2925,13,[2, 2, 2, 7, 11, 17, 19, 43],[2, 7]),
(3387,1,[2, 2, 2, 7, 11, 11, 1693],[2])])))
(.branch 7
(.branch 11
(.uniform 2 28)
(.branch 13
(.uniform 2 28)
(.explicitRows [(2991,1,[2, 2, 2, 2, 2, 5, 11, 13, 17, 23],[2, 5]),
(2289,9,[2, 2, 2, 2, 2, 5, 11, 13, 229],[2, 5]),
(2859,9,[2, 2, 2, 5, 11, 13, 1429],[2, 5])])))
(.branch 11
(.branch 13
(.branch 17
(.uniform 2 30)
(.explicitRows [(3501,1,[2, 2, 2, 5, 5, 5, 7, 17, 103],[2, 5]),
(2379,9,[2, 2, 2, 5, 7, 17, 29, 41],[2, 5])]))
(.explicitRows [(2211,1,[2, 2, 2, 5, 7, 13, 17, 79],[2, 5]),
(3459,9,[2, 2, 2, 5, 7, 13, 19, 173],[2, 5]),
(3249,9,[2, 2, 2, 2, 2, 5, 5, 5, 7, 13, 29],[2, 5]),
(3639,9,[2, 2, 2, 2, 5, 7, 13, 17, 107],[2, 5])]))
(.explicitRows [(3081,1,[2, 2, 2, 2, 5, 7, 11, 23, 67],[2, 5]),
(2661,1,[2, 2, 2, 5, 7, 11, 11, 11, 19],[2, 5]),
(2421,1,[2, 2, 2, 5, 7, 11, 11, 173],[2, 5]),
(2619,9,[2, 2, 2, 5, 7, 11, 17, 131],[2, 5]),
(2199,9,[2, 2, 2, 2, 5, 5, 7, 11, 157],[2, 5]),
(3849,69,[2, 2, 2, 2, 5, 5, 7, 11, 13, 37],[2, 5, 7])]))))
(.branch 5
(.branch 7
(.branch 11
(.uniform 2 28)
(.branch 13
(.uniform 2 30)
(.explicitRows [(3433,1,[2, 2, 2, 2, 3, 11, 13, 17, 101],[2, 3]),
(2443,1,[2, 2, 2, 3, 11, 13, 37, 47],[2, 3]),
(2287,1,[2, 2, 2, 2, 2, 3, 3, 11, 13, 127],[2, 3]),
(3145,1,[2, 2, 2, 2, 3, 11, 11, 13, 131],[2, 3]),
(3587,17,[2, 2, 2, 3, 11, 13, 23, 163],[2, 3]),
(2705,17,[2, 2, 2, 2, 2, 3, 11, 13, 13, 41],[2, 3]),
(3563,17,[2, 2, 2, 3, 3, 3, 3, 11, 13, 137],[2, 3]),
(2573,17,[2, 2, 2, 3, 3, 11, 13, 643],[2, 3])])))
(.branch 11
(.branch 13
(.branch 17
(.branch 19
(.uniform 2 36)
(.explicitRows [(2395,1,[2, 2, 2, 3, 3, 7, 19, 599],[2, 3]),
(3193,1,[2, 2, 2, 2, 3, 7, 19, 1597],[2, 3]),
(3725,17,[2, 2, 2, 3, 3, 3, 3, 7, 7, 19, 23],[2, 3]),
(3305,17,[2, 2, 2, 2, 3, 7, 19, 29, 59],[2, 3]),
(2813,17,[2, 2, 2, 3, 7, 19, 37, 67],[2, 3])]))
(.explicitRows [(2143,1,[2, 2, 2, 2, 2, 2, 3, 3, 7, 17, 67],[2, 3]),
(2857,1,[2, 2, 2, 2, 3, 7, 17, 1429],[2, 3]),
(3025,1,[2, 2, 2, 2, 2, 3, 3, 3, 7, 17, 89],[2, 3]),
(3163,1,[2, 2, 2, 3, 7, 17, 31, 113],[2, 3]),
(3877,1,[2, 2, 2, 3, 7, 17, 19, 277],[2, 3]),
(4045,1,[2, 2, 2, 3, 7, 17, 17, 337],[2, 3]),
(3263,17,[2, 2, 2, 2, 2, 2, 2, 3, 7, 17, 233],[2, 3]),
(2687,17,[2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 17, 79],[2, 3]),
(2855,17,[2, 2, 2, 2, 3, 7, 17, 1427],[2, 3])]))
(.explicitRows [(2185,1,[2, 2, 2, 2, 3, 7, 13, 1093],[2, 3]),
(3823,1,[2, 2, 2, 2, 2, 3, 7, 7, 13, 239],[2, 3]),
(3067,1,[2, 2, 2, 3, 7, 13, 59, 73],[2, 3]),
(3613,1,[2, 2, 2, 3, 7, 13, 43, 139],[2, 3]),
(3667,1,[2, 2, 2, 3, 7, 13, 47, 131],[2, 3]),
(2365,1,[2, 2, 2, 3, 7, 13, 13, 197],[2, 3]),
(3457,1,[2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 7, 13, 19],[2, 3]),
(3095,17,[2, 2, 2, 2, 3, 3, 7, 13, 17, 43],[2, 3]),
(2885,17,[2, 2, 2, 3, 7, 13, 37, 103],[2, 3]),
(3977,17,[2, 2, 2, 2, 3, 3, 7, 13, 17, 71],[2, 3]),
(2393,17,[2, 2, 2, 2, 3, 3, 7, 13, 19, 23],[2, 3]),
(3485,17,[2, 2, 2, 3, 7, 13, 67, 83],[2, 3]),
(2183,17,[2, 2, 2, 2, 3, 7, 13, 1091],[2, 3]),
(3275,17,[2, 2, 2, 3, 3, 7, 13, 1637],[2, 3])]))
(.explicitRows [(2773,1,[2, 2, 2, 3, 3, 7, 11, 19, 73],[2, 3]),
(3235,1,[2, 2, 2, 3, 7, 7, 11, 809],[2, 3]),
(3697,1,[2, 2, 2, 2, 2, 3, 7, 11, 43, 43],[2, 3]),
(2353,1,[2, 2, 2, 2, 2, 3, 7, 7, 11, 107],[2, 3]),
(2815,1,[2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 11, 67],[2, 3]),
(3277,1,[2, 2, 2, 3, 3, 7, 11, 13, 149],[2, 3]),
(2113,1,[2, 2, 2, 2, 2, 2, 2, 3, 7, 11, 151],[2, 3]),
(2575,13,[2, 2, 2, 2, 2, 3, 3, 7, 11, 13, 23],[2, 3, 7]),
(3037,1,[2, 2, 2, 3, 7, 7, 11, 23, 31],[2, 3]),
(2155,1,[2, 2, 2, 3, 7, 7, 11, 359],[2, 3]),
(2617,1,[2, 2, 2, 2, 3, 7, 11, 17, 109],[2, 3]),
(4003,13,[2, 2, 2, 3, 7, 11, 13, 23, 29],[2, 3, 7]),
(2465,17,[2, 2, 2, 2, 2, 2, 3, 3, 7, 11, 137],[2, 3]),
(2927,17,[2, 2, 2, 2, 2, 3, 7, 11, 19, 61],[2, 3]),
(2507,17,[2, 2, 2, 3, 7, 11, 19, 179],[2, 3]),
(3893,17,[2, 2, 2, 3, 7, 11, 59, 139],[2, 3]),
(2267,17,[2, 2, 2, 3, 3, 3, 3, 7, 11, 103],[2, 3]),
(3653,17,[2, 2, 2, 3, 3, 7, 11, 29, 83],[2, 3]),
(3233,17,[2, 2, 2, 2, 2, 2, 3, 7, 7, 11, 101],[2, 3]),
(3695,17,[2, 2, 2, 2, 2, 3, 7, 11, 1847],[2, 3])])))
(.branch 7
(.branch 11
(.branch 13
(.uniform 3 30)
(.explicitRows [(2341,1,[2, 2, 2, 3, 3, 5, 13, 1171],[2, 3]),
(3511,1,[2, 2, 2, 2, 3, 3, 3, 5, 13, 439],[2, 3]),
(3901,1,[2, 2, 2, 3, 5, 5, 13, 1951],[2, 3]),
(2131,1,[2, 2, 2, 3, 5, 13, 41, 71],[2, 3]),
(3691,1,[2, 2, 2, 3, 3, 5, 13, 41, 71],[2, 3]),
(4081,1,[2, 2, 2, 2, 2, 3, 5, 13, 17, 157],[2, 3, 5]),
(2809,1,[2, 2, 2, 2, 3, 3, 3, 5, 13, 281],[2, 3]),
(3199,1,[2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 13, 41],[2, 3]),
(3589,1,[2, 2, 2, 3, 5, 13, 23, 359],[2, 3]),
(3979,19,[2, 2, 2, 3, 3, 5, 13, 17, 199],[2, 3, 5]),
(2209,19,[2, 2, 2, 2, 2, 2, 3, 5, 13, 17, 23],[2, 3, 5]),
(2599,1,[2, 2, 2, 2, 3, 5, 5, 13, 433],[2, 3]),
(2989,19,[2, 2, 2, 3, 3, 5, 13, 23, 83],[2, 3, 5]),
(3379,1,[2, 2, 2, 3, 5, 13, 13, 563],[2, 3]),
(3769,1,[2, 2, 2, 2, 3, 5, 13, 29, 157],[2, 3]),
(2081,17,[2, 2, 2, 2, 2, 2, 3, 5, 13, 347],[2, 3]),
(2471,41,[2, 2, 2, 2, 3, 5, 13, 19, 103],[2, 3, 5]),
(3251,17,[2, 2, 2, 3, 5, 5, 5, 13, 271],[2, 3]),
(2261,17,[2, 2, 2, 3, 5, 13, 29, 113],[2, 3]),
(2651,41,[2, 2, 2, 3, 5, 5, 13, 17, 53],[2, 3, 5]),
(3041,41,[2, 2, 2, 2, 2, 2, 3, 3, 5, 13, 13, 19],[2, 3, 5]),
(2159,17,[2, 2, 2, 2, 2, 3, 3, 3, 5, 13, 83],[2, 3]),
(3329,17,[2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 13, 37],[2, 3]),
(3119,17,[2, 2, 2, 2, 2, 3, 5, 13, 1559],[2, 3]),
(3509,17,[2, 2, 2, 3, 3, 3, 5, 13, 877],[2, 3]),
(3899,17,[2, 2, 2, 3, 5, 5, 13, 1949],[2, 3])]))
(.explicitRows [(2641,1,[2, 2, 2, 2, 2, 3, 5, 11, 1321],[2, 3]),
(2971,1,[2, 2, 2, 3, 3, 3, 5, 11, 743],[2, 3]),
(3301,1,[2, 2, 2, 3, 5, 5, 11, 13, 127],[2, 3, 5]),
(3631,1,[2, 2, 2, 2, 2, 3, 5, 11, 11, 227],[2, 3]),
(2221,1,[2, 2, 2, 3, 5, 11, 37, 101],[2, 3, 5]),
(2551,1,[2, 2, 2, 2, 3, 5, 5, 11, 17, 29],[2, 3, 5]),
(2881,1,[2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 11, 131],[2, 3]),
(3211,1,[2, 2, 2, 3, 5, 11, 73, 107],[2, 3]),
(3871,1,[2, 2, 2, 2, 2, 2, 3, 3, 5, 11, 11, 43],[2, 3]),
(2179,1,[2, 2, 2, 3, 3, 5, 11, 11, 109],[2, 3]),
(2509,19,[2, 2, 2, 3, 5, 11, 19, 251],[2, 3, 5]),
(2839,19,[2, 2, 2, 2, 3, 5, 11, 43, 71],[2, 3, 5]),
(3169,1,[2, 2, 2, 2, 2, 2, 3, 3, 5, 11, 317],[2, 3]),
(3829,19,[2, 2, 2, 3, 5, 11, 29, 383],[2, 3, 5]),
(2089,19,[2, 2, 2, 2, 3, 3, 5, 11, 19, 29],[2, 3, 5]),
(2419,19,[2, 2, 2, 3, 5, 11, 11, 13, 31],[2, 3, 5]),
(2749,1,[2, 2, 2, 3, 5, 5, 5, 11, 229],[2, 3]),
(3409,19,[2, 2, 2, 2, 2, 3, 5, 11, 31, 71],[2, 3, 5]),
(4069,19,[2, 2, 2, 3, 3, 5, 11, 37, 113],[2, 3, 5]),
(2201,17,[2, 2, 2, 2, 3, 5, 5, 11, 367],[2, 3]),
(2531,41,[2, 2, 2, 3, 5, 11, 23, 211],[2, 3, 5]),
(2861,41,[2, 2, 2, 3, 3, 3, 5, 11, 13, 53],[2, 3, 5]),
(3521,17,[2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 587],[2, 3]),
(2111,17,[2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 211],[2, 3]),
(2441,41,[2, 2, 2, 2, 3, 5, 11, 37, 61],[2, 3, 5]),
(3101,41,[2, 2, 2, 3, 5, 5, 11, 31, 47],[2, 3, 5]),
(3761,41,[2, 2, 2, 2, 2, 3, 3, 5, 11, 19, 47],[2, 3, 5]),
(4091,17,[2, 2, 2, 3, 5, 11, 31, 409],[2, 3]),
(2069,29,[2, 2, 2, 3, 3, 5, 11, 23, 47],[2, 3, 5]),
(2399,17,[2, 2, 2, 2, 2, 2, 3, 5, 5, 11, 109],[2, 3]),
(3059,29,[2, 2, 2, 3, 3, 5, 11, 17, 139],[2, 3, 5]),
(3719,29,[2, 2, 2, 2, 3, 5, 11, 13, 13, 31],[2, 3, 5]),
(4049,29,[2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 11, 23],[2, 3, 5]),
(2639,17,[2, 2, 2, 2, 2, 3, 5, 11, 1319],[2, 3]),
(3299,29,[2, 2, 2, 3, 5, 5, 11, 17, 97],[2, 3, 5]),
(3629,17,[2, 2, 2, 3, 5, 11, 11, 907],[2, 3]),
(3959,17,[2, 2, 2, 2, 3, 3, 5, 11, 1979],[2, 3])]))
(.branch 11
(.branch 13
(.branch 17
(.branch 19
(.branch 23
(.branch 29
(.branch 31
(.branch 37
(.uniform 3 46)
(.explicitRows [(3109,19,[2, 2, 2, 3, 5, 7, 37, 311],[2, 3, 5]),
(2591,41,[2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 7, 37],[2, 3, 5])]))
(.explicitRows [(3781,1,[2, 2, 2, 3, 3, 3, 5, 7, 31, 61],[2, 3, 5]),
(2479,19,[2, 2, 2, 2, 2, 3, 5, 7, 31, 59],[2, 3, 5]),
(2171,41,[2, 2, 2, 3, 5, 7, 31, 181],[2, 3, 5])]))
(.explicitRows [(4061,41,[2, 2, 2, 3, 5, 7, 29, 677],[2, 3, 5])]))
(.explicitRows [(2071,1,[2, 2, 2, 2, 3, 3, 5, 7, 23, 37],[2, 3, 5]),
(2899,19,[2, 2, 2, 3, 3, 5, 5, 7, 23, 29],[2, 3, 5]),
(3221,41,[2, 2, 2, 3, 3, 5, 7, 23, 179],[2, 3, 5]),
(2759,29,[2, 2, 2, 2, 3, 5, 7, 23, 197],[2, 3, 5]),
(3359,29,[2, 2, 2, 2, 2, 2, 3, 5, 7, 23, 73],[2, 3, 5])]))
(.explicitRows [(3991,1,[2, 2, 2, 2, 3, 5, 7, 19, 499],[2, 3, 5]),
(2281,1,[2, 2, 2, 2, 3, 5, 7, 19, 163],[2, 3, 5]),
(2659,19,[2, 2, 2, 3, 5, 7, 19, 443],[2, 3, 5]),
(3611,41,[2, 2, 2, 3, 5, 7, 19, 19, 43],[2, 3, 5]),
(2129,29,[2, 2, 2, 2, 2, 3, 5, 7, 19, 71],[2, 3, 5]),
(3989,29,[2, 2, 2, 3, 5, 7, 19, 997],[2, 3, 5])]))
(.explicitRows [(3571,1,[2, 2, 2, 3, 5, 7, 17, 19, 47],[2, 3, 5]),
(3331,1,[2, 2, 2, 3, 3, 5, 7, 7, 17, 37],[2, 3, 5]),
(2449,19,[2, 2, 2, 2, 2, 3, 3, 5, 5, 7, 7, 17],[2, 3, 5]),
(2381,41,[2, 2, 2, 3, 5, 7, 17, 397],[2, 3, 5]),
(3401,41,[2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5, 7, 17],[2, 3, 5]),
(2141,41,[2, 2, 2, 3, 3, 5, 7, 17, 107],[2, 3, 5]),
(3809,29,[2, 2, 2, 2, 2, 2, 3, 5, 7, 17, 127],[2, 3, 5]),
(3569,29,[2, 2, 2, 2, 2, 3, 5, 7, 17, 223],[2, 3, 5])]))
(.explicitRows [(2731,1,[2, 2, 2, 3, 5, 7, 13, 683],[2, 3, 5]),
(2521,1,[2, 2, 2, 2, 3, 3, 5, 7, 13, 97],[2, 3, 5]),
(3121,1,[2, 2, 2, 2, 2, 3, 5, 7, 13, 223],[2, 3, 5]),
(2911,1,[2, 2, 2, 2, 2, 2, 3, 5, 7, 13, 97],[2, 3, 5]),
(3641,41,[2, 2, 2, 2, 3, 5, 7, 13, 607],[2, 3, 5]),
(4031,41,[2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 31],[2, 3, 5]),
(3821,41,[2, 2, 2, 3, 5, 7, 7, 13, 191],[2, 3, 5]),
(2549,29,[2, 2, 2, 3, 5, 5, 7, 7, 13, 17],[2, 3, 5]),
(2339,29,[2, 2, 2, 3, 3, 5, 7, 13, 167],[2, 3, 5]),
(2939,29,[2, 2, 2, 3, 5, 7, 7, 13, 113],[2, 3, 5])]))
(.explicitRows [(3961,1,[2, 2, 2, 2, 3, 3, 5, 7, 11, 283],[2, 3, 5]),
(3541,1,[2, 2, 2, 3, 5, 7, 11, 23, 59],[2, 3, 5]),
(3499,19,[2, 2, 2, 3, 5, 5, 5, 7, 11, 53],[2, 3, 5]),
(3079,19,[2, 2, 2, 2, 3, 3, 3, 3, 5, 7, 11, 19],[2, 3, 5]),
(3851,41,[2, 2, 2, 3, 3, 5, 5, 7, 11, 107],[2, 3, 5]),
(2771,41,[2, 2, 2, 3, 3, 5, 7, 11, 277],[2, 3, 5]),
(3389,29,[2, 2, 2, 3, 5, 7, 11, 11, 113],[2, 3, 5]),
(2969,29,[2, 2, 2, 2, 3, 3, 3, 5, 7, 11, 53],[2, 3, 5]),
(2309,29,[2, 2, 2, 3, 5, 7, 11, 577],[2, 3, 5])]))))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem pass11 : coveragePass table seeds 2048 4095 tree11 startState = true := by decide

private def tree12 : CoverageTree :=
(.branch 2
(.branch 3
(.branch 5
(.branch 7
(.branch 11
(.uniform 0 30)
(.uniform 1 30))
(.branch 11
(.uniform 1 30)
(.branch 13
(.uniform 1 30)
(.explicitRows [(7008,1,[7, 7, 11, 13, 43, 163],[7]),
(5160,1,[7, 11, 13, 67, 397],[]),
(4278,1,[7, 11, 13, 47, 389],[7]),
(6852,6,[7, 11, 13, 17, 31, 89],[7])]))))
(.branch 7
(.branch 11
(.uniform 1 30)
(.branch 13
(.uniform 1 30)
(.explicitRows [(7866,1,[5, 11, 11, 13, 7867],[5]),
(6876,1,[5, 5, 5, 5, 11, 13, 23, 23],[5]),
(5136,1,[5, 11, 13, 79, 467],[5]),
(4146,1,[5, 11, 13, 29, 829],[5]),
(4434,4,[5, 11, 13, 31, 887],[5]),
(5994,4,[5, 11, 13, 109, 461],[5])])))
(.branch 11
(.uniform 2 28)
(.branch 13
(.uniform 2 28)
(.explicitRows [(7734,34,[5, 7, 11, 13, 17, 19, 37],[5, 7]),
(5004,4,[5, 7, 11, 13, 5003],[5])])))))
(.branch 5
(.branch 7
(.uniform 1 28)
(.branch 11
(.uniform 2 30)
(.branch 13
(.branch 17
(.uniform 2 30)
(.explicitRows [(6238,1,[3, 3, 3, 3, 7, 11, 17, 367],[3]),
(5048,8,[3, 3, 3, 7, 7, 11, 17, 103],[3]),
(8042,8,[3, 7, 11, 17, 43, 383],[3])]))
(.explicitRows [(7162,1,[3, 7, 11, 13, 19, 29, 31],[3, 7]),
(6280,1,[3, 7, 11, 13, 23, 571],[3, 7]),
(4432,1,[3, 7, 11, 13, 31, 211],[3, 7]),
(5578,1,[3, 7, 11, 13, 13, 797],[3]),
(7580,20,[3, 7, 11, 13, 19, 19, 53],[3, 7]),
(5732,8,[3, 3, 7, 7, 11, 13, 521],[3]),
(4850,8,[3, 3, 7, 7, 11, 13, 373],[3])]))))
(.branch 7
(.branch 11
(.uniform 2 30)
(.branch 13
(.uniform 2 30)
(.explicitRows [(6436,1,[3, 3, 5, 11, 13, 41, 157],[3, 5]),
(5446,1,[3, 3, 5, 11, 11, 13, 419],[3, 5]),
(7996,1,[3, 5, 11, 13, 41, 727],[3, 5]),
(7294,4,[3, 5, 11, 13, 17, 1459],[3, 5]),
(6304,4,[3, 5, 11, 13, 97, 191],[3, 5]),
(4564,4,[3, 3, 3, 5, 11, 13, 13, 83],[3, 5]),
(7864,4,[3, 5, 11, 11, 13, 2621],[3, 5]),
(6566,26,[3, 5, 11, 13, 101, 199],[3, 5]),
(5576,26,[3, 5, 5, 11, 13, 13, 223],[3, 5]),
(5864,14,[3, 5, 11, 13, 17, 23, 41],[3, 5]),
(4874,14,[3, 5, 5, 5, 11, 13, 443],[3, 5]),
(7424,14,[3, 3, 3, 5, 5, 11, 13, 571],[3, 5])])))
(.branch 11
(.branch 13
(.branch 17
(.branch 19
(.uniform 2 36)
(.explicitRows [(5986,1,[3, 3, 5, 7, 19, 5987],[3, 5]),
(5566,1,[3, 5, 7, 19, 53, 293],[3, 5]),
(7846,1,[3, 5, 7, 19, 59, 523],[3, 5]),
(6364,4,[3, 3, 5, 7, 19, 67, 101],[3, 5]),
(5074,4,[3, 5, 5, 7, 19, 29, 89],[3, 5]),
(5606,26,[3, 3, 5, 7, 19, 59, 89],[3, 5]),
(8114,14,[3, 5, 7, 19, 61, 541],[3, 5]),
(7694,14,[3, 3, 3, 3, 5, 7, 7, 19, 157],[3, 5]),
(6404,14,[3, 5, 7, 19, 61, 337],[3, 5]),
(5984,14,[3, 3, 5, 7, 19, 31, 193],[3, 5])]))
(.explicitRows [(6376,1,[3, 5, 5, 5, 7, 17, 911],[3, 5]),
(6784,4,[3, 5, 7, 17, 19, 23, 59],[3, 5]),
(7804,4,[3, 3, 3, 5, 7, 17, 17, 223],[3, 5]),
(4166,26,[3, 3, 5, 7, 7, 17, 463],[3, 5]),
(6476,26,[3, 5, 5, 7, 17, 37, 127],[3, 5]),
(7496,26,[3, 3, 5, 7, 7, 17, 1499],[3, 5]),
(5594,14,[3, 5, 7, 17, 47, 373],[3, 5]),
(4334,14,[3, 5, 7, 17, 17, 619],[3, 5]),
(7904,14,[3, 5, 7, 17, 31, 1129],[3, 5]),
(6614,14,[3, 3, 3, 5, 7, 7, 17, 389],[3, 5]),
(5354,14,[3, 3, 5, 7, 17, 53, 101],[3, 5])]))
(.explicitRows [(4096,1,[3, 3, 5, 7, 13, 17, 241],[3, 5]),
(6826,1,[3, 5, 5, 7, 13, 6827],[3, 5]),
(6616,1,[3, 3, 3, 5, 7, 7, 13, 509],[3, 5]),
(4486,1,[3, 5, 7, 13, 23, 641],[3, 5]),
(7216,1,[3, 5, 7, 13, 37, 1031],[3, 5]),
(4276,1,[3, 3, 5, 5, 7, 13, 19, 47],[3, 5]),
(5734,4,[3, 3, 5, 7, 7, 13, 31, 37],[3, 5]),
(5524,4,[3, 5, 5, 7, 13, 17, 263],[3, 5]),
(6124,4,[3, 5, 5, 5, 7, 7, 13, 157],[3, 5]),
(5914,4,[3, 3, 3, 3, 5, 7, 13, 13, 73],[3, 5]),
(7736,26,[3, 5, 7, 13, 17, 2579],[3, 5]),
(4796,26,[3, 3, 5, 7, 13, 41, 137],[3, 5]),
(7526,26,[3, 5, 5, 7, 13, 43, 193],[3, 5]),
(5396,26,[3, 5, 7, 13, 83, 257],[3, 5]),
(8126,26,[3, 3, 3, 5, 5, 5, 5, 7, 13, 43],[3, 5]),
(5186,41,[3, 5, 7, 13, 17, 19, 61],[3, 5, 7]),
(7916,26,[3, 5, 7, 13, 29, 1583],[3, 5]),
(6644,14,[3, 5, 7, 13, 73, 443],[3, 5]),
(4304,14,[3, 5, 7, 13, 41, 331],[3, 5]),
(7034,14,[3, 5, 7, 13, 67, 541],[3, 5]),
(6824,14,[3, 5, 5, 7, 13, 6823],[3, 5])]))
(.explicitRows [(5776,1,[3, 5, 5, 7, 11, 53, 109],[3, 5]),
(8086,1,[3, 5, 7, 7, 11, 8087],[3, 5]),
(5356,1,[3, 3, 5, 7, 11, 17, 487],[3, 5]),
(7666,1,[3, 5, 7, 11, 17, 41, 73],[3, 5, 7]),
(5116,76,[3, 5, 7, 11, 17, 31, 43],[3, 5, 7]),
(7426,1,[3, 3, 3, 5, 5, 7, 11, 1061],[3, 5]),
(4696,1,[3, 5, 7, 11, 61, 313],[3, 5]),
(7006,1,[3, 5, 7, 7, 11, 13, 467],[3, 5]),
(5314,4,[3, 5, 7, 11, 23, 1063],[3, 5]),
(7624,4,[3, 3, 5, 5, 5, 7, 11, 11, 61],[3, 5]),
(4894,4,[3, 5, 7, 11, 89, 233],[3, 5]),
(7204,4,[3, 5, 7, 7, 7, 7, 11, 131],[3, 5]),
(4654,4,[3, 3, 5, 7, 7, 11, 19, 47],[3, 5]),
(6964,4,[3, 5, 7, 11, 199, 211],[3, 5]),
(4234,4,[3, 5, 7, 11, 11, 17, 83],[3, 5]),
(6544,4,[3, 3, 5, 7, 11, 17, 727],[3, 5]),
(5006,26,[3, 5, 7, 11, 13, 1669],[3, 5]),
(7316,26,[3, 3, 3, 5, 7, 11, 19, 271],[3, 5]),
(4586,26,[3, 5, 7, 11, 131, 139],[3, 5]),
(6896,26,[3, 5, 7, 11, 11, 19, 197],[3, 5]),
(4346,26,[3, 3, 3, 5, 7, 11, 23, 79],[3, 5]),
(6656,26,[3, 5, 7, 11, 11, 11, 317],[3, 5]),
(6236,26,[3, 3, 3, 3, 5, 7, 11, 29, 43],[3, 5]),
(4544,14,[3, 3, 5, 7, 11, 59, 101],[3, 5]),
(6854,14,[3, 5, 7, 11, 89, 457],[3, 5]),
(4124,14,[3, 5, 5, 5, 7, 11, 19, 31],[3, 5]),
(6434,14,[3, 3, 5, 7, 11, 13, 919],[3, 5]),
(6194,14,[3, 5, 7, 11, 59, 563],[3, 5]),
(5774,14,[3, 5, 5, 7, 11, 23, 251],[3, 5]),
(8084,14,[3, 5, 7, 7, 11, 59, 137],[3, 5])])))))
(.branch 3
(.branch 5
(.branch 7
(.branch 11
(.uniform 1 30)
(.uniform 2 30))
(.branch 11
(.uniform 2 30)
(.branch 13
(.uniform 2 30)
(.explicitRows [(8163,1,[2, 2, 2, 7, 11, 13, 53, 157],[2, 7]),
(5433,1,[2, 2, 2, 2, 7, 11, 13, 19, 97],[2, 7]),
(8007,1,[2, 2, 2, 2, 7, 11, 13, 4003],[2])]))))
(.branch 7
(.branch 11
(.uniform 2 30)
(.branch 13
(.uniform 2 30)
(.explicitRows [(5721,1,[2, 2, 2, 2, 5, 11, 13, 2861],[2, 5]),
(6291,1,[2, 2, 2, 5, 11, 11, 13, 17, 37],[2, 5]),
(5589,9,[2, 2, 2, 5, 11, 13, 43, 127],[2, 5]),
(8139,9,[2, 2, 2, 5, 11, 13, 37, 313],[2, 5]),
(7149,9,[2, 2, 2, 5, 5, 11, 13, 1787],[2, 5])])))
(.branch 11
(.branch 13
(.branch 17
(.uniform 2 36)
(.explicitRows [(4761,1,[2, 2, 2, 2, 5, 7, 17, 2381],[2, 5]),
(5781,1,[2, 2, 2, 5, 7, 7, 17, 17, 59],[2, 5]),
(4521,1,[2, 2, 2, 2, 5, 7, 17, 19, 113],[2, 5]),
(8091,1,[2, 2, 2, 5, 7, 17, 17, 809],[2, 5]),
(7209,9,[2, 2, 2, 2, 5, 7, 17, 53, 103],[2, 5]),
(5949,9,[2, 2, 2, 5, 5, 7, 17, 1487],[2, 5])]))
(.explicitRows [(4551,1,[2, 2, 2, 2, 5, 5, 7, 13, 569],[2, 5]),
(4341,1,[2, 2, 2, 5, 7, 13, 31, 167],[2, 5]),
(7071,1,[2, 2, 2, 2, 2, 2, 5, 7, 13, 17, 101],[2, 5]),
(4941,1,[2, 2, 2, 5, 7, 13, 19, 353],[2, 5]),
(7671,1,[2, 2, 2, 2, 5, 7, 13, 59, 137],[2, 5]),
(7461,1,[2, 2, 2, 5, 7, 13, 41, 373],[2, 5]),
(6189,9,[2, 2, 2, 5, 7, 13, 17, 619],[2, 5]),
(5979,9,[2, 2, 2, 5, 7, 7, 13, 23, 61],[2, 5]),
(6369,9,[2, 2, 2, 2, 2, 2, 5, 7, 7, 13, 199],[2, 5])]))
(.explicitRows [(5391,1,[2, 2, 2, 2, 2, 5, 7, 7, 11, 337],[2, 5]),
(7701,1,[2, 2, 2, 5, 5, 7, 11, 3851],[2, 5]),
(4971,1,[2, 2, 2, 5, 7, 11, 71, 113],[2, 5]),
(7281,1,[2, 2, 2, 2, 2, 5, 7, 11, 13, 331],[2, 5]),
(4731,41,[2, 2, 2, 5, 7, 11, 13, 13, 43],[2, 5, 7]),
(7041,1,[2, 2, 2, 2, 2, 2, 2, 2, 5, 7, 11, 503],[2, 5]),
(4311,1,[2, 2, 2, 2, 5, 7, 7, 11, 431],[2, 5]),
(6621,1,[2, 2, 2, 5, 7, 11, 43, 331],[2, 5]),
(4929,29,[2, 2, 2, 2, 2, 2, 2, 5, 7, 11, 17, 29],[2, 5, 7]),
(7239,9,[2, 2, 2, 2, 5, 7, 11, 47, 181],[2, 5]),
(4509,9,[2, 2, 2, 5, 7, 7, 11, 23, 41],[2, 5]),
(6819,9,[2, 2, 2, 5, 7, 11, 31, 487],[2, 5]),
(4269,9,[2, 2, 2, 5, 7, 11, 61, 97],[2, 5]),
(6579,69,[2, 2, 2, 5, 7, 11, 13, 23, 47],[2, 5, 7]),
(6159,9,[2, 2, 2, 2, 2, 5, 7, 11, 3079],[2, 5])]))))
(.branch 5
(.branch 7
(.branch 11
(.uniform 2 30)
(.branch 13
(.uniform 2 30)
(.explicitRows [(6865,1,[2, 2, 2, 2, 2, 3, 11, 13, 3433],[2, 3]),
(7723,1,[2, 2, 2, 3, 3, 3, 11, 13, 1931],[2, 3]),
(5017,1,[2, 2, 2, 2, 3, 11, 13, 19, 193],[2, 3]),
(5875,1,[2, 2, 2, 3, 11, 13, 89, 113],[2, 3]),
(4135,1,[2, 2, 2, 2, 3, 11, 13, 47, 53],[2, 3]),
(4993,1,[2, 2, 2, 2, 2, 2, 2, 2, 3, 11, 13, 227],[2, 3]),
(7567,1,[2, 2, 2, 2, 2, 3, 11, 13, 43, 97],[2, 3]),
(6577,1,[2, 2, 2, 2, 2, 3, 11, 13, 23, 137],[2, 3]),
(5435,17,[2, 2, 2, 3, 3, 11, 13, 19, 151],[2, 3]),
(6293,17,[2, 2, 2, 3, 11, 11, 13, 1049],[2, 3]),
(4445,17,[2, 2, 2, 3, 3, 11, 13, 19, 101],[2, 3]),
(5303,17,[2, 2, 2, 2, 3, 11, 13, 17, 241],[2, 3]),
(7877,17,[2, 2, 2, 3, 11, 13, 101, 179],[2, 3]),
(6137,17,[2, 2, 2, 2, 3, 3, 11, 13, 31, 59],[2, 3]),
(6995,17,[2, 2, 2, 3, 11, 13, 53, 269],[2, 3]),
(5147,17,[2, 2, 2, 3, 3, 11, 13, 31, 83],[2, 3]),
(6863,17,[2, 2, 2, 2, 2, 3, 11, 13, 47, 73],[2, 3])])))
(.branch 11
(.uniform 3 28)
(.branch 13
(.branch 17
(.uniform 3 30)
(.explicitRows [(7855,1,[2, 2, 2, 2, 2, 3, 7, 11, 17, 491],[2, 3]),
(5237,17,[2, 2, 2, 3, 3, 3, 7, 11, 17, 97],[2, 3]),
(7547,17,[2, 2, 2, 3, 7, 7, 7, 11, 17, 37],[2, 3]),
(6665,17,[2, 2, 2, 2, 3, 7, 7, 11, 17, 101],[2, 3]),
(4115,17,[2, 2, 2, 3, 7, 7, 7, 11, 11, 17],[2, 3]),
(6425,17,[2, 2, 2, 2, 3, 3, 3, 7, 11, 17, 73],[2, 3]),
(5543,17,[2, 2, 2, 2, 3, 3, 7, 11, 17, 163],[2, 3])]))
(.explicitRows [(6007,1,[2, 2, 2, 2, 3, 7, 11, 13, 751],[2, 3]),
(7435,1,[2, 2, 2, 3, 3, 7, 11, 13, 13, 59],[2, 3]),
(6733,13,[2, 2, 2, 3, 3, 7, 11, 13, 17, 37],[2, 3, 7]),
(4577,17,[2, 2, 2, 2, 2, 2, 3, 7, 11, 13, 109],[2, 3]),
(7853,41,[2, 2, 2, 3, 7, 11, 13, 17, 151],[2, 3, 7]),
(6005,41,[2, 2, 2, 3, 7, 11, 13, 19, 79],[2, 3, 7])]))))
(.branch 7
(.branch 11
(.uniform 3 28)
(.branch 13
(.uniform 3 28)
(.explicitRows [(4291,1,[2, 2, 2, 3, 5, 11, 13, 29, 37],[2, 3, 5]),
(7591,1,[2, 2, 2, 2, 3, 5, 11, 13, 23, 73],[2, 3, 5]),
(4861,1,[2, 2, 2, 3, 3, 3, 3, 3, 5, 11, 13, 17],[2, 3, 5]),
(5149,19,[2, 2, 2, 3, 3, 5, 5, 11, 13, 103],[2, 3, 5]),
(6709,19,[2, 2, 2, 3, 5, 11, 13, 43, 61],[2, 3, 5]),
(5719,19,[2, 2, 2, 2, 3, 5, 11, 13, 953],[2, 3, 5]),
(7151,41,[2, 2, 2, 2, 2, 3, 5, 5, 11, 13, 149],[2, 3, 5]),
(4421,41,[2, 2, 2, 3, 5, 11, 13, 17, 67],[2, 3, 5]),
(7721,41,[2, 2, 2, 2, 3, 3, 3, 5, 11, 13, 193],[2, 3, 5]),
(7019,29,[2, 2, 2, 3, 3, 3, 5, 11, 11, 13, 29],[2, 3, 5]),
(4289,29,[2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 13, 67],[2, 3, 5])])))
(.branch 11
(.branch 13
(.branch 17
(.branch 19
(.uniform 3 36)
(.explicitRows [(7561,1,[2, 2, 2, 2, 3, 3, 3, 5, 7, 19, 199],[2, 3, 5]),
(4789,19,[2, 2, 2, 3, 3, 5, 7, 19, 479],[2, 3, 5]),
(7069,19,[2, 2, 2, 3, 5, 7, 19, 31, 101],[2, 3, 5]),
(6649,19,[2, 2, 2, 2, 3, 5, 5, 7, 19, 277],[2, 3, 5]),
(5321,41,[2, 2, 2, 2, 3, 5, 7, 19, 887],[2, 3, 5]),
(4901,41,[2, 2, 2, 3, 5, 5, 7, 7, 19, 43],[2, 3, 5]),
(7601,41,[2, 2, 2, 2, 2, 3, 5, 5, 7, 19, 181],[2, 3, 5]),
(7181,41,[2, 2, 2, 3, 3, 3, 5, 7, 19, 359],[2, 3, 5]),
(4409,29,[2, 2, 2, 2, 3, 3, 5, 7, 7, 19, 29],[2, 3, 5]),
(7979,29,[2, 2, 2, 3, 5, 7, 19, 3989],[2, 3, 5])]))
(.explicitRows [(7141,1,[2, 2, 2, 3, 5, 7, 17, 3571],[2, 3, 5]),
(5881,1,[2, 2, 2, 2, 3, 5, 7, 7, 17, 173],[2, 3, 5]),
(4591,1,[2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 17, 41],[2, 3, 5]),
(6901,1,[2, 2, 2, 3, 5, 5, 7, 17, 23, 29],[2, 3, 5]),
(4999,19,[2, 2, 2, 2, 3, 5, 5, 5, 5, 7, 7, 17],[2, 3, 5]),
(7309,19,[2, 2, 2, 3, 3, 5, 7, 17, 29, 43],[2, 3, 5]),
(6019,19,[2, 2, 2, 3, 5, 7, 17, 43, 59],[2, 3, 5]),
(5951,41,[2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 7, 17, 31],[2, 3, 5]),
(4691,41,[2, 2, 2, 3, 5, 7, 17, 23, 67],[2, 3, 5]),
(6971,41,[2, 2, 2, 3, 5, 7, 17, 41, 83],[2, 3, 5]),
(5711,41,[2, 2, 2, 2, 2, 3, 5, 7, 17, 571],[2, 3, 5]),
(7379,29,[2, 2, 2, 3, 3, 5, 7, 17, 31, 41],[2, 3, 5]),
(6119,29,[2, 2, 2, 2, 3, 3, 5, 7, 17, 19, 23],[2, 3, 5]),
(4829,29,[2, 2, 2, 3, 5, 7, 17, 23, 71],[2, 3, 5]),
(7139,29,[2, 2, 2, 3, 5, 7, 17, 43, 83],[2, 3, 5])]))
(.explicitRows [(5461,1,[2, 2, 2, 3, 5, 7, 13, 2731],[2, 3, 5]),
(8191,1,[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 13],[2, 3, 5]),
(5251,1,[2, 2, 2, 3, 5, 5, 5, 7, 13, 101],[2, 3, 5]),
(7981,1,[2, 2, 2, 3, 5, 7, 13, 19, 307],[2, 3, 5]),
(5641,1,[2, 2, 2, 2, 3, 5, 7, 13, 31, 47],[2, 3, 5]),
(7099,19,[2, 2, 2, 3, 5, 5, 7, 13, 13, 71],[2, 3, 5]),
(6889,19,[2, 2, 2, 2, 3, 5, 7, 13, 41, 53],[2, 3, 5]),
(4759,19,[2, 2, 2, 2, 3, 5, 7, 13, 17, 61],[2, 3, 5]),
(7489,19,[2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 107],[2, 3, 5]),
(4549,19,[2, 2, 2, 3, 5, 5, 7, 13, 379],[2, 3, 5]),
(7279,19,[2, 2, 2, 2, 2, 3, 5, 7, 13, 1213],[2, 3, 5]),
(6371,41,[2, 2, 2, 3, 3, 3, 5, 7, 7, 13, 59],[2, 3, 5]),
(6761,41,[2, 2, 2, 2, 3, 5, 7, 7, 13, 13, 23],[2, 3, 5]),
(6551,41,[2, 2, 2, 2, 3, 3, 5, 5, 7, 13, 131],[2, 3, 5]),
(5069,29,[2, 2, 2, 3, 5, 7, 13, 13, 181],[2, 3, 5]),
(7799,29,[2, 2, 2, 2, 3, 5, 5, 7, 13, 557],[2, 3, 5]),
(5669,29,[2, 2, 2, 3, 3, 3, 3, 5, 7, 13, 109],[2, 3, 5]),
(5459,29,[2, 2, 2, 3, 5, 7, 13, 2729],[2, 3, 5]),
(8189,29,[2, 2, 2, 3, 3, 5, 7, 13, 23, 89],[2, 3, 5])]))
(.explicitRows [(4621,1,[2, 2, 2, 3, 5, 7, 11, 2311],[2, 3, 5]),
(6931,1,[2, 2, 2, 3, 3, 5, 7, 11, 1733],[2, 3, 5]),
(4201,1,[2, 2, 2, 2, 3, 5, 5, 7, 11, 191],[2, 3, 5]),
(6511,1,[2, 2, 2, 2, 2, 3, 5, 7, 11, 31, 37],[2, 3, 5]),
(6271,1,[2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 7, 11, 19],[2, 3, 5]),
(8161,1,[2, 2, 2, 2, 2, 2, 3, 5, 7, 11, 17, 53],[2, 3, 5]),
(4159,169,[2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 11, 13],[2, 3, 5, 7]),
(6469,19,[2, 2, 2, 3, 5, 7, 7, 11, 647],[2, 3, 5]),
(6049,19,[2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 7, 11, 11],[2, 3, 5]),
(5809,19,[2, 2, 2, 2, 2, 3, 5, 7, 11, 11, 83],[2, 3, 5]),
(8119,19,[2, 2, 2, 2, 3, 3, 5, 7, 11, 29, 41],[2, 3, 5]),
(5389,19,[2, 2, 2, 3, 5, 7, 7, 11, 449],[2, 3, 5]),
(7699,19,[2, 2, 2, 3, 5, 5, 7, 11, 1283],[2, 3, 5]),
(6161,71,[2, 2, 2, 2, 2, 3, 5, 7, 11, 13, 79],[2, 3, 5, 7]),
(5741,41,[2, 2, 2, 3, 3, 5, 7, 11, 29, 41],[2, 3, 5]),
(8051,41,[2, 2, 2, 3, 5, 5, 7, 11, 23, 61],[2, 3, 5]),
(5501,41,[2, 2, 2, 3, 5, 5, 5, 7, 11, 131],[2, 3, 5]),
(7811,41,[2, 2, 2, 3, 3, 5, 7, 11, 31, 71],[2, 3, 5]),
(5081,41,[2, 2, 2, 2, 3, 5, 7, 11, 11, 127],[2, 3, 5]),
(7391,41,[2, 2, 2, 2, 2, 2, 3, 5, 7, 11, 739],[2, 3, 5]),
(5699,29,[2, 2, 2, 3, 5, 5, 7, 11, 19, 37],[2, 3, 5, 7]),
(8009,29,[2, 2, 2, 2, 3, 3, 5, 7, 11, 13, 89],[2, 3, 5, 7]),
(5279,29,[2, 2, 2, 2, 2, 2, 3, 5, 7, 11, 13, 29],[2, 3, 5, 7]),
(7589,29,[2, 2, 2, 3, 5, 7, 11, 23, 271],[2, 3, 5]),
(5039,29,[2, 2, 2, 2, 2, 3, 3, 5, 7, 11, 229],[2, 3, 5]),
(7349,29,[2, 2, 2, 3, 5, 5, 7, 7, 11, 167],[2, 3, 5]),
(4619,29,[2, 2, 2, 3, 5, 7, 11, 2309],[2, 3, 5]),
(6929,29,[2, 2, 2, 2, 2, 3, 3, 5, 7, 11, 433],[2, 3, 5])]))))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem pass12 : coveragePass table seeds 4096 8191 tree12 startState = true := by decide

private def tree13 : CoverageTree :=
(.branch 2
(.branch 3
(.branch 5
(.branch 7
(.branch 11
(.uniform 0 36)
(.uniform 1 30))
(.branch 11
(.uniform 1 30)
(.branch 13
(.uniform 1 30)
(.branch 17
(.uniform 1 30)
(.explicitRows [(15588,6,[7, 11, 13, 17, 109, 131],[7])])))))
(.branch 7
(.branch 11
(.uniform 1 30)
(.branch 13
(.uniform 1 30)
(.branch 17
(.uniform 1 30)
(.explicitRows [(12156,1,[5, 11, 13, 17, 12157],[5]),
(13584,4,[5, 11, 13, 17, 17, 19, 47],[5])]))))
(.branch 11
(.uniform 2 30)
(.branch 13
(.uniform 2 30)
(.explicitRows [(11166,1,[5, 7, 11, 13, 29, 859],[5, 7]),
(8436,1,[5, 7, 11, 13, 59, 241],[5, 7]),
(13014,29,[5, 7, 11, 13, 13, 19, 137],[5, 7]),
(10284,29,[5, 7, 11, 11, 13, 17, 113],[5, 7])])))))
(.branch 5
(.branch 7
(.branch 11
(.uniform 1 36)
(.uniform 2 30))
(.branch 11
(.uniform 2 30)
(.branch 13
(.uniform 2 30)
(.explicitRows [(9010,1,[3, 3, 7, 11, 13, 9011],[3]),
(13168,1,[3, 3, 7, 11, 13, 19, 1013],[3, 7]),
(10438,1,[3, 7, 7, 11, 13, 71, 73],[3, 7]),
(15742,13,[3, 3, 3, 7, 11, 13, 53, 173],[3, 7]),
(14860,1,[3, 3, 7, 11, 13, 127, 193],[3]),
(13012,1,[3, 7, 11, 13, 13, 4337],[3]),
(11012,8,[3, 7, 11, 11, 13, 3671],[3]),
(15170,8,[3, 7, 11, 13, 197, 389],[3]),
(8282,8,[3, 7, 7, 11, 13, 13, 251],[3]),
(14288,8,[3, 7, 11, 13, 157, 433],[3]),
(12440,8,[3, 7, 11, 13, 29, 1777],[3, 7]),
(11738,20,[3, 7, 11, 11, 13, 43, 97],[3, 7]),
(9008,8,[3, 3, 7, 11, 13, 9007],[3])]))))
(.branch 7
(.branch 11
(.uniform 2 30)
(.branch 13
(.uniform 2 30)
(.explicitRows [(10726,1,[3, 5, 5, 11, 13, 17, 631],[3, 5]),
(14026,1,[3, 5, 5, 11, 13, 13, 17, 83],[3, 5]),
(11296,1,[3, 3, 5, 11, 13, 79, 251],[3, 5]),
(15586,1,[3, 5, 11, 13, 109, 1039],[3, 5]),
(15874,4,[3, 5, 5, 5, 11, 13, 37, 127],[3, 5]),
(10594,4,[3, 3, 5, 11, 13, 107, 163],[3, 5]),
(14884,4,[3, 5, 11, 11, 13, 41, 229],[3, 5]),
(13144,4,[3, 5, 11, 13, 239, 337],[3, 5]),
(12154,4,[3, 5, 11, 13, 17, 4051],[3, 5]),
(9296,26,[3, 3, 5, 11, 13, 13, 1033],[3, 5]),
(8306,26,[3, 3, 5, 11, 13, 71, 151],[3, 5]),
(12596,26,[3, 5, 11, 13, 17, 19, 229],[3, 5]),
(15146,26,[3, 3, 3, 3, 5, 11, 13, 17, 233],[3, 5]),
(9866,26,[3, 5, 11, 13, 23, 1973],[3, 5]),
(14156,26,[3, 3, 5, 11, 11, 13, 19, 149],[3, 5]),
(10154,14,[3, 5, 11, 13, 71, 677],[3, 5]),
(14444,14,[3, 3, 3, 5, 11, 13, 101, 107],[3, 5]),
(13454,14,[3, 3, 5, 11, 13, 23, 1223],[3, 5]),
(11714,14,[3, 5, 11, 13, 17, 53, 71],[3, 5]),
(16004,14,[3, 5, 11, 13, 97, 1231],[3, 5]),
(10724,14,[3, 5, 5, 11, 13, 10723],[3, 5])])))
(.branch 11
(.branch 13
(.uniform 3 30)
(.branch 17
(.uniform 3 30)
(.explicitRows [(14806,1,[3, 3, 5, 7, 13, 17, 47, 67],[3, 5]),
(9946,1,[3, 3, 5, 7, 7, 7, 13, 17, 29],[3, 5]),
(13924,4,[3, 3, 5, 5, 7, 13, 17, 557],[3, 5]),
(11374,4,[3, 5, 5, 5, 7, 13, 17, 223],[3, 5]),
(12494,14,[3, 5, 7, 7, 13, 17, 31, 31],[3, 5])])))
(.branch 13
(.branch 17
(.branch 19
(.uniform 3 36)
(.explicitRows [(9976,1,[3, 5, 5, 7, 11, 19, 907],[3, 5]),
(16246,1,[3, 3, 5, 7, 11, 19, 19, 211],[3, 5]),
(13166,26,[3, 3, 5, 7, 11, 19, 2633],[3, 5]),
(16094,29,[3, 5, 7, 11, 11, 19, 29, 37],[3, 5, 7]),
(15674,14,[3, 5, 5, 7, 11, 19, 2239],[3, 5]),
(10394,14,[3, 3, 3, 5, 7, 11, 19, 547],[3, 5])]))
(.explicitRows [(15896,26,[3, 5, 7, 11, 17, 17, 757],[3, 5]),
(11474,14,[3, 3, 3, 5, 5, 7, 11, 17, 149],[3, 5])]))
(.explicitRows [(15016,1,[3, 5, 7, 11, 13, 15017],[3, 5]),
(12286,1,[3, 3, 3, 5, 7, 11, 13, 1117],[3, 5]),
(9736,76,[3, 5, 7, 11, 13, 59, 107],[3, 5, 7]),
(11584,4,[3, 3, 3, 3, 5, 7, 11, 13, 331],[3, 5]),
(8854,34,[3, 5, 7, 11, 13, 23, 227],[3, 5, 7]),
(13586,41,[3, 5, 7, 11, 13, 19, 647],[3, 5, 7]),
(10856,41,[3, 5, 7, 11, 13, 47, 167],[3, 5, 7]),
(9164,29,[3, 5, 7, 7, 11, 13, 17, 47],[3, 5, 7]),
(15014,14,[3, 5, 7, 11, 13, 15013],[3, 5])]))))))
(.branch 3
(.branch 5
(.branch 7
(.branch 11
(.uniform 1 36)
(.uniform 2 30))
(.branch 11
(.uniform 2 30)
(.branch 13
(.uniform 2 30)
(.explicitRows [(16017,1,[2, 2, 2, 2, 2, 7, 11, 13, 8009],[2]),
(13287,1,[2, 2, 2, 2, 7, 11, 13, 73, 151],[2]),
(12585,13,[2, 2, 2, 2, 7, 11, 11, 13, 29, 31],[2, 7]),
(10737,13,[2, 2, 2, 2, 2, 7, 11, 13, 59, 61],[2, 7]),
(9855,1,[2, 2, 2, 2, 2, 2, 2, 2, 7, 11, 13, 379],[2]),
(14013,13,[2, 2, 2, 7, 7, 11, 13, 31, 113],[2, 7])]))))
(.branch 7
(.branch 11
(.uniform 2 30)
(.branch 13
(.uniform 2 30)
(.explicitRows [(14301,1,[2, 2, 2, 5, 5, 11, 13, 7151],[2, 5]),
(9021,1,[2, 2, 2, 5, 11, 13, 41, 347],[2, 5]),
(13311,1,[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 11, 11, 11, 13],[2, 5]),
(11571,1,[2, 2, 2, 5, 11, 13, 89, 263],[2, 5]),
(10581,1,[2, 2, 2, 5, 11, 13, 23, 23, 37],[2, 5]),
(14871,1,[2, 2, 2, 2, 5, 11, 13, 13, 1487],[2, 5]),
(10869,9,[2, 2, 2, 5, 11, 13, 19, 1087],[2, 5]),
(15159,9,[2, 2, 2, 2, 5, 11, 13, 53, 379],[2, 5]),
(9879,9,[2, 2, 2, 2, 5, 11, 13, 19, 449],[2, 5]),
(12429,9,[2, 2, 2, 5, 11, 13, 113, 239],[2, 5]),
(15729,9,[2, 2, 2, 2, 2, 5, 11, 11, 13, 983],[2, 5])])))
(.branch 11
(.branch 13
(.uniform 3 30)
(.branch 17
(.uniform 3 30)
(.explicitRows [(15471,1,[2, 2, 2, 2, 2, 5, 7, 13, 17, 967],[2, 5]),
(12921,41,[2, 2, 2, 2, 5, 7, 13, 17, 19, 71],[2, 5, 7])])))
(.branch 13
(.branch 17
(.uniform 3 30)
(.explicitRows [(11901,1,[2, 2, 2, 5, 5, 7, 11, 17, 541],[2, 5]),
(14211,1,[2, 2, 2, 5, 7, 7, 11, 17, 19, 29],[2, 5, 7]),
(9351,1,[2, 2, 2, 2, 5, 5, 7, 11, 17, 167],[2, 5]),
(11661,1,[2, 2, 2, 5, 7, 7, 7, 11, 17, 53],[2, 5]),
(10779,9,[2, 2, 2, 5, 7, 7, 11, 17, 317],[2, 5]),
(13089,9,[2, 2, 2, 2, 2, 2, 5, 7, 11, 17, 409],[2, 5])]))
(.explicitRows [(10011,1,[2, 2, 2, 5, 7, 11, 13, 2503],[2, 5]),
(15861,41,[2, 2, 2, 5, 7, 11, 13, 61, 103],[2, 5, 7]),
(14169,29,[2, 2, 2, 2, 5, 7, 11, 13, 23, 109],[2, 5, 7]),
(11439,29,[2, 2, 2, 2, 2, 5, 7, 11, 13, 19, 43],[2, 5, 7])])))))
(.branch 5
(.branch 7
(.branch 11
(.uniform 2 30)
(.branch 13
(.uniform 2 30)
(.branch 17
(.uniform 2 30)
(.explicitRows [(12715,1,[2, 2, 2, 3, 11, 13, 17, 17, 163],[2, 3]),
(9725,17,[2, 2, 2, 3, 11, 13, 17, 1621],[2, 3]),
(13157,17,[2, 2, 2, 3, 3, 11, 13, 17, 23, 43],[2, 3]),
(11153,17,[2, 2, 2, 2, 2, 3, 11, 13, 13, 17, 41],[2, 3]),
(14585,17,[2, 2, 2, 2, 3, 11, 13, 17, 1823],[2, 3])]))))
(.branch 11
(.uniform 3 30)
(.branch 13
(.branch 17
(.uniform 3 36)
(.explicitRows [(11593,1,[2, 2, 2, 2, 3, 3, 7, 11, 17, 23, 31],[2, 3, 7]),
(9043,13,[2, 2, 2, 3, 7, 11, 17, 19, 137],[2, 3, 7]),
(8975,17,[2, 2, 2, 2, 2, 3, 7, 11, 17, 641],[2, 3]),
(13397,41,[2, 2, 2, 3, 7, 11, 17, 29, 197],[2, 3, 7]),
(15707,17,[2, 2, 2, 3, 7, 11, 17, 7853],[2, 3])]))
(.explicitRows [(12013,1,[2, 2, 2, 3, 7, 11, 13, 6007],[2, 3]),
(10165,1,[2, 2, 2, 3, 7, 11, 11, 13, 17, 23],[2, 3, 7]),
(9283,1,[2, 2, 2, 3, 7, 11, 13, 17, 211],[2, 3, 7]),
(14587,13,[2, 2, 2, 3, 7, 11, 13, 17, 521],[2, 3, 7]),
(11857,13,[2, 2, 2, 2, 2, 3, 7, 7, 11, 11, 13, 19],[2, 3, 7]),
(16015,13,[2, 2, 2, 2, 2, 3, 7, 11, 13, 17, 157],[2, 3, 7]),
(14015,17,[2, 2, 2, 2, 2, 2, 2, 3, 7, 7, 11, 13, 73],[2, 3]),
(12167,17,[2, 2, 2, 2, 3, 3, 7, 11, 13, 13, 79],[2, 3]),
(11285,29,[2, 2, 2, 3, 3, 3, 7, 11, 13, 19, 31],[2, 3, 7]),
(9437,17,[2, 2, 2, 3, 7, 11, 11, 13, 337],[2, 3]),
(15443,17,[2, 2, 2, 3, 3, 3, 7, 11, 13, 1103],[2, 3]),
(10583,41,[2, 2, 2, 2, 3, 3, 3, 7, 7, 11, 13, 37],[2, 3, 7]),
(8735,17,[2, 2, 2, 2, 2, 2, 3, 7, 11, 13, 397],[2, 3])]))))
(.branch 7
(.branch 11
(.uniform 3 30)
(.branch 13
(.uniform 3 30)
(.explicitRows [(12871,1,[2, 2, 2, 2, 3, 3, 5, 11, 13, 1609],[2, 3, 5]),
(11881,1,[2, 2, 2, 2, 3, 3, 3, 5, 11, 13, 457],[2, 3, 5]),
(10141,1,[2, 2, 2, 3, 5, 11, 13, 13, 461],[2, 3, 5]),
(14431,1,[2, 2, 2, 2, 2, 2, 3, 5, 11, 13, 37, 41],[2, 3, 5]),
(9151,1,[2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 11, 13, 61],[2, 3, 5]),
(9439,19,[2, 2, 2, 2, 2, 2, 3, 5, 11, 11, 13, 59],[2, 3, 5]),
(13729,19,[2, 2, 2, 2, 2, 2, 3, 5, 11, 13, 1373],[2, 3, 5]),
(8449,19,[2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 11, 13, 13],[2, 3, 5]),
(10999,19,[2, 2, 2, 2, 3, 3, 5, 5, 5, 11, 13, 47],[2, 3, 5]),
(14299,19,[2, 2, 2, 3, 5, 5, 11, 13, 2383],[2, 3, 5]),
(11441,41,[2, 2, 2, 2, 2, 3, 5, 11, 13, 1907],[2, 3, 5]),
(15731,41,[2, 2, 2, 3, 3, 5, 11, 11, 13, 19, 23],[2, 3, 5]),
(10451,41,[2, 2, 2, 3, 5, 5, 11, 13, 19, 67],[2, 3, 5]),
(8711,41,[2, 2, 2, 2, 3, 3, 5, 11, 11, 13, 67],[2, 3, 5]),
(13001,41,[2, 2, 2, 2, 3, 5, 5, 5, 11, 13, 197],[2, 3, 5]),
(16301,41,[2, 2, 2, 3, 5, 5, 11, 13, 19, 163],[2, 3, 5]),
(12299,29,[2, 2, 2, 3, 5, 5, 11, 13, 41, 43],[2, 3, 5]),
(11309,29,[2, 2, 2, 3, 5, 11, 13, 29, 257],[2, 3, 5]),
(15599,29,[2, 2, 2, 2, 2, 3, 5, 5, 11, 13, 709],[2, 3, 5]),
(9569,29,[2, 2, 2, 2, 2, 2, 3, 5, 11, 13, 23, 29],[2, 3, 5]),
(8579,29,[2, 2, 2, 3, 5, 11, 13, 4289],[2, 3, 5]),
(12869,29,[2, 2, 2, 3, 3, 5, 11, 13, 3217],[2, 3, 5])])))
(.branch 11
(.branch 13
(.branch 17
(.branch 19
(.uniform 3 40)
(.explicitRows [(11971,1,[2, 2, 2, 3, 3, 5, 7, 19, 41, 73],[2, 3, 5]),
(15961,1,[2, 2, 2, 2, 3, 5, 7, 19, 23, 347],[2, 3, 5]),
(15541,1,[2, 2, 2, 3, 5, 7, 19, 37, 409],[2, 3, 5]),
(10261,1,[2, 2, 2, 3, 3, 3, 5, 7, 19, 733],[2, 3, 5]),
(14251,1,[2, 2, 2, 3, 5, 5, 5, 7, 19, 509],[2, 3, 5]),
(9841,1,[2, 2, 2, 2, 2, 3, 5, 7, 19, 37, 41],[2, 3, 5]),
(12769,19,[2, 2, 2, 2, 2, 2, 3, 5, 7, 19, 1277],[2, 3, 5]),
(16339,19,[2, 2, 2, 3, 5, 7, 19, 43, 389],[2, 3, 5]),
(11059,19,[2, 2, 2, 3, 5, 7, 19, 79, 97],[2, 3, 5]),
(10639,19,[2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 19, 197],[2, 3, 5]),
(9311,41,[2, 2, 2, 2, 2, 2, 3, 5, 7, 7, 19, 97],[2, 3, 5]),
(13301,41,[2, 2, 2, 3, 3, 5, 5, 7, 19, 739],[2, 3, 5]),
(12881,41,[2, 2, 2, 2, 2, 3, 5, 7, 19, 23, 113],[2, 3, 5]),
(11591,41,[2, 2, 2, 2, 3, 3, 5, 7, 19, 23, 61],[2, 3, 5]),
(15581,41,[2, 2, 2, 3, 5, 7, 7, 19, 41, 53],[2, 3, 5]),
(11171,41,[2, 2, 2, 3, 5, 7, 7, 19, 1117],[2, 3, 5]),
(15161,41,[2, 2, 2, 2, 3, 5, 7, 19, 19, 379],[2, 3, 5]),
(10109,29,[2, 2, 2, 3, 5, 7, 19, 19, 337],[2, 3, 5]),
(14099,29,[2, 2, 2, 3, 5, 5, 7, 19, 47, 53],[2, 3, 5]),
(13679,29,[2, 2, 2, 2, 2, 3, 3, 5, 7, 19, 977],[2, 3, 5]),
(12389,29,[2, 2, 2, 3, 5, 7, 19, 59, 163],[2, 3, 5]),
(15959,29,[2, 2, 2, 2, 3, 5, 7, 19, 79, 101],[2, 3, 5])]))
(.explicitRows [(14281,1,[2, 2, 2, 2, 3, 5, 7, 17, 37, 193],[2, 3, 5]),
(9451,1,[2, 2, 2, 3, 3, 3, 5, 5, 7, 17, 139],[2, 3, 5]),
(13021,1,[2, 2, 2, 3, 5, 7, 17, 31, 383],[2, 3, 5]),
(11731,1,[2, 2, 2, 3, 5, 7, 17, 23, 419],[2, 3, 5]),
(15301,1,[2, 2, 2, 3, 3, 5, 5, 7, 17, 1093],[2, 3, 5]),
(8569,19,[2, 2, 2, 2, 3, 3, 5, 7, 17, 857],[2, 3, 5]),
(12139,19,[2, 2, 2, 3, 5, 7, 17, 17, 607],[2, 3, 5]),
(10879,19,[2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 7, 17, 37],[2, 3, 5]),
(14449,19,[2, 2, 2, 2, 2, 3, 5, 5, 7, 17, 17, 43],[2, 3, 5]),
(9589,19,[2, 2, 2, 3, 5, 7, 17, 47, 137],[2, 3, 5]),
(13159,19,[2, 2, 2, 2, 3, 3, 5, 7, 17, 43, 47],[2, 3, 5]),
(8329,19,[2, 2, 2, 2, 3, 5, 7, 7, 17, 347],[2, 3, 5]),
(11899,19,[2, 2, 2, 3, 3, 5, 5, 7, 17, 661],[2, 3, 5]),
(9521,41,[2, 2, 2, 2, 2, 3, 3, 5, 7, 17, 23, 23],[2, 3, 5]),
(8261,41,[2, 2, 2, 3, 3, 3, 3, 3, 5, 7, 17, 59],[2, 3, 5]),
(10541,41,[2, 2, 2, 3, 5, 7, 17, 31, 251],[2, 3, 5]),
(14111,41,[2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 7, 17, 83],[2, 3, 5]),
(12851,41,[2, 2, 2, 3, 3, 3, 5, 5, 7, 17, 257],[2, 3, 5]),
(10949,29,[2, 2, 2, 3, 5, 5, 7, 17, 23, 73],[2, 3, 5]),
(9689,29,[2, 2, 2, 2, 3, 5, 7, 17, 19, 173],[2, 3, 5]),
(15539,29,[2, 2, 2, 3, 5, 7, 17, 37, 457],[2, 3, 5]),
(10709,29,[2, 2, 2, 3, 3, 5, 7, 17, 2677],[2, 3, 5])]))
(.explicitRows [(10921,1,[2, 2, 2, 2, 3, 5, 7, 13, 43, 127],[2, 3, 5]),
(13651,1,[2, 2, 2, 3, 5, 5, 7, 13, 3413],[2, 3, 5]),
(16381,1,[2, 2, 2, 3, 3, 5, 7, 13, 8191],[2, 3, 5]),
(10711,1,[2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 103],[2, 3, 5]),
(11311,1,[2, 2, 2, 2, 2, 3, 5, 7, 13, 29, 101],[2, 3, 5]),
(14041,1,[2, 2, 2, 2, 3, 3, 3, 5, 7, 13, 17, 59],[2, 3, 5]),
(8371,1,[2, 2, 2, 3, 3, 3, 5, 7, 13, 23, 31],[2, 3, 5]),
(11101,1,[2, 2, 2, 3, 5, 5, 7, 13, 37, 61],[2, 3, 5]),
(13831,1,[2, 2, 2, 2, 3, 5, 7, 13, 19, 461],[2, 3, 5]),
(9829,19,[2, 2, 2, 3, 3, 3, 5, 7, 13, 983],[2, 3, 5]),
(12559,19,[2, 2, 2, 2, 2, 3, 5, 7, 13, 23, 157],[2, 3, 5]),
(9619,19,[2, 2, 2, 3, 5, 7, 13, 37, 229],[2, 3, 5]),
(12349,19,[2, 2, 2, 3, 3, 5, 5, 7, 7, 7, 13, 19],[2, 3, 5]),
(15079,19,[2, 2, 2, 2, 3, 5, 7, 13, 29, 359],[2, 3, 5]),
(10219,19,[2, 2, 2, 3, 5, 7, 13, 73, 131],[2, 3, 5]),
(12949,19,[2, 2, 2, 3, 5, 5, 7, 13, 37, 83],[2, 3, 5]),
(15679,19,[2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 7, 13, 67],[2, 3, 5]),
(15469,19,[2, 2, 2, 3, 5, 7, 13, 17, 1289],[2, 3, 5]),
(9101,41,[2, 2, 2, 3, 5, 5, 7, 13, 37, 41],[2, 3, 5]),
(11831,41,[2, 2, 2, 2, 3, 5, 7, 13, 13, 17, 29],[2, 3, 5]),
(14561,41,[2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 809],[2, 3, 5]),
(8891,41,[2, 2, 2, 3, 3, 5, 7, 13, 19, 127],[2, 3, 5]),
(11621,41,[2, 2, 2, 3, 5, 7, 13, 83, 149],[2, 3, 5]),
(14351,41,[2, 2, 2, 2, 2, 3, 5, 5, 7, 13, 23, 41],[2, 3, 5]),
(9491,41,[2, 2, 2, 3, 5, 7, 13, 73, 113],[2, 3, 5]),
(12221,41,[2, 2, 2, 3, 3, 5, 7, 13, 47, 97],[2, 3, 5]),
(14951,41,[2, 2, 2, 2, 3, 5, 5, 7, 13, 23, 89],[2, 3, 5]),
(9281,41,[2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 13, 17, 29],[2, 3, 5]),
(10739,29,[2, 2, 2, 3, 5, 7, 13, 59, 179],[2, 3, 5]),
(13469,29,[2, 2, 2, 3, 5, 7, 13, 37, 449],[2, 3, 5]),
(16199,29,[2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 7, 13, 89],[2, 3, 5]),
(10529,29,[2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 7, 13, 47],[2, 3, 5]),
(13259,29,[2, 2, 2, 3, 5, 7, 13, 17, 947],[2, 3, 5]),
(15989,29,[2, 2, 2, 3, 5, 7, 13, 41, 571],[2, 3, 5]),
(8399,209,[2, 2, 2, 2, 2, 3, 5, 5, 7, 13, 17, 19],[2, 3, 5, 7]),
(11129,29,[2, 2, 2, 2, 3, 5, 7, 13, 53, 107],[2, 3, 5]),
(10919,29,[2, 2, 2, 2, 3, 5, 7, 13, 53, 103],[2, 3, 5]),
(13649,29,[2, 2, 2, 2, 2, 3, 5, 5, 7, 13, 853],[2, 3, 5]),
(16379,29,[2, 2, 2, 3, 3, 5, 7, 13, 19, 431],[2, 3, 5])]))
(.explicitRows [(9241,1,[2, 2, 2, 2, 3, 5, 7, 11, 4621],[2, 3, 5]),
(11551,1,[2, 2, 2, 2, 2, 2, 3, 5, 5, 7, 11, 19, 19],[2, 3, 5]),
(13861,1,[2, 2, 2, 3, 3, 5, 7, 11, 29, 239],[2, 3, 5]),
(16171,1,[2, 2, 2, 3, 5, 7, 7, 11, 13, 311],[2, 3, 5]),
(8821,1,[2, 2, 2, 3, 3, 5, 7, 7, 11, 401],[2, 3, 5]),
(11131,1,[2, 2, 2, 3, 5, 7, 11, 11, 23, 53],[2, 3, 5]),
(13441,1,[2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 11, 13, 47],[2, 3, 5, 7]),
(15751,1,[2, 2, 2, 2, 3, 3, 5, 5, 5, 7, 11, 179],[2, 3, 5]),
(8581,1,[2, 2, 2, 3, 5, 7, 11, 13, 613],[2, 3, 5]),
(10891,1,[2, 2, 2, 3, 3, 5, 7, 11, 11, 389],[2, 3, 5]),
(13201,1,[2, 2, 2, 2, 2, 3, 5, 5, 7, 11, 23, 41],[2, 3, 5]),
(15511,1,[2, 2, 2, 2, 3, 5, 7, 11, 47, 277],[2, 3, 5]),
(10471,1,[2, 2, 2, 2, 3, 5, 7, 11, 17, 349],[2, 3, 5]),
(12781,1,[2, 2, 2, 3, 3, 5, 7, 11, 71, 83],[2, 3, 5]),
(15091,1,[2, 2, 2, 3, 5, 7, 7, 7, 11, 503],[2, 3, 5]),
(8779,19,[2, 2, 2, 3, 5, 7, 11, 19, 439],[2, 3, 5]),
(11089,19,[2, 2, 2, 2, 2, 3, 3, 5, 7, 11, 1109],[2, 3, 5]),
(13399,19,[2, 2, 2, 2, 3, 5, 5, 7, 11, 29, 67],[2, 3, 5]),
(15709,19,[2, 2, 2, 3, 5, 7, 11, 17, 1571],[2, 3, 5]),
(8359,19,[2, 2, 2, 2, 3, 5, 7, 11, 19, 199],[2, 3, 5]),
(10669,19,[2, 2, 2, 3, 5, 7, 11, 97, 127],[2, 3, 5]),
(12979,19,[2, 2, 2, 3, 3, 5, 7, 11, 59, 103],[2, 3, 5]),
(15289,19,[2, 2, 2, 2, 3, 5, 7, 7, 11, 13, 139],[2, 3, 5]),
(10429,19,[2, 2, 2, 3, 5, 7, 11, 79, 149],[2, 3, 5]),
(12739,19,[2, 2, 2, 3, 5, 7, 7, 11, 13, 193],[2, 3, 5]),
(15049,19,[2, 2, 2, 2, 3, 3, 5, 5, 7, 11, 19, 43],[2, 3, 5]),
(10009,19,[2, 2, 2, 2, 3, 3, 5, 7, 11, 13, 139],[2, 3, 5]),
(12319,19,[2, 2, 2, 2, 2, 2, 3, 5, 7, 11, 2053],[2, 3, 5]),
(14629,139,[2, 2, 2, 3, 5, 7, 11, 19, 23, 53],[2, 3, 5, 7]),
(8471,41,[2, 2, 2, 2, 3, 5, 7, 11, 11, 353],[2, 3, 5]),
(10781,41,[2, 2, 2, 3, 3, 5, 7, 7, 11, 599],[2, 3, 5]),
(13091,41,[2, 2, 2, 3, 5, 7, 11, 17, 1091],[2, 3, 5]),
(15401,41,[2, 2, 2, 2, 3, 5, 5, 7, 11, 17, 151],[2, 3, 5]),
(10361,41,[2, 2, 2, 2, 3, 5, 7, 11, 37, 157],[2, 3, 5]),
(12671,41,[2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 11, 181],[2, 3, 5]),
(14981,41,[2, 2, 2, 3, 5, 7, 11, 107, 227],[2, 3, 5]),
(10121,41,[2, 2, 2, 2, 3, 5, 7, 11, 23, 241],[2, 3, 5]),
(12431,41,[2, 2, 2, 2, 2, 3, 5, 7, 11, 37, 113],[2, 3, 5]),
(14741,41,[2, 2, 2, 3, 3, 3, 3, 5, 7, 11, 13, 67],[2, 3, 5, 7]),
(9701,41,[2, 2, 2, 3, 3, 5, 5, 7, 7, 11, 97],[2, 3, 5]),
(12011,41,[2, 2, 2, 3, 5, 7, 11, 13, 1201],[2, 3, 5]),
(14321,41,[2, 2, 2, 2, 2, 3, 5, 7, 11, 31, 179],[2, 3, 5]),
(10319,29,[2, 2, 2, 2, 2, 3, 5, 7, 11, 43, 67],[2, 3, 5]),
(12629,29,[2, 2, 2, 3, 5, 7, 11, 41, 421],[2, 3, 5]),
(14939,29,[2, 2, 2, 3, 3, 5, 7, 11, 83, 97],[2, 3, 5]),
(9899,29,[2, 2, 2, 3, 3, 5, 5, 7, 7, 11, 101],[2, 3, 5]),
(12209,29,[2, 2, 2, 2, 2, 3, 5, 7, 11, 37, 109],[2, 3, 5]),
(14519,29,[2, 2, 2, 2, 3, 5, 7, 11, 11, 17, 61],[2, 3, 5]),
(9659,29,[2, 2, 2, 3, 5, 7, 11, 23, 439],[2, 3, 5]),
(11969,209,[2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 11, 17, 19],[2, 3, 5, 7]),
(14279,29,[2, 2, 2, 2, 3, 5, 7, 11, 11, 17, 59],[2, 3, 5]),
(9239,29,[2, 2, 2, 2, 3, 5, 7, 11, 31, 149],[2, 3, 5]),
(11549,29,[2, 2, 2, 3, 5, 5, 7, 11, 2887],[2, 3, 5]),
(13859,209,[2, 2, 2, 3, 3, 5, 7, 11, 13, 13, 41],[2, 3, 5, 7]),
(16169,29,[2, 2, 2, 2, 3, 5, 7, 7, 11, 43, 47],[2, 3, 5])]))))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem pass13 : coveragePass table seeds 8192 16383 tree13 startState = true := by decide

private def tree14 : CoverageTree :=
(.branch 2
(.branch 3
(.branch 5
(.branch 7
(.branch 11
(.uniform 0 36)
(.uniform 1 36))
(.branch 11
(.uniform 1 36)
(.uniform 2 30)))
(.branch 7
(.branch 11
(.uniform 1 36)
(.uniform 2 30))
(.branch 11
(.uniform 2 30)
(.branch 13
(.uniform 2 30)
(.explicitRows [(25026,1,[5, 5, 7, 11, 13, 29, 863],[5, 7]),
(22296,1,[5, 7, 7, 7, 11, 13, 2027],[5]),
(19746,6,[5, 7, 7, 11, 13, 31, 359],[5, 7]),
(30876,6,[5, 5, 5, 7, 11, 13, 19, 401],[5, 7]),
(17016,6,[5, 7, 11, 13, 17, 41, 83],[5, 7]),
(29184,4,[5, 7, 11, 13, 379, 449],[5]),
(26454,29,[5, 7, 11, 13, 37, 3779],[5, 7]),
(21594,4,[5, 7, 11, 13, 151, 617],[5]),
(18864,4,[5, 7, 7, 7, 11, 13, 1451],[5])])))))
(.branch 5
(.branch 7
(.branch 11
(.uniform 1 36)
(.uniform 2 30))
(.branch 11
(.uniform 2 30)
(.branch 13
(.uniform 2 30)
(.branch 17
(.uniform 2 30)
(.explicitRows [(17018,8,[3, 3, 7, 11, 13, 17, 31, 61],[3, 7]),
(27182,8,[3, 7, 11, 13, 17, 41, 353],[3, 7]),
(26300,8,[3, 7, 11, 13, 17, 17, 797],[3, 7]),
(23750,20,[3, 3, 7, 11, 13, 17, 29, 127],[3, 7])])))))
(.branch 7
(.branch 11
(.uniform 2 30)
(.branch 13
(.uniform 2 30)
(.branch 17
(.branch 19
(.uniform 2 36)
(.explicitRows [(24454,4,[3, 3, 5, 11, 13, 19, 67, 73],[3, 5]),
(23464,4,[3, 3, 3, 5, 11, 13, 19, 19, 79],[3, 5]),
(19436,26,[3, 5, 11, 13, 13, 19, 23, 31],[3, 5])]))
(.explicitRows [(16576,1,[3, 5, 5, 11, 11, 13, 17, 137],[3, 5]),
(32044,4,[3, 5, 11, 13, 17, 29, 971],[3, 5])]))))
(.branch 11
(.branch 13
(.uniform 3 36)
(.branch 17
(.uniform 3 36)
(.explicitRows [(23206,1,[3, 5, 7, 13, 17, 23, 1009],[3, 5]),
(20656,1,[3, 3, 3, 3, 3, 5, 7, 13, 17, 227],[3, 5]),
(24634,4,[3, 3, 5, 7, 13, 17, 23, 379],[3, 5]),
(27964,4,[3, 3, 5, 7, 13, 17, 47, 239],[3, 5]),
(21776,26,[3, 5, 5, 7, 13, 17, 61, 67],[3, 5]),
(32486,26,[3, 5, 7, 7, 13, 17, 73, 89],[3, 5]),
(25754,14,[3, 5, 7, 13, 17, 101, 283],[3, 5]),
(23204,14,[3, 5, 7, 13, 17, 23203],[3, 5])])))
(.branch 13
(.branch 17
(.uniform 3 36)
(.explicitRows [(19636,1,[3, 5, 7, 11, 17, 73, 269],[3, 5]),
(21946,1,[3, 5, 7, 11, 17, 19, 1291],[3, 5, 7]),
(27796,76,[3, 5, 7, 11, 17, 19, 19, 109],[3, 5, 7]),
(30106,76,[3, 3, 3, 5, 7, 11, 17, 23, 223],[3, 5, 7]),
(21064,4,[3, 5, 7, 11, 17, 59, 383],[3, 5]),
(23374,4,[3, 3, 5, 5, 5, 7, 7, 11, 17, 53],[3, 5]),
(18514,34,[3, 3, 5, 7, 11, 11, 17, 23, 23],[3, 5, 7]),
(20824,4,[3, 5, 5, 7, 7, 11, 17, 631],[3, 5]),
(32726,26,[3, 5, 5, 7, 11, 17, 10909],[3, 5]),
(20756,26,[3, 5, 7, 11, 17, 37, 593],[3, 5]),
(18206,26,[3, 3, 5, 7, 11, 17, 17, 331],[3, 5]),
(17324,14,[3, 3, 5, 5, 7, 11, 17, 1019],[3, 5]),
(19634,14,[3, 5, 7, 11, 17, 29, 677],[3, 5])]))
(.explicitRows [(31186,1,[3, 3, 3, 3, 5, 7, 11, 13, 2399],[3, 5]),
(28456,1,[3, 5, 7, 11, 13, 199, 271],[3, 5]),
(23596,1,[3, 5, 7, 11, 11, 13, 3371],[3, 5]),
(20866,1,[3, 5, 7, 11, 13, 107, 271],[3, 5]),
(19174,64,[3, 5, 5, 7, 11, 13, 59, 83],[3, 5, 7]),
(30304,64,[3, 3, 5, 7, 11, 13, 19, 29, 37],[3, 5, 7]),
(16444,64,[3, 3, 3, 3, 5, 7, 11, 13, 23, 29],[3, 5, 7]),
(27754,34,[3, 5, 7, 11, 13, 29, 29, 61],[3, 5, 7]),
(25024,34,[3, 5, 5, 7, 11, 13, 19, 439],[3, 5, 7]),
(21176,26,[3, 3, 5, 5, 7, 11, 11, 13, 181],[3, 5]),
(32306,71,[3, 5, 7, 11, 11, 13, 71, 89],[3, 5, 7]),
(18446,71,[3, 5, 7, 11, 13, 17, 31, 43],[3, 5, 7]),
(29756,26,[3, 5, 7, 11, 13, 109, 541],[3, 5]),
(27026,41,[3, 3, 3, 5, 5, 7, 11, 13, 23, 47],[3, 5, 7]),
(23024,29,[3, 5, 5, 7, 11, 13, 23, 307],[3, 5, 7]),
(20294,29,[3, 3, 5, 7, 11, 13, 41, 223],[3, 5, 7]),
(31604,104,[3, 5, 7, 7, 11, 13, 13, 17, 43],[3, 5, 7]),
(17744,14,[3, 5, 7, 11, 13, 13, 1613],[3, 5]),
(28874,14,[3, 5, 5, 5, 7, 11, 13, 2221],[3, 5])]))))))
(.branch 3
(.branch 5
(.branch 7
(.branch 11
(.uniform 1 36)
(.uniform 2 30))
(.branch 11
(.uniform 2 30)
(.branch 13
(.uniform 2 36)
(.branch 17
(.branch 19
(.uniform 2 36)
(.explicitRows [(32187,1,[2, 2, 2, 7, 11, 11, 13, 19, 619],[2, 7])]))
(.explicitRows [])))))
(.branch 7
(.branch 11
(.uniform 2 36)
(.branch 13
(.uniform 2 36)
(.branch 17
(.uniform 3 36)
(.explicitRows [(22881,1,[2, 2, 2, 2, 2, 2, 5, 11, 13, 17, 673],[2, 5]),
(28731,1,[2, 2, 2, 5, 11, 13, 13, 17, 653],[2, 5]),
(19449,9,[2, 2, 2, 2, 5, 5, 11, 13, 17, 389],[2, 5]),
(24309,9,[2, 2, 2, 5, 11, 13, 17, 59, 103],[2, 5])]))))
(.branch 11
(.uniform 3 30)
(.branch 13
(.uniform 3 30)
(.explicitRows [(26181,1,[2, 2, 2, 5, 7, 11, 13, 17, 19, 53],[2, 5, 7]),
(23451,1,[2, 2, 2, 5, 5, 7, 11, 13, 41, 67],[2, 5, 7]),
(18591,1,[2, 2, 2, 2, 2, 2, 5, 7, 11, 13, 13, 83],[2, 5]),
(32031,1,[2, 2, 2, 2, 2, 2, 5, 7, 11, 13, 3203],[2, 5]),
(28029,9,[2, 2, 2, 5, 7, 7, 11, 13, 2803],[2, 5]),
(25299,29,[2, 2, 2, 5, 5, 7, 11, 13, 23, 139],[2, 5, 7]),
(22749,69,[2, 2, 2, 5, 5, 5, 7, 11, 11, 13, 47],[2, 5, 7]),
(20019,9,[2, 2, 2, 5, 7, 11, 13, 10009],[2, 5])])))))
(.branch 5
(.branch 7
(.branch 11
(.uniform 2 36)
(.uniform 3 30))
(.branch 11
(.uniform 3 30)
(.branch 13
(.uniform 3 30)
(.explicitRows [(24025,1,[2, 2, 2, 2, 3, 7, 11, 13, 41, 293],[2, 3, 7]),
(22177,1,[2, 2, 2, 2, 2, 2, 3, 3, 7, 11, 13, 853],[2, 3]),
(28183,1,[2, 2, 2, 2, 3, 7, 11, 13, 61, 271],[2, 3]),
(21295,1,[2, 2, 2, 2, 2, 3, 3, 7, 11, 11, 11, 13, 13],[2, 3]),
(19447,1,[2, 2, 2, 2, 3, 7, 11, 13, 17, 463],[2, 3, 7]),
(25453,1,[2, 2, 2, 3, 3, 7, 11, 13, 89, 101],[2, 3]),
(20593,1,[2, 2, 2, 2, 2, 3, 3, 7, 11, 13, 1471],[2, 3]),
(32605,13,[2, 2, 2, 3, 7, 11, 13, 17, 19, 137],[2, 3, 7]),
(18745,13,[2, 2, 2, 2, 3, 7, 11, 13, 71, 103],[2, 3, 7]),
(30757,1,[2, 2, 2, 3, 7, 11, 13, 13, 13, 233],[2, 3]),
(17863,13,[2, 2, 2, 2, 3, 7, 11, 13, 29, 229],[2, 3, 7]),
(29875,1,[2, 2, 2, 3, 7, 11, 13, 97, 383],[2, 3]),
(28027,1,[2, 2, 2, 3, 3, 3, 3, 7, 7, 11, 13, 173],[2, 3]),
(26027,17,[2, 2, 2, 3, 3, 3, 7, 11, 13, 13, 241],[2, 3]),
(32033,29,[2, 2, 2, 2, 2, 2, 3, 7, 11, 13, 19, 281],[2, 3, 7]),
(18173,29,[2, 2, 2, 3, 7, 11, 13, 59, 233],[2, 3, 7]),
(30185,29,[2, 2, 2, 2, 3, 3, 3, 7, 7, 7, 11, 13, 43],[2, 3, 7]),
(23297,17,[2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 11, 13, 353],[2, 3]),
(29303,29,[2, 2, 2, 2, 3, 3, 7, 7, 11, 13, 23, 37],[2, 3, 7]),
(27455,29,[2, 2, 2, 2, 2, 2, 2, 3, 7, 11, 13, 37, 53],[2, 3, 7]),
(22595,17,[2, 2, 2, 3, 7, 11, 13, 79, 269],[2, 3]),
(20747,41,[2, 2, 2, 3, 7, 11, 13, 19, 23, 41],[2, 3, 7]),
(26753,41,[2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 7, 7, 11, 13, 19],[2, 3, 7]),
(19865,41,[2, 2, 2, 2, 3, 7, 11, 13, 43, 191],[2, 3, 7]),
(31877,41,[2, 2, 2, 3, 3, 7, 11, 13, 23, 613],[2, 3, 7]),
(18017,17,[2, 2, 2, 2, 2, 2, 3, 3, 7, 11, 13, 563],[2, 3]),
(24023,17,[2, 2, 2, 2, 3, 7, 11, 13, 12011],[2, 3])]))))
(.branch 7
(.branch 11
(.uniform 3 30)
(.branch 13
(.uniform 3 30)
(.explicitRows [(17161,1,[2, 2, 2, 2, 3, 5, 11, 13, 8581],[2, 3, 5]),
(21451,1,[2, 2, 2, 3, 5, 5, 11, 13, 31, 173],[2, 3, 5]),
(25741,1,[2, 2, 2, 3, 3, 5, 11, 13, 61, 211],[2, 3, 5]),
(20461,1,[2, 2, 2, 3, 5, 11, 13, 31, 787],[2, 3, 5]),
(29041,1,[2, 2, 2, 2, 2, 3, 5, 11, 11, 13, 1117],[2, 3, 5]),
(18721,1,[2, 2, 2, 2, 2, 2, 3, 3, 5, 11, 13, 23, 37],[2, 3, 5]),
(23011,1,[2, 2, 2, 3, 5, 11, 13, 59, 523],[2, 3, 5]),
(31591,1,[2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 11, 13, 359],[2, 3, 5]),
(17731,1,[2, 2, 2, 3, 3, 5, 11, 13, 31, 197],[2, 3, 5]),
(26311,1,[2, 2, 2, 2, 3, 5, 11, 13, 23, 877],[2, 3, 5]),
(30601,1,[2, 2, 2, 2, 3, 3, 5, 5, 11, 13, 17, 107],[2, 3, 5]),
(22309,19,[2, 2, 2, 3, 5, 11, 13, 13, 23, 97],[2, 3, 5]),
(30889,19,[2, 2, 2, 2, 3, 3, 3, 5, 11, 13, 3089],[2, 3, 5]),
(17029,19,[2, 2, 2, 3, 3, 5, 11, 13, 43, 131],[2, 3, 5]),
(21319,19,[2, 2, 2, 2, 3, 5, 11, 13, 17, 19, 41],[2, 3, 5]),
(25609,19,[2, 2, 2, 2, 3, 5, 11, 13, 97, 197],[2, 3, 5]),
(29899,19,[2, 2, 2, 3, 3, 5, 5, 11, 13, 23, 151],[2, 3, 5]),
(19579,19,[2, 2, 2, 3, 5, 11, 13, 89, 251],[2, 3, 5]),
(28159,19,[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 13, 19, 19],[2, 3, 5]),
(32449,19,[2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 11, 13, 13, 59],[2, 3, 5]),
(18589,19,[2, 2, 2, 3, 5, 11, 13, 13, 1549],[2, 3, 5]),
(22879,19,[2, 2, 2, 2, 2, 2, 3, 3, 5, 11, 13, 31, 41],[2, 3, 5]),
(27169,19,[2, 2, 2, 2, 2, 2, 3, 5, 11, 13, 19, 283],[2, 3, 5]),
(24311,41,[2, 2, 2, 2, 3, 5, 11, 13, 17, 1013],[2, 3, 5]),
(19031,41,[2, 2, 2, 2, 3, 5, 11, 13, 61, 173],[2, 3, 5]),
(23321,41,[2, 2, 2, 2, 3, 5, 11, 13, 13, 23, 53],[2, 3, 5]),
(27611,41,[2, 2, 2, 3, 3, 5, 11, 13, 59, 251],[2, 3, 5]),
(31901,41,[2, 2, 2, 3, 5, 5, 11, 13, 29, 409],[2, 3, 5]),
(21581,41,[2, 2, 2, 3, 3, 5, 11, 13, 83, 109],[2, 3, 5]),
(30161,41,[2, 2, 2, 2, 2, 3, 5, 11, 13, 29, 457],[2, 3, 5]),
(20591,41,[2, 2, 2, 2, 2, 3, 3, 5, 11, 13, 29, 71],[2, 3, 5]),
(24881,41,[2, 2, 2, 2, 2, 3, 5, 11, 13, 29, 311],[2, 3, 5]),
(29171,41,[2, 2, 2, 3, 5, 11, 13, 17, 2917],[2, 3, 5]),
(20879,29,[2, 2, 2, 2, 2, 3, 3, 5, 11, 13, 29, 73],[2, 3, 5]),
(25169,29,[2, 2, 2, 2, 2, 3, 5, 11, 11, 13, 839],[2, 3, 5]),
(29459,29,[2, 2, 2, 3, 5, 11, 13, 103, 491],[2, 3, 5]),
(19889,29,[2, 2, 2, 2, 2, 3, 3, 5, 11, 13, 17, 113],[2, 3, 5]),
(28469,29,[2, 2, 2, 3, 5, 11, 13, 73, 647],[2, 3, 5]),
(18149,29,[2, 2, 2, 3, 5, 5, 11, 11, 13, 349],[2, 3, 5]),
(22439,29,[2, 2, 2, 2, 3, 5, 11, 13, 17, 863],[2, 3, 5]),
(26729,29,[2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 11, 13, 257],[2, 3, 5]),
(31019,29,[2, 2, 2, 3, 5, 11, 13, 47, 1193],[2, 3, 5]),
(17159,29,[2, 2, 2, 2, 3, 5, 11, 13, 23, 373],[2, 3, 5]),
(25739,29,[2, 2, 2, 3, 3, 5, 11, 13, 17, 757],[2, 3, 5])])))
(.branch 11
(.branch 13
(.uniform 4 30)
(.branch 17
(.branch 19
(.uniform 4 36)
(.explicitRows [(22231,1,[2, 2, 2, 2, 3, 3, 5, 7, 13, 19, 397],[2, 3, 5]),
(30211,1,[2, 2, 2, 3, 5, 7, 13, 19, 53, 83],[2, 3, 5]),
(20749,19,[2, 2, 2, 3, 5, 5, 5, 7, 13, 19, 83],[2, 3, 5]),
(25271,41,[2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 7, 13, 19, 19],[2, 3, 5]),
(23141,41,[2, 2, 2, 3, 5, 7, 13, 19, 29, 89],[2, 3, 5]),
(31121,41,[2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 19, 389],[2, 3, 5]),
(29639,29,[2, 2, 2, 2, 3, 5, 7, 13, 19, 29, 73],[2, 3, 5])]))
(.explicitRows [(28729,169,[2, 2, 2, 2, 3, 3, 3, 5, 7, 13, 13, 17, 19],[2, 3, 5, 7]),
(30941,41,[2, 2, 2, 3, 3, 3, 3, 5, 7, 13, 17, 191],[2, 3, 5]),
(22541,41,[2, 2, 2, 3, 5, 7, 7, 13, 17, 17, 23],[2, 3, 5]),
(17681,41,[2, 2, 2, 2, 2, 3, 5, 7, 13, 17, 421],[2, 3, 5]),
(28391,41,[2, 2, 2, 2, 3, 5, 7, 13, 13, 17, 167],[2, 3, 5]),
(21659,29,[2, 2, 2, 3, 5, 7, 7, 13, 17, 19, 19],[2, 3, 5, 7]),
(32369,29,[2, 2, 2, 2, 2, 3, 5, 7, 13, 17, 17, 83],[2, 3, 5]),
(19109,29,[2, 2, 2, 3, 5, 7, 7, 13, 17, 281],[2, 3, 5])])))
(.branch 13
(.branch 17
(.branch 19
(.uniform 4 36)
(.explicitRows [(31921,1,[2, 2, 2, 2, 2, 3, 5, 7, 11, 19, 1451],[2, 3, 5]),
(17821,1,[2, 2, 2, 3, 3, 3, 3, 5, 7, 11, 19, 67],[2, 3, 5]),
(20329,19,[2, 2, 2, 2, 3, 5, 7, 11, 11, 19, 107],[2, 3, 5]),
(29261,41,[2, 2, 2, 3, 5, 7, 11, 19, 4877],[2, 3, 5]),
(28841,71,[2, 2, 2, 2, 3, 5, 7, 11, 19, 23, 103],[2, 3, 5, 7]),
(26069,29,[2, 2, 2, 3, 5, 7, 7, 7, 11, 19, 79],[2, 3, 5]),
(32339,209,[2, 2, 2, 3, 5, 7, 7, 11, 19, 23, 37],[2, 3, 5, 7])]))
(.explicitRows [(24991,1,[2, 2, 2, 2, 2, 2, 3, 5, 7, 7, 11, 17, 71],[2, 3, 5]),
(22441,1,[2, 2, 2, 2, 3, 5, 7, 7, 11, 17, 229],[2, 3, 5]),
(26179,19,[2, 2, 2, 3, 5, 7, 11, 17, 4363],[2, 3, 5]),
(21251,41,[2, 2, 2, 3, 5, 5, 5, 5, 7, 11, 17, 23],[2, 3, 5, 7]),
(23561,41,[2, 2, 2, 2, 3, 3, 5, 7, 11, 17, 19, 31],[2, 3, 5, 7]),
(28799,29,[2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 7, 11, 11, 17],[2, 3, 5]),
(31109,29,[2, 2, 2, 3, 5, 7, 11, 17, 61, 101],[2, 3, 5]),
(16829,29,[2, 2, 2, 3, 3, 5, 7, 11, 17, 601],[2, 3, 5])]))
(.explicitRows [(30031,1,[2, 2, 2, 2, 2, 3, 5, 7, 11, 13, 1877],[2, 3, 5]),
(27301,1,[2, 2, 2, 3, 5, 5, 7, 11, 13, 17, 73],[2, 3, 5, 7]),
(24751,181,[2, 2, 2, 2, 2, 3, 3, 5, 5, 5, 7, 11, 13, 17],[2, 3, 5, 7]),
(22021,1,[2, 2, 2, 3, 5, 7, 11, 11, 13, 367],[2, 3, 5]),
(18019,169,[2, 2, 2, 3, 3, 5, 7, 11, 13, 17, 53],[2, 3, 5, 7]),
(31459,19,[2, 2, 2, 3, 5, 7, 7, 11, 11, 13, 107],[2, 3, 5]),
(26599,139,[2, 2, 2, 2, 3, 5, 5, 7, 11, 13, 19, 31],[2, 3, 5, 7]),
(23869,139,[2, 2, 2, 3, 3, 3, 5, 7, 11, 13, 17, 31],[2, 3, 5, 7]),
(20021,71,[2, 2, 2, 3, 5, 7, 11, 13, 47, 71],[2, 3, 5, 7]),
(17291,71,[2, 2, 2, 3, 5, 7, 11, 13, 19, 131],[2, 3, 5, 7]),
(28601,41,[2, 2, 2, 2, 3, 3, 5, 5, 7, 11, 13, 227],[2, 3, 5]),
(25871,41,[2, 2, 2, 2, 2, 3, 5, 7, 7, 11, 13, 199],[2, 3, 5]),
(24179,29,[2, 2, 2, 3, 5, 7, 11, 13, 31, 157],[2, 3, 5, 7]),
(21449,29,[2, 2, 2, 2, 3, 5, 5, 7, 11, 13, 383],[2, 3, 5]),
(16589,209,[2, 2, 2, 3, 5, 7, 11, 13, 29, 79],[2, 3, 5, 7]),
(32759,29,[2, 2, 2, 2, 3, 3, 5, 7, 11, 13, 1489],[2, 3, 5]),
(30029,29,[2, 2, 2, 3, 5, 7, 11, 13, 7507],[2, 3, 5])])))))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem pass14 : coveragePass table seeds 16384 32767 tree14 startState = true := by decide

private def tree15 : CoverageTree :=
(.branch 2
(.branch 3
(.branch 5
(.branch 7
(.branch 11
(.uniform 0 40)
(.uniform 1 36))
(.branch 11
(.uniform 1 36)
(.uniform 2 30)))
(.branch 7
(.branch 11
(.uniform 1 36)
(.uniform 2 30))
(.branch 11
(.uniform 2 36)
(.branch 13
(.uniform 2 36)
(.branch 17
(.branch 19
(.uniform 2 40)
(.explicitRows [(51624,34,[5, 5, 5, 7, 11, 13, 19, 19, 59],[5, 7])]))
(.explicitRows []))))))
(.branch 5
(.branch 7
(.branch 11
(.uniform 1 36)
(.uniform 2 36))
(.branch 11
(.uniform 2 36)
(.branch 13
(.uniform 2 36)
(.branch 17
(.uniform 3 36)
(.explicitRows [(51052,1,[3, 7, 11, 13, 17, 19, 2687],[3, 7]),
(43198,1,[3, 7, 11, 11, 13, 17, 3323],[3, 7]),
(52480,1,[3, 3, 7, 7, 7, 11, 13, 17, 367],[3, 7]),
(44318,8,[3, 7, 11, 13, 17, 79, 487],[3, 7]),
(49622,20,[3, 7, 11, 13, 17, 139, 347],[3, 7]),
(41768,20,[3, 3, 3, 7, 11, 13, 17, 3797],[3, 7]),
(33032,20,[3, 7, 11, 11, 13, 17, 29, 67],[3, 7]),
(51050,20,[3, 7, 11, 13, 17, 71, 719],[3, 7])])))))
(.branch 7
(.branch 11
(.uniform 2 36)
(.uniform 3 30))
(.branch 11
(.uniform 3 30)
(.branch 13
(.uniform 3 30)
(.branch 17
(.uniform 3 30)
(.explicitRows [(61216,1,[3, 5, 7, 11, 13, 17, 53, 277],[3, 5, 7]),
(60334,64,[3, 5, 7, 11, 13, 13, 17, 1097],[3, 5, 7]),
(57784,34,[3, 5, 7, 11, 13, 17, 103, 127],[3, 5, 7]),
(35036,71,[3, 3, 5, 7, 7, 11, 13, 17, 229],[3, 5, 7]),
(40886,41,[3, 3, 5, 7, 11, 13, 17, 37, 59],[3, 5, 7]),
(36464,29,[3, 5, 7, 11, 13, 17, 5209],[3, 5, 7]),
(58904,104,[3, 3, 5, 7, 11, 13, 17, 23, 197],[3, 5, 7])])))))))
(.branch 3
(.branch 5
(.branch 7
(.branch 11
(.uniform 1 36)
(.uniform 2 36))
(.branch 11
(.uniform 2 36)
(.uniform 3 30)))
(.branch 7
(.branch 11
(.uniform 2 36)
(.uniform 3 30))
(.branch 11
(.uniform 3 30)
(.branch 13
(.uniform 3 30)
(.explicitRows [(40041,1,[2, 2, 2, 2, 5, 7, 11, 13, 20021],[2, 5]),
(56211,1,[2, 2, 2, 5, 7, 11, 13, 23, 47, 73],[2, 5, 7]),
(37311,1,[2, 2, 2, 2, 2, 2, 2, 5, 7, 11, 13, 41, 53],[2, 5, 7]),
(53481,1,[2, 2, 2, 2, 5, 7, 11, 11, 13, 17, 191],[2, 5, 7]),
(48621,41,[2, 2, 2, 5, 7, 11, 13, 17, 23, 151],[2, 5, 7]),
(34761,1,[2, 2, 2, 2, 5, 7, 11, 13, 79, 191],[2, 5]),
(64791,41,[2, 2, 2, 2, 5, 7, 11, 13, 19, 31, 89],[2, 5, 7]),
(45891,1,[2, 2, 2, 5, 7, 11, 13, 149, 353],[2, 5]),
(62061,41,[2, 2, 2, 5, 7, 11, 13, 29, 31, 107],[2, 5, 7]),
(58059,29,[2, 2, 2, 5, 7, 11, 13, 29, 2903],[2, 5, 7]),
(44199,29,[2, 2, 2, 2, 5, 5, 7, 7, 11, 13, 17, 41],[2, 5, 7]),
(55329,29,[2, 2, 2, 2, 2, 2, 5, 7, 11, 13, 19, 503],[2, 5, 7]),
(41469,29,[2, 2, 2, 5, 7, 11, 13, 29, 1481],[2, 5, 7]),
(36609,9,[2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 7, 11, 13, 523],[2, 5]),
(52779,69,[2, 2, 2, 5, 7, 11, 13, 29, 2399],[2, 5, 7]),
(33879,9,[2, 2, 2, 2, 5, 7, 11, 11, 13, 1303],[2, 5]),
(63909,9,[2, 2, 2, 5, 7, 11, 13, 83, 1229],[2, 5]),
(50049,69,[2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 7, 11, 13, 17, 23],[2, 5, 7])])))))
(.branch 5
(.branch 7
(.branch 11
(.uniform 2 36)
(.uniform 3 30))
(.branch 11
(.uniform 3 36)
(.branch 13
(.uniform 3 36)
(.branch 17
(.branch 19
(.uniform 3 36)
(.explicitRows [(49477,1,[2, 2, 2, 3, 7, 11, 13, 19, 31, 173],[2, 3, 7]),
(64637,41,[2, 2, 2, 3, 3, 3, 3, 3, 7, 11, 13, 19, 113],[2, 3, 7]),
(49895,41,[2, 2, 2, 2, 3, 3, 3, 3, 7, 11, 13, 19, 101],[2, 3, 7])]))
(.explicitRows [(41887,13,[2, 2, 2, 2, 2, 2, 3, 3, 7, 11, 13, 17, 179],[2, 3, 7]),
(34033,13,[2, 2, 2, 2, 2, 3, 7, 11, 13, 17, 709],[2, 3, 7]),
(60215,29,[2, 2, 2, 2, 3, 7, 11, 13, 17, 23, 193],[2, 3, 7])])))))
(.branch 7
(.branch 11
(.uniform 3 36)
(.branch 13
(.uniform 3 36)
(.branch 17
(.branch 19
(.uniform 3 40)
(.explicitRows [(42901,1,[2, 2, 2, 3, 5, 5, 11, 13, 19, 1129],[2, 3, 5]),
(37621,1,[2, 2, 2, 3, 3, 5, 11, 13, 19, 1447],[2, 3, 5]),
(44461,1,[2, 2, 2, 3, 3, 5, 11, 13, 19, 43, 47],[2, 3, 5]),
(65209,19,[2, 2, 2, 2, 3, 5, 11, 13, 19, 6521],[2, 3, 5]),
(54341,41,[2, 2, 2, 3, 3, 5, 11, 13, 19, 3019],[2, 3, 5]),
(53351,41,[2, 2, 2, 2, 3, 3, 3, 5, 5, 11, 13, 19, 97],[2, 3, 5]),
(60191,41,[2, 2, 2, 2, 2, 2, 3, 3, 5, 11, 13, 19, 463],[2, 3, 5]),
(37049,29,[2, 2, 2, 2, 3, 5, 5, 11, 13, 19, 421],[2, 3, 5]),
(38609,29,[2, 2, 2, 2, 2, 3, 3, 3, 5, 11, 13, 19, 127],[2, 3, 5])]))
(.explicitRows [(47191,1,[2, 2, 2, 2, 3, 5, 11, 11, 13, 17, 347],[2, 3, 5]),
(50491,1,[2, 2, 2, 3, 3, 3, 5, 11, 13, 17, 971],[2, 3, 5]),
(53041,1,[2, 2, 2, 2, 2, 3, 5, 11, 13, 17, 2411],[2, 3, 5]),
(43759,19,[2, 2, 2, 2, 2, 3, 3, 5, 11, 13, 17, 547],[2, 3, 5]),
(48619,19,[2, 2, 2, 3, 3, 5, 11, 13, 17, 37, 73],[2, 3, 5]),
(49061,41,[2, 2, 2, 3, 5, 11, 13, 17, 37, 223],[2, 3, 5]),
(51611,41,[2, 2, 2, 3, 5, 11, 13, 17, 23, 397],[2, 3, 5]),
(54911,41,[2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 13, 17, 17, 19],[2, 3, 5]),
(42329,29,[2, 2, 2, 2, 3, 5, 11, 13, 17, 37, 83],[2, 3, 5]),
(45629,29,[2, 2, 2, 3, 3, 3, 5, 11, 13, 13, 17, 61],[2, 3, 5]),
(48179,29,[2, 2, 2, 3, 5, 11, 13, 17, 73, 109],[2, 3, 5])]))))
(.branch 11
(.branch 13
(.uniform 4 36)
(.branch 17
(.uniform 4 36)
(.explicitRows [(46411,1,[2, 2, 2, 3, 5, 7, 13, 17, 41, 283],[2, 3, 5]),
(57121,1,[2, 2, 2, 2, 2, 2, 3, 5, 7, 13, 13, 13, 13, 17],[2, 3, 5]),
(38011,1,[2, 2, 2, 3, 5, 7, 13, 17, 43, 181],[2, 3, 5]),
(33151,1,[2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 7, 13, 17, 37],[2, 3, 5]),
(60451,1,[2, 2, 2, 3, 5, 5, 7, 13, 17, 31, 127],[2, 3, 5]),
(43861,1,[2, 2, 2, 3, 5, 7, 13, 17, 43, 241],[2, 3, 5]),
(37129,19,[2, 2, 2, 2, 3, 5, 7, 13, 17, 47, 79],[2, 3, 5]),
(64429,19,[2, 2, 2, 3, 5, 7, 13, 17, 59, 379],[2, 3, 5]),
(47839,169,[2, 2, 2, 2, 2, 2, 3, 5, 7, 13, 17, 23, 67],[2, 3, 5, 7]),
(51169,19,[2, 2, 2, 2, 2, 2, 3, 5, 7, 13, 17, 41, 43],[2, 3, 5]),
(34579,139,[2, 2, 2, 3, 3, 5, 7, 13, 17, 19, 113],[2, 3, 5, 7]),
(61879,19,[2, 2, 2, 2, 3, 5, 7, 13, 17, 10313],[2, 3, 5]),
(58241,41,[2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 13, 17, 571],[2, 3, 5]),
(41651,41,[2, 2, 2, 3, 3, 5, 5, 7, 7, 13, 17, 89],[2, 3, 5]),
(64091,41,[2, 2, 2, 3, 5, 7, 7, 13, 17, 29, 109],[2, 3, 5]),
(44981,41,[2, 2, 2, 3, 3, 3, 5, 7, 7, 13, 17, 173],[2, 3, 5]),
(55691,41,[2, 2, 2, 3, 3, 5, 7, 13, 17, 5569],[2, 3, 5]),
(48959,29,[2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 269],[2, 3, 5]),
(59669,29,[2, 2, 2, 3, 3, 3, 5, 7, 13, 17, 2131],[2, 3, 5]),
(54809,209,[2, 2, 2, 2, 3, 3, 3, 5, 7, 13, 17, 29, 31],[2, 3, 5, 7]),
(35699,29,[2, 2, 2, 3, 5, 5, 7, 13, 17, 1373],[2, 3, 5]),
(65519,29,[2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 41, 47],[2, 3, 5]),
(46409,29,[2, 2, 2, 2, 3, 5, 7, 13, 17, 5801],[2, 3, 5])])))
(.branch 13
(.branch 17
(.uniform 4 36)
(.explicitRows [(39271,1,[2, 2, 2, 2, 3, 5, 7, 11, 17, 4909],[2, 3, 5]),
(41581,1,[2, 2, 2, 3, 3, 3, 5, 7, 11, 17, 1223],[2, 3, 5]),
(64261,1,[2, 2, 2, 3, 3, 3, 5, 7, 11, 17, 23, 127],[2, 3, 5, 7]),
(61711,181,[2, 2, 2, 2, 2, 3, 5, 7, 11, 11, 17, 19, 29],[2, 3, 5, 7]),
(64021,1,[2, 2, 2, 3, 5, 7, 11, 17, 97, 269],[2, 3, 5]),
(47431,1,[2, 2, 2, 2, 3, 3, 5, 7, 7, 11, 11, 17, 31],[2, 3, 5]),
(49741,181,[2, 2, 2, 3, 5, 7, 11, 17, 19, 829],[2, 3, 5, 7]),
(54979,19,[2, 2, 2, 3, 5, 7, 7, 11, 17, 2749],[2, 3, 5]),
(57289,19,[2, 2, 2, 2, 3, 5, 7, 11, 17, 31, 337],[2, 3, 5]),
(40699,169,[2, 2, 2, 3, 3, 5, 5, 7, 11, 17, 19, 37],[2, 3, 5, 7]),
(43009,169,[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 11, 17, 23],[2, 3, 5, 7]),
(38149,19,[2, 2, 2, 3, 5, 5, 7, 11, 17, 17, 109],[2, 3, 5]),
(40459,19,[2, 2, 2, 3, 5, 7, 11, 17, 17, 613],[2, 3, 5]),
(63139,19,[2, 2, 2, 3, 5, 7, 11, 17, 41, 619],[2, 3, 5]),
(65449,19,[2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 7, 11, 17, 101],[2, 3, 5]),
(52361,41,[2, 2, 2, 2, 3, 3, 5, 7, 11, 17, 2909],[2, 3, 5]),
(54671,41,[2, 2, 2, 2, 2, 3, 5, 7, 11, 17, 67, 71],[2, 3, 5]),
(38081,41,[2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 11, 17, 577],[2, 3, 5]),
(40391,41,[2, 2, 2, 2, 3, 3, 3, 5, 7, 11, 17, 577],[2, 3, 5]),
(35531,41,[2, 2, 2, 3, 3, 3, 5, 7, 11, 17, 19, 47],[2, 3, 5, 7]),
(37841,41,[2, 2, 2, 2, 2, 3, 5, 7, 11, 17, 43, 53],[2, 3, 5, 7]),
(60521,41,[2, 2, 2, 2, 3, 5, 7, 11, 17, 89, 131],[2, 3, 5]),
(62831,41,[2, 2, 2, 2, 2, 3, 5, 7, 11, 17, 61, 103],[2, 3, 5]),
(53789,29,[2, 2, 2, 3, 5, 7, 11, 17, 113, 163],[2, 3, 5]),
(56099,29,[2, 2, 2, 3, 5, 5, 7, 11, 17, 4007],[2, 3, 5]),
(51239,29,[2, 2, 2, 2, 3, 5, 7, 11, 17, 61, 137],[2, 3, 5]),
(53549,29,[2, 2, 2, 3, 3, 5, 5, 7, 11, 17, 1217],[2, 3, 5]),
(36959,29,[2, 2, 2, 2, 2, 2, 3, 5, 7, 11, 17, 1087],[2, 3, 5]),
(39269,29,[2, 2, 2, 3, 5, 7, 11, 17, 9817],[2, 3, 5])]))
(.explicitRows [(60061,1,[2, 2, 2, 3, 5, 7, 11, 13, 59, 509],[2, 3, 5]),
(46201,1,[2, 2, 2, 2, 3, 5, 5, 7, 11, 13, 1777],[2, 3, 5]),
(57331,1,[2, 2, 2, 3, 3, 5, 7, 7, 11, 13, 1303],[2, 3, 5]),
(43471,1,[2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 11, 13, 19, 23],[2, 3, 5, 7]),
(38611,1,[2, 2, 2, 3, 3, 3, 5, 7, 7, 11, 13, 197],[2, 3, 5]),
(54781,181,[2, 2, 2, 3, 5, 7, 7, 11, 13, 43, 83],[2, 3, 5, 7]),
(35881,181,[2, 2, 2, 2, 3, 5, 7, 11, 13, 23, 233],[2, 3, 5, 7]),
(52051,1,[2, 2, 2, 3, 5, 5, 7, 11, 13, 13, 347],[2, 3, 5]),
(48049,169,[2, 2, 2, 2, 2, 3, 5, 5, 7, 11, 13, 31, 31],[2, 3, 5, 7]),
(34189,169,[2, 2, 2, 3, 5, 7, 11, 13, 37, 263],[2, 3, 5, 7]),
(64219,169,[2, 2, 2, 3, 5, 7, 11, 13, 13, 19, 139],[2, 3, 5, 7]),
(45319,169,[2, 2, 2, 2, 3, 5, 7, 11, 13, 83, 103],[2, 3, 5, 7]),
(61489,169,[2, 2, 2, 2, 2, 3, 3, 5, 7, 11, 13, 43, 61],[2, 3, 5, 7]),
(56629,19,[2, 2, 2, 3, 3, 5, 7, 11, 11, 13, 809],[2, 3, 5]),
(42769,139,[2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 7, 11, 13, 47],[2, 3, 5, 7]),
(53899,19,[2, 2, 2, 3, 5, 5, 7, 7, 11, 13, 691],[2, 3, 5]),
(40039,19,[2, 2, 2, 2, 3, 5, 7, 11, 13, 6673],[2, 3, 5]),
(50051,71,[2, 2, 2, 3, 5, 5, 7, 11, 13, 43, 97],[2, 3, 5, 7]),
(36191,71,[2, 2, 2, 2, 2, 2, 3, 5, 7, 11, 13, 29, 47],[2, 3, 5, 7]),
(47321,41,[2, 2, 2, 2, 3, 3, 5, 7, 11, 13, 13, 239],[2, 3, 5]),
(33461,41,[2, 2, 2, 3, 3, 5, 7, 11, 13, 13, 239],[2, 3, 5]),
(63491,71,[2, 2, 2, 3, 5, 7, 11, 13, 37, 907],[2, 3, 5, 7]),
(58631,41,[2, 2, 2, 2, 3, 5, 7, 11, 13, 41, 349],[2, 3, 5, 7]),
(44771,41,[2, 2, 2, 3, 5, 7, 11, 11, 13, 37, 41],[2, 3, 5, 7]),
(55901,41,[2, 2, 2, 3, 5, 5, 7, 11, 11, 11, 13, 43],[2, 3, 5, 7]),
(42041,41,[2, 2, 2, 2, 3, 5, 7, 7, 11, 13, 1051],[2, 3, 5]),
(38039,29,[2, 2, 2, 2, 3, 5, 7, 11, 13, 19, 317],[2, 3, 5, 7]),
(54209,29,[2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 11, 11, 13, 139],[2, 3, 5]),
(35309,29,[2, 2, 2, 3, 5, 7, 11, 13, 97, 107],[2, 3, 5, 7]),
(65339,29,[2, 2, 2, 3, 3, 3, 5, 7, 11, 11, 13, 359],[2, 3, 5]),
(51479,29,[2, 2, 2, 2, 3, 3, 5, 7, 11, 13, 3677],[2, 3, 5]),
(46619,209,[2, 2, 2, 3, 3, 5, 7, 11, 13, 37, 163],[2, 3, 5, 7]),
(62789,209,[2, 2, 2, 3, 5, 7, 11, 13, 23, 1427],[2, 3, 5, 7]),
(43889,209,[2, 2, 2, 2, 2, 3, 5, 7, 11, 13, 19, 211],[2, 3, 5, 7]),
(60059,29,[2, 2, 2, 3, 5, 7, 11, 13, 30029],[2, 3, 5])])))))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem pass15 : coveragePass table seeds 32768 65535 tree15 startState = true := by decide

private def tree16 : CoverageTree :=
(.branch 2
(.branch 3
(.branch 5
(.branch 7
(.branch 11
(.uniform 0 40)
(.uniform 1 36))
(.branch 11
(.uniform 1 36)
(.uniform 2 36)))
(.branch 7
(.branch 11
(.uniform 1 40)
(.uniform 2 36))
(.branch 11
(.uniform 2 36)
(.uniform 3 30))))
(.branch 5
(.branch 7
(.branch 11
(.uniform 1 40)
(.uniform 2 36))
(.branch 11
(.uniform 2 36)
(.uniform 3 30)))
(.branch 7
(.branch 11
(.uniform 2 36)
(.uniform 3 36))
(.branch 11
(.uniform 3 36)
(.branch 13
(.uniform 3 36)
(.branch 17
(.branch 19
(.uniform 3 40)
(.explicitRows [(121276,1,[3, 3, 5, 5, 7, 7, 11, 13, 19, 491],[3, 5, 7]),
(106534,64,[3, 3, 5, 7, 11, 13, 19, 89, 149],[3, 5, 7]),
(68914,34,[3, 3, 5, 7, 11, 13, 19, 31, 179],[3, 5, 7]),
(95096,71,[3, 5, 7, 11, 13, 19, 31699],[3, 5, 7]),
(100946,41,[3, 5, 7, 11, 13, 19, 23, 1553],[3, 5, 7]),
(121694,104,[3, 5, 7, 11, 13, 19, 23, 37, 61],[3, 5, 7]),
(77804,104,[3, 3, 5, 7, 11, 11, 13, 19, 643],[3, 5, 7])]))
(.explicitRows [(83656,76,[3, 3, 5, 7, 11, 13, 13, 17, 19, 37],[3, 5, 7]),
(67066,76,[3, 5, 7, 11, 13, 17, 67, 263],[3, 5, 7]),
(85084,34,[3, 5, 7, 11, 13, 17, 79, 359],[3, 5, 7]),
(111266,71,[3, 3, 3, 5, 7, 11, 13, 17, 17, 317],[3, 5, 7]),
(129284,29,[3, 3, 5, 7, 11, 13, 13, 17, 23, 73],[3, 5, 7])])))))))
(.branch 3
(.branch 5
(.branch 7
(.branch 11
(.uniform 1 40)
(.uniform 2 36))
(.branch 11
(.uniform 2 36)
(.uniform 3 36)))
(.branch 7
(.branch 11
(.uniform 2 36)
(.uniform 3 36))
(.branch 11
(.uniform 3 36)
(.branch 13
(.uniform 3 36)
(.branch 17
(.branch 19
(.uniform 3 40)
(.explicitRows [(70071,1,[2, 2, 2, 2, 5, 7, 7, 11, 13, 19, 461],[2, 5, 7]),
(108681,41,[2, 2, 2, 2, 5, 7, 7, 11, 13, 19, 1109],[2, 5, 7])]))
(.explicitRows [(75921,41,[2, 2, 2, 2, 2, 5, 7, 11, 13, 17, 29, 73],[2, 5, 7]),
(66639,69,[2, 2, 2, 2, 2, 5, 7, 7, 11, 13, 17, 233],[2, 5, 7])]))))))
(.branch 5
(.branch 7
(.branch 11
(.uniform 2 36)
(.uniform 3 36))
(.branch 11
(.uniform 3 36)
(.branch 13
(.uniform 3 36)
(.branch 17
(.uniform 4 36)
(.explicitRows [(102103,1,[2, 2, 2, 2, 3, 7, 11, 13, 17, 12763],[2, 3, 7]),
(112267,1,[2, 2, 2, 3, 3, 3, 3, 3, 3, 7, 11, 13, 17, 127],[2, 3, 7]),
(111385,1,[2, 2, 2, 2, 3, 3, 7, 11, 13, 17, 61, 83],[2, 3, 7]),
(129403,1,[2, 2, 2, 3, 3, 7, 11, 13, 17, 79, 173],[2, 3, 7]),
(108835,13,[2, 2, 2, 3, 7, 11, 13, 13, 17, 23, 97],[2, 3, 7]),
(126853,13,[2, 2, 2, 3, 7, 11, 13, 17, 31, 31, 41],[2, 3, 7]),
(118117,13,[2, 2, 2, 3, 3, 7, 11, 13, 17, 59, 193],[2, 3, 7]),
(86087,29,[2, 2, 2, 2, 3, 7, 11, 13, 17, 43, 211],[2, 3, 7]),
(78233,29,[2, 2, 2, 2, 3, 7, 11, 13, 17, 59, 127],[2, 3, 7]),
(69497,29,[2, 2, 2, 2, 3, 3, 3, 3, 3, 7, 11, 13, 17, 73],[2, 3, 7]),
(87515,29,[2, 2, 2, 3, 3, 7, 7, 11, 13, 17, 19, 47],[2, 3, 7]),
(82655,41,[2, 2, 2, 2, 2, 2, 3, 3, 7, 11, 13, 17, 17, 41],[2, 3, 7]),
(100673,41,[2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 11, 11, 13, 17, 47],[2, 3, 7]),
(91937,41,[2, 2, 2, 2, 2, 2, 3, 7, 11, 13, 13, 17, 199],[2, 3, 7]),
(109955,41,[2, 2, 2, 3, 7, 7, 11, 13, 17, 4229],[2, 3, 7]),
(84083,41,[2, 2, 2, 3, 7, 7, 11, 13, 17, 2473],[2, 3, 7])])))))
(.branch 7
(.branch 11
(.uniform 3 36)
(.uniform 4 30))
(.branch 11
(.uniform 4 30)
(.branch 13
(.branch 17
(.uniform 4 36)
(.explicitRows [(78541,1,[2, 2, 2, 3, 5, 7, 11, 17, 173, 227],[2, 3, 5]),
(117811,1,[2, 2, 2, 3, 3, 5, 7, 11, 17, 29453],[2, 3, 5]),
(80851,1,[2, 2, 2, 3, 5, 5, 7, 7, 11, 17, 29, 41],[2, 3, 5, 7]),
(66571,1,[2, 2, 2, 3, 5, 7, 11, 17, 89, 317],[2, 3, 5]),
(105841,1,[2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 7, 11, 17, 283],[2, 3, 5]),
(100981,1,[2, 2, 2, 3, 3, 3, 5, 7, 11, 17, 7213],[2, 3, 5]),
(103291,1,[2, 2, 2, 3, 5, 7, 7, 11, 17, 31, 313],[2, 3, 5]),
(86701,1,[2, 2, 2, 3, 5, 5, 7, 11, 17, 17, 563],[2, 3, 5]),
(89011,181,[2, 2, 2, 3, 3, 5, 7, 11, 17, 17, 23, 43],[2, 3, 5, 7]),
(128281,1,[2, 2, 2, 2, 3, 5, 7, 7, 7, 11, 17, 1069],[2, 3, 5]),
(96559,169,[2, 2, 2, 2, 2, 3, 5, 7, 11, 11, 17, 19, 71],[2, 3, 5, 7]),
(79969,19,[2, 2, 2, 2, 2, 2, 3, 5, 7, 7, 11, 17, 727],[2, 3, 5]),
(119239,19,[2, 2, 2, 2, 3, 5, 7, 11, 17, 167, 271],[2, 3, 5]),
(82279,19,[2, 2, 2, 2, 3, 3, 5, 7, 11, 11, 17, 653],[2, 3, 5]),
(77419,139,[2, 2, 2, 3, 3, 5, 7, 7, 11, 17, 23, 79],[2, 3, 5, 7]),
(79729,19,[2, 2, 2, 2, 2, 3, 5, 7, 11, 17, 67, 151],[2, 3, 5]),
(118999,19,[2, 2, 2, 2, 3, 3, 5, 5, 5, 7, 11, 17, 601],[2, 3, 5]),
(102409,139,[2, 2, 2, 2, 3, 5, 7, 7, 11, 17, 19, 251],[2, 3, 5, 7]),
(104719,19,[2, 2, 2, 2, 2, 3, 5, 7, 11, 17, 31, 563],[2, 3, 5]),
(91631,71,[2, 2, 2, 2, 2, 3, 5, 7, 7, 11, 17, 23, 83],[2, 3, 5, 7]),
(130901,41,[2, 2, 2, 3, 5, 5, 7, 11, 17, 21817],[2, 3, 5]),
(93941,41,[2, 2, 2, 3, 3, 5, 7, 11, 17, 61, 307],[2, 3, 5]),
(116621,71,[2, 2, 2, 3, 3, 5, 7, 7, 7, 11, 17, 19, 31],[2, 3, 5, 7]),
(79661,41,[2, 2, 2, 3, 5, 7, 11, 17, 71, 569],[2, 3, 5]),
(118931,41,[2, 2, 2, 3, 5, 7, 11, 17, 53, 1699],[2, 3, 5]),
(114071,41,[2, 2, 2, 2, 3, 5, 7, 7, 11, 17, 61, 97],[2, 3, 5]),
(77111,41,[2, 2, 2, 2, 3, 3, 3, 3, 5, 7, 11, 17, 701],[2, 3, 5]),
(116381,41,[2, 2, 2, 3, 5, 7, 11, 17, 23, 23, 163],[2, 3, 5, 7]),
(99791,41,[2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 7, 11, 17, 587],[2, 3, 5]),
(107339,29,[2, 2, 2, 3, 5, 7, 11, 17, 41, 1789],[2, 3, 5]),
(70379,29,[2, 2, 2, 3, 3, 5, 7, 11, 17, 23, 457],[2, 3, 5, 7]),
(109649,29,[2, 2, 2, 2, 2, 3, 5, 5, 7, 11, 17, 43, 89],[2, 3, 5]),
(93059,29,[2, 2, 2, 3, 3, 5, 7, 11, 17, 17, 23, 47],[2, 3, 5, 7]),
(90509,29,[2, 2, 2, 3, 5, 7, 11, 11, 11, 17, 431],[2, 3, 5]),
(129779,29,[2, 2, 2, 3, 3, 5, 7, 11, 17, 103, 347],[2, 3, 5]),
(76229,209,[2, 2, 2, 3, 3, 5, 7, 11, 11, 17, 19, 59],[2, 3, 5, 7]),
(115499,29,[2, 2, 2, 3, 5, 5, 5, 7, 11, 17, 43, 79],[2, 3, 5]),
(78539,29,[2, 2, 2, 3, 5, 7, 11, 17, 107, 367],[2, 3, 5]),
(117809,29,[2, 2, 2, 2, 2, 3, 3, 5, 7, 11, 17, 37, 199],[2, 3, 5])]))
(.branch 17
(.branch 19
(.uniform 4 36)
(.explicitRows [(87361,1,[2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 11, 11, 13, 19, 19],[2, 3, 5, 7]),
(82081,181,[2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 11, 13, 19, 41],[2, 3, 5, 7]),
(108109,169,[2, 2, 2, 3, 3, 3, 5, 7, 11, 13, 19, 569],[2, 3, 5, 7]),
(102829,139,[2, 2, 2, 3, 5, 7, 11, 13, 19, 41, 113],[2, 3, 5, 7]),
(125399,29,[2, 2, 2, 2, 3, 5, 5, 7, 11, 13, 13, 19, 53],[2, 3, 5, 7]),
(81509,29,[2, 2, 2, 3, 5, 7, 11, 13, 19, 41, 71],[2, 3, 5, 7]),
(120119,209,[2, 2, 2, 2, 3, 5, 7, 11, 13, 19, 29, 109],[2, 3, 5, 7])]))
(.explicitRows [(120121,1,[2, 2, 2, 2, 3, 5, 7, 11, 13, 17, 3533],[2, 3, 5, 7]),
(103531,1,[2, 2, 2, 3, 5, 7, 11, 13, 17, 29, 181],[2, 3, 5, 7]),
(125971,181,[2, 2, 2, 3, 5, 7, 11, 13, 17, 19, 409],[2, 3, 5, 7]),
(94249,169,[2, 2, 2, 2, 3, 3, 5, 5, 5, 7, 11, 13, 17, 29],[2, 3, 5, 7]),
(121549,169,[2, 2, 2, 3, 5, 5, 7, 11, 13, 17, 1447],[2, 3, 5, 7]),
(116689,139,[2, 2, 2, 2, 2, 3, 5, 7, 11, 13, 17, 1667],[2, 3, 5, 7]),
(77351,71,[2, 2, 2, 2, 3, 5, 5, 7, 11, 13, 17, 293],[2, 3, 5, 7]),
(74801,41,[2, 2, 2, 2, 2, 3, 5, 5, 7, 11, 13, 17, 137],[2, 3, 5, 7]),
(102101,41,[2, 2, 2, 3, 5, 5, 7, 11, 13, 17, 1021],[2, 3, 5, 7]),
(68069,29,[2, 2, 2, 3, 5, 7, 11, 13, 17, 2269],[2, 3, 5, 7]),
(95369,29,[2, 2, 2, 2, 3, 5, 7, 11, 13, 17, 17, 131],[2, 3, 5, 7]),
(92819,209,[2, 2, 2, 3, 5, 7, 11, 13, 17, 4219],[2, 3, 5, 7])]))))))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem pass16 : coveragePass table seeds 65536 131071 tree16 startState = true := by decide

private def tree17 : CoverageTree :=
(.branch 2
(.branch 3
(.branch 5
(.branch 7
(.branch 11
(.uniform 0 40)
(.uniform 1 40))
(.branch 11
(.uniform 1 40)
(.uniform 2 36)))
(.branch 7
(.branch 11
(.uniform 1 40)
(.uniform 2 36))
(.branch 11
(.uniform 2 36)
(.uniform 3 36))))
(.branch 5
(.branch 7
(.branch 11
(.uniform 1 40)
(.uniform 2 36))
(.branch 11
(.uniform 2 40)
(.uniform 3 36)))
(.branch 7
(.branch 11
(.uniform 2 40)
(.uniform 3 36))
(.branch 11
(.uniform 3 36)
(.branch 13
(.uniform 3 36)
(.branch 17
(.branch 19
(.uniform 3 40)
(.explicitRows [(165166,1,[3, 5, 7, 11, 11, 13, 19, 8693],[3, 5, 7]),
(241396,1,[3, 5, 7, 11, 11, 13, 19, 31, 599],[3, 5, 7]),
(203776,76,[3, 5, 5, 7, 11, 13, 19, 43, 677],[3, 5, 7]),
(247246,76,[3, 5, 7, 11, 13, 13, 19, 53, 311],[3, 5, 7]),
(150424,64,[3, 5, 5, 7, 11, 13, 19, 29, 547],[3, 5, 7]),
(182456,71,[3, 3, 5, 7, 11, 13, 19, 97, 401],[3, 5, 7]),
(258686,71,[3, 3, 3, 5, 7, 11, 13, 19, 67, 389],[3, 5, 7]),
(221066,41,[3, 3, 5, 7, 11, 11, 13, 19, 29, 179],[3, 5, 7]),
(177176,41,[3, 5, 5, 7, 11, 13, 19, 59, 373],[3, 5, 7]),
(203204,29,[3, 5, 7, 7, 11, 13, 19, 23, 29, 31],[3, 5, 7]),
(159314,29,[3, 5, 7, 11, 13, 19, 43, 2069],[3, 5, 7]),
(241814,104,[3, 5, 7, 7, 7, 11, 13, 19, 47, 89],[3, 5, 7]),
(197924,104,[3, 5, 5, 7, 11, 13, 19, 29, 947],[3, 5, 7])]))
(.explicitRows [(255256,1,[3, 5, 7, 11, 13, 17, 47, 5431],[3, 5, 7]),
(162436,1,[3, 5, 7, 7, 11, 13, 17, 14767],[3, 5, 7]),
(159886,76,[3, 3, 5, 7, 7, 11, 13, 17, 19, 251],[3, 5, 7]),
(187186,76,[3, 5, 7, 11, 11, 13, 17, 12479],[3, 5, 7]),
(153154,64,[3, 3, 5, 7, 11, 13, 17, 30631],[3, 5, 7]),
(180454,64,[3, 5, 7, 11, 13, 17, 193, 661],[3, 5, 7]),
(256684,64,[3, 5, 7, 11, 13, 17, 359, 719],[3, 5, 7]),
(177904,34,[3, 3, 3, 5, 7, 11, 13, 17, 23, 599],[3, 5, 7]),
(231386,71,[3, 5, 7, 11, 13, 17, 349, 601],[3, 5, 7]),
(138566,71,[3, 5, 7, 11, 13, 17, 19, 37, 107],[3, 5, 7]),
(133706,41,[3, 5, 7, 11, 11, 13, 17, 6367],[3, 5, 7]),
(253826,41,[3, 3, 3, 5, 5, 7, 11, 13, 17, 71, 79],[3, 5, 7]),
(161006,41,[3, 5, 7, 11, 13, 17, 41, 2477],[3, 5, 7]),
(237236,41,[3, 5, 7, 11, 13, 17, 79, 2791],[3, 5, 7]),
(230504,29,[3, 5, 7, 11, 11, 13, 17, 127, 149],[3, 5, 7]),
(151724,104,[3, 5, 5, 7, 11, 13, 17, 17, 1061],[3, 5, 7]),
(227954,104,[3, 5, 7, 11, 13, 17, 23, 53, 167],[3, 5, 7]),
(135134,104,[3, 3, 3, 5, 7, 11, 13, 17, 7949],[3, 5, 7]),
(255254,104,[3, 5, 7, 11, 13, 17, 255253],[3, 5, 7])])))))))
(.branch 3
(.branch 5
(.branch 7
(.branch 11
(.uniform 1 40)
(.uniform 2 36))
(.branch 11
(.uniform 2 40)
(.uniform 3 36)))
(.branch 7
(.branch 11
(.uniform 2 40)
(.uniform 3 36))
(.branch 11
(.uniform 3 36)
(.branch 13
(.uniform 3 36)
(.branch 17
(.uniform 4 36)
(.explicitRows [(146301,1,[2, 2, 2, 5, 5, 7, 11, 13, 17, 19, 331],[2, 5, 7]),
(247521,1,[2, 2, 2, 2, 2, 2, 5, 7, 11, 13, 17, 11251],[2, 5, 7]),
(168741,41,[2, 2, 2, 5, 7, 11, 13, 17, 59, 709],[2, 5, 7]),
(244971,41,[2, 2, 2, 5, 7, 11, 13, 17, 131, 673],[2, 5, 7]),
(152151,41,[2, 2, 2, 2, 5, 5, 7, 11, 13, 17, 19, 179],[2, 5, 7]),
(238239,29,[2, 2, 2, 2, 2, 2, 5, 7, 7, 11, 13, 17, 1489],[2, 5, 7]),
(145419,29,[2, 2, 2, 5, 7, 11, 13, 17, 47, 661],[2, 5, 7]),
(142869,69,[2, 2, 2, 5, 7, 11, 13, 17, 157, 191],[2, 5, 7]),
(170169,69,[2, 2, 2, 2, 5, 7, 11, 13, 17, 89, 239],[2, 5, 7])]))))))
(.branch 5
(.branch 7
(.branch 11
(.uniform 2 40)
(.uniform 3 36))
(.branch 11
(.uniform 3 36)
(.branch 13
(.uniform 3 36)
(.branch 17
(.uniform 4 36)
(.explicitRows [(204205,1,[2, 2, 2, 3, 7, 11, 13, 17, 102103],[2, 3, 7]),
(222223,1,[2, 2, 2, 2, 2, 3, 7, 11, 13, 17, 19, 37, 43],[2, 3, 7]),
(213487,1,[2, 2, 2, 2, 2, 3, 7, 11, 13, 17, 23, 1213],[2, 3, 7]),
(231505,1,[2, 2, 2, 2, 2, 3, 7, 11, 13, 17, 53, 619],[2, 3, 7]),
(205633,1,[2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 7, 11, 13, 17, 719],[2, 3, 7]),
(134707,13,[2, 2, 2, 3, 7, 11, 13, 17, 157, 283],[2, 3, 7]),
(210937,13,[2, 2, 2, 2, 3, 7, 11, 13, 17, 19, 47, 61],[2, 3, 7]),
(228955,13,[2, 2, 2, 3, 7, 11, 13, 17, 37, 3469],[2, 3, 7]),
(228073,13,[2, 2, 2, 2, 3, 7, 11, 13, 17, 43, 1481],[2, 3, 7]),
(136135,13,[2, 2, 2, 2, 3, 3, 3, 7, 11, 13, 17, 2521],[2, 3, 7]),
(238237,13,[2, 2, 2, 3, 7, 7, 11, 13, 17, 19853],[2, 3, 7]),
(162317,29,[2, 2, 2, 3, 7, 11, 13, 17, 31, 2081],[2, 3, 7]),
(180335,29,[2, 2, 2, 2, 2, 3, 7, 11, 13, 17, 17, 1171],[2, 3, 7]),
(179453,29,[2, 2, 2, 3, 7, 11, 13, 17, 29, 2719],[2, 3, 7]),
(189617,29,[2, 2, 2, 2, 2, 3, 7, 11, 13, 13, 17, 1693],[2, 3, 7]),
(184757,41,[2, 2, 2, 3, 7, 11, 13, 17, 19, 53, 83],[2, 3, 7]),
(202775,41,[2, 2, 2, 2, 3, 7, 11, 13, 17, 71, 709],[2, 3, 7]),
(176903,41,[2, 2, 2, 2, 3, 3, 3, 3, 3, 7, 11, 11, 13, 17, 43],[2, 3, 7]),
(212057,41,[2, 2, 2, 2, 3, 3, 3, 3, 7, 11, 13, 17, 2039],[2, 3, 7]),
(186185,41,[2, 2, 2, 2, 3, 7, 11, 13, 17, 31, 37, 37],[2, 3, 7]),
(204203,41,[2, 2, 2, 3, 7, 11, 13, 17, 102101],[2, 3, 7])])))))
(.branch 7
(.branch 11
(.uniform 3 36)
(.uniform 4 36))
(.branch 11
(.uniform 4 36)
(.branch 13
(.uniform 4 36)
(.branch 17
(.branch 19
(.uniform 4 40)
(.explicitRows [(207481,1,[2, 2, 2, 2, 3, 5, 7, 11, 13, 19, 9431],[2, 3, 5, 7]),
(163591,1,[2, 2, 2, 2, 3, 5, 7, 11, 11, 13, 13, 19, 41],[2, 3, 5, 7]),
(228229,169,[2, 2, 2, 3, 5, 7, 11, 13, 19, 29, 787],[2, 3, 5, 7]),
(184339,169,[2, 2, 2, 3, 3, 5, 7, 7, 11, 13, 19, 709],[2, 3, 5, 7]),
(146719,139,[2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 11, 13, 19, 131],[2, 3, 5, 7]),
(234079,139,[2, 2, 2, 2, 2, 2, 3, 5, 7, 11, 13, 19, 3001],[2, 3, 5, 7]),
(190189,139,[2, 2, 2, 3, 3, 3, 3, 5, 7, 11, 13, 19, 587],[2, 3, 5, 7]),
(260261,71,[2, 2, 2, 3, 3, 5, 7, 11, 13, 13, 19, 761],[2, 3, 5, 7]),
(216371,71,[2, 2, 2, 3, 5, 7, 11, 13, 19, 73, 281],[2, 3, 5, 7]),
(178751,41,[2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 5, 5, 7, 7, 11, 13, 19],[2, 3, 5, 7]),
(254981,41,[2, 2, 2, 3, 5, 7, 11, 13, 19, 61, 467],[2, 3, 5, 7]),
(134861,41,[2, 2, 2, 3, 5, 7, 11, 13, 13, 19, 613],[2, 3, 5, 7]),
(245519,29,[2, 2, 2, 2, 2, 3, 3, 5, 7, 11, 13, 19, 31, 71],[2, 3, 5, 7]),
(201629,29,[2, 2, 2, 3, 5, 7, 11, 13, 19, 47, 379],[2, 3, 5, 7]),
(164009,209,[2, 2, 2, 2, 3, 5, 7, 11, 13, 19, 71, 83],[2, 3, 5, 7])]))
(.explicitRows [(196351,1,[2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 7, 11, 13, 17, 59],[2, 3, 5, 7]),
(223651,1,[2, 2, 2, 3, 3, 5, 5, 7, 11, 13, 17, 23, 71],[2, 3, 5, 7]),
(218791,181,[2, 2, 2, 2, 3, 3, 5, 7, 11, 13, 17, 3907],[2, 3, 5, 7]),
(246091,181,[2, 2, 2, 3, 5, 7, 11, 13, 17, 47, 631],[2, 3, 5, 7]),
(214369,169,[2, 2, 2, 2, 2, 2, 3, 5, 7, 11, 13, 17, 29, 97],[2, 3, 5, 7]),
(236809,139,[2, 2, 2, 2, 3, 3, 5, 7, 11, 13, 17, 23, 199],[2, 3, 5, 7]),
(143989,139,[2, 2, 2, 3, 5, 7, 11, 11, 13, 13, 17, 71],[2, 3, 5, 7]),
(220219,139,[2, 2, 2, 3, 5, 7, 11, 11, 13, 17, 17, 127],[2, 3, 5, 7]),
(170171,71,[2, 2, 2, 3, 3, 5, 7, 11, 13, 17, 29, 163],[2, 3, 5, 7]),
(197471,71,[2, 2, 2, 2, 2, 2, 3, 5, 7, 7, 11, 11, 13, 17, 31],[2, 3, 5, 7]),
(194921,41,[2, 2, 2, 2, 3, 3, 5, 7, 7, 11, 13, 17, 443],[2, 3, 5, 7]),
(188189,29,[2, 2, 2, 3, 3, 3, 5, 7, 11, 13, 17, 41, 47],[2, 3, 5, 7]),
(171599,29,[2, 2, 2, 2, 2, 3, 5, 5, 7, 7, 11, 13, 17, 103],[2, 3, 5, 7]),
(194039,209,[2, 2, 2, 2, 3, 3, 5, 7, 7, 11, 13, 17, 439],[2, 3, 5, 7])]))))))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem pass17 : coveragePass table seeds 131072 262143 tree17 startState = true := by decide

private def tree18 : CoverageTree :=
(.branch 2
(.branch 3
(.branch 5
(.branch 7
(.branch 11
(.branch 13
(.uniform 0 42)
(.uniform 1 42))
(.uniform 1 40))
(.branch 11
(.uniform 1 40)
(.uniform 2 40)))
(.branch 7
(.branch 11
(.uniform 1 40)
(.uniform 2 40))
(.branch 11
(.uniform 2 40)
(.uniform 3 36))))
(.branch 5
(.branch 7
(.branch 11
(.uniform 1 40)
(.uniform 2 40))
(.branch 11
(.uniform 2 40)
(.uniform 3 36)))
(.branch 7
(.branch 11
(.uniform 2 40)
(.uniform 3 36))
(.branch 11
(.uniform 3 36)
(.branch 13
(.uniform 3 36)
(.branch 17
(.uniform 4 40)
(.branch 19
(.uniform 4 40)
(.explicitRows [(349504,64,[3, 5, 7, 11, 13, 17, 19, 89, 283],[3, 5, 7]),
(469624,64,[3, 5, 5, 5, 7, 11, 13, 17, 17, 19, 107],[3, 5, 7]),
(475474,34,[3, 5, 5, 7, 11, 13, 17, 19, 9323],[3, 5, 7]),
(323324,29,[3, 3, 3, 5, 5, 7, 11, 13, 17, 19, 479],[3, 5, 7]),
(449294,104,[3, 5, 7, 11, 13, 17, 19, 107, 389],[3, 5, 7])]))))))))
(.branch 3
(.branch 5
(.branch 7
(.branch 11
(.branch 13
(.uniform 1 42)
(.uniform 2 42))
(.uniform 2 40))
(.branch 11
(.uniform 2 40)
(.uniform 3 36)))
(.branch 7
(.branch 11
(.uniform 2 40)
(.uniform 3 36))
(.branch 11
(.uniform 3 40)
(.uniform 4 36))))
(.branch 5
(.branch 7
(.branch 11
(.uniform 2 40)
(.uniform 3 40))
(.branch 11
(.uniform 3 40)
(.uniform 4 36)))
(.branch 7
(.branch 11
(.uniform 3 40)
(.uniform 4 36))
(.branch 11
(.uniform 4 36)
(.branch 13
(.uniform 4 36)
(.branch 17
(.branch 19
(.uniform 4 40)
(.explicitRows [(450451,1,[2, 2, 2, 3, 3, 5, 5, 7, 11, 13, 19, 5927],[2, 3, 5, 7]),
(406561,1,[2, 2, 2, 2, 2, 2, 3, 5, 7, 11, 11, 13, 19, 823],[2, 3, 5, 7]),
(489061,181,[2, 2, 2, 3, 3, 5, 7, 11, 13, 19, 181, 193],[2, 3, 5, 7]),
(368941,181,[2, 2, 2, 3, 5, 7, 11, 13, 19, 19, 43, 73],[2, 3, 5, 7]),
(445171,181,[2, 2, 2, 3, 5, 7, 11, 13, 19, 71, 1223],[2, 3, 5, 7]),
(325051,181,[2, 2, 2, 3, 5, 5, 7, 11, 13, 19, 47, 197],[2, 3, 5, 7]),
(391819,169,[2, 2, 2, 3, 5, 7, 11, 13, 19, 137, 491],[2, 3, 5, 7]),
(271699,169,[2, 2, 2, 3, 5, 5, 7, 11, 13, 19, 6469],[2, 3, 5, 7]),
(354199,139,[2, 2, 2, 2, 3, 5, 5, 7, 11, 13, 19, 23, 239],[2, 3, 5, 7]),
(310309,139,[2, 2, 2, 3, 5, 7, 11, 13, 19, 31, 1361],[2, 3, 5, 7]),
(380381,71,[2, 2, 2, 3, 5, 7, 11, 13, 19, 63397],[2, 3, 5, 7]),
(336491,71,[2, 2, 2, 3, 3, 5, 7, 11, 13, 19, 23, 719],[2, 3, 5, 7]),
(467741,71,[2, 2, 2, 3, 5, 7, 11, 13, 19, 257, 373],[2, 3, 5, 7]),
(423851,71,[2, 2, 2, 3, 5, 5, 7, 7, 11, 13, 13, 19, 173],[2, 3, 5, 7]),
(298871,41,[2, 2, 2, 2, 3, 3, 5, 7, 11, 11, 13, 19, 593],[2, 3, 5, 7]),
(506351,41,[2, 2, 2, 2, 2, 3, 5, 5, 7, 11, 13, 19, 41, 137],[2, 3, 5, 7]),
(386231,41,[2, 2, 2, 2, 3, 5, 7, 11, 11, 13, 19, 2971],[2, 3, 5, 7]),
(462461,41,[2, 2, 2, 3, 5, 7, 7, 11, 11, 13, 19, 1217],[2, 3, 5, 7]),
(342341,41,[2, 2, 2, 3, 3, 5, 7, 11, 13, 19, 17117],[2, 3, 5, 7]),
(488489,29,[2, 2, 2, 2, 3, 5, 7, 11, 13, 19, 61, 857],[2, 3, 5, 7]),
(444599,29,[2, 2, 2, 2, 3, 3, 5, 5, 7, 11, 13, 19, 2887],[2, 3, 5, 7]),
(363089,209,[2, 2, 2, 2, 2, 3, 5, 7, 7, 11, 13, 19, 2063],[2, 3, 5, 7])]))
(.explicitRows [(510511,1,[2, 2, 2, 2, 2, 3, 5, 7, 11, 13, 17, 31907],[2, 3, 5, 7]),
(316471,1,[2, 2, 2, 2, 3, 5, 7, 11, 13, 17, 137, 179],[2, 3, 5, 7]),
(417691,1,[2, 2, 2, 3, 3, 3, 5, 7, 11, 11, 13, 17, 863],[2, 3, 5, 7]),
(338911,181,[2, 2, 2, 2, 2, 2, 3, 5, 7, 11, 13, 17, 79, 89],[2, 3, 5, 7]),
(415141,181,[2, 2, 2, 3, 5, 7, 11, 13, 17, 37, 2281],[2, 3, 5, 7]),
(322321,181,[2, 2, 2, 2, 2, 3, 5, 7, 7, 11, 13, 17, 23, 79],[2, 3, 5, 7]),
(442441,181,[2, 2, 2, 2, 3, 3, 5, 7, 11, 13, 13, 17, 1229],[2, 3, 5, 7]),
(408409,169,[2, 2, 2, 2, 3, 5, 7, 11, 13, 17, 40841],[2, 3, 5, 7]),
(315589,169,[2, 2, 2, 3, 5, 7, 11, 13, 17, 17, 19, 151],[2, 3, 5, 7]),
(435709,169,[2, 2, 2, 3, 3, 5, 7, 7, 11, 13, 17, 19, 233],[2, 3, 5, 7]),
(511939,169,[2, 2, 2, 3, 3, 5, 7, 11, 13, 17, 179, 239],[2, 3, 5, 7]),
(313039,139,[2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 11, 13, 17, 31, 43],[2, 3, 5, 7]),
(433159,139,[2, 2, 2, 2, 3, 5, 7, 7, 11, 13, 17, 6563],[2, 3, 5, 7]),
(340339,139,[2, 2, 2, 3, 5, 7, 11, 13, 17, 131, 433],[2, 3, 5, 7]),
(290291,71,[2, 2, 2, 3, 5, 7, 11, 13, 17, 29, 1423],[2, 3, 5, 7]),
(366521,71,[2, 2, 2, 2, 3, 5, 7, 7, 11, 13, 17, 37, 127],[2, 3, 5, 7]),
(486641,71,[2, 2, 2, 2, 2, 3, 5, 7, 11, 13, 17, 79, 367],[2, 3, 5, 7]),
(273701,71,[2, 2, 2, 3, 5, 5, 7, 11, 11, 13, 17, 23, 29],[2, 3, 5, 7]),
(393821,71,[2, 2, 2, 3, 3, 3, 3, 5, 7, 11, 13, 17, 29, 97],[2, 3, 5, 7]),
(388961,41,[2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 7, 7, 7, 7, 11, 13, 17],[2, 3, 5, 7]),
(509081,41,[2, 2, 2, 2, 3, 5, 7, 11, 13, 17, 23, 31, 89],[2, 3, 5, 7]),
(296141,41,[2, 2, 2, 3, 5, 7, 11, 13, 17, 67, 641],[2, 3, 5, 7]),
(416261,41,[2, 2, 2, 3, 5, 7, 11, 13, 17, 53, 1601],[2, 3, 5, 7]),
(492491,41,[2, 2, 2, 3, 5, 7, 11, 13, 17, 41, 2897],[2, 3, 5, 7]),
(264419,29,[2, 2, 2, 3, 3, 5, 7, 11, 13, 17, 101, 113],[2, 3, 5, 7]),
(384539,29,[2, 2, 2, 3, 5, 7, 11, 11, 13, 17, 29, 227],[2, 3, 5, 7]),
(485759,29,[2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 11, 13, 17, 23, 157],[2, 3, 5, 7]),
(291719,29,[2, 2, 2, 2, 3, 5, 7, 11, 13, 17, 67, 311],[2, 3, 5, 7]),
(286859,209,[2, 2, 2, 3, 5, 7, 11, 13, 17, 59, 683],[2, 3, 5, 7]),
(406979,209,[2, 2, 2, 3, 3, 5, 7, 11, 13, 17, 19, 1423],[2, 3, 5, 7]),
(483209,209,[2, 2, 2, 2, 3, 3, 5, 7, 11, 13, 17, 17, 19, 59],[2, 3, 5, 7]),
(314159,209,[2, 2, 2, 2, 2, 3, 5, 7, 11, 13, 17, 43, 281],[2, 3, 5, 7]),
(390389,209,[2, 2, 2, 3, 5, 7, 11, 13, 13, 17, 5741],[2, 3, 5, 7]),
(510509,209,[2, 2, 2, 3, 5, 7, 11, 13, 17, 23, 31, 179],[2, 3, 5, 7])]))))))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem pass18 : coveragePass table seeds 262144 524287 tree18 startState = true := by decide

private def tree19 : CoverageTree :=
(.branch 2
(.branch 3
(.branch 5
(.branch 7
(.branch 11
(.branch 13
(.uniform 0 46)
(.uniform 1 42))
(.uniform 1 40))
(.branch 11
(.branch 13
(.uniform 1 42)
(.uniform 2 42))
(.uniform 2 40)))
(.branch 7
(.branch 11
(.branch 13
(.uniform 1 42)
(.uniform 2 42))
(.uniform 2 40))
(.branch 11
(.uniform 2 40)
(.uniform 3 36))))
(.branch 5
(.branch 7
(.branch 11
(.branch 13
(.uniform 1 42)
(.uniform 2 42))
(.uniform 2 40))
(.branch 11
(.uniform 2 40)
(.uniform 3 40)))
(.branch 7
(.branch 11
(.uniform 2 40)
(.uniform 3 40))
(.branch 11
(.uniform 3 40)
(.uniform 4 36)))))
(.branch 3
(.branch 5
(.branch 7
(.branch 11
(.branch 13
(.uniform 1 46)
(.uniform 2 42))
(.uniform 2 40))
(.branch 11
(.uniform 2 40)
(.uniform 3 40)))
(.branch 7
(.branch 11
(.uniform 2 40)
(.uniform 3 40))
(.branch 11
(.uniform 3 40)
(.uniform 4 36))))
(.branch 5
(.branch 7
(.branch 11
(.branch 13
(.uniform 2 42)
(.uniform 3 42))
(.uniform 3 40))
(.branch 11
(.uniform 3 40)
(.uniform 4 36)))
(.branch 7
(.branch 11
(.uniform 3 40)
(.branch 13
(.uniform 4 40)
(.branch 17
(.uniform 4 40)
(.branch 19
(.uniform 4 40)
(.explicitRows [(776491,1,[2, 2, 2, 3, 5, 11, 13, 17, 19, 181, 601],[2, 3, 5]),
(852721,1,[2, 2, 2, 2, 2, 3, 5, 11, 13, 17, 19, 32797],[2, 3, 5]),
(608191,1,[2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 13, 17, 19, 43, 97],[2, 3, 5]),
(902461,1,[2, 2, 2, 3, 5, 11, 13, 13, 17, 19, 89, 127],[2, 3, 5]),
(978691,241,[2, 2, 2, 3, 5, 11, 13, 17, 19, 29, 59, 101],[2, 3, 5, 11]),
(554269,19,[2, 2, 2, 3, 5, 11, 13, 17, 19, 43, 1289],[2, 3, 5]),
(1042339,19,[2, 2, 2, 3, 5, 11, 13, 17, 19, 211, 929],[2, 3, 5]),
(797809,19,[2, 2, 2, 2, 2, 3, 5, 11, 13, 17, 19, 19, 1511],[2, 3, 5]),
(680239,19,[2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 11, 13, 17, 19, 773],[2, 3, 5]),
(923779,19,[2, 2, 2, 3, 3, 3, 5, 11, 13, 17, 19, 17107],[2, 3, 5]),
(949961,41,[2, 2, 2, 2, 3, 5, 11, 13, 17, 19, 127, 641],[2, 3, 5]),
(831401,41,[2, 2, 2, 2, 3, 3, 5, 5, 11, 13, 17, 19, 4157],[2, 3, 5]),
(1016159,29,[2, 2, 2, 2, 2, 2, 3, 5, 11, 11, 13, 17, 19, 29, 73],[2, 3, 5]),
(651509,29,[2, 2, 2, 3, 3, 3, 5, 11, 13, 17, 19, 67, 127],[2, 3, 5]),
(771629,29,[2, 2, 2, 3, 5, 11, 13, 17, 17, 19, 71, 89],[2, 3, 5]),
(777479,29,[2, 2, 2, 2, 3, 5, 11, 13, 17, 19, 31, 1759],[2, 3, 5]),
(897599,329,[2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 11, 13, 17, 19, 23, 79],[2, 3, 5, 11]),
(532949,29,[2, 2, 2, 3, 5, 5, 11, 13, 17, 19, 37, 277],[2, 3, 5]),
(609179,329,[2, 2, 2, 3, 5, 11, 13, 17, 19, 23, 41, 71],[2, 3, 5, 11])])))))
(.branch 11
(.uniform 4 40)
(.branch 13
(.uniform 5 40)
(.branch 17
(.uniform 5 40)
(.branch 19
(.uniform 5 40)
(.explicitRows [(1021021,1,[2, 2, 2, 3, 5, 7, 11, 13, 17, 19, 97, 277],[2, 3, 5, 7]),
(614041,1,[2, 2, 2, 2, 3, 5, 7, 11, 13, 17, 19, 43, 113],[2, 3, 5, 7]),
(734161,1,[2, 2, 2, 2, 2, 3, 5, 7, 11, 13, 17, 19, 23, 151],[2, 3, 5, 7]),
(587861,71,[2, 2, 2, 3, 3, 5, 7, 11, 13, 17, 19, 2969],[2, 3, 5, 7]),
(705431,41,[2, 2, 2, 2, 3, 5, 7, 11, 11, 11, 13, 17, 19, 53],[2, 3, 5, 7])])))))))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem pass19 : coveragePass table seeds 524288 1048575 tree19 startState = true := by decide

private def tree20 : CoverageTree :=
(.branch 2
(.branch 3
(.branch 5
(.branch 7
(.branch 11
(.branch 13
(.uniform 0 46)
(.uniform 1 42))
(.branch 13
(.uniform 1 42)
(.uniform 2 42)))
(.branch 11
(.branch 13
(.uniform 1 46)
(.uniform 2 42))
(.uniform 2 40)))
(.branch 7
(.branch 11
(.branch 13
(.uniform 1 46)
(.uniform 2 42))
(.uniform 2 40))
(.branch 11
(.uniform 2 40)
(.uniform 3 40))))
(.branch 5
(.branch 7
(.branch 11
(.branch 13
(.uniform 1 46)
(.uniform 2 42))
(.branch 13
(.uniform 2 42)
(.uniform 3 42)))
(.branch 11
(.branch 13
(.uniform 2 42)
(.uniform 3 42))
(.uniform 3 40)))
(.branch 7
(.branch 11
(.branch 13
(.uniform 2 42)
(.uniform 3 42))
(.uniform 3 40))
(.branch 11
(.uniform 3 40)
(.branch 13
(.uniform 4 40)
(.branch 17
(.uniform 4 40)
(.branch 19
(.uniform 4 40)
(.explicitRows [(1180906,76,[3, 5, 7, 11, 13, 17, 19, 421, 683],[3, 5, 7]),
(1301026,76,[3, 5, 5, 7, 11, 13, 17, 19, 29, 29, 83],[3, 5, 7]),
(1490644,64,[3, 3, 3, 3, 5, 7, 11, 13, 17, 19, 71, 239],[3, 5, 7]),
(2023594,34,[3, 5, 7, 11, 13, 17, 19, 53, 89, 179],[3, 5, 7]),
(1616614,34,[3, 5, 7, 11, 13, 17, 19, 538871],[3, 5, 7]),
(1642796,71,[3, 3, 5, 7, 11, 13, 17, 19, 251, 739],[3, 5, 7]),
(1762916,71,[3, 5, 7, 11, 13, 17, 19, 241, 2659],[3, 5, 7]),
(1154726,41,[3, 3, 5, 5, 7, 11, 13, 17, 19, 18329],[3, 5, 7]),
(1768766,41,[3, 5, 7, 11, 13, 17, 19, 31, 20809],[3, 5, 7]),
(1888886,41,[3, 5, 7, 11, 13, 17, 19, 37, 59, 337],[3, 5, 7]),
(1344344,29,[3, 5, 7, 11, 13, 17, 19, 53, 79, 89],[3, 5, 7]),
(1464464,29,[3, 5, 7, 7, 11, 11, 13, 17, 19, 5743],[3, 5, 7]),
(1057484,29,[3, 5, 7, 11, 13, 17, 19, 29, 7951],[3, 5, 7]),
(2078504,29,[3, 3, 5, 7, 11, 13, 17, 19, 296929],[3, 5, 7]),
(1470314,104,[3, 5, 7, 11, 13, 17, 19, 67, 6653],[3, 5, 7]),
(1590434,104,[3, 3, 3, 3, 3, 5, 7, 11, 13, 17, 19, 47, 137],[3, 5, 7])]))))))))
(.branch 3
(.branch 5
(.branch 7
(.branch 11
(.branch 13
(.uniform 1 46)
(.uniform 2 42))
(.branch 13
(.uniform 2 42)
(.uniform 3 42)))
(.branch 11
(.branch 13
(.uniform 2 42)
(.uniform 3 42))
(.uniform 3 40)))
(.branch 7
(.branch 11
(.branch 13
(.uniform 2 46)
(.uniform 3 42))
(.uniform 3 40))
(.branch 11
(.uniform 3 40)
(.branch 13
(.uniform 4 40)
(.branch 17
(.uniform 4 40)
(.branch 19
(.uniform 4 40)
(.explicitRows [(1167321,1,[2, 2, 2, 2, 5, 7, 11, 13, 17, 19, 139, 379],[2, 5, 7]),
(1700271,111,[2, 2, 2, 2, 2, 5, 7, 11, 13, 17, 19, 29, 41, 47],[2, 5, 7, 11]),
(1776501,41,[2, 2, 2, 5, 5, 5, 7, 11, 13, 17, 19, 43, 227],[2, 5, 7]),
(1293291,41,[2, 2, 2, 5, 7, 11, 13, 17, 19, 23, 5623],[2, 5, 7]),
(1966119,29,[2, 2, 2, 2, 5, 7, 11, 13, 17, 19, 199, 751],[2, 5, 7]),
(2086239,309,[2, 2, 2, 2, 2, 2, 5, 7, 11, 13, 17, 19, 23, 31, 59],[2, 5, 7, 11]),
(1478049,69,[2, 2, 2, 2, 2, 2, 5, 5, 7, 11, 13, 17, 19, 41, 103],[2, 5, 7]),
(1071069,69,[2, 2, 2, 5, 7, 11, 13, 17, 19, 107, 829],[2, 5, 7]),
(2092089,69,[2, 2, 2, 2, 5, 7, 11, 11, 13, 17, 19, 15383],[2, 5, 7])])))))))
(.branch 5
(.branch 7
(.branch 11
(.branch 13
(.uniform 2 46)
(.uniform 3 42))
(.uniform 3 40))
(.branch 11
(.uniform 3 40)
(.uniform 4 40)))
(.branch 7
(.branch 11
(.branch 13
(.uniform 3 42)
(.uniform 4 42))
(.uniform 4 40))
(.branch 11
(.uniform 4 40)
(.uniform 5 36))))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem pass20 : coveragePass table seeds 1048576 2097151 tree20 startState = true := by decide

private def tree21 : CoverageTree :=
(.branch 2
(.branch 3
(.branch 5
(.branch 7
(.branch 11
(.branch 13
(.uniform 0 46)
(.uniform 1 46))
(.branch 13
(.uniform 1 46)
(.uniform 2 42)))
(.branch 11
(.branch 13
(.uniform 1 46)
(.uniform 2 42))
(.branch 13
(.uniform 2 42)
(.uniform 3 42))))
(.branch 7
(.branch 11
(.branch 13
(.uniform 1 46)
(.uniform 2 42))
(.branch 13
(.uniform 2 42)
(.uniform 3 42)))
(.branch 11
(.branch 13
(.uniform 2 46)
(.uniform 3 42))
(.uniform 3 40))))
(.branch 5
(.branch 7
(.branch 11
(.branch 13
(.uniform 1 46)
(.uniform 2 46))
(.branch 13
(.uniform 2 46)
(.uniform 3 42)))
(.branch 11
(.branch 13
(.uniform 2 46)
(.uniform 3 42))
(.uniform 3 40)))
(.branch 7
(.branch 11
(.branch 13
(.uniform 2 46)
(.uniform 3 42))
(.uniform 3 40))
(.branch 11
(.branch 13
(.uniform 3 42)
(.uniform 4 42))
(.uniform 4 40)))))
(.branch 3
(.branch 5
(.branch 7
(.branch 11
(.branch 13
(.uniform 1 46)
(.uniform 2 46))
(.branch 13
(.uniform 2 46)
(.uniform 3 42)))
(.branch 11
(.branch 13
(.uniform 2 46)
(.uniform 3 42))
(.uniform 3 40)))
(.branch 7
(.branch 11
(.branch 13
(.uniform 2 46)
(.uniform 3 42))
(.branch 13
(.uniform 3 42)
(.uniform 4 42)))
(.branch 11
(.branch 13
(.uniform 3 42)
(.uniform 4 42))
(.uniform 4 40))))
(.branch 5
(.branch 7
(.branch 11
(.branch 13
(.uniform 2 46)
(.uniform 3 42))
(.branch 13
(.uniform 3 42)
(.uniform 4 42)))
(.branch 11
(.branch 13
(.uniform 3 42)
(.uniform 4 42))
(.uniform 4 40)))
(.branch 7
(.branch 11
(.branch 13
(.uniform 3 46)
(.uniform 4 42))
(.uniform 4 40))
(.branch 11
(.uniform 4 40)
(.branch 13
(.uniform 5 40)
(.branch 17
(.uniform 5 40)
(.branch 19
(.uniform 5 42)
(.explicitRows [(2162161,1,[2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 11, 13, 17, 19, 3347],[2, 3, 5, 7]),
(2238391,1,[2, 2, 2, 2, 3, 3, 5, 7, 11, 13, 17, 19, 21523],[2, 3, 5, 7]),
(3259411,1,[2, 2, 2, 3, 5, 7, 11, 13, 17, 19, 83, 3299],[2, 3, 5, 7]),
(3379531,1,[2, 2, 2, 3, 5, 7, 7, 11, 11, 13, 17, 19, 3823],[2, 3, 5, 7]),
(2771341,181,[2, 2, 2, 3, 5, 7, 7, 11, 13, 17, 19, 28279],[2, 3, 5, 7]),
(3792361,181,[2, 2, 2, 2, 3, 5, 7, 11, 13, 13, 17, 19, 53, 269],[2, 3, 5, 7]),
(3912481,181,[2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 11, 13, 17, 17, 19, 967],[2, 3, 5, 7]),
(2288131,181,[2, 2, 2, 3, 5, 7, 11, 13, 17, 19, 23, 5867],[2, 3, 5, 7]),
(2364361,181,[2, 2, 2, 2, 3, 5, 7, 11, 13, 17, 19, 61, 1181],[2, 3, 5, 7]),
(3385381,181,[2, 2, 2, 3, 5, 7, 11, 13, 17, 19, 89, 3319],[2, 3, 5, 7]),
(3505501,181,[2, 2, 2, 3, 3, 5, 5, 5, 7, 11, 13, 17, 19, 41, 103],[2, 3, 5, 7]),
(2960959,169,[2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 11, 13, 17, 19, 29, 487],[2, 3, 5, 7]),
(3081079,169,[2, 2, 2, 2, 3, 3, 3, 3, 5, 7, 11, 13, 17, 19, 23, 197],[2, 3, 5, 7]),
(4102099,169,[2, 2, 2, 3, 5, 5, 7, 11, 13, 17, 19, 127, 683],[2, 3, 5, 7]),
(4178329,169,[2, 2, 2, 2, 3, 5, 7, 7, 11, 13, 17, 19, 32141],[2, 3, 5, 7]),
(2553979,169,[2, 2, 2, 3, 5, 7, 7, 7, 11, 13, 17, 19, 47, 73],[2, 3, 5, 7]),
(2674099,169,[2, 2, 2, 3, 3, 5, 5, 7, 11, 11, 13, 17, 19, 1117],[2, 3, 5, 7]),
(3695119,169,[2, 2, 2, 2, 2, 3, 5, 7, 11, 13, 17, 19, 97, 907],[2, 3, 5, 7]),
(3086929,139,[2, 2, 2, 2, 2, 3, 3, 5, 7, 11, 13, 17, 19, 97, 211],[2, 3, 5, 7]),
(3207049,139,[2, 2, 2, 2, 3, 5, 5, 7, 7, 7, 11, 13, 17, 19, 541],[2, 3, 5, 7]),
(3233231,71,[2, 2, 2, 2, 2, 3, 3, 5, 7, 11, 13, 17, 19, 22453],[2, 3, 5, 7]),
(2750021,71,[2, 2, 2, 3, 3, 5, 7, 11, 13, 17, 19, 43, 1511],[2, 3, 5, 7]),
(2826251,71,[2, 2, 2, 3, 3, 3, 3, 5, 5, 5, 5, 7, 11, 13, 17, 19, 61],[2, 3, 5, 7]),
(3847271,71,[2, 2, 2, 2, 3, 5, 7, 11, 13, 17, 19, 53, 59, 61],[2, 3, 5, 7]),
(3967391,71,[2, 2, 2, 2, 2, 2, 3, 5, 7, 11, 13, 17, 17, 19, 19, 157],[2, 3, 5, 7]),
(3359201,41,[2, 2, 2, 2, 2, 2, 3, 5, 5, 7, 11, 11, 13, 17, 19, 661],[2, 3, 5, 7]),
(2527799,29,[2, 2, 2, 2, 3, 5, 5, 7, 11, 13, 17, 19, 43, 383],[2, 3, 5, 7]),
(3548819,659,[2, 2, 2, 3, 5, 7, 11, 13, 17, 19, 31, 37, 283],[2, 3, 5, 7, 11]),
(3668939,29,[2, 2, 2, 3, 3, 5, 7, 11, 13, 17, 19, 109, 1061],[2, 3, 5, 7]),
(2645369,209,[2, 2, 2, 2, 3, 3, 5, 7, 11, 13, 17, 19, 23, 1307],[2, 3, 5, 7])])))))))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem pass21 : coveragePass table seeds 2097152 4194303 tree21 startState = true := by decide

private def tree22 : CoverageTree :=
(.branch 2
(.branch 3
(.branch 5
(.branch 7
(.branch 11
(.branch 13
(.uniform 0 52)
(.uniform 1 46))
(.branch 13
(.uniform 1 46)
(.uniform 2 46)))
(.branch 11
(.branch 13
(.uniform 1 46)
(.uniform 2 46))
(.branch 13
(.uniform 2 46)
(.uniform 3 42))))
(.branch 7
(.branch 11
(.branch 13
(.uniform 1 46)
(.uniform 2 46))
(.branch 13
(.uniform 2 46)
(.uniform 3 42)))
(.branch 11
(.branch 13
(.uniform 2 46)
(.uniform 3 42))
(.branch 13
(.uniform 3 42)
(.uniform 4 42)))))
(.branch 5
(.branch 7
(.branch 11
(.branch 13
(.uniform 1 52)
(.uniform 2 46))
(.branch 13
(.uniform 2 46)
(.uniform 3 42)))
(.branch 11
(.branch 13
(.uniform 2 46)
(.uniform 3 42))
(.branch 13
(.uniform 3 42)
(.uniform 4 42))))
(.branch 7
(.branch 11
(.branch 13
(.uniform 2 46)
(.uniform 3 42))
(.branch 13
(.uniform 3 42)
(.uniform 4 42)))
(.branch 11
(.branch 13
(.uniform 3 46)
(.uniform 4 42))
(.uniform 4 40)))))
(.branch 3
(.branch 5
(.branch 7
(.branch 11
(.branch 13
(.uniform 1 52)
(.uniform 2 46))
(.branch 13
(.uniform 2 46)
(.uniform 3 42)))
(.branch 11
(.branch 13
(.uniform 2 46)
(.uniform 3 42))
(.branch 13
(.uniform 3 46)
(.uniform 4 42))))
(.branch 7
(.branch 11
(.branch 13
(.uniform 2 46)
(.uniform 3 46))
(.branch 13
(.uniform 3 46)
(.uniform 4 42)))
(.branch 11
(.branch 13
(.uniform 3 46)
(.uniform 4 42))
(.uniform 4 40))))
(.branch 5
(.branch 7
(.branch 11
(.branch 13
(.uniform 2 46)
(.uniform 3 46))
(.branch 13
(.uniform 3 46)
(.uniform 4 42)))
(.branch 11
(.branch 13
(.uniform 3 46)
(.uniform 4 42))
(.branch 13
(.uniform 4 42)
(.uniform 5 42))))
(.branch 7
(.branch 11
(.branch 13
(.uniform 3 46)
(.uniform 4 42))
(.branch 13
(.uniform 4 42)
(.uniform 5 42)))
(.branch 11
(.branch 13
(.uniform 4 42)
(.uniform 5 42))
(.uniform 5 40))))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem pass22 : coveragePass table seeds 4194304 8388607 tree22 startState = true := by decide

theorem finite_coverage (n : ℕ) (hn : eligible n) (small : n<2^23) (no : n ∉ seeds) :
    ∃ m M, liftAt n m M := by
  have n2 : 2≤n := by
    have pos := hn.1
    by_contra! h
    have e : n=1 := by omega
    subst n
    exact no (List.Mem.head _)
  by_cases h1 : n≤3
  · exact coverage_sound table seeds table_ok 2 3 n n2 hn no (by omega) h1 tree1 startState (start_describes n) pass1
  by_cases h2 : n≤7
  · exact coverage_sound table seeds table_ok 4 7 n n2 hn no (by omega) h2 tree2 startState (start_describes n) pass2
  by_cases h3 : n≤15
  · exact coverage_sound table seeds table_ok 8 15 n n2 hn no (by omega) h3 tree3 startState (start_describes n) pass3
  by_cases h4 : n≤31
  · exact coverage_sound table seeds table_ok 16 31 n n2 hn no (by omega) h4 tree4 startState (start_describes n) pass4
  by_cases h5 : n≤63
  · exact coverage_sound table seeds table_ok 32 63 n n2 hn no (by omega) h5 tree5 startState (start_describes n) pass5
  by_cases h6 : n≤127
  · exact coverage_sound table seeds table_ok 64 127 n n2 hn no (by omega) h6 tree6 startState (start_describes n) pass6
  by_cases h7 : n≤255
  · exact coverage_sound table seeds table_ok 128 255 n n2 hn no (by omega) h7 tree7 startState (start_describes n) pass7
  by_cases h8 : n≤511
  · exact coverage_sound table seeds table_ok 256 511 n n2 hn no (by omega) h8 tree8 startState (start_describes n) pass8
  by_cases h9 : n≤1023
  · exact coverage_sound table seeds table_ok 512 1023 n n2 hn no (by omega) h9 tree9 startState (start_describes n) pass9
  by_cases h10 : n≤2047
  · exact coverage_sound table seeds table_ok 1024 2047 n n2 hn no (by omega) h10 tree10 startState (start_describes n) pass10
  by_cases h11 : n≤4095
  · exact coverage_sound table seeds table_ok 2048 4095 n n2 hn no (by omega) h11 tree11 startState (start_describes n) pass11
  by_cases h12 : n≤8191
  · exact coverage_sound table seeds table_ok 4096 8191 n n2 hn no (by omega) h12 tree12 startState (start_describes n) pass12
  by_cases h13 : n≤16383
  · exact coverage_sound table seeds table_ok 8192 16383 n n2 hn no (by omega) h13 tree13 startState (start_describes n) pass13
  by_cases h14 : n≤32767
  · exact coverage_sound table seeds table_ok 16384 32767 n n2 hn no (by omega) h14 tree14 startState (start_describes n) pass14
  by_cases h15 : n≤65535
  · exact coverage_sound table seeds table_ok 32768 65535 n n2 hn no (by omega) h15 tree15 startState (start_describes n) pass15
  by_cases h16 : n≤131071
  · exact coverage_sound table seeds table_ok 65536 131071 n n2 hn no (by omega) h16 tree16 startState (start_describes n) pass16
  by_cases h17 : n≤262143
  · exact coverage_sound table seeds table_ok 131072 262143 n n2 hn no (by omega) h17 tree17 startState (start_describes n) pass17
  by_cases h18 : n≤524287
  · exact coverage_sound table seeds table_ok 262144 524287 n n2 hn no (by omega) h18 tree18 startState (start_describes n) pass18
  by_cases h19 : n≤1048575
  · exact coverage_sound table seeds table_ok 524288 1048575 n n2 hn no (by omega) h19 tree19 startState (start_describes n) pass19
  by_cases h20 : n≤2097151
  · exact coverage_sound table seeds table_ok 1048576 2097151 n n2 hn no (by omega) h20 tree20 startState (start_describes n) pass20
  by_cases h21 : n≤4194303
  · exact coverage_sound table seeds table_ok 2097152 4194303 n n2 hn no (by omega) h21 tree21 startState (start_describes n) pass21
  by_cases h22 : n≤8388607
  · exact coverage_sound table seeds table_ok 4194304 8388607 n n2 hn no (by omega) h22 tree22 startState (start_describes n) pass22
  omega

end SunCoverage
theorem OMA.solution : OMA.R_oeis_a229130_R2.H2 := SunCoverage.finite_coverage
