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

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem band23 : bandTest 23 23 8 17 41 := replay_pass (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem band24 : bandTest 24 26 9 17 43 := replay_pass (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem band27 : bandTest 27 30 10 17 47 := replay_pass (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem band31 : bandTest 31 41 12 19 67 := replay_pass (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem band42 : bandTest 42 68 12 29 103 := replay_pass (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem band69 : bandTest 69 155 15 47 233 := replay_pass (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem band156 : bandTest 156 528 15 109 761 := replay_pass (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem band529 : bandTest 529 2047 13 383 2887 := replay_pass (by decide)

theorem above_power23 (n : ℕ) (hn : 2^23 ≤ n) : ∃ m M, liftAt n m M := by
  have pos : 2 ≤ n := by omega
  have lo : 23 ≤ n.log2 := by
    by_contra! h
    exact (Nat.not_lt_of_ge hn) ((Nat.log2_lt (by omega)).mp h)
  by_cases h23 : n.log2 ≤ 23
  · exact by_band n 23 23 8 17 41 pos (by omega) h23 band23
  by_cases h26 : n.log2 ≤ 26
  · exact by_band n 24 26 9 17 43 pos (by omega) h26 band24
  by_cases h30 : n.log2 ≤ 30
  · exact by_band n 27 30 10 17 47 pos (by omega) h30 band27
  by_cases h41 : n.log2 ≤ 41
  · exact by_band n 31 41 12 19 67 pos (by omega) h41 band31
  by_cases h68 : n.log2 ≤ 68
  · exact by_band n 42 68 12 29 103 pos (by omega) h68 band42
  by_cases h155 : n.log2 ≤ 155
  · exact by_band n 69 155 15 47 233 pos (by omega) h155 band69
  by_cases h528 : n.log2 ≤ 528
  · exact by_band n 156 528 15 109 761 pos (by omega) h528 band156
  by_cases h2047 : n.log2 ≤ 2047
  · exact by_band n 529 2047 13 383 2887 pos (by omega) h2047 band529
  exact large_lift_certificate n (by omega)

end SunPath
theorem OMA.solution : OMA.R_oeis_a229130_R2.H3 := fun n h _ => SunPath.above_power23 n h
