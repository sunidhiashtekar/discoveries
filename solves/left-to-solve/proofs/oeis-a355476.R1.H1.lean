import OMAReductions.R_oeis_a355476_R1
import Mathlib


/-!
# Recurrence via large visit counts at smaller bases

The first hypothesis isolates the exact factorial bound from multiplying the transition
ratios. The second asks for the quantitative transfer obtained by applying the divisor-count
rule to two families of prime multiples. The assembly uses the recurrence dichotomy of
@jh005479-sudo, adapted from their public proof at commit
1eb04f90bc656d2cf6d5167d058c406143988d52, with their local first-visit and padding lemmas.
-/

namespace DivisorMultiplicityCriterion
open OMA.S_oeis_a355476 Nat Finset

private theorem propagate_recurrence :
    (∃ m : ℕ, ∀ B, ∃ i ≥ B, a (i+1) = m) → OMA.R_oeis_a355476_R1.H1 := by
  let past : ℕ → List ℕ := fun
    | 0 => []
    | n+1 => terms n

  let val (n:ℕ) : ℕ := a (n+1)
  let cnt (n x:ℕ) := (past n).count x

  have past_step (n:ℕ) : past (n+1)=val n::past n := by cases n <;> rfl

  have rule (n:ℕ) : val (n+1)=if cnt n (val n)=0 then (val n).divisors.card else (cnt n (val n)+1)*val n := by
    change OMA.S_oeis_a355476.next (past (n+1))=_
    rw [past_step]
    by_cases e:(past n).count (val n)=0 <;> simp [OMA.S_oeis_a355476.next,cnt,e]

  have positive (n:ℕ) : 0< val n := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [rule];split_ifs
      · exact card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr ih.ne'⟩
      · positivity

  have count_step (n x:ℕ) : cnt (n+1) x=cnt n x+(if val n=x then 1 else 0) := by
    dsimp [cnt];rw [past_step];by_cases e:val n=x
    · simp [e]
    · simp [e]

  have mem_past (n x:ℕ) : x∈past n ↔ ∃i< n,val i=x := by
    induction n with
    | zero => simp [past]
    | succ n ih =>
      rw [past_step,List.mem_cons,ih]
      constructor
      · rintro (e|⟨i,hi,e⟩)
        · exact ⟨n,by omega,e.symm⟩
        · exact ⟨i,by omega,e⟩
      · rintro ⟨i,hi,e⟩
        by_cases eqn:i=n
        · subst i;exact Or.inl e.symm
        · exact Or.inr ⟨i,by omega,e⟩

  have count_pos (n x:ℕ) : 0< cnt n x ↔ ∃i< n,val i=x := List.count_pos_iff.trans (mem_past ..)

  have count_monotone (x:ℕ) : Monotone (fun n => cnt n x) := by
    apply monotone_nat_of_le_succ;intro n;rw [count_step];omega

  have first_div (x:ℕ) (seen:∃i,val i=x) : ∃n,val n=x ∧ val (n+1)=x.divisors.card := by
    classical
    let n := Nat.find seen
    have e : val n=x := Nat.find_spec seen
    have fresh : cnt n x=0 := by
      by_contra! h
      obtain ⟨i,ib,eqn⟩ := (count_pos n x).mp (by omega)
      exact Nat.find_min seen ib eqn
    exact ⟨n,e,by rw [rule,e,fresh,if_pos rfl]⟩

  have counts_grow {x:ℕ} (often:∀B,∃i≥ B,val i=x) (k:ℕ) : ∃n,k≤ cnt n x := by
    induction k with
    | zero => exact ⟨0,by omega⟩
    | succ k ih =>
      obtain ⟨n,b⟩ := ih
      obtain ⟨j,jn,e⟩ := often n
      have c : cnt n x≤ cnt j x := count_monotone x jn
      exact ⟨j+1,by rw [count_step,e,if_pos rfl];omega⟩

  have finite_multiple {x k:ℕ} (h:∃n,k≤ cnt n x) (kb:2≤ k) : ∃j,val j=k*x := by
    classical
    let i := Nat.find h
    have ip : 0< i := by
      by_contra! notpos
      have iz : i=0 := by omega
      have lo : k≤ cnt i x := Nat.find_spec h
      rw [iz] at lo
      change k≤0 at lo
      omega
    obtain ⟨t,et⟩ := Nat.exists_eq_succ_of_ne_zero ip.ne'
    have below : cnt t x< k := Nat.lt_of_not_ge (Nat.find_min h (show t< i by omega))
    have top : k≤ cnt (t+1) x := by have a : k≤ cnt i x := Nat.find_spec h;rw [et] at a;exact a
    rw [count_step] at top
    split_ifs at top with e
    · exact ⟨t+1,by rw [rule,e,if_neg (by omega : cnt t x≠0),show cnt t x+1=k by omega]⟩
    · omega

  have multiply_seen {x:ℕ} (often:∀B,∃i≥ B,val i=x) {k:ℕ} (kb:2≤ k) : ∃j,val j=k*x :=
    finite_multiple (counts_grow often k) kb

  have tau_power {p:ℕ} (pp:p.Prime) (k:ℕ) : (p^k).divisors.card=k+1 := by
    simp [Nat.divisors_prime_pow pp]

  have tau_prime {p:ℕ} (pp:p.Prime) : p.divisors.card=2 := by
    simpa using tau_power pp 1

  have padded (m:ℕ) (mp:0< m) : ∃u s:ℕ,0< u ∧ m∣u ∧ u.divisors.card=2^s := by
    let r := primorial m
    let E := 2^m-1
    have epos : 0< E := by have := m.lt_two_pow_self;dsimp [E];omega
    have zero : r≠0 := primorial_ne_zero _
    have md : m∣r^m := (Nat.dvd_pow_self_iff mp.ne' zero).mpr (by
      intro p hp
      obtain ⟨pp,div,_⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr ⟨pp,pp.dvd_primorial_iff.mpr (Nat.le_of_dvd mp div),zero⟩)
    have eplus : E+1=2^m := by dsimp [E];have := Nat.one_le_two_pow (n:=m);omega
    have cnt : (r^E).divisors.card=(2^m)^r.primeFactors.card := by
      rw [Nat.card_divisors (pow_ne_zero _ zero),Nat.primeFactors_pow r epos.ne']
      calc
        _ = ∏p∈r.primeFactors,2^m := by
          apply prod_congr rfl
          intro p hp
          obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hp
          have one := Nat.factorization_eq_one_of_squarefree (squarefree_primorial m) pp pd
          rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,one,mul_one,eplus]
        _ = _ := by simp
    exact ⟨r^E,m*r.primeFactors.card,Nat.pos_of_ne_zero (pow_ne_zero _ zero),
      md.trans (pow_dvd_pow _ (show m≤ E by dsimp [E];have := m.lt_two_pow_self;omega)),
      cnt.trans (pow_mul ..).symm⟩

  have seen_multiple {x v:ℕ} (_xp:0< x) (often:∀B,∃i≥ B,val i=x) (vp:0< v) (dv:x∣v) :
      ∃i,val i=v := by
    obtain ⟨k,e⟩ := dv
    by_cases k1:k=1
    · obtain ⟨i,_,eqn⟩ := often 0;exact ⟨i,by simpa only [e,k1,mul_one] using eqn⟩
    · have kn:k≠0 := by intro z;rw [e,z,mul_zero] at vp;omega
      simpa only [e,Nat.mul_comm x k] using multiply_seen often (show 2≤ k by omega)

  have image_often {m:ℕ} (inputs:∀B,∃x> B,(∃j,val j=x) ∧ x.divisors.card=m) :
      ∀B,∃j≥ B,val j=m := by
    intro B
    let bound := ∑i∈range B,val i
    obtain ⟨x,lb,seen,num⟩ := inputs bound
    obtain ⟨n,e,after⟩ := first_div _ seen
    have large : B≤ n := by
      by_contra! small
      have := Finset.single_le_sum (f:=val) (fun i _ => Nat.zero_le _) (mem_range.mpr small)
      change val n≤ bound at this
      omega
    exact ⟨n+1,by omega,after.trans num⟩

  have recover_two {m:ℕ} (mp:0< m) (often:∀B,∃i≥ B,val i=m) : ∀B,∃i≥ B,val i=2 := by
    obtain ⟨u,s,up,mu,du⟩ := padded m mp
    have twopow : ∀B,∃i≥ B,val i=2^(s+1) := by
      apply image_often
      intro B
      obtain ⟨q,lb,pq⟩ := Nat.exists_infinite_primes (B+u+1)
      have high : B< u*q := by have := Nat.le_mul_of_pos_left q up;omega
      have cop := pq.coprime_iff_not_dvd.mpr (fun h => (by have := Nat.le_of_dvd up h;omega : False))
      exact ⟨u*q,high,seen_multiple mp often (Nat.mul_pos up pq.pos) (mu.trans (dvd_mul_right ..)),by
        rw [cop.symm.card_divisors_mul,du,tau_prime pq,pow_succ]⟩
    apply image_often
    intro B
    obtain ⟨p,lb,pp⟩ := Nat.exists_infinite_primes (B+s+4)
    have ep : s+1≤ p-1 := by omega
    have power := seen_multiple (by positivity : 0<2^(s+1)) twopow (by positivity : 0<2^(p-1)) (pow_dvd_pow 2 ep)
    obtain ⟨n,_,later⟩ := first_div _ power
    refine ⟨p,by omega,⟨n+1,?_⟩,tau_prime pp⟩
    rw [later,tau_power Nat.prime_two];omega

  have propagate {m:ℕ} (mp:0< m) (often:∀B,∃i≥ B,val i=m) :
      ∀v:ℕ,2≤ v → ∀B,∃i≥ B,val i=v := by
    have twos := recover_two mp often
    have all (v:ℕ) (hv:2≤ v) : ∃i,val i=v := by
      have seen := seen_multiple (by decide : 0<2) twos (by positivity : 0<2^(v-1))
        (dvd_pow_self 2 (by omega : v-1≠0))
      obtain ⟨n,_,after⟩ := first_div _ seen
      exact ⟨n+1,by rw [after,tau_power Nat.prime_two];omega⟩
    intro v hv
    apply image_often
    intro B
    obtain ⟨p,lb,pp⟩ := Nat.exists_infinite_primes (B+2)
    have grow := Nat.le_self_pow (by omega : v-1≠0) p
    exact ⟨p^(v-1),by omega,all _ (by omega),by rw [tau_power pp];omega⟩

  have visits_iff (x:ℕ) :
      (∀B,∃i≥ B,val i=x) ↔ Set.Infinite {n:ℕ | 1≤ n ∧ a n=x} := by
    constructor
    · intro inf
      apply Set.infinite_of_forall_exists_gt
      intro b
      obtain ⟨i,ib,e⟩ := inf b
      exact ⟨i+1,⟨by omega,e⟩,by omega⟩
    · intro h b
      obtain ⟨i,⟨ip,e⟩,ib⟩ := h.exists_gt b
      exact ⟨i-1,by omega,by change a (i-1+1)=x;simpa only [Nat.sub_add_cancel ip] using e⟩

  rintro ⟨m,oft⟩ v hv
  obtain ⟨i,_,e⟩ := oft 0
  exact (visits_iff _).mp (propagate (e ▸ positive _) oft _ hv)

/-- At arbitrarily large bases, a realized visit count offsets the first-visit drop. -/
def H1 : Prop :=
  let pastTerms : ℕ → List ℕ := fun | 0 => [] | n+1 => terms n
  ∀ f : ℕ → ℕ, (∀ n x, (pastTerms n).count x ≤ f x) →
  ∀ B : ℕ, ∃ n x : ℕ, B < x ∧ x < x.divisors.card * ((pastTerms n).count x).factorial

/-- Transfer a realized factorial bound to a strictly smaller base with at least the same score. -/
def H2 : Prop :=
  let pastTerms : ℕ → List ℕ := fun | 0 => [] | n+1 => terms n
  let height (x : ℕ) := max 1 x.log2.log2
  let score (x k : ℕ) := max (height x / 4) (k.log2^2 / height x)
  ∃ B : ℕ, ∀ x k : ℕ, B < x → x < x.divisors.card * k.factorial →
  (∃ n, k ≤ (pastTerms n).count x) → ∃ y l : ℕ, y < x ∧ y < y.divisors.card * l.factorial ∧
    (∃ n, l ≤ (pastTerms n).count y) ∧ score x k ≤ score y l

theorem main : H1 → H2 → OMA.R_oeis_a355476_R1.H1 := by
  intro seed step
  let pastTerms : ℕ → List ℕ := fun | 0 => [] | n+1 => terms n
  let height (x : ℕ) := max 1 x.log2.log2
  let score (x k : ℕ) := max (height x / 4) (k.log2^2 / height x)
  apply propagate_recurrence
  by_contra! stop
  choose last ended using stop
  have count_le (n x : ℕ) : (pastTerms n).count x ≤ last x := by
    induction n with
    | zero => simp [pastTerms]
    | succ n ih =>
      have step' : pastTerms (n+1) = a (n+1) :: pastTerms n := by cases n <;> rfl
      by_cases h : n < last x
      · have len : ∀ t, (pastTerms t).length = t := by
          intro t
          induction t with
          | zero => rfl
          | succ t ih =>
            have e : pastTerms (t+1) = a (t+1) :: pastTerms t := by cases t <;> rfl
            simp [e, ih]
        calc
          (pastTerms (n+1)).count x ≤ (pastTerms (n+1)).length := List.count_le_length ..
          _ = n+1 := len (n+1)
          _ ≤ last x := h
      · simpa [step', ended x n (by omega)] using ih
  obtain ⟨B,down⟩ := step
  let cap := ∑ i ∈ range (B+1), (height i + (last i)^2)
  have bound (x : ℕ) : ∀ k, x < x.divisors.card * k.factorial →
      (∃ n, k ≤ (pastTerms n).count x) → score x k ≤ cap := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro k good seen
      by_cases small : x ≤ B
      · obtain ⟨n,hk⟩ := seen
        have kl : k ≤ last x := hk.trans (count_le n x)
        have sq : k.log2^2 ≤ (last x)^2 := Nat.pow_le_pow_left ((Nat.log2_le_self k).trans kl) 2
        apply le_trans _ (Finset.single_le_sum (f := fun i => height i + (last i)^2)
          (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le small)))
        unfold score
        exact max_le (by have := Nat.div_le_self (height x) 4; omega)
          (by have := Nat.div_le_self (k.log2^2) (height x); omega)
      · obtain ⟨y,l,hy,hg,hs,hscore⟩ := down x k (by omega) good seen
        exact hscore.trans (ih y hy l hg hs)
  obtain ⟨n,x,hx,good⟩ := seed last count_le (2^(2^(4*(cap+1))))
  have lg {u v : ℕ} (h : u ≤ v) : u.log2 ≤ v.log2 := by
    simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b:=2) h)
  have big := lg (lg hx.le)
  simp only [Nat.log2_two_pow] at big
  have hs := bound x ((pastTerms n).count x) good ⟨n,le_rfl⟩
  have hh := le_max_right 1 x.log2.log2
  have bottom := le_max_left (height x / 4) (((pastTerms n).count x).log2^2 / height x)
  change height x / 4 ≤ score x ((pastTerms n).count x) at bottom
  change x.log2.log2 ≤ height x at hh
  omega

end DivisorMultiplicityCriterion


namespace DivisorMultiplicity
open OMA.S_oeis_a355476

def past : ℕ → List ℕ
  | 0 => []
  | n+1 => terms n

def value (n : ℕ) : ℕ := a (n+1)

theorem past_step (n : ℕ) : past (n+1) = value n :: past n := by
  cases n <;> rfl

theorem walk_rule (n : ℕ) : value (n+1) =
    if (past n).count (value n) = 0 then (value n).divisors.card
    else ((past n).count (value n) + 1) * value n := by
  change OMA.S_oeis_a355476.next (past (n+1)) = _
  rw [past_step]
  by_cases h : (past n).count (value n) = 0 <;> simp [OMA.S_oeis_a355476.next, h]

theorem value_pos (n : ℕ) : 0 < value n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [walk_rule]
    split_ifs
    · exact Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr ih.ne'⟩
    · positivity

def weight (x c : ℕ) : ℚ :=
  if c = 0 then 1 else (x.divisors.card : ℚ) * c.factorial / x

/-- Multiplying the ratios contributed by each distinct visited value. -/
theorem visit_product (n : ℕ) (s : Finset ℕ) (cover : ∀ x ∈ past n, x ∈ s) :
    (value n : ℚ) = ∏ x ∈ s, weight x ((past n).count x) := by
  induction n with
  | zero => simp [value, a, terms, past, weight]
  | succ n ih =>
    classical
    have hx : value n ∈ s := cover _ (by rw [past_step]; exact List.mem_cons_self)
    have sub : ∀ x ∈ past n, x ∈ s := fun x h => cover x (by rw [past_step]; exact List.mem_cons_of_mem _ h)
    have prev := ih sub
    rw [← Finset.mul_prod_erase _ _ hx] at prev ⊢
    have rest : (∏ i ∈ s.erase (value n), weight i ((past (n+1)).count i)) =
        ∏ i ∈ s.erase (value n), weight i ((past n).count i) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hne := (Finset.mem_erase.mp hi).1
      simp [past_step, Ne.symm hne]
    rw [rest, past_step, List.count_cons_self]
    have xpos : (value n : ℚ) ≠ 0 := by exact_mod_cast (value_pos n).ne'
    by_cases hz : (past n).count (value n) = 0
    · rw [hz] at prev ⊢
      rw [show weight (value n) 0 = 1 by rfl, one_mul] at prev
      rw [walk_rule, if_pos hz, ← prev]
      simp [weight, xpos]
    · rw [walk_rule, if_neg hz, Nat.cast_mul, prev]
      simp only [weight, if_neg hz, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, Nat.add_one_ne_zero, if_false]
      ring

theorem unbounded_values_of_caps (f : ℕ → ℕ)
    (cap : ∀ n x, (past n).count x ≤ f x) : ∀ B, ∃ n, B < value n := by
  intro B
  by_contra! bounded
  let s := Finset.range (B+1)
  let N := (∑ i ∈ s, f i) + 1
  have cover : ∀ n x, x ∈ past n → x ∈ s := by
    intro n
    induction n with
    | zero => simp [past]
    | succ n ih =>
      intro x hx
      rw [past_step, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (bounded _))
      · exact ih _ hx
  have len : ∀ n, (past n).length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [past_step, ih]
  have small : (past N).toFinset ⊆ s := fun x hx => cover N x (List.mem_toFinset.mp hx)
  have hsum := Finset.sum_le_sum (s := (past N).toFinset) (fun x _ => cap N x)
  have hsum' := Finset.sum_le_sum_of_subset_of_nonneg (f := f) small (fun _ _ _ => Nat.zero_le _)
  rw [List.sum_toFinset_count_eq_length, len] at hsum
  have := hsum.trans hsum'
  dsimp [N] at this
  omega

/-- Under finite visit caps there are arbitrarily large bases whose actual prefix counts
have factorial large enough to outweigh the divisor-count drop on their first visit. -/
theorem factorial_seed (f : ℕ → ℕ) (cap : ∀ n x, (past n).count x ≤ f x) :
    ∀ B : ℕ, ∃ n x : ℕ, B < x ∧ x < x.divisors.card * ((past n).count x).factorial := by
  classical
  intro B
  by_contra! small
  let low := Finset.range (B+1)
  let g (x : ℕ) := 1 + x.divisors.card * (f x).factorial
  let lim := ∏ x ∈ low, g x
  obtain ⟨n,hn⟩ := unbounded_values_of_caps f cap lim
  let s := low ∪ (past n).toFinset
  have hcover : ∀ x ∈ past n, x ∈ s := fun x hx =>
    Finset.mem_union_right _ (List.mem_toFinset.mpr hx)
  have hprod := visit_product n s hcover
  have hlow : low ⊆ s := Finset.subset_union_left
  have hbnd : (value n : ℚ) ≤ lim := calc
    _ = _ := hprod
    _ ≤ ∏ x ∈ s, (if x ∈ low then (g x : ℚ) else 1) := by
      apply Finset.prod_le_prod
      · intro x _
        unfold weight
        split <;> positivity
      · intro x _
        by_cases hz : (past n).count x = 0
        · rw [hz, show weight x 0 = 1 by rfl]
          by_cases h : x ∈ low <;> simp [h,g] <;> positivity
        · have xp : 0 < x := by
            by_contra! h
            have hx : x ∈ past n := List.count_pos_iff.mp (by omega)
            have nozero : ∀ t, 0 ∉ past t := by
              intro t
              induction t with
              | zero => simp [past]
              | succ t ih => simp [past_step, Ne.symm (value_pos t).ne', ih]
            exact nozero n (by simpa [Nat.eq_zero_of_le_zero h] using hx)
          have xpos : (0:ℚ) < x := by exact_mod_cast xp
          simp only [weight, if_neg hz]
          by_cases hx : x ∈ low
          · rw [if_pos hx, div_le_iff₀ xpos]
            exact_mod_cast (show x.divisors.card * ((past n).count x).factorial ≤ g x * x from
              calc
                _ ≤ x.divisors.card * (f x).factorial :=
                  Nat.mul_le_mul_left _ (Nat.factorial_le (cap n x))
                _ ≤ g x := by dsimp [g]; omega
                _ ≤ _ := Nat.le_mul_of_pos_right _ xp)
          · rw [if_neg hx, div_le_iff₀ xpos, one_mul]
            exact_mod_cast small n x (by simpa [low] using hx)
    _ = ∏ x ∈ low, (g x : ℚ) := by
      rw [← Finset.prod_filter]
      congr 1
      ext x
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hx => ⟨hlow hx, hx⟩⟩
    _ = _ := by simp [lim]
  exact (not_lt_of_ge (by exact_mod_cast hbnd : value n ≤ lim)) hn

end DivisorMultiplicity


/-! The first-visit and finite-multiple arguments are adapted from @jh005479-sudo's
public recurrence dichotomy, commit 1eb04f90bc656d2cf6d5167d058c406143988d52. -/
namespace DivisorMultiplicityPacket
open OMA.S_oeis_a355476 Nat Finset

/-- A family of distinct multipliers leading to a common divisor count gives
one distinct occurrence per member, including when a product was visited earlier. -/
theorem packet {x k y : ℕ} (hx : 0 < x) (P : Finset ℕ)
    (hm : ∀ p ∈ P, 2 ≤ p ∧ p ≤ k ∧ (p*x).divisors.card = y)
    (hk : ∃ n, k ≤ ((match n with | 0 => [] | n+1 => terms n) : List ℕ).count x) :
    ∃ n, P.card ≤ ((match n with | 0 => [] | n+1 => terms n) : List ℕ).count y := by
  classical
  let past : ℕ → List ℕ := fun
    | 0 => []
    | n+1 => terms n

  let val (n:ℕ) : ℕ := a (n+1)
  let cnt (n x:ℕ) := (past n).count x

  have past_step (n:ℕ) : past (n+1)=val n::past n := by cases n <;> rfl

  have rule (n:ℕ) : val (n+1)=if cnt n (val n)=0 then (val n).divisors.card else (cnt n (val n)+1)*val n := by
    change OMA.S_oeis_a355476.next (past (n+1))=_
    rw [past_step]
    by_cases e:(past n).count (val n)=0 <;> simp [OMA.S_oeis_a355476.next,cnt,e]

  have count_step (n x:ℕ) : cnt (n+1) x=cnt n x+(if val n=x then 1 else 0) := by
    dsimp [cnt];rw [past_step];by_cases e:val n=x
    · simp [e]
    · simp [e]

  have mem_past (n x:ℕ) : x∈past n ↔ ∃i< n,val i=x := by
    induction n with
    | zero => simp [past]
    | succ n ih =>
      rw [past_step,List.mem_cons,ih]
      constructor
      · rintro (e|⟨i,hi,e⟩)
        · exact ⟨n,by omega,e.symm⟩
        · exact ⟨i,by omega,e⟩
      · rintro ⟨i,hi,e⟩
        by_cases eqn:i=n
        · subst i;exact Or.inl e.symm
        · exact Or.inr ⟨i,by omega,e⟩

  have count_pos (n x:ℕ) : 0< cnt n x ↔ ∃i< n,val i=x := List.count_pos_iff.trans (mem_past ..)

  have first_div (x:ℕ) (seen:∃i,val i=x) : ∃n,val n=x ∧ val (n+1)=x.divisors.card := by
    classical
    let n := Nat.find seen
    have e : val n=x := Nat.find_spec seen
    have fresh : cnt n x=0 := by
      by_contra! h
      obtain ⟨i,ib,eqn⟩ := (count_pos n x).mp (by omega)
      exact Nat.find_min seen ib eqn
    exact ⟨n,e,by rw [rule,e,fresh,if_pos rfl]⟩

  have finite_multiple {x k:ℕ} (h:∃n,k≤ cnt n x) (kb:2≤ k) : ∃j,val j=k*x := by
    classical
    let i := Nat.find h
    have ip : 0< i := by
      by_contra! notpos
      have iz : i=0 := by omega
      have lo : k≤ cnt i x := Nat.find_spec h
      rw [iz] at lo
      change k≤0 at lo
      omega
    obtain ⟨t,et⟩ := Nat.exists_eq_succ_of_ne_zero ip.ne'
    have below : cnt t x< k := Nat.lt_of_not_ge (Nat.find_min h (show t< i by omega))
    have top : k≤ cnt (t+1) x := by have a : k≤ cnt i x := Nat.find_spec h;rw [et] at a;exact a
    rw [count_step] at top
    split_ifs at top with e
    · exact ⟨t+1,by rw [rule,e,if_neg (by omega : cnt t x≠0),show cnt t x+1=k by omega]⟩
    · omega

  change ∃ n, k ≤ cnt n x at hk
  change ∃ n, P.card ≤ cnt n y
  have hit (p : ℕ) (hp : p ∈ P) : ∃ i, val i = p*x ∧ val (i+1) = y := by
    obtain ⟨lo,hi,e⟩ := hm p hp
    obtain ⟨n,hn⟩ := hk
    obtain ⟨i,ei,after⟩ := first_div (p*x) (finite_multiple ⟨n,hi.trans hn⟩ lo)
    exact ⟨i,ei,after.trans e⟩
  let atTime (p : ℕ) := if hp : p ∈ P then Nat.find (hit p hp) else 0
  have atSpec (p : ℕ) (hp : p ∈ P) : val (atTime p) = p*x ∧ val (atTime p+1) = y := by
    simpa [atTime,hp] using Nat.find_spec (hit p hp)
  let N := (∑ p ∈ P, (atTime p+2)) + 1
  have card_times (n : ℕ) : ((range n).filter fun i => val i = y).card = cnt n y := by
    induction n with
    | zero => simp [cnt,past]
    | succ n ih =>
      rw [count_step,Finset.range_add_one,Finset.filter_insert]
      by_cases e : val n = y <;> simp [e,ih]
  refine ⟨N, ?_⟩
  apply le_trans _ (card_times N).le
  apply Finset.card_le_card_of_injOn (fun p => atTime p+1)
  · intro p hp
    have hle := Finset.single_le_sum (s := P) (f := fun i => atTime i+2)
      (fun i _ => Nat.zero_le _) hp
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [N]; omega), (atSpec p hp).2⟩
  · intro p hp q hq he
    have eqt : atTime p = atTime q := by simpa using he
    have eqprod : p*x = q*x := (atSpec p hp).1.symm.trans ((congrArg val eqt).trans (atSpec q hq).1)
    exact Nat.eq_of_mul_eq_mul_right hx eqprod

end DivisorMultiplicityPacket

open Finset
namespace DivisorMultiplicity

/-- Total multiplicity available to any finite family of prime multipliers. -/
theorem sum_exponents (x : ℕ) (hx : x ≠ 0) (s : Finset ℕ) :
    (∑ p ∈ s, x.factorization p) ≤ Nat.log 2 x := by
  have all : (∑ p ∈ x.primeFactors, x.factorization p) ≤ Nat.log 2 x := by
    apply Nat.le_log_of_pow_le (by decide)
    calc
      _ = ∏ p ∈ x.primeFactors, 2^(x.factorization p) := (prod_pow_eq_pow_sum ..).symm
      _ ≤ ∏ p ∈ x.primeFactors, p^(x.factorization p) :=
        prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp =>
          Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _)
      _ = x := (Nat.prod_primeFactors_pow_factorization hx).symm
  apply le_trans _ all
  rw [← sum_filter_ne_zero]
  apply sum_le_sum_of_subset
  intro p hp
  exact Finsupp.mem_support_iff.mpr (mem_filter.mp hp).2

/-- After discarding a controlled number of high exponents, some remaining exponent
is shared by a prescribed number of multipliers. -/
theorem many_equal_exponents (x : ℕ) (hx : x ≠ 0) (s : Finset ℕ) (T m : ℕ)
    (enough : (T+1)*m + Nat.log 2 x / (T+1) < s.card) :
    ∃ e ≤ T, ∃ P : Finset ℕ, P ⊆ s ∧ m < P.card ∧ ∀ p ∈ P, x.factorization p = e := by
  let low := s.filter fun p => x.factorization p ≤ T
  let high := s.filter fun p => ¬x.factorization p ≤ T
  have split : low.card + high.card = s.card := card_filter_add_card_filter_not ..
  have cost : high.card*(T+1) ≤ Nat.log 2 x := by
    calc
      _ = ∑ _ ∈ high, (T+1) := by simp
      _ ≤ ∑ p ∈ high, x.factorization p := sum_le_sum fun p hp => by
        have := (mem_filter.mp hp).2
        omega
      _ ≤ _ := sum_exponents x hx high
  have loss := (Nat.le_div_iff_mul_le (by omega : 0 < T+1)).mpr cost
  have low_count : (range (T+1)).card * m < low.card := by rw [card_range]; omega
  obtain ⟨e,he,hsize⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := x.factorization) (s := low) (t := range (T+1))
    (fun p hp => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)) low_count
  exact ⟨e, Nat.le_of_lt_succ (mem_range.mp he), _, fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1,
    hsize, fun p hp => (mem_filter.mp hp).2⟩

/-- Multipliers with equal exponent at x share the same divisor count at their product. -/
theorem divisor_prime_ratio {x p : ℕ} (hx : x ≠ 0) (hp : p.Prime) :
    (p*x).divisors.card * (x.factorization p + 1) =
    x.divisors.card * (x.factorization p + 2) := by
  let e := x.factorization p
  let b := x / p^e
  have factor : p^e*b = x := Nat.ordProj_mul_ordCompl_eq_self x p
  have cop : p.Coprime b := Nat.coprime_ordCompl hp hx
  have first : x.divisors.card = (e+1)*b.divisors.card := by
    calc
      _ = (p^e*b).divisors.card := congrArg (fun z : ℕ => z.divisors.card) factor.symm
      _ = _ := by rw [(cop.pow_left e).card_divisors_mul]; simp [Nat.divisors_prime_pow hp]
  have enlarged : p*x = p^(e+1)*b := by rw [pow_succ, ← factor]; ring
  have second : (p*x).divisors.card = (e+2)*b.divisors.card := by
    rw [enlarged,(cop.pow_left (e+1)).card_divisors_mul]; simp [Nat.divisors_prime_pow hp]
  change _ * (e+1) = _ * (e+2)
  rw [first,second]; ring

end DivisorMultiplicity
namespace DivisorMultiplicity

open OMA.S_oeis_a355476 Finset

private def attained (x k : ℕ) : Prop :=
  ∃ n, k ≤ ((match n with | 0 => [] | n+1 => terms n) : List ℕ).count x

private theorem attained_mono {x l k : ℕ} (h : l ≤ k) (seen : attained x k) : attained x l := by
  obtain ⟨n,hn⟩ := seen
  exact ⟨n,h.trans hn⟩

private theorem first_prime_transfer (x k T m : ℕ) (hx : x ≠ 0) (seen : attained x k)
    (enough : (T+1)*m + Nat.log 2 x / (T+1) < k.primeCounting) :
    ∃ p, p.Prime ∧ attained (p*x).divisors.card m := by
  have hpop : (T+1)*m + Nat.log 2 x / (T+1) < k.primesLE.card := by simpa using enough
  obtain ⟨e,_,P,sub,size,equal⟩ := many_equal_exponents x hx k.primesLE T m hpop
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  have prime := Nat.prime_of_mem_primesLE (sub hp)
  refine ⟨p,prime,attained_mono size.le (DivisorMultiplicityPacket.packet (Nat.pos_of_ne_zero hx) P ?_ seen)⟩
  intro q hq
  obtain ⟨small,qprime⟩ := Nat.mem_primesLE.mp (sub hq)
  refine ⟨qprime.two_le, small, ?_⟩
  have ep := divisor_prime_ratio hx prime
  have eq := divisor_prime_ratio hx qprime
  rw [equal p hp] at ep
  rw [equal q hq] at eq
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < e+1) (eq.trans ep.symm)

private theorem coprime_prime_transfer (y m l : ℕ) (hy : y ≠ 0) (seen : attained y m)
    (enough : l + y.primeFactors.card ≤ m.primeCounting) :
    attained (2*y.divisors.card) l := by
  let P := m.primesLE \ y.primeFactors
  have hpop : l + y.primeFactors.card ≤ m.primesLE.card := by simpa using enough
  have count := Finset.le_card_sdiff y.primeFactors m.primesLE
  have size : l ≤ P.card := by dsimp [P]; omega
  apply attained_mono size (DivisorMultiplicityPacket.packet (Nat.pos_of_ne_zero hy) P ?_ seen)
  intro p hp
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hp
  obtain ⟨small,prime⟩ := Nat.mem_primesLE.mp hm
  have cop := prime.coprime_iff_not_dvd.mpr (fun hd => hn (Nat.mem_primeFactors.mpr ⟨prime,hd,hy⟩))
  refine ⟨prime.two_le,small,?_⟩
  rw [cop.card_divisors_mul,prime.divisors]
  simp [prime.ne_one.symm]

end DivisorMultiplicity


open Finset
namespace DivisorMultiplicity

theorem divisor_sqrt_upper (n : ℕ) : n.divisors.card ≤ 2*(n.sqrt+1) := by
  let small := range (n.sqrt+1)
  have cover : n.divisors ⊆ small ∪ small.image (n / ·) := by
    intro d hd
    by_cases h : d ≤ n.sqrt
    · exact mem_union_left _ (mem_range.mpr (by omega))
    obtain ⟨hdiv, hn⟩ := Nat.mem_divisors.mp hd
    have prod := Nat.div_mul_cancel hdiv
    have bound : n/d ≤ n.sqrt := by
      by_contra! large
      have both := Nat.mul_le_mul (Nat.succ_le_of_lt large) (by omega : n.sqrt+1 ≤ d)
      exact (Nat.lt_succ_sqrt n).not_ge (both.trans_eq prod)
    apply mem_union_right
    apply mem_image.mpr
    refine ⟨n/d, mem_range.mpr (by omega), ?_⟩
    have pos : 0 < n/d := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) (Nat.pos_of_mem_divisors hd)
    calc
      n / (n/d) = (n/d*d)/(n/d) := congrArg (·/(n/d)) prod.symm
      _ = d := Nat.mul_div_cancel_left d pos
  have h := (card_le_card cover).trans (card_union_le ..)
  have im : (small.image (n / ·)).card ≤ small.card := card_image_le
  have eq : small.card = n.sqrt+1 := card_range _
  omega

/-- The finite telescope condition forces a quantitative relationship
between the base and its realized multiplicity. -/
theorem factorial_base_bound (n k : ℕ) (h : n < n.divisors.card * k.factorial) :
    n < (4*k.factorial+1)^2 := by
  have small := Nat.mul_le_mul_right k.factorial (divisor_sqrt_upper n)
  have sq := Nat.sqrt_le n
  have hs : n.sqrt ≤ 4*k.factorial := by
    by_contra! big
    nlinarith [Nat.mul_le_mul (show 2*k.factorial+1 ≤ n.sqrt by omega)
      (show 2*k.factorial+1 ≤ n.sqrt by omega),
      Nat.zero_le ((n.sqrt - (2*k.factorial+1))^2),
      Nat.mul_le_mul_right n.sqrt (show 2*k.factorial+1 ≤ n.sqrt by omega),
      Nat.factorial_pos k]
  exact (Nat.lt_succ_sqrt' n).trans_le (Nat.pow_le_pow_left (by omega) 2)

end DivisorMultiplicity


namespace DivisorMultiplicity
open Finset

def primeSum (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, p

theorem primeSum_mul_le (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    primeSum (a*b) ≤ primeSum a + primeSum b := by
  unfold primeSum
  rw [Nat.primeFactors_mul ha hb]
  have h := Finset.sum_union_inter (s₁ := a.primeFactors) (s₂ := b.primeFactors) (f := id)
  simpa [id] using (Nat.le.intro (k := ∑ p ∈ a.primeFactors ∩ b.primeFactors, p) h)

theorem primeSum_le (n : ℕ) : primeSum n ≤ n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp [primeSum]
  | one => simp [primeSum]
  | prime_pow p e hp he =>
    simpa [primeSum, Nat.primeFactors_pow p he.ne', hp.primeFactors] using
      Nat.le_self_pow he.ne' p
  | coprime a b ha hb _ ia ib =>
    exact (primeSum_mul_le a b (by omega) (by omega)).trans
      ((Nat.add_le_add ia ib).trans (by nlinarith [Nat.mul_le_mul (by omega : 1 ≤ a-1) (by omega : 1 ≤ b-1), Nat.sub_add_cancel (by omega : 1 ≤ a), Nat.sub_add_cancel (by omega : 1 ≤ b)]))

/-- Uniform elementary control on the distinct prime factors of the divisor count. -/
theorem divisor_prime_mass (n : ℕ) (hn : n ≠ 0) : 2^(primeSum n.divisors.card) ≤ n^2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => simp [primeSum]
  | prime_pow p e hp he =>
    have hcard : (p^e).divisors.card = e+1 := by simp [Nat.divisors_prime_pow hp]
    rw [hcard]
    calc
      _ ≤ 2^(e*2) := Nat.pow_le_pow_right (by decide) ((primeSum_le _).trans (by omega))
      _ ≤ p^(e*2) := Nat.pow_le_pow_left hp.two_le _
      _ = _ := pow_mul p e 2
  | coprime a b ha hb hab ia ib =>
    have ha' : a ≠ 0 := by omega
    have hb' : b ≠ 0 := by omega
    have da : 0 < a.divisors.card := Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr ha'⟩
    have db : 0 < b.divisors.card := Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hb'⟩
    rw [hab.card_divisors_mul]
    calc
      _ ≤ 2^(primeSum a.divisors.card + primeSum b.divisors.card) :=
        Nat.pow_le_pow_right (by decide) (primeSum_mul_le _ _ da.ne' db.ne')
      _ = _ := pow_add _ _ _
      _ ≤ a^2*b^2 := Nat.mul_le_mul (ia ha') (ib hb')
      _ = _ := (mul_pow ..).symm

/-- Distinct nonnegative integers have quadratic total size in their count. -/
theorem card_squared (s : Finset ℕ) : s.card^2 ≤ 2 * (∑ i ∈ s, i) + s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s lt ih =>
    have ha : a ∉ s := fun h => (Nat.lt_irrefl a) (lt a h)
    have sub : s ⊆ range a := fun i hi => mem_range.mpr (lt i hi)
    have hc : s.card ≤ a := by simpa using card_le_card sub
    rw [card_insert_of_notMem ha, sum_insert ha]
    nlinarith

/-- The number of distinct prime divisors of a divisor count has square
bounded by six binary logarithms of the input. -/
theorem card_primeFactors_divisors (n : ℕ) (hn : n ≠ 0) :
    n.divisors.card.primeFactors.card^2 ≤ 3 * Nat.log 2 (n^2) := by
  let s := n.divisors.card.primeFactors
  have one : s.card ≤ ∑ i ∈ s, i := by
    calc
      s.card = ∑ _ ∈ s, 1 := by simp
      _ ≤ _ := sum_le_sum fun i hi => (Nat.prime_of_mem_primeFactors hi).one_lt.le
  have mass := Nat.le_log_of_pow_le (by decide : 1 < 2) (divisor_prime_mass n hn)
  change (∑ i ∈ s, i) ≤ _ at mass
  have square := card_squared s
  change s.card^2 ≤ _
  omega

theorem divisor_card_of_few_primes (n : ℕ) (hn : n ≠ 0) :
    n.divisors.card ≤ (Nat.log 2 n + 1)^n.primeFactors.card := by
  rw [Nat.card_divisors hn, ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  have hpow : 2^(n.factorization p) ≤ n :=
    (Nat.pow_le_pow_left h.two_le _).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.ordProj_dvd n p))
  exact Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) hpow)

/-- A uniform estimate for the first transfer, including multipliers larger than x. -/
theorem first_target_bounds (p x : ℕ) (hp : p.Prime) (hx : x ≠ 0) :
    (p*x).divisors.card ≤ 2*x^2 ∧
    2^(primeSum (p*x).divisors.card) ≤ 4*x^4 := by
  have positive : 1 ≤ x := by omega
  have xs : x ≤ x^2 := by simpa [pow_two] using Nat.mul_le_mul_right x positive
  by_cases hd : p ∣ x
  · have hpx := Nat.le_of_dvd positive hd
    have small : p*x ≤ x^2 := by simpa [pow_two] using Nat.mul_le_mul_right x hpx
    constructor
    · exact (Nat.card_divisors_le_self _).trans (by omega)
    · have m := (divisor_prime_mass _ (Nat.mul_ne_zero hp.ne_zero hx)).trans
          (Nat.pow_le_pow_left small 2)
      calc
        _ ≤ (x^2)^2 := m
        _ = x^4 := by ring
        _ ≤ _ := by omega
  · have eq := (hp.coprime_iff_not_dvd.mpr hd).card_divisors_mul
    rw [eq, hp.divisors, Finset.card_insert_of_notMem (by simp [hp.ne_one.symm]),
      Finset.card_singleton]
    have pos : x.divisors.card ≠ 0 := Finset.card_ne_zero.mpr ⟨1,Nat.one_mem_divisors.mpr hx⟩
    have mass := primeSum_mul_le 2 x.divisors.card (by decide) pos
    have m2 : primeSum 2 = 2 := by simp [primeSum, Nat.prime_two.primeFactors]
    constructor
    · have := Nat.card_divisors_le_self x
      omega
    · calc
        _ ≤ 2^(primeSum 2 + primeSum x.divisors.card) := Nat.pow_le_pow_right (by decide) mass
        _ = 4 * 2^(primeSum x.divisors.card) := by rw [m2,pow_add]; norm_num
        _ ≤ 4*x^2 := Nat.mul_le_mul_left 4 (divisor_prime_mass x hx)
        _ ≤ 4*x^4 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right positive (by decide))

end DivisorMultiplicity


open Filter Real Asymptotics
open scoped Topology

namespace DivisorMultiplicity

/-- A prime family of any fixed exponent below one is available at every
sufficiently large natural cutoff. -/
theorem eventually_prime_family {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)^b ≤ (Nat.primeCounting n : ℝ) := by
  have hc : 0 < Real.log 2 / 3 := by positivity
  have hr : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ Real.log 2 / 3 * ‖x^(1-b)‖ :=
    (isLittleO_log_rpow_atTop (sub_pos.mpr hb')).bound hc
  have hN : ∀ᶠ n : ℕ in atTop, ‖Real.log (n : ℝ)‖ ≤ Real.log 2 / 3 * ‖(n : ℝ)^(1-b)‖ :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hr
  filter_upwards [hN,eventually_ge_atTop 2] with n h hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0 : ℝ) < n := by linarith
  have logpos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  simp only [Real.norm_eq_abs, abs_of_pos logpos, abs_of_nonneg (Real.rpow_nonneg pos.le _)] at h
  have small : (n : ℝ)^(1-b) ≤ n := by
    calc
      _ ≤ (n : ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = _ := Real.rpow_one _
  have hsum : Real.log ((n : ℝ)+1) ≤ 2 * Real.log (n : ℝ) := by
    calc
      _ ≤ Real.log ((n : ℝ)^2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [Real.log_pow]; norm_num
  have hp : (n : ℝ)^b * (n : ℝ)^(1-b) = n := by
    rw [← Real.rpow_add pos, show b + (1-b) = 1 by ring, Real.rpow_one]
  apply le_trans _ (Chebyshev.pi_ge n)
  apply (le_div_iff₀ logpos).mpr
  have hm := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg pos.le b)
  have hs := mul_le_mul_of_nonneg_left small hc.le
  rw [show (n : ℝ)^b * (Real.log 2 / 3 * (n : ℝ)^(1-b)) = Real.log 2 / 3 * ((n : ℝ)^b * (n : ℝ)^(1-b)) by ring, hp] at hm
  linarith

/-- A binary-log version with integer thresholds for the finite transfer. -/
theorem eventually_prime_family_dyadic :
    ∀ᶠ n : ℕ in atTop, 2^(99 * n.log2 / 100) ≤ n.primeCounting := by
  filter_upwards [eventually_prime_family (b := 99/100) (by norm_num) (by norm_num),
      eventually_ge_atTop 1] with n h hn
  have base := Nat.log2_self_le (by omega : n ≠ 0)
  have exponent : ((99*n.log2/100 : ℕ) : ℝ) ≤ (n.log2 : ℝ)*(99/100) := by
    have hdiv := Nat.div_mul_le_self (99*n.log2) 100
    have hc : ((99*n.log2/100 : ℕ) : ℝ)*100 ≤ 99*(n.log2 : ℝ) := by exact_mod_cast hdiv
    linarith
  have real_bound : (2:ℝ)^((99*n.log2/100 : ℕ)) ≤ n.primeCounting := by
    calc
      _ = (2:ℝ)^((99*n.log2/100 : ℕ) : ℝ) := (Real.rpow_natCast ..).symm
      _ ≤ (2:ℝ)^((n.log2 : ℝ)*(99/100)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) exponent
      _ = ((2:ℝ)^n.log2)^(99/100:ℝ) := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ ≤ (n:ℝ)^(99/100:ℝ) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast base) (by norm_num)
      _ ≤ _ := h
  exact_mod_cast real_bound

end DivisorMultiplicity


namespace DivisorMultiplicity

/-- A uniform linear allowance for logarithmic factors at large binary heights. -/
theorem linear_absorb (v : ℕ) (hv : 2000 ≤ v) : 32*(v+4) ≤ 2^(v/12) := by
  have powers (q : ℕ) (hq : 20 ≤ q) : 512*(q+2) ≤ 2^q := by
    induction q, hq using Nat.le_induction with
    | base => decide
    | succ q hq ih => rw [pow_succ]; omega
  have qlarge : 20 ≤ v/12 := by omega
  exact le_trans (by omega) (powers (v/12) qlarge)

/-- The size inequality forced by telescoping implies the required lower bound
on the binary logarithm of the multiplicity. -/
theorem factorial_heavy (x k : ℕ) (bound : x < (4*k.factorial+1)^2)
    (large : 2000 ≤ k.log2) : 9*x.log2.log2 ≤ 10*k.log2 := by
  let a := k.log2
  have hlarge : 2000 ≤ a := large
  have k_upper : k < 2^(a+1) := Nat.lt_log2_self
  have fact : k.factorial ≤ 2^((a+1)*k) := by
    rw [pow_mul]
    exact k.factorial_le_pow.trans (Nat.pow_le_pow_left k_upper.le _)
  let t := (a+1)*k
  have nonzero : 1 ≤ (2:ℕ)^t := Nat.one_le_two_pow
  have rounded : 4*k.factorial+1 ≤ 2^(t+3) := by
    rw [pow_add]; change 4*k.factorial+1 ≤ 2^t*8
    change k.factorial ≤ 2^t at fact
    omega
  have hx : x < 2^((t+3)*2) := bound.trans_le (by
    rw [pow_mul]; exact Nat.pow_le_pow_left rounded 2)
  have lo : x.log2 ≤ (t+3)*2 := by
    rcases eq_or_ne x 0 with rfl | nz
    · simp
    · exact (Nat.log2_lt nz).mpr hx |>.le
  have linear : (t+3)*2 ≤ 2^(a+a/12) := by
    rw [pow_add]
    have hmul := Nat.mul_le_mul_left (a+1) k_upper.le
    rw [pow_succ] at hmul
    have hh := Nat.mul_le_mul_left (2^a) (linear_absorb a hlarge)
    have hz : 1 ≤ (2:ℕ)^a := Nat.one_le_two_pow
    dsimp [t]
    nlinarith
  have lg : x.log2.log2 ≤ a+a/12 := by
    rw [← Nat.log2_two_pow (n := a+a/12)]
    simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b := 2) (lo.trans linear))
  change 9*x.log2.log2 ≤ 10*a
  omega

/-- The second divisor count is small on the double-log scale, uniformly in the multiplier. -/
theorem compressed_height (x y z d S : ℕ)
    (size : y ≤ 2*x^2) (mass : 2^S ≤ 4*x^4) (distinct : d^2 ≤ 3*S)
    (divisors : z ≤ 2*(y.log2+1)^d) (large : 2000 ≤ x.log2.log2) :
    d ≤ 2^(3*x.log2.log2/5) ∧ z.log2 ≤ 2^(3*x.log2.log2/5) := by
  let L := x.log2
  let h := L.log2
  have hh : 2000 ≤ h := large
  have xsmall : x ≤ 2^(L+1) := Nat.lt_log2_self.le
  have Lsmall : L ≤ 2^(h+1) := Nat.lt_log2_self.le
  have logmono {v w : ℕ} (hvw : v ≤ w) : v.log2 ≤ w.log2 := by
    simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b := 2) hvw)
  have Sbound : S ≤ 2 + (L+1)*4 := by
    have b := (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left xsmall 4))
    have b' : 2^S ≤ 2^(2+(L+1)*4) := by
      rw [pow_add, pow_mul]
      exact mass.trans b
    simpa only [Nat.log2_two_pow] using logmono b'
  have ybound : y.log2 ≤ 1 + (L+1)*2 := by
    have b' : y ≤ 2^(1+(L+1)*2) := by
      rw [pow_add, pow_mul]
      exact size.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left xsmall 2))
    simpa only [Nat.log2_two_pow] using logmono b'
  have inc : 1 ≤ (2:ℕ)^(h+1) := Nat.one_le_two_pow
  have dsmall : d ≤ 2^(h/2+4) := by
    have hpow : (2:ℕ)^(h+1)*32 = 2^(h+1+5) := (pow_add (2:ℕ) (h+1) 5).symm
    have q := Nat.pow_le_pow_right (by decide : 0 < 2) (show h+1+5 ≤ (h/2+4)*2 by omega)
    rw [pow_mul] at q
    have ds : d^2 ≤ (2^(h/2+4))^2 := by omega
    exact (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp ds
  have ylog : y.log2+1 ≤ 2^(h+4) := by
    have e : (2:ℕ)^(h+4) = 2^(h+1)*8 := by rw [show h+4=h+1+3 by omega,pow_add]; rfl
    omega
  have zlog : z.log2 ≤ 1+(h+4)*d := by
    have b' : z ≤ 2^(1+(h+4)*d) := by
      rw [pow_add, pow_mul]
      exact divisors.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left ylog d))
    simpa only [Nat.log2_two_pow] using logmono b'
  have E : (h+4)*d ≤ 2^(h/12 + (h/2+4)) := by
    rw [pow_add]
    exact Nat.mul_le_mul (by have := linear_absorb h hh; omega) dsmall
  have F := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show h/12 + (h/2+4) + 1 ≤ 3*h/5 by omega)
  rw [pow_succ] at F
  have inc' : 1 ≤ (2:ℕ)^(h/12+(h/2+4)) := Nat.one_le_two_pow
  change d ≤ 2^(3*h/5) ∧ z.log2 ≤ 2^(3*h/5)
  exact ⟨dsmall.trans (Nat.pow_le_pow_right (by decide) (by omega)), by omega⟩

end DivisorMultiplicity


namespace DivisorMultiplicity

/-- Integer exponent margins for discarding high multiplicities and applying pigeonhole. -/
theorem first_family_budget (a h L N : ℕ) (ha : 2000 ≤ a) (heavy : 9*h ≤ 10*a)
    (hL : L ≤ 2^(h+1)) (population : 2^(99*a/100) ≤ N) :
    2^(a/7)*2^(5*a/6) + L/2^(a/7) < N := by
  let b := 99*a/100 - 2
  have h₁ : a/7 + 5*a/6 ≤ b := by dsimp [b]; omega
  have h₂ : h+1 ≤ a/7 + b := by dsimp [b]; omega
  have h₃ : b+1 < 99*a/100 := by dsimp [b]; omega
  have e₁ : (2:ℕ)^(a/7)*2^(5*a/6) ≤ 2^b := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) h₁
  have e₂ : L/2^(a/7) ≤ 2^b := by
    apply Nat.div_le_of_le_mul
    rw [← pow_add]
    exact hL.trans (Nat.pow_le_pow_right (by decide) h₂)
  have e₃ := Nat.pow_lt_pow_right (by decide : 1 < 2) h₃
  rw [pow_succ] at e₃
  omega

/-- After the first transfer at least 2^(5a/6) visits are available.
Removing up to 2^(3h/5) prime divisors still leaves enough distinct coprime primes. -/
theorem second_family_budget (a h m N F : ℕ) (ha : 2000 ≤ a) (heavy : 9*h ≤ 10*a)
    (hm : 5*a/6 ≤ m) (population : 2^(99*m/100) ≤ N) (bad : F ≤ 2^(3*h/5)) :
    2^(81*a/100) + F ≤ N := by
  have h₁ : 3*h/5 ≤ 81*a/100 := by omega
  have h₂ : 81*a/100+1 ≤ 99*m/100 := by omega
  have e₁ := bad.trans (Nat.pow_le_pow_right (by decide : 0 < 2) h₁)
  have e₂ := (Nat.pow_le_pow_right (by decide : 0 < 2) h₂).trans population
  rw [pow_succ] at e₂
  omega

end DivisorMultiplicity


namespace DivisorMultiplicity

/-- A weight which never decreases on a strictly descending chain of good
natural-number bases is bounded by a weight at one of the finitely many terminal bases. -/
theorem bounded_by_descent (Good : ℕ → Prop) (score : ℕ → ℝ) (cutoff : ℕ)
    (step : ∀ x, cutoff < x → Good x → ∃ y < x, Good y ∧ score x ≤ score y) :
    ∃ b : ℝ, ∀ x, Good x → score x ≤ b := by
  let b := ∑ i ∈ Finset.range (cutoff+1), |score i|
  refine ⟨b, ?_⟩
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases small : x ≤ cutoff
    · exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |score i|)
        (fun i _ => abs_nonneg (score i)) (Finset.mem_range.mpr (by omega)))
    · obtain ⟨y,hy,hgood,hscore⟩ := step x (by omega) hx
      exact hscore.trans (ih y hy hgood)

/-- Constants in the two prime-counting steps leave room for strict descent:
the logarithmic visit count retains 4/5 and the logarithmic height retains at most 3/5. -/
theorem score_transfer {k h k' h' : ℝ}
    (hk : 0 ≤ k) (hh : 0 < h) (hh' : 0 < h')
    (visits : 4*k ≤ 5*k') (height : 5*h' ≤ 3*h) :
    k^2/h ≤ k'^2/h' := by
  apply (div_le_div_iff₀ hh hh').mpr
  have hsq : (4*k)^2 ≤ (5*k')^2 := by
    exact pow_le_pow_left₀ (by positivity) visits _
  nlinarith [mul_nonneg (show 0 ≤ 3*h-5*h' by linarith) (sq_nonneg k),
    mul_nonneg (show 0 ≤ 25*k'^2-16*k^2 by nlinarith) hh.le,
    mul_nonneg (sq_nonneg k) hh.le]

/-- Transfer the exact integer score appearing in the reduction, including rounding. -/
theorem nat_score_transfer (a b h g : ℕ) (hh : 0 < h) (hg : 0 < g)
    (visits : 4*a ≤ 5*b) (height : 5*g ≤ 3*h) (large : h ≤ 2*b) :
    max (h/4) (a^2/h) ≤ max (g/4) (b^2/g) := by
  apply le_trans _ (le_max_right _ _)
  apply max_le
  · apply (Nat.le_div_iff_mul_le hg).mpr
    have d := Nat.div_mul_le_self h 4
    have gh : g ≤ h := by omega
    have x := Nat.mul_le_mul_right g d
    have y := Nat.mul_le_mul gh (le_refl h)
    have z := Nat.pow_le_pow_left large 2
    nlinarith
  · apply (Nat.le_div_iff_mul_le hg).mpr
    apply Nat.le_of_mul_le_mul_right (c := h) _ hh
    have d := Nat.div_mul_le_self (a^2) h
    have d' := Nat.mul_le_mul_right g d
    have m := Nat.mul_le_mul_left (a^2) height
    have v := Nat.mul_le_mul_right h (Nat.pow_le_pow_left visits 2)
    nlinarith

end DivisorMultiplicity

namespace DivisorMultiplicity

open Finset Filter

private theorem log_mono_base {x y : ℕ} (h : x ≤ y) : x.log2 ≤ y.log2 := by
  simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b:=2) h)

theorem finite_descent : DivisorMultiplicityCriterion.H2 := by
  obtain ⟨N,density⟩ := Filter.eventually_atTop.mp eventually_prime_family_dyadic
  let A := 2*N+2000
  let M := 2000 + N
  let B := max (2^(2^M)) ((4*(2^A).factorial+1)^2)
  refine ⟨B,?_⟩
  intro x k big fact seen
  have hx : x ≠ 0 := (lt_of_le_of_lt (Nat.zero_le B) big).ne'
  have base := factorial_base_bound x k fact
  let a := k.log2
  let h := x.log2.log2
  have hk : A ≤ a := by
    by_contra! ha
    have kbound := (Nat.lt_log2_self (n:=k)).le.trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show k.log2+1 ≤ A by omega))
    have fbound := Nat.factorial_le kbound
    have den := Nat.pow_le_pow_left (show 4*k.factorial+1 ≤ 4*(2^A).factorial+1 by omega) 2
    exact (not_lt_of_ge (le_max_right _ _)) (big.trans (base.trans_le den))
  have hh : 2000 ≤ h := by
    have h₀ : 2^(2^M) ≤ x := (le_max_left ..).trans big.le
    have v := log_mono_base (log_mono_base h₀)
    exact (show 2000 ≤ M by dsimp [M]; omega).trans (by simpa only [Nat.log2_two_pow] using v : M ≤ h)
  have ha : 2000 ≤ a := by dsimp [A] at hk; omega
  have heavy : 9*h ≤ 10*a := factorial_heavy x k base ha
  let m := 2^(5*a/6)
  let l := 2^(81*a/100)
  have kN : N ≤ k := by
    have := Nat.log2_le_self k
    dsimp [A,a] at hk
    omega
  have mN : N ≤ m := by
    have hN : N ≤ 5*a/6 := by dsimp [A] at hk; omega
    exact hN.trans (Nat.lt_two_pow_self.le)
  have kpop := density k kN
  have estimate := first_family_budget a h x.log2 k.primeCounting ha heavy Nat.lt_log2_self.le kpop
  let T := 2^(a/7)-1
  have T_eq : T+1 = 2^(a/7) := Nat.sub_add_cancel Nat.one_le_two_pow
  obtain ⟨p,prime,seen_y⟩ := first_prime_transfer x k T m hx seen (by
    rw [T_eq, ←Nat.log2_eq_log_two]; exact estimate)
  let y := (p*x).divisors.card
  let d := y.primeFactors.card
  let z := 2*y.divisors.card
  have hy : y ≠ 0 := Finset.card_ne_zero.mpr ⟨1,Nat.one_mem_divisors.mpr (Nat.mul_ne_zero prime.ne_zero hx)⟩
  have hz : z ≠ 0 := Nat.mul_ne_zero (by decide) (Finset.card_ne_zero.mpr ⟨1,Nat.one_mem_divisors.mpr hy⟩)
  obtain ⟨ys,mass⟩ := first_target_bounds p x prime hx
  have count : d ≤ primeSum y := by
    calc
      d = ∑ _ ∈ y.primeFactors, 1 := by simp [d]
      _ ≤ _ := sum_le_sum fun i hi => (Nat.prime_of_mem_primeFactors hi).one_lt.le
  have d2 : d^2 ≤ 3*(primeSum y) := by
    have cs := card_squared y.primeFactors
    change d^2 ≤ 2*primeSum y+d at cs
    omega
  have dz : z ≤ 2*(y.log2+1)^d := Nat.mul_le_mul_left 2 (by
    simpa only [Nat.log2_eq_log_two] using divisor_card_of_few_primes y hy)
  obtain ⟨few,short⟩ := compressed_height x y z d (primeSum y) ys mass d2 dz hh
  change d ≤ 2^(3*h/5) at few
  change z.log2 ≤ 2^(3*h/5) at short
  have mlog : m.log2 = 5*a/6 := Nat.log2_two_pow
  have llog : l.log2 = 81*a/100 := Nat.log2_two_pow
  have avail := second_family_budget a h m.log2 m.primeCounting d ha heavy mlog.ge (density m mN) few
  have seen_z := coprime_prime_transfer y m l hy seen_y avail
  have low_height : z.log2.log2 ≤ 3*h/5 := by
    simpa only [Nat.log2_two_pow] using log_mono_base short
  have down : z < x := by
    by_contra! le
    have old : h ≤ z.log2.log2 := log_mono_base (log_mono_base le)
    omega
  have e : 3*h/5+2 ≤ 81*a/100 := by omega
  have gap := Nat.pow_le_pow_right (by decide : 0 < 2) e
  rw [pow_add] at gap
  change 2^(3*h/5)*4 ≤ l at gap
  have one : 1 ≤ (2:ℕ)^(3*h/5) := Nat.one_le_two_pow
  have enough : z.log2+1 ≤ l-1 := by omega
  have powfact : 2^(l-1) ≤ l.factorial := by
    have f := Nat.factorial_mul_pow_le_factorial (m:=1) (n:=l-1)
    have el : 1+(l-1)=l := by omega
    simpa only [Nat.factorial_one,one_mul,el] using f
  have zsmall := (Nat.lt_log2_self (n:=z)).trans_le ((Nat.pow_le_pow_right (by decide) enough).trans powfact)
  have zd : 1 ≤ z.divisors.card := Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hz⟩
  refine ⟨z,l,down,?_,seen_z,?_⟩
  · exact zsmall.trans_le (by simpa using Nat.mul_le_mul_right l.factorial zd)
  · have old : max 1 x.log2.log2 = h := max_eq_right (by change 1 ≤ h; omega)
    change max (max 1 x.log2.log2 / 4) (a^2 / max 1 x.log2.log2) ≤ max (_ / 4) (_ / _)
    rw [old]
    exact nat_score_transfer a l.log2 h (max 1 z.log2.log2) (by omega) (by omega)
      (by omega) (by omega) (by omega)

end DivisorMultiplicity

theorem OMA.solution : OMA.R_oeis_a355476_R1.H1 :=
  DivisorMultiplicityCriterion.main DivisorMultiplicity.factorial_seed DivisorMultiplicity.finite_descent
