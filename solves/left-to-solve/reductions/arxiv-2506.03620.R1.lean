import OMAStatements.S_arxiv_2506_03620

/-!
# Two counting formulas for representable primes

For generators 3, 4 and 6, all representable primes below the Frobenius
cutoff except a prime generator itself belong to one residue class. Both
extremal examples are verified explicitly. For other generators a positive
Bézout identity partitions the representable primes into disjoint intervals.
The second hypothesis involves only ordinary prime counts at their endpoints.
-/

namespace OMA.R_arxiv_2506_03620_R1
open OMA.S_arxiv_2506_03620

theorem coordinates {a b u v m : ℕ} (det : a*v=b*u+1) :
    m ∈ T a b ↔ ∃ j : ℕ, u*m ≤ a*j ∧ b*j ≤ v*m := by
  constructor
  · rintro ⟨x,y,rfl⟩
    refine ⟨u*x+v*y, ?_, ?_⟩
    · nlinarith [congrArg (· * y) det]
    · nlinarith [congrArg (· * x) det]
  · rintro ⟨j,lo,hi⟩
    refine ⟨v*m-b*j,a*j-u*m,?_⟩
    zify [lo,hi] at det ⊢
    linear_combination -(m:ℤ)*det

theorem separated {a b u v F m i j : ℕ} (det : a*v=b*u+1) (small : F<a*b)
    (hm : m≤F) (hi : u*m≤a*i) (hj : b*j≤v*m) (lt : i<j) : False := by
  have h₁ := Nat.mul_le_mul_right b hi
  have h₂ := Nat.mul_le_mul_left a hj
  have h₃ := Nat.mul_le_mul_left (a*b) (show i+1≤j from lt)
  nlinarith [congrArg (· * m) det]

theorem mem_band {a b u v F j m : ℕ} (hb : 0<b) (hu : 0<u) (hv : 0<v) (hj : 0<j) :
    m∈((min F (a*j/u)).primesLE \ ((b*j-1)/v).primesLE) ↔ m.Prime ∧ m≤F ∧ u*m≤a*j ∧ b*j≤v*m := by
  have h := Nat.mul_pos hb hj
  simp only [Finset.mem_sdiff, Nat.mem_primesLE, le_min_iff,
    Nat.le_div_iff_mul_le hu]
  constructor
  · rintro ⟨⟨⟨hm,hl⟩,pr⟩,hn⟩
    have hx : (b*j-1)/v < m := by by_contra! h; exact hn ⟨h,pr⟩
    have hy := (Nat.div_lt_iff_lt_mul hv).mp hx
    exact ⟨pr,hm,by simpa [Nat.mul_comm] using hl,by rw [Nat.mul_comm v]; omega⟩
  · rintro ⟨pr,hm,hl,hr⟩
    refine ⟨⟨⟨hm,by simpa [Nat.mul_comm] using hl⟩,pr⟩,?_⟩
    rintro ⟨hz,_⟩
    have hvv := (Nat.le_div_iff_mul_le hv).mp hz
    rw [Nat.mul_comm v] at hr
    omega

theorem band_card (a b u v F j : ℕ) :
    (((min F (a*j/u)).primesLE \ ((b*j-1)/v).primesLE)).card = (min F (a*j/u)).primeCounting -
        ((b*j-1)/v).primeCounting := by
  rcases le_total ((b*j-1)/v) (min F (a*j/u)) with le | le
  · have sub : ((b*j-1)/v).primesLE ⊆ (min F (a*j/u)).primesLE := by
      intro p hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans le,(Nat.mem_primesLE.mp hp).2⟩
    rw [Finset.card_sdiff_of_subset sub, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  · have sub : (min F (a*j/u)).primesLE ⊆ ((b*j-1)/v).primesLE := by
      intro p hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans le,(Nat.mem_primesLE.mp hp).2⟩
    rw [Finset.sdiff_eq_empty_iff_subset.mpr sub,Finset.card_empty,Nat.sub_eq_zero_of_le]
    simpa only [← Nat.primesLE_card_eq_primeCounting] using Finset.card_le_card sub

theorem count {a b u v : ℕ} (ha : 0<a) (hb : 0<b) (hu : 0<u) (hv : 0<v)
    (det : a*v=b*u+1) : piAB a b = (∑ j ∈ Finset.Icc 1 (v*(a*b-a-b)/b), ((min (a*b-a-b) (a*j/u)).primeCounting - ((b*j-1)/v).primeCounting)) := by
  classical
  let F := a*b-a-b
  let J := Finset.Icc 1 (v*F/b)
  let blocks := J.biUnion (fun j => (min F (a*j/u)).primesLE \ ((b*j-1)/v).primesLE)
  have small : F<a*b := by dsimp [F]; have := Nat.mul_pos ha hb; omega
  have seteq : {p : ℕ | p.Prime ∧ p≤F ∧ p∈T a b} = (blocks : Set ℕ) := by
    ext m
    change (m.Prime ∧ m≤F ∧ m∈T a b) ↔ m∈J.biUnion _
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨pr,hm,rep⟩
      obtain ⟨j,h1,h2⟩ := (coordinates det).mp rep
      have jp : 0<j := by
        by_contra! z
        have e : j=0 := by omega
        simp [e, (Nat.mul_pos hu pr.pos).ne'] at h1
      have jlim : j≤v*F/b := (Nat.le_div_iff_mul_le hb).mpr (by
        rw [Nat.mul_comm j]; exact h2.trans (Nat.mul_le_mul_left v hm))
      exact ⟨j, Finset.mem_Icc.mpr ⟨jp,jlim⟩,(mem_band hb hu hv jp).mpr ⟨pr,hm,h1,h2⟩⟩
    · rintro ⟨j,hj,mem⟩
      obtain ⟨pr,hm,l,r⟩ := (mem_band hb hu hv (Finset.mem_Icc.mp hj).1).mp mem
      exact ⟨pr,hm,(coordinates det).mpr ⟨j,l,r⟩⟩
  have disj : (J : Set ℕ).PairwiseDisjoint (fun j => (min F (a*j/u)).primesLE \ ((b*j-1)/v).primesLE) := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro m mi mj
    obtain ⟨_,sm,li,ri⟩ := (mem_band hb hu hv (Finset.mem_Icc.mp hi).1).mp mi
    obtain ⟨_,_,lj,rj⟩ := (mem_band hb hu hv (Finset.mem_Icc.mp hj).1).mp mj
    rcases lt_or_gt_of_ne ne with h | h
    · exact separated det small sm li rj h
    · exact separated det small sm lj ri h
  change Set.ncard {p : ℕ | p.Prime ∧ p≤F ∧ p∈T a b} = _
  rw [seteq,Set.ncard_coe_finset]
  change (J.biUnion _).card = _
  rw [Finset.card_biUnion disj]
  exact Finset.sum_congr rfl fun j _ => band_card ..

theorem small_count {a b : ℕ} (family : a=3 ∨ a=4 ∨ a=6) (lt : a<b) :
    piAB a b = (((Finset.Icc b (a*b-a-b)).filter (fun p => p.Prime ∧ p%a=b%a)).card + (if a.Prime then 1 else 0)) := by
  classical
  let F := (a*b-a-b)
  let S := (Finset.Icc b F).filter (fun p => p.Prime ∧ p%a=b%a)
  let extra : Finset ℕ := if a.Prime then {a} else ∅
  have age : 3≤a := by rcases family with rfl|rfl|rfl <;> decide
  have small : a≤F := by
    dsimp [F]
    rcases family with rfl|rfl|rfl <;> omega
  have before : F < b*(a-1) := by
    dsimp [F]
    rcases family with rfl|rfl|rfl <;> omega
  have extras {p : ℕ} : p∈extra ↔ p=a ∧ a.Prime := by
    dsimp [extra]
    split <;> simp [*]
  have eq : {p : ℕ | p.Prime ∧ p≤F ∧ p∈T a b} = (↑(S ∪ extra) : Set ℕ) := by
    ext p
    change (p.Prime ∧ p≤F ∧ p∈T a b) ↔ p∈S ∪ extra
    rw [Finset.mem_union,extras]
    constructor
    · rintro ⟨pr,pF,x,y,rfl⟩
      by_cases zero : y=0
      · right
        subst y
        simp only [mul_zero,add_zero] at *
        have dv : a∣a*x := dvd_mul_right ..
        exact ⟨((Nat.dvd_prime pr).mp dv).resolve_left (by omega) |>.symm,
          by rwa [((Nat.dvd_prime pr).mp dv).resolve_left (by omega)]⟩
      · left
        have byle : b*y≤a*x+b*y := Nat.le_add_left ..
        have yl : y<a-1 := Nat.lt_of_mul_lt_mul_left (byle.trans_lt (pF.trans_lt before))
        have eq1 : y=1 := by
          have no (d : ℕ) (hd : 1<d) (da : d∣a) (dy : d∣y) : False := by
            have h := (Nat.dvd_prime pr).mp (dvd_add (dvd_mul_of_dvd_left da x) (dvd_mul_of_dvd_right dy b))
            have e : d=a*x+b*y := h.resolve_left (by omega)
            have dlea := Nat.le_of_dvd (by omega) da
            have lb : b≤b*y := Nat.le_mul_of_pos_right _ (by omega)
            omega
          rcases family with rfl|rfl|rfl
          · omega
          · interval_cases y <;> first | omega | exact (no 2 (by decide) (by decide) (by decide)).elim
          · interval_cases y <;> first | omega | exact (no 2 (by decide) (by decide) (by decide)).elim
                                                | exact (no 3 (by decide) (by decide) (by decide)).elim
        subst y
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by simp,pF⟩,pr,by simp⟩
    · rintro (hs | ⟨rfl,pr⟩)
      · obtain ⟨bound,pr,mod⟩ := Finset.mem_filter.mp hs
        obtain ⟨bp,pF⟩ := Finset.mem_Icc.mp bound
        have dv : a∣p-b := (Nat.modEq_iff_dvd' bp).mp mod.symm
        obtain ⟨x,ex⟩ := dv
        exact ⟨pr,pF,x,1,by simp; omega⟩
      · exact ⟨pr,small,1,0,by simp⟩
  have disj : Disjoint S extra := by
    apply Finset.disjoint_left.mpr
    intro p hp he
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    obtain ⟨rfl,_⟩ := extras.mp he
    omega
  change Set.ncard {p : ℕ | p.Prime ∧ p≤F ∧ p∈T a b} = _
  rw [eq,Set.ncard_coe_finset,Finset.card_union_of_disjoint disj]
  by_cases pr : a.Prime <;> simp [extra,pr,S,F]

theorem positive_coordinates {a b : ℕ} (ha : 0<a) (hb : 0<b) (hg : a.Coprime b) :
    ∃ u v : ℕ, 0<u ∧ 0<v ∧ a*v=b*u+1 := by
  have h := Nat.gcd_eq_gcd_ab a b
  rw [hg.gcd_eq_one] at h
  let A := a.gcdA b
  let B := a.gcdB b
  let k := |A|+|B|+1
  have hk : 0≤k := by dsimp [k]; positivity
  have aa : (1:ℤ) ≤ a := by exact_mod_cast ha
  have bb : (1:ℤ) ≤ b := by exact_mod_cast hb
  have lA := neg_abs_le A
  have lB := le_abs_self B
  have hp : 0 < A+b*k := by
    have := mul_nonneg (sub_nonneg.mpr bb) hk
    have := abs_nonneg B
    dsimp [k] at *
    nlinarith
  have hq : 0 < -B+a*k := by
    have := mul_nonneg (sub_nonneg.mpr aa) hk
    have := abs_nonneg A
    dsimp [k] at *
    nlinarith
  refine ⟨(-B+a*k).toNat,(A+b*k).toNat,by omega,by omega,?_⟩
  zify
  rw [Int.toNat_of_nonneg hp.le,Int.toNat_of_nonneg hq.le]
  dsimp [A,B]
  push_cast at h
  linear_combination -h

theorem exact_endpoints :
    ((((Finset.Icc 5 7).filter (fun p : ℕ => p.Prime ∧ p%3=5%3)).card + 1), ((7 : ℕ)).primeCounting) = (2,4) ∧
    ((((Finset.Icc 166 329).filter (fun p : ℕ => p.Prime ∧ p%3=166%3)).card + 1), ((329 : ℕ)).primeCounting) = (13,66) := by
  decide +kernel

def H1 : Prop := ∀ a b : ℕ, (a=3 ∨ a=4 ∨ a=6) → a<b → a.Coprime b →
    (a,b) ≠ (3,5) → (a,b) ≠ (3,166) →
    let F := a*b-a-b
    let n := ((Finset.Icc b F).filter (fun p => p.Prime ∧ p%a=b%a)).card + (if a.Prime then 1 else 0)
    13*F.primeCounting ≤ 66*n ∧ 2*n ≤ F.primeCounting

def H2 : Prop := ∀ a b u v : ℕ, 3≤a → a<b → a.Coprime b →
    a≠3 → a≠4 → a≠6 → 0<u → 0<v → a*v=b*u+1 →
    let F := (a*b-a-b)
    let n := ∑ j ∈ Finset.Icc 1 (v*F/b), ((min F (a*j/u)).primeCounting - ((b*j-1)/v).primeCounting)
    13*F.primeCounting ≤ 66*n ∧ 2*n ≤ F.primeCounting

set_option maxRecDepth 8000 in
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2506_03620.main := by
  intro residue intervals a b ha hab hg
  have transfer {n P k l : ℕ} (e : (n,P) = (k,l)) (h : 13*l ≤ 66*k ∧ 2*k ≤ l) :
      13*P ≤ 66*n ∧ 2*n ≤ P := by cases e; exact h
  have bounds : 13*(a*b-a-b).primeCounting ≤ 66*piAB a b ∧
      2*piAB a b ≤ (a*b-a-b).primeCounting := by
    by_cases small : a=3 ∨ a=4 ∨ a=6
    · rw [small_count small hab]
      by_cases first : (a,b) = (3,5)
      · cases first
        exact transfer exact_endpoints.1 (by decide)
      by_cases last : (a,b) = (3,166)
      · cases last
        exact transfer exact_endpoints.2 (by decide)
      exact residue a b small hab hg first last
    · obtain ⟨u,v,hu,hv,det⟩ := positive_coordinates (by omega : 0<a) (by omega : 0<b) hg
      rw [count (by omega) (by omega) hu hv det]
      push Not at small
      exact intervals a b u v ha hab hg small.1 small.2.1 small.2.2 hu hv det
  have lo : (13:ℝ)*((a*b-a-b).primeCounting:ℝ) ≤ 66*(piAB a b:ℝ) := by exact_mod_cast bounds.1
  have hi : (2:ℝ)*(piAB a b:ℝ) ≤ ((a*b-a-b).primeCounting:ℝ) := by exact_mod_cast bounds.2
  constructor <;> linarith

end OMA.R_arxiv_2506_03620_R1
