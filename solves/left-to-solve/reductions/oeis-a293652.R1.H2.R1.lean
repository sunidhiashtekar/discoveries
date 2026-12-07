import OMAReductions.R_oeis_a293652_R1
import Mathlib

/-! A uniform prime-rank bound for the first admissible cofactor up to 716. -/
namespace OMA.R_oeis_a293652_R1_H2_R1

private def weight (k : ℕ) := k.primeFactorsList.sum

-- A cofactor of each possible weight, or 717 when there is no smaller one.
private def witness (e : ℕ) : ℕ :=
  let idx := e/32
  let packed : ℕ := (if idx < 11 then (if idx < 5 then (if idx < 2 then (if idx < 1 then 64991690738028789299749970603699159748730174881038538016650631145753629823399503151814878639821 else 254843507887038147286414630150355476878641906472938229233191460543609792270697880453691613444183) else (if idx < 3 then 1486085675630546646790176244146995753775928201062193771023986528388891282503099852993728536105143 else (if idx < 4 then 266374437162676269382255816782195089481766485841470958141060160564642353342796999736715547608687 else 656441268194749916742769971281608215126531055146174834800623905464734942794434692999041831402189))) else (if idx < 8 then (if idx < 6 then 399873626907733149531636629450907149055093463950784348120509489614101011357852137007203695055319 else (if idx < 7 then 466623221780261589606789101850121615823746709885745425791999737073614138371786422598752661604045 else 1497069664926052004728717798657075732116333192455023579615375686745858723715498719255877842827981)) else (if idx < 9 then 1497069792240861233248146355292293256212063666564988643342576068865907738988742378524624490333901 else (if idx < 10 then 1323937535206947845907810674591622484839175654639951840639475934256854274991203784890587260073677 else 1457436788608849685853500082349845704615627413776892418750830445053428914480841364032370582959821)))) else (if idx < 17 then (if idx < 14 then (if idx < 12 then 800371196142262557475569547852086136791491549029217661050991508397186157753983840678668701894349 else (if idx < 13 then 1497070092624919382704950534693576969025666451590017564472416926962722532577902509643084802504397 else 1497070092624399567562521896815235435914381876223931727150003383374872385451495847155275967182541)) else (if idx < 15 then 1000619980760489110205544528534534788723107966243731211017561684165386107949367132571659543185101 else (if idx < 16 then 1497069678851986690319713321626701147709398653945343738691516608316122776525378959750123981846221 else 1497069742509360950772403886759058464139730859141743774201936711932791881945510816747826909492941))) else (if idx < 20 then (if idx < 18 then 1497070092624642400906281386259177768438242148186284814585985363853703830872658230735057823938253 else (if idx < 19 then 1267618360250602870295048876461575968913910564771166204378043376535872957598723505868149173585613 else 1497070092624919383262199815760614703504480860015622896578682686935832160146120141721764378654413)) else (if idx < 21 then 1497070092624919383262199964148069011155374327161406386097775597649521446945411684464368547399373 else (if idx < 22 then 1497070060796232253035854866203697278064267362153666859539543450271004239503728625097908149716685 else 953988101983628067656841798386582238925)))))
  (packed >>> (10*(e%32))) % 1024

private theorem lookup_sound : (List.range 717).all (fun e =>
    decide (717 ≤ witness e ∨ (1 < witness e ∧ weight (witness e) = e))) := by
  decide +kernel

private theorem weight_bound : (List.range 717).all (fun k => decide (weight k ≤ 716)) := by
  decide +kernel

private def modulus (k : ℕ) := if k = 681 ∨ k = 699 then 2310 else 30

private def survives (k d m r i : ℕ) : Bool :=
  decide (k ≤ witness (d-i)) && decide (Nat.gcd ((r+i)%m) m = 1)

private def row (k d m r : ℕ) : Bool :=
  decide (Nat.gcd r m ≠ 1) || decide (Nat.gcd ((r+d)%m) m ≠ 1) ||
    decide (((List.range d).countP (survives k d m r)) ≤ 22)

private def checked (k : ℕ) : Bool :=
  let d := weight k
  decide (witness d < k) || (List.range (modulus k)).all (row k d (modulus k))

private theorem mod_unit {x m : ℕ} (hp : x.Prime) (hm : 0 < m) (hx : m < x) :
    Nat.gcd (x%m) m = 1 := by
  rw [← Nat.gcd_rec, Nat.gcd_comm]
  exact hp.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le_of_gt hx) (Nat.le_of_dvd hm h))

-- The candidate prime is p-weight(k). Earlier cofactors exclude some offsets
-- in its interval, and small prime divisors of the modulus exclude others.
private theorem bound_of_check {p k : ℕ} (hp : p.Prime) (hlarge : 3026 < p) (hk : 1 < k)
    (hcap : k ≤ 716) (hq : (p-weight k).Prime)
    (hfirst : ∀ b, 1 < b → b < k → ¬ (p-weight b).Prime)
    (audit : checked k) :
    Nat.count (fun i => (p-weight k+i).Prime) (weight k) ≤ 22 := by
  let d := weight k
  let m := modulus k
  let r := (p-d)%m
  have hd : d ≤ 716 := of_decide_eq_true
    (List.all_eq_true.mp weight_bound k (List.mem_range.mpr (by omega)))
  have hm : m = 30 ∨ m = 2310 := by unfold m modulus; split <;> simp
  have hw (e : ℕ) (he : e ≤ d) (h : witness e < k) :
      1 < witness e ∧ weight (witness e) = e := by
    have u := of_decide_eq_true (List.all_eq_true.mp lookup_sound e (List.mem_range.mpr (by omega)))
    exact u.resolve_left (by omega)
  have first (e : ℕ) (he : e ≤ d) (h : (p-e).Prime) : k ≤ witness e := by
    by_contra! hh
    obtain ⟨hgt,hw'⟩ := hw e he hh
    exact hfirst _ hgt hh (by simpa only [hw'] using h)
  have hwd := first d (by omega) hq
  have hr : r < m := Nat.mod_lt _ (by omega)
  have hu := List.all_eq_true.mp (show (List.range m).all (row k d m) = true by
    simpa [checked, ← show weight k = d from rfl, Nat.not_lt.mpr hwd, m, d] using audit) r
    (List.mem_range.mpr hr)
  have hu0 : Nat.gcd r m = 1 := mod_unit hq (by omega) (by omega)
  have eqmod (i : ℕ) : (r+i)%m = (p-d+i)%m := Nat.mod_add_mod _ _ _
  have hend : Nat.gcd ((r+d)%m) m = 1 := by
    rw [eqmod, Nat.sub_add_cancel (by omega)]
    exact mod_unit hp (by omega) (by omega)
  have hrow : (List.range d).countP (survives k d m r) ≤ 22 := by
    simpa [row, hu0, hend] using hu
  apply le_trans _ hrow
  apply List.countP_mono_left
  intro i hi hprime
  have hi' := List.mem_range.mp hi
  have hprime' : (p-d+i).Prime := of_decide_eq_true hprime
  have he : p-(d-i) = p-d+i := by omega
  have hc := first (d-i) (by omega) (he ▸ hprime')
  simp [survives,hc,eqmod,mod_unit hprime' (by omega : 0 < m) (by omega : m < p-d+i)]


set_option maxRecDepth 12000 in
private theorem audit : (List.range' 2 715).all checked := by
  decide +kernel

/-- Any prime above 3026 whose first successful cofactor is at most 716 has type
at most 22 in its cofactor interval. The bound is independent of an upper limit on p. -/
theorem rank_le_22 {p k : ℕ} (hp : p.Prime) (hlarge : 3026 < p) (hk : 1 < k)
    (hcap : k ≤ 716) (hq : (p-k.primeFactorsList.sum).Prime)
    (hfirst : ∀ b, 1 < b → b < k → ¬ (p-b.primeFactorsList.sum).Prime) :
    Nat.count (fun i => (p-k.primeFactorsList.sum+i).Prime) k.primeFactorsList.sum ≤ 22 :=
  bound_of_check hp hlarge hk hcap hq hfirst (List.all_eq_true.mp audit k
    (by rw [List.mem_range'_1]; omega))

/-- Existence of a prime translate on the exceptional inputs. Any witness meeting
the square bound suffices here, irrespective of its rank or minimality. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 110419 < p → p ≤ 14000000000 →
  (∀ j : ℕ, 1 < j → j ≤ 716 → (j+1)^2 < p → ¬ (p-j.primeFactorsList.sum).Prime) →
  ∃ b : ℕ, 1 < b ∧ b ≤ 1835 ∧ (b+1)^2 < p ∧ (p-b.primeFactorsList.sum).Prime

/-- Only a first successful cofactor above 716 needs its prime interval checked. -/
def H2 : Prop := ∀ p k : ℕ, p.Prime → 110419 < p → p ≤ 14000000000 →
  716 < k → k ≤ 1835 → (k+1)^2 < p → (p-k.primeFactorsList.sum).Prime →
  (∀ j : ℕ, 1 < j → j < k → ¬ (p-j.primeFactorsList.sum).Prime) →
  Nat.count (fun i => (p-k.primeFactorsList.sum+i).Prime) k.primeFactorsList.sum ≤ 22

theorem main : H1 → H2 → OMA.R_oeis_a293652_R1.H2 := by
  intro cover sparse p hp hlo hhi
  have existsBounded : ∃ b : ℕ, 1 < b ∧ b ≤ 1835 ∧ (b+1)^2 < p ∧ (p-b.primeFactorsList.sum).Prime := by
    by_cases hs : ∃ j : ℕ, 1 < j ∧ j ≤ 716 ∧ (j+1)^2 < p ∧ (p-j.primeFactorsList.sum).Prime
    · obtain ⟨j,hj,hc,hsq,ht⟩ := hs
      exact ⟨j,hj,by omega,hsq,ht⟩
    · exact cover p hp hlo hhi (fun j hj hc hsq ht => hs ⟨j,hj,hc,hsq,ht⟩)
  obtain ⟨b,hb,hcap,hsq,hq⟩ := existsBounded
  let P := fun j : ℕ => 1 < j ∧ (p-j.primeFactorsList.sum).Prime
  have hex : ∃ j, P j := ⟨b,hb,hq⟩
  let k := Nat.find hex
  have hk : P k := Nat.find_spec hex
  have hkb : k ≤ b := Nat.find_min' hex ⟨hb,hq⟩
  have hsq' : (k+1)^2 < p :=
    lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : k+1 ≤ b+1) 2) hsq
  have hw : k.primeFactorsList.sum < p :=
    Nat.sub_pos_iff_lt.mp hk.2.pos
  have hf (j : ℕ) (hj : 1 < j) (he : j < k) : ¬ (p-j.primeFactorsList.sum).Prime :=
    fun ht => Nat.find_min hex he ⟨hj,ht⟩
  refine ⟨k,hk.1,by omega,hsq',hw,hk.2,hf,?_⟩
  by_cases hc : k ≤ 716
  · exact rank_le_22 hp (by omega) hk.1 hc hk.2 hf
  · exact sparse p k hp hlo hhi (by omega) (by omega) hsq' hk.2 hf

end OMA.R_oeis_a293652_R1_H2_R1
