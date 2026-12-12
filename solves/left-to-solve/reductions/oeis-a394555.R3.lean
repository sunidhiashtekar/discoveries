import OMAStatements.S_oeis_a394555

/-! A finite search over arbitrary sets of prime factors. A row enumerates only
powers of the current prime, with the remaining bound divided by that power.
On a candidate A^e the computation tests the prime factors of one sum. -/

namespace OMA.R_oeis_a394555_R3
open Finset OMA.S_oeis_a394555

private theorem nonzero_rad {k : ℕ} (hk : 0 < k) : rad k ≠ 0 :=
  fun hz => hk.ne' (Nat.zero_dvd.mp (hz ▸ (Nat.prod_primeFactors_dvd k : rad k ∣ k)))

private theorem normalized_prefix {k : ℕ} (hk : 0 < k) (products : List ℕ → ℕ → Finset ℕ)
    (h : ∀ ps x n, (∀ p ∈ ps, Nat.Prime p) →
      (n ∈ products ps x ↔ 0 < n ∧ n ≤ x ∧ ∀ r ∈ n.primeFactors, r ∈ ps)) :
    let ps := k.primeFactors.sort (· ≤ ·)
    ((Icc 1 k).filter fun n => rad n = rad k) =
      (products ps (k/rad k)).image (fun t => rad k*t) := by
  let ps := k.primeFactors.sort (· ≤ ·)
  have hps : ∀ r ∈ ps, r.Prime := by
    intro r hr
    exact Nat.prime_of_mem_primeFactors (by simpa [ps] using hr : r ∈ k.primeFactors)
  have hn := nonzero_rad hk
  ext n
  constructor
  · intro hmem
    obtain ⟨hb,hr⟩ := mem_filter.mp hmem
    obtain ⟨hpos,hbound⟩ := mem_Icc.mp hb
    have hfac : n.primeFactors = k.primeFactors := by
      simpa only [rad,Nat.primeFactors_prod_primeFactors] using congrArg Nat.primeFactors hr
    have hd : rad k ∣ n := hr ▸ Nat.prod_primeFactors_dvd n
    obtain ⟨t,he⟩ := hd
    have ht : 0 < t := by by_contra! hz; simp [show t=0 by omega] at he; omega
    apply mem_image.mpr
    refine ⟨t,(h ps _ t hps).mpr ⟨ht,?_,?_⟩,he.symm⟩
    · rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hn),Nat.mul_comm,← he]
      exact hbound
    · intro r hr
      have hsub := Nat.primeFactors_mono (show t ∣ n by rw [he]; exact dvd_mul_left _ _) (by omega : n ≠ 0)
      simpa [ps,←hfac] using hsub hr
  · intro hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    obtain ⟨htpos,htle,hsub⟩ := (h ps _ t hps).mp ht
    have hs : t.primeFactors ⊆ k.primeFactors := by
      intro r hr
      simpa [ps] using hsub r hr
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (Nat.pos_of_ne_zero hn) htpos,?_⟩,?_⟩
    · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hn)).mp htle
    · change (∏ p ∈ (rad k*t).primeFactors, p) = ∏ p ∈ k.primeFactors, p
      have hrad : (rad k).primeFactors = k.primeFactors := Nat.primeFactors_prod_primeFactors k
      rw [Nat.primeFactors_mul hn htpos.ne',hrad,
        Finset.union_eq_left.mpr hs]

def H1 : Prop :=
  ∃ A e : ℕ, Achilles A ∧ 2 ≤ e ∧
    let k := A^e
    let ps := k.primeFactors.sort (· ≤ ·)
    let row := List.foldr (fun (p : ℕ) (next : ℕ → Finset ℕ) (x : ℕ) =>
      (range (Nat.log p x + 1)).biUnion fun i =>
        (next (x / p^i)).image (fun y => p^i*y))
      (fun x => if 0 < x then {1} else ∅) ps
    (∑ t ∈ row (k / rad k), t).primeFactors ⊆ k.primeFactors

def H2 : Prop :=
  ∀ (ps : List ℕ) (x n : ℕ), (∀ p ∈ ps, p.Prime) →
    let row := List.foldr (fun (p : ℕ) (next : ℕ → Finset ℕ) (x : ℕ) =>
      (range (Nat.log p x + 1)).biUnion fun i =>
        (next (x / p^i)).image (fun y => p^i*y))
      (fun x => if 0 < x then {1} else ∅) ps
    (n ∈ row x ↔ 0 < n ∧ n ≤ x ∧ ∀ r ∈ n.primeFactors, r ∈ ps)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a394555.main := by
  rintro ⟨A,e,hA,he,hw⟩ h₂
  let k := A^e
  have hk : 0 < k := pow_pos hA.1.1 _
  have hr := nonzero_rad hk
  let products (ps : List ℕ) := List.foldr (fun (p : ℕ) (next : ℕ → Finset ℕ) (x : ℕ) =>
      (range (Nat.log p x + 1)).biUnion fun i =>
        (next (x / p^i)).image (fun y => p^i*y))
      (fun x => if 0 < x then {1} else ∅) ps
  let S := products (k.primeFactors.sort (· ≤ ·)) (k/rad k)
  have hpre := normalized_prefix hk products h₂
  change ((Icc 1 k).filter fun n => rad n = rad k) = S.image (fun t => rad k*t) at hpre
  have hsum : (∑ n ∈ (Icc 1 k).filter (fun n => rad n = rad k), n) = rad k * ∑ t ∈ S, t := by
    rw [hpre, sum_image, mul_sum]
    intro u _ v _ huv
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr) huv
  have hm : k ∈ ((Icc 1 k).filter fun n => rad n = rad k) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hk,le_rfl⟩,rfl⟩
  have hle := single_le_sum (f:=id) (fun n _ => Nat.zero_le n) hm
  have hspos : (∑ t ∈ S, t) ≠ 0 := by
    intro hz
    have hz' := hsum.trans (by rw [hz,mul_zero])
    change k ≤ (∑ n ∈ (Icc 1 k).filter (fun n => rad n = rad k), n) at hle
    omega
  refine ⟨k,⟨⟨hk,?_⟩,?_⟩,A,e,hA,he,rfl⟩
  · intro p hp hd
    have hdA := hp.dvd_of_dvd_pow hd
    exact pow_dvd_pow_of_dvd_of_le hdA he
  · rw [hsum]
    change (∏ p ∈ (rad k * ∑ t ∈ S, t).primeFactors, p) = ∏ p ∈ k.primeFactors, p
    rw [Nat.primeFactors_mul hr hspos]
    change (∏ p ∈ (∏ r ∈ k.primeFactors,r).primeFactors ∪ (∑ t ∈ S,t).primeFactors, p) = _
    rw [Nat.primeFactors_prod_primeFactors, Finset.union_eq_left.mpr hw]

end OMA.R_oeis_a394555_R3
