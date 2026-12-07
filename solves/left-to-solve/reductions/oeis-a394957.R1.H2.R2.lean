import OMAReductions.R_oeis_a394957_R1

/-!
# A394957: arithmetic restrictions on collisions above row 400

This reduction separates the rows two below a prime from the complementary rows.
Both cases inherit the coupled growth bound and a prime-free interval from
Lucas's theorem. In the first case a linear congruence determines the smallest
index and a second-order harmonic congruence constrains the remaining indices.
The complementary case uses residue equations for primes above the row.
-/

namespace PascalCollision

private theorem Bpos {n k : ℕ} (h : k ≤ n) : 0 < (n.choose k : ℤ) := by
  exact_mod_cast Nat.choose_pos h

private theorem Bmono {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n/2) : (n.choose a : ℤ) ≤ (n.choose b : ℤ) := by
  induction b with
  | zero =>
    obtain rfl : a=0 := by omega
    exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with he | hlt
    · subst a
      exact le_rfl
    · have hstep : (n.choose b : ℤ) ≤ (n.choose (b+1) : ℤ) := by
        exact_mod_cast Nat.choose_le_succ_of_lt_half_left (show b<n/2 by omega)
      exact (ih (by omega) (by omega)).trans hstep

private theorem weighted_step (n t : ℕ) (ht : t ≤ n) :
    ((t : ℤ)+1)*((n.choose (t+1) : ℤ)-(n.choose t : ℤ)) = ((n : ℤ)-2*t-1)*(n.choose t : ℤ) := by
  have h := Nat.choose_succ_right_eq n t
  have hz : (n.choose (t+1) : ℤ)*((t : ℤ)+1) = (n.choose t : ℤ)*((n : ℤ)-t) := by
    have hcast := congrArg (fun v : ℕ => (v : ℤ)) h
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub ht] using hcast
  linear_combination hz

/-- A lower bound on the accumulated relative growth on the increasing half-row. -/
theorem weighted_binomial_growth {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n/2) :
    ((b : ℤ)-a)*((n : ℤ)-b-a)*(n.choose a : ℤ) ≤ (b : ℤ)*((n.choose b : ℤ)-(n.choose a : ℤ)) := by
  induction b with
  | zero =>
    obtain rfl : a=0 := by omega
    simp
  | succ b ih =>
    by_cases he : a=b+1
    · subst a
      simp
    · have ha : a ≤ b := by omega
      have hb' : b ≤ n/2 := by omega
      have hbn : b ≤ n := by omega
      have hcoeff : 0 ≤ (n : ℤ)-2*b-1 := by omega
      have hdiff : 0 ≤ (n.choose b : ℤ)-(n.choose a : ℤ) := sub_nonneg.mpr (Bmono ha hb')
      have hold : ((b : ℤ)-a)*((n : ℤ)-b-a)*(n.choose a : ℤ) ≤ ((b : ℤ)+1)*((n.choose b : ℤ)-(n.choose a : ℤ)) :=
        (ih ha hb').trans (mul_le_mul_of_nonneg_right (by omega) hdiff)
      have hnew : ((n : ℤ)-2*b-1)*(n.choose a : ℤ) ≤ ((b : ℤ)+1)*((n.choose (b+1) : ℤ)-(n.choose b : ℤ)) := by
        rw [weighted_step n b hbn]
        exact mul_le_mul_of_nonneg_left (Bmono ha hb') hcoeff
      have hsum := add_le_add hold hnew
      rw [Nat.cast_succ]
      nlinarith only [hsum]

/-- A collision constrains both upper index gaps simultaneously. -/
theorem collision_coupled_gap_bound {n i r s j : ℕ}
    (hir : i < r) (hrs : r ≤ s) (hsj : s < j) (hj : j ≤ n/2)
    (h : n.choose i+n.choose j = n.choose r+n.choose s) :
    ((j : ℤ)-s)*((n : ℤ)-j-s)*((s : ℤ)+((s : ℤ)-r)*((n : ℤ)-s-r)) < (j : ℤ)*s := by
  have hsj' : s ≤ n/2 := by omega
  have hl : 0 < (s : ℤ) := by omega
  have hj' : 0 < (j : ℤ) := by omega
  have hsp : 0 < (n.choose s : ℤ) := Bpos (by omega)
  have hip : 0 < (n.choose i : ℤ) := Bpos (by omega)
  have hGs : 0 ≤ ((s : ℤ)-r)*((n : ℤ)-s-r) :=
    mul_nonneg (by omega) (by omega)
  let top := ((j : ℤ)-s)*((n : ℤ)-j-s)
  let middle := (s : ℤ)+((s : ℤ)-r)*((n : ℤ)-s-r)
  have hm : 0 < middle := by dsimp [middle]; linarith
  have hhigh : top*(n.choose s : ℤ) ≤ (j : ℤ)*((n.choose j : ℤ)-(n.choose s : ℤ)) :=
    weighted_binomial_growth hsj.le hj
  have hmiddle : middle*(n.choose r : ℤ) ≤ (s : ℤ)*(n.choose s : ℤ) := by
    have hh := weighted_binomial_growth hrs hsj'
    dsimp [middle]
    linarith only [hh]
  have hz : (n.choose i : ℤ)+(n.choose j : ℤ)=(n.choose r : ℤ)+(n.choose s : ℤ) := by exact_mod_cast h
  have hmain : top*(n.choose s : ℤ) < (j : ℤ)*(n.choose r : ℤ) := by
    refine lt_of_le_of_lt hhigh ?_
    apply mul_lt_mul_of_pos_left _ hj'
    linarith only [hz,hip]
  change top*middle < (j : ℤ)*s
  apply (mul_lt_mul_iff_left₀ hsp).mp
  calc
    top*middle*(n.choose s : ℤ) = middle*(top*(n.choose s : ℤ)) := by ring
    _ < middle*((j : ℤ)*(n.choose r : ℤ)) := mul_lt_mul_of_pos_left hmain hm
    _ = (j : ℤ)*(middle*(n.choose r : ℤ)) := by ring
    _ ≤ (j : ℤ)*((s : ℤ)*(n.choose s : ℤ)) := mul_le_mul_of_nonneg_left hmiddle hj'.le
    _ = (j : ℤ)*s*(n.choose s : ℤ) := by ring


end PascalCollision

namespace PascalCollision

/-- The one-low-digit case of Lucas's theorem for a prime above half the row. -/
theorem choose_cast_of_large_prime {n k p : ℕ} [Fact p.Prime]
    (hpn : p ≤ n) (hnp : n < 2*p) (hkp : k < p) :
    (n.choose k : ZMod p) = ((n-p).choose k : ℕ) := by
  have hmod : n%p=n-p := by
    rw [Nat.mod_eq_sub_mod hpn,Nat.mod_eq_of_lt (by omega : n-p<p)]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  simpa only [hmod,Nat.mod_eq_of_lt hkp,Nat.div_eq_of_lt hkp,Nat.choose_zero_right,mul_one]
    using (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=n) (k:=k) (p:=p))

/-- In an ordered collision the interval (n−r,n−i] contains no prime.
Such a prime divides exactly the three indexed coefficients with indices at least r. -/
theorem collision_lower_gap_contains_no_prime {n i r s j p : ℕ}
    (hir : i < r) (hrs : r ≤ s) (hsj : s < j) (hj : j ≤ n/2)
    (h : n.choose i+n.choose j=n.choose r+n.choose s)
    (hp : p.Prime) (hpr : n-r < p) (hpi : p ≤ n-i) : False := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hpn : p ≤ n := by omega
  have hnp : n < 2*p := by omega
  have hc : (n.choose i : ZMod p)+n.choose j=n.choose r+n.choose s := by
    simpa only [Nat.cast_add] using congrArg (fun a : ℕ => (a : ZMod p)) h
  rw [choose_cast_of_large_prime hpn hnp (by omega : i<p),
    choose_cast_of_large_prime hpn hnp (by omega : j<p),
    choose_cast_of_large_prime hpn hnp (by omega : r<p),
    choose_cast_of_large_prime hpn hnp (by omega : s<p)] at hc
  rw [Nat.choose_eq_zero_of_lt (by omega : n-p<j),
    Nat.choose_eq_zero_of_lt (by omega : n-p<r),
    Nat.choose_eq_zero_of_lt (by omega : n-p<s)] at hc
  have hz : ((n-p).choose i : ZMod p)=0 := by simpa using hc
  have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hcop := hp.coprime_choose_of_lt (by omega : n-p<p) (by omega : i≤n-p)
  exact (hp.coprime_iff_not_dvd.mp hcop) hdiv


end PascalCollision

namespace PascalCollision

/-- The Pascal row two below a prime reduces to alternating linear residues. -/
theorem choose_prime_minus_two {p k : ℕ} [Fact p.Prime] (hk : k ≤ p-2) :
    (((p-2).choose k : ℕ) : ZMod p) = (-1)^k*((k : ZMod p)+1) := by
  have hp : p.Prime := Fact.out
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ p-2 := by omega
    have hshift : (((p-2-k : ℕ)) : ZMod p) = -((k : ZMod p)+2) := by
      rw [Nat.cast_sub hk',Nat.cast_sub hp.two_le,ZMod.natCast_self]
      push_cast
      ring
    have hknz : (k : ZMod p)+1 ≠ 0 := by
      intro hz
      have hdiv : p ∣ k+1 := (ZMod.natCast_eq_zero_iff (k+1) p).mp
        (by simpa only [Nat.cast_add,Nat.cast_one] using hz)
      have := Nat.le_of_dvd (Nat.succ_pos k) hdiv
      omega
    apply mul_right_cancel₀ hknz
    have hcast := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.choose_succ_right_eq (p-2) k)
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] at hcast ⊢
    rw [hcast,hshift,ih hk',pow_succ]
    ring

/-- A collision in this row forces equality of sums of alternating linear residues. -/
theorem prime_minus_two_collision_congruence {p i r s j : ℕ} [Fact p.Prime]
    (hij : i ≤ j) (hrj : r ≤ j) (hsj : s ≤ j) (hj : j ≤ (p-2)/2)
    (h : (p-2).choose i+(p-2).choose j=(p-2).choose r+(p-2).choose s) :
    (-1 : ZMod p)^i*((i : ZMod p)+1)+(-1)^j*((j : ZMod p)+1) =
      (-1)^r*((r : ZMod p)+1)+(-1)^s*((s : ZMod p)+1) := by
  have hcast := congrArg (fun x : ℕ => (x : ZMod p)) h
  push_cast at hcast
  rwa [choose_prime_minus_two (by omega : i ≤ p-2),choose_prime_minus_two (by omega : j ≤ p-2),
    choose_prime_minus_two (by omega : r ≤ p-2),choose_prime_minus_two (by omega : s ≤ p-2)] at hcast

/-- The congruence determines the smallest index from the other three.
The first three indices share their parity. -/
theorem prime_minus_two_forced_smallest_index {p i r s j : ℕ} [Fact p.Prime]
    (hir : i < r) (hrs : r ≤ s) (hsj : s < j) (hj : j ≤ (p-2)/2)
    (h : (p-2).choose i+(p-2).choose j=(p-2).choose r+(p-2).choose s) :
    i%2=r%2 ∧ r%2=s%2 ∧
      (if s%2=j%2 then i+j=r+s else r+s+j=i+p-2) := by
  have hp : p.Prime := Fact.out
  have hpodd : p%2=1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hpp : 0 < (p : ℤ) := by omega
  let alternatingIndex (k : ℕ) : ℤ :=
    if k%2=0 then (k : ℤ)+1 else -((k : ℤ)+1)
  have alternatingIndex_cast (k : ℕ) :
      (alternatingIndex k : ZMod p) = (-1)^k*((k : ZMod p)+1) := by
    dsimp [alternatingIndex]
    split
    · rename_i he
      rw [(Nat.even_iff.mpr he).neg_one_pow]
      push_cast
      ring
    · rename_i he
      rw [(Nat.odd_iff.mpr (by omega : k%2=1)).neg_one_pow]
      push_cast
      ring
  have heq := prime_minus_two_collision_congruence (by omega : i≤j)
    (by omega : r≤j) hsj.le hj h
  simp only [← alternatingIndex_cast] at heq
  have hd : (p : ℤ) ∣ (alternatingIndex i+alternatingIndex j-alternatingIndex r-alternatingIndex s) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; rw [heq]; ring)
  obtain ⟨w,hw⟩ := hd
  have hbound (k : ℕ) (hk : k≤j) : -(p : ℤ) < 2*alternatingIndex k ∧ 2*alternatingIndex k < p := by
    dsimp [alternatingIndex]
    split <;> omega
  have hb₁ := hbound i (by omega)
  have hb₂ := hbound j le_rfl
  have hb₃ := hbound r (by omega)
  have hb₄ := hbound s hsj.le
  have hleft : (p : ℤ)*(-2) < (p : ℤ)*w := by rw [←hw]; linarith
  have hright : (p : ℤ)*w < (p : ℤ)*2 := by rw [←hw]; linarith
  have hwlo := (mul_lt_mul_iff_right₀ hpp).mp hleft
  have hwhi := (mul_lt_mul_iff_right₀ hpp).mp hright
  have hjsharp : (2 : ℤ)*j+3 ≤ p := by omega
  interval_cases w <;>
    by_cases hi : i%2=0 <;> by_cases hj' : j%2=0 <;>
    by_cases hr : r%2=0 <;> by_cases hs : s%2=0 <;>
    simp [alternatingIndex,hi,hj',hr,hs] at hw <;>
    split <;> omega


end PascalCollision

namespace PascalCollision

private theorem signedCoefficient_eq {p k : ℕ} [Fact p.Prime] (hk : k ≤ p-2) :
    ((-1 : ℤ)^k * ((p-2).choose k : ℤ)) = ((k : ℤ)+1) + p * ((((-1 : ℤ)^k * ((p-2).choose k : ℤ))-((k : ℤ)+1)) / (p : ℤ) : ℤ) := by
  have hz : ((((-1 : ℤ)^k * ((p-2).choose k : ℤ)) - ((k : ℤ)+1) : ℤ) : ZMod p) = 0 := by
    simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_one,
      Int.cast_mul,Int.cast_pow,Int.cast_neg]
    rw [choose_prime_minus_two hk, ←mul_assoc, ←mul_pow]
    simp
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have h := Int.ediv_mul_cancel hd
  change ((((-1 : ℤ)^k * ((p-2).choose k : ℤ))-((k : ℤ)+1)) / (p : ℤ) : ℤ) * (p : ℤ) = ((-1 : ℤ)^k * ((p-2).choose k : ℤ)) - ((k : ℤ)+1) at h
  rw [mul_comm] at h
  omega

private theorem signedCoefficient_step {p k : ℕ} (hk : k+1 ≤ p-2) :
    ((k : ℤ)+1) * ((-1 : ℤ)^(k+1) * ((p-2).choose (k+1) : ℤ)) = ((k : ℤ)+2-p) * ((-1 : ℤ)^k * ((p-2).choose k : ℤ)) := by
  have hraw := congrArg (fun n : ℕ => (n : ℤ)) (Nat.choose_succ_right_eq (p-2) k)
  have hcast : ((p-2).choose (k+1) : ℤ)*((k : ℤ)+1) = ((p-2).choose k : ℤ)*((p : ℤ)-2-k) := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub (by omega : k ≤ p-2),
      Nat.cast_sub (by omega : 2 ≤ p),Nat.cast_one,Nat.cast_ofNat] using hraw
  rw [pow_succ]
  linear_combination -((-1 : ℤ)^k) * hcast

private theorem deviation_step {p k : ℕ} [Fact p.Prime] (hk : k+1 ≤ p-2) :
    ((k : ℤ)+1)*((((-1 : ℤ)^(k+1) * ((p-2).choose (k+1) : ℤ))-(((k+1) : ℤ)+1)) / (p : ℤ) : ℤ) =
      ((k : ℤ)+2-p)*((((-1 : ℤ)^k * ((p-2).choose k : ℤ))-((k : ℤ)+1)) / (p : ℤ) : ℤ)-((k : ℤ)+1) := by
  have hp : p.Prime := Fact.out
  have hstep := signedCoefficient_step hk
  rw [signedCoefficient_eq hk,signedCoefficient_eq (by omega : k ≤ p-2)] at hstep
  simp only [Nat.cast_add,Nat.cast_one] at hstep
  apply mul_right_cancel₀ (by omega : (p : ℤ) ≠ 0)
  linear_combination hstep

/-- Second-order information on row p−2. Dividing the signed deviation from
k+1 by p gives a harmonic sum after reduction modulo p. -/
theorem coefficientDeviation_mod_prime {p k : ℕ} [Fact p.Prime] (hk : k ≤ p-2) :
    (((((-1 : ℤ)^k * ((p-2).choose k : ℤ))-((k : ℤ)+1)) / (p : ℤ) : ℤ) : ZMod p) = -(((k : ZMod p)+1) * (∑ t ∈ Finset.range k, ((t : ZMod p)+2)⁻¹)) := by
  have hp : p.Prime := Fact.out
  induction k with
  | zero => simp
  | succ k ih =>
    have hcast := congrArg (fun x : ℤ => (x : ZMod p)) (deviation_step hk)
    simp only [Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_one,
      Int.cast_ofNat,ZMod.natCast_self,sub_zero] at hcast
    have hknonzero (t : ℕ) (ht : 0 < t) (htp : t < p) : (t : ZMod p) ≠ 0 := by
      intro hz
      exact (not_le_of_gt htp) (Nat.le_of_dvd ht ((ZMod.natCast_eq_zero_iff t p).mp hz))
    have h1 : (k : ZMod p)+1 ≠ 0 := by
      simpa only [Nat.cast_add,Nat.cast_one] using hknonzero (k+1) (by omega) (by omega)
    have h2 : (k : ZMod p)+2 ≠ 0 := by
      simpa only [Nat.cast_add,Nat.cast_ofNat] using hknonzero (k+2) (by omega) (by omega)
    apply mul_left_cancel₀ h1
    simp only [Nat.cast_add,Nat.cast_one]
    rw [hcast,ih (by omega)]
    simp only [Finset.sum_range_succ]
    field_simp
    ring

private theorem sign_from_parity (k : ℕ) : (-1 : ℤ)^k = if k%2=0 then 1 else -1 := by
  split
  · rename_i hk
    exact (Nat.even_iff.mpr hk).neg_one_pow
  · rename_i hk
    exact (Nat.odd_iff.mpr (by omega : k%2=1)).neg_one_pow

private theorem sign_same {i j : ℕ} (h : i%2=j%2) : (-1 : ℤ)^i = (-1)^j := by
  simp only [sign_from_parity,h]

private theorem sign_opp {i j : ℕ} (h : i%2≠j%2) : (-1 : ℤ)^i = -((-1)^j) := by
  by_cases hi : i%2=0
  · have hj : j%2≠0 := by omega
    simp [sign_from_parity,hi,hj]
  · have hj : j%2=0 := by omega
    simp [sign_from_parity,hi,hj]

/-- The harmonic obstruction is necessary for each ordered collision in row p−2. -/
theorem prime_minus_two_collision_harmonic {p i r s j : ℕ} [Fact p.Prime]
    (hir : i < r) (hrs : r ≤ s) (hsj : s < j) (hj : j ≤ (p-2)/2)
    (h : (p-2).choose i+(p-2).choose j=(p-2).choose r+(p-2).choose s) :
    if s%2=j%2 then
      (((i : ZMod p)+1) * (∑ t ∈ Finset.range i, ((t : ZMod p)+2)⁻¹))+(((j : ZMod p)+1) * (∑ t ∈ Finset.range j, ((t : ZMod p)+2)⁻¹)) = (((r : ZMod p)+1) * (∑ t ∈ Finset.range r, ((t : ZMod p)+2)⁻¹))+(((s : ZMod p)+1) * (∑ t ∈ Finset.range s, ((t : ZMod p)+2)⁻¹))
    else (((i : ZMod p)+1) * (∑ t ∈ Finset.range i, ((t : ZMod p)+2)⁻¹))-(((j : ZMod p)+1) * (∑ t ∈ Finset.range j, ((t : ZMod p)+2)⁻¹))-(((r : ZMod p)+1) * (∑ t ∈ Finset.range r, ((t : ZMod p)+2)⁻¹))-(((s : ZMod p)+1) * (∑ t ∈ Finset.range s, ((t : ZMod p)+2)⁻¹)) = -1 := by
  have hp : p.Prime := Fact.out
  have hpnz : (p : ℤ) ≠ 0 := by omega
  have hi' : i ≤ p-2 := by omega
  have hr' : r ≤ p-2 := by omega
  have hs' : s ≤ p-2 := by omega
  have hj' : j ≤ p-2 := by omega
  obtain ⟨hirp,hrsp,hidx⟩ := prime_minus_two_forced_smallest_index hir hrs hsj hj h
  have hcast : ((p-2).choose i : ℤ)+((p-2).choose j : ℤ) = ((p-2).choose r : ℤ)+((p-2).choose s : ℤ) := by exact_mod_cast h
  have hsi := sign_same (hirp.trans hrsp)
  have hsr := sign_same hrsp
  by_cases hpar : s%2=j%2
  · rw [if_pos hpar] at hidx ⊢
    have hsigned : ((-1 : ℤ)^i * ((p-2).choose i : ℤ))+((-1 : ℤ)^j * ((p-2).choose j : ℤ)) = ((-1 : ℤ)^r * ((p-2).choose r : ℤ))+((-1 : ℤ)^s * ((p-2).choose s : ℤ)) := by
      rw [hsi,hsr,sign_same hpar.symm]
      linear_combination (-1 : ℤ)^s * hcast
    rw [signedCoefficient_eq hi',signedCoefficient_eq hj',signedCoefficient_eq hr',signedCoefficient_eq hs'] at hsigned
    have hindex : (i : ℤ)+j=(r : ℤ)+s := by exact_mod_cast hidx
    have hdev : ((((-1 : ℤ)^i * ((p-2).choose i : ℤ))-((i : ℤ)+1)) / (p : ℤ) : ℤ)+((((-1 : ℤ)^j * ((p-2).choose j : ℤ))-((j : ℤ)+1)) / (p : ℤ) : ℤ)=((((-1 : ℤ)^r * ((p-2).choose r : ℤ))-((r : ℤ)+1)) / (p : ℤ) : ℤ)+((((-1 : ℤ)^s * ((p-2).choose s : ℤ))-((s : ℤ)+1)) / (p : ℤ) : ℤ) := by
      apply mul_left_cancel₀ hpnz
      linear_combination hsigned - hindex
    have hmod := congrArg (fun x : ℤ => (x : ZMod p)) hdev
    simp only [Int.cast_add,coefficientDeviation_mod_prime hi',coefficientDeviation_mod_prime hj',
      coefficientDeviation_mod_prime hr',coefficientDeviation_mod_prime hs'] at hmod
    linear_combination -hmod
  · rw [if_neg hpar] at hidx ⊢
    have hsigned : ((-1 : ℤ)^i * ((p-2).choose i : ℤ))-((-1 : ℤ)^j * ((p-2).choose j : ℤ))-((-1 : ℤ)^r * ((p-2).choose r : ℤ))-((-1 : ℤ)^s * ((p-2).choose s : ℤ)) = 0 := by
      rw [hsi,hsr,sign_opp (Ne.symm hpar)]
      linear_combination (-1 : ℤ)^s * hcast
    rw [signedCoefficient_eq hi',signedCoefficient_eq hj',signedCoefficient_eq hr',signedCoefficient_eq hs'] at hsigned
    have hindex : (i : ℤ)-j-r-s-2=-(p : ℤ) := by omega
    have hdev : ((((-1 : ℤ)^i * ((p-2).choose i : ℤ))-((i : ℤ)+1)) / (p : ℤ) : ℤ)-((((-1 : ℤ)^j * ((p-2).choose j : ℤ))-((j : ℤ)+1)) / (p : ℤ) : ℤ)-((((-1 : ℤ)^r * ((p-2).choose r : ℤ))-((r : ℤ)+1)) / (p : ℤ) : ℤ)-((((-1 : ℤ)^s * ((p-2).choose s : ℤ))-((s : ℤ)+1)) / (p : ℤ) : ℤ)=1 := by
      apply mul_left_cancel₀ hpnz
      linear_combination hsigned - hindex
    have hmod := congrArg (fun x : ℤ => (x : ZMod p)) hdev
    simp only [Int.cast_sub,Int.cast_one,coefficientDeviation_mod_prime hi',coefficientDeviation_mod_prime hj',
      coefficientDeviation_mod_prime hr',coefficientDeviation_mod_prime hs'] at hmod
    linear_combination -hmod


end PascalCollision

namespace PascalCollision

/-- If p is prime and n is d below p, the k-th entry in row n equals the
alternating k-th entry in row d+k−1 modulo p. -/
theorem choose_cast_of_prime_above_row {n d p k : ℕ}
    [Fact p.Prime] (hn : n+d=p) (hd : 0<d) (hk : k≤n) :
    (n.choose k : ZMod p) = (-1)^k*((d+k-1).choose k : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ n := by omega
    have hkp : k+1 < p := by omega
    have hshift : ((n-k : ℕ) : ZMod p) = -((d : ZMod p)+k) := by
      have hcast : (n : ZMod p)+(d : ZMod p)=0 := by
        have hn' := congrArg (fun x : ℕ => (x : ZMod p)) hn
        simpa only [Nat.cast_add,ZMod.natCast_self] using hn'
      rw [Nat.cast_sub hk']
      linear_combination hcast
    have hknz : (k : ZMod p)+1 ≠ 0 := by
      intro hz
      have hdiv : p ∣ k+1 := (ZMod.natCast_eq_zero_iff (k+1) p).mp
        (by simpa only [Nat.cast_add,Nat.cast_one] using hz)
      exact not_le_of_gt hkp (Nat.le_of_dvd (Nat.succ_pos k) hdiv)
    have hleft := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.choose_succ_right_eq n k)
    have hright := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.add_one_mul_choose_eq (d+k-1) k)
    have hadd : d+k-1+1=d+k := by omega
    rw [hadd] at hright
    apply mul_right_cancel₀ hknz
    rw [show d+(k+1)-1=d+k by omega]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] at hleft hright ⊢
    rw [hleft,hshift,ih hk',pow_succ]
    linear_combination -((-1 : ZMod p)^k)*hright

/-- A collision in any row gives a polynomial-shaped congruence modulo a nearby
prime above the row. This contains the alternating linear case d=2. -/
theorem collision_congruence_of_prime_above_row {n d p i r s j : ℕ}
    [Fact p.Prime] (hn : n+d=p) (hd : 0<d)
    (hir : i < r) (hrs : r ≤ s) (hsj : s < j) (hj : j ≤ n/2)
    (h : n.choose i+n.choose j=n.choose r+n.choose s) :
    (-1 : ZMod p)^i*((d+i-1).choose i : ℕ)+(-1)^j*((d+j-1).choose j : ℕ) =
      (-1)^r*((d+r-1).choose r : ℕ)+(-1)^s*((d+s-1).choose s : ℕ) := by
  have hcast := congrArg (fun x : ℕ => (x : ZMod p)) h
  simp only [Nat.cast_add] at hcast
  rwa [choose_cast_of_prime_above_row hn hd (by omega : i≤n),
    choose_cast_of_prime_above_row hn hd (by omega : j≤n),
    choose_cast_of_prime_above_row hn hd (by omega : r≤n),
    choose_cast_of_prime_above_row hn hd (by omega : s≤n)] at hcast


end PascalCollision

namespace OMA.R_oeis_a394957_R1_H2_R2

open PascalCollision

private theorem choose_strict_half {n a b : ℕ} (hab : a < b) (hb : b ≤ n/2) :
    n.choose a < n.choose b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hx : n.choose b < n.choose (b+1) := by
      have hs := Nat.choose_succ_right_eq n b
      have hpos : 0 < n.choose b := Nat.choose_pos (by omega)
      have hmul := Nat.mul_lt_mul_of_pos_left (by omega : b+1 < n-b) hpos
      rw [←hs] at hmul
      exact Nat.lt_of_mul_lt_mul_right hmul
    by_cases he : a=b
    · subst a
      exact hx
    · exact (ih (by omega) (by omega)).trans hx

private theorem collision_of_nonmaximal {n : ℕ}
    (h : (OMA.S_oeis_a394957.sumset n).card < (n/2+2).choose 2) :
    ∃ i r s j : ℕ, i < r ∧ r ≤ s ∧ s < j ∧ j ≤ n/2 ∧
      n.choose i+n.choose j=n.choose r+n.choose s := by
  let pairs := (((Finset.range (n/2+1)) ×ˢ (Finset.range (n/2+1))).filter
    fun ij : ℕ × ℕ => ij.1 ≤ ij.2)
  let sum (ij : ℕ × ℕ) := n.choose ij.1+n.choose ij.2
  have hcard : (pairs.image sum).card < pairs.card := by
    rw [OMA.R_oeis_a394957_R1.dom_card (n/2)]
    exact h
  have hnot : ¬Set.InjOn sum (pairs : Set (ℕ × ℕ)) := fun hinj =>
    (ne_of_lt hcard) (Finset.card_image_iff.mpr hinj)
  unfold Set.InjOn at hnot
  push Not at hnot
  obtain ⟨⟨a,b⟩,hab,⟨c,d⟩,hcd,hsum,hne⟩ := hnot
  change (a,b)∈pairs at hab
  change (c,d)∈pairs at hcd
  simp only [pairs,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hab hcd
  change n.choose a+n.choose b=n.choose c+n.choose d at hsum
  rcases lt_trichotomy b d with hbd | he | hdb
  · have hstrict : n.choose b < n.choose d := choose_strict_half hbd (by omega)
    have hca : c < a := by
      by_contra! hac
      have hmono : n.choose a ≤ n.choose c := by
        rcases eq_or_lt_of_le hac with hh | hh
        · subst a; rfl
        · exact (choose_strict_half hh (by omega)).le
      omega
    exact ⟨c,a,b,d,hca,hab.2,hbd,by omega,hsum.symm⟩
  · subst d
    have hac : n.choose a=n.choose c := by omega
    have hval : a=c := by
      rcases lt_trichotomy a c with hh | hh | hh
      · exact absurd hac (ne_of_lt (choose_strict_half hh (by omega)))
      · exact hh
      · exact absurd hac.symm (ne_of_lt (choose_strict_half hh (by omega)))
    exact (hne (by simp [hval])).elim
  · have hstrict : n.choose d < n.choose b := choose_strict_half hdb (by omega)
    have hac : a < c := by
      by_contra! hca
      have hmono : n.choose c ≤ n.choose a := by
        rcases eq_or_lt_of_le hca with hh | hh
        · subst c; rfl
        · exact (choose_strict_half hh (by omega)).le
      omega
    exact ⟨a,c,d,b,hac,hcd.2,hdb,by omega,hsum⟩

/-- In the prime-minus-two rows, classify collisions subject to the exact
index and harmonic equations. Only the square-minus-four family can occur. -/
def H1 : Prop := ∀ p i r s j : ℕ, p.Prime → 400 < p-2 →
    i < r → r ≤ s → s < j → j ≤ (p-2)/2 →
    (p-2).choose i+(p-2).choose j=(p-2).choose r+(p-2).choose s →
    ((j : ℤ)-s)*((p : ℤ)-2-j-s)*((s : ℤ)+((s : ℤ)-r)*((p : ℤ)-2-s-r)) < (j : ℤ)*s →
    (∀ q : ℕ, q.Prime → p-2-r < q → p-2-i < q) →
    i%2=r%2 → r%2=s%2 → (if s%2=j%2 then i+j=r+s else r+s+j=i+p-2) →
    (let w (k : ℕ) := ((k : ZMod p)+1) * ∑ t ∈ Finset.range k, ((t : ZMod p)+2)⁻¹
    if s%2=j%2 then w i+w j=w r+w s else w i-w j-w r-w s=-1) →
    ∃ d : ℕ, 4≤d ∧ p+2=d^2

/-- Classify the surviving collisions in the complementary rows. -/
def H2 : Prop := ∀ n i r s j : ℕ, 400 < n → ¬(n+2).Prime →
    i < r → r ≤ s → s < j → j ≤ n/2 → n.choose i+n.choose j=n.choose r+n.choose s →
    ((j : ℤ)-s)*((n : ℤ)-j-s)*((s : ℤ)+((s : ℤ)-r)*((n : ℤ)-s-r)) < (j : ℤ)*s →
    (∀ q : ℕ, q.Prime → n-r < q → n-i < q) →
    (∀ q d : ℕ, q.Prime → n+d=q → 0<d →
      (-1 : ZMod q)^i*((d+i-1).choose i : ℕ)+(-1)^j*((d+j-1).choose j : ℕ) =
        (-1)^r*((d+r-1).choose r : ℕ)+(-1)^s*((d+s-1).choose s : ℕ)) →
    ∃ d : ℕ, 4≤d ∧ (n+4=d^2 ∨ n+3=d^2 ∨ n+2=d^2)

/-- The two constrained cases imply the remaining step of the merged reduction. -/
theorem main : H1 → H2 → OMA.R_oeis_a394957_R1.H2 := by
  intro h1 h2 n hn h
  obtain ⟨i,r,s,j,hir,hrs,hsj,hj,he⟩ := collision_of_nonmaximal h
  have hgap := collision_coupled_gap_bound hir hrs hsj hj he
  have hfree (q : ℕ) (hp : q.Prime) (hq : n-r < q) : n-i < q :=
    lt_of_not_ge (fun hi => collision_lower_gap_contains_no_prime hir hrs hsj hj he hp hq hi)
  refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
  by_cases hp : (n+2).Prime
  · let p := n+2
    have _ : Fact p.Prime := ⟨hp⟩
    have hpn : p-2=n := by omega
    have hj' : j ≤ (p-2)/2 := by simpa only [hpn] using hj
    have he' : (p-2).choose i+(p-2).choose j=(p-2).choose r+(p-2).choose s := by simpa only [hpn] using he
    have hpar := prime_minus_two_forced_smallest_index hir hrs hsj hj' he'
    have hhar := prime_minus_two_collision_harmonic hir hrs hsj hj' he'
    have hgap' : ((j : ℤ)-s)*((p : ℤ)-2-j-s)*((s : ℤ)+((s : ℤ)-r)*((p : ℤ)-2-s-r)) < (j : ℤ)*s := by
      have hh : (p : ℤ)-2=n := by omega
      rwa [hh]
    have hf' : ∀ q : ℕ, q.Prime → p-2-r < q → p-2-i < q := by simpa only [hpn] using hfree
    obtain ⟨d,hd,hpd⟩ := h1 p i r s j hp (by omega) hir hrs hsj hj' he' hgap' hf' hpar.1 hpar.2.1 hpar.2.2 hhar
    exact ⟨d,hd,Or.inl (by dsimp [p] at hpd; omega)⟩
  · refine h2 n i r s j hn hp hir hrs hsj hj he hgap hfree ?_
    intro q d hq hd hd0
    have _ : Fact q.Prime := ⟨hq⟩
    exact collision_congruence_of_prime_above_row hd hd0 hir hrs hsj hj he

end OMA.R_oeis_a394957_R1_H2_R2
