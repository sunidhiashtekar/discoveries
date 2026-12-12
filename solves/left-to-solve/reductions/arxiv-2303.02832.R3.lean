import OMAStatements.S_arxiv_2303_02832
/-!
Ash, Ash, Ash and Plaza ask whether all iterated harmonic numbers with index
and order at least two are nonintegral. For order two the desk note by
@kenja-b uses the valuation of the individual summands to get their parity.
Here we pair consecutive terms and compare the pair to its parent term.
The resulting bound on the change of the dyadic increment stabilizes at
every precision. At precision four the increment is one, producing an
explicit residue test from the leading four binary digits.
-/

open Finset
namespace OMA.R_arxiv_2303_02832_R3

/-- Divisibility by a power of two in the rationals with odd denominator. -/
private def Deep (s : ℤ) (x : ℚ) : Prop := x = 0 ∨ s ≤ padicValRat 2 x

private theorem deep_add {s : ℤ} {x y : ℚ} (hx : Deep s x) (hy : Deep s y) :
    Deep s (x+y) := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · rw [add_zero]; exact Or.inr hx
  by_cases h : x+y=0
  · exact Or.inl h
  exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add h))

private theorem odd_inv (k : ℕ) : Deep 0 (((2*k+1 : ℕ) : ℚ)⁻¹) := by
  right
  rw [padicValRat.inv, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by omega)]
  simp

private theorem odd_part (n : ℕ) : Deep 0 (harmonic (2*n) - harmonic n / 2) := by
  induction n with
  | zero => simp [Deep]
  | succ n ih =>
    have eq : harmonic (2*(n+1)) - harmonic (n+1)/2 =
        harmonic (2*n) - harmonic n/2 + (((2*n+1 : ℕ):ℚ)⁻¹) := by
      rw [show 2*(n+1) = (2*n+1)+1 by omega, harmonic_succ (2*n+1),
        harmonic_succ (2*n), harmonic_succ n]
      push_cast
      have ht : (2*(n:ℚ)+1+1) = 2*(n+1) := by ring
      rw [ht, mul_inv_rev]
      ring
    rw [eq]
    exact deep_add ih (odd_inv n)

private def term (n : ℕ) : ℚ := ((n:ℚ) * harmonic n)⁻¹

private theorem term_odd (n : ℕ) :
    Deep (Nat.log 2 (2*n+1)) (term (2*n+1)) := by
  have hp : (2*n+1:ℕ) ≠ 0 := by omega
  right
  rw [term, padicValRat.inv, padicValRat.mul (Nat.cast_ne_zero.mpr hp)
    (harmonic_pos hp).ne', padicValRat.of_nat, padicValRat_two_harmonic,
    padicValNat.eq_zero_of_not_dvd (by omega)]
  simp

private theorem term_double (n : ℕ) (hn : n ≠ 0) :
    Deep ((Nat.log 2 n : ℤ) + 1) (term (2*n) - term n) := by
  have h2 : 2*n ≠ 0 := by omega
  have ha := (harmonic_pos hn).ne'
  have hb := (harmonic_pos h2).ne'
  have hc : (n:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  let o := harmonic (2*n) - harmonic n / 2
  have eq : term (2*n) - term n = -o / ((n:ℚ)*harmonic n*harmonic (2*n)) := by
    dsimp [term,o]
    push_cast
    field_simp
    ring
  rw [eq]
  rcases odd_part n with ho | ho
  · exact Or.inl (by change o = 0 at ho; simp [ho])
  by_cases z : o = 0
  · exact Or.inl (by simp [z])
  right
  rw [padicValRat.div (neg_ne_zero.mpr z) (mul_ne_zero (mul_ne_zero hc ha) hb),
    padicValRat.neg, padicValRat.mul (mul_ne_zero hc ha) hb, padicValRat.mul hc ha,
    padicValRat.of_nat, padicValRat_two_harmonic, padicValRat_two_harmonic,
    Nat.mul_comm 2 n, Nat.log_mul_base (by decide : 1 < 2) hn]
  change 0 ≤ padicValRat 2 o at ho
  have hle := padicValNat_le_nat_log (p:=2) n
  omega

private def secondSum (n : ℕ) : ℚ := ∑ k ∈ range n, term (k+1)

private theorem secondSum_step (n : ℕ) : secondSum (n+1) = secondSum n + term (n+1) := by
  simp [secondSum, sum_range_succ]

private def jump (n : ℕ) := secondSum (2*n+1) - secondSum n

theorem jump_step (n : ℕ) (hn : 0 < n) :
    Deep ((Nat.log 2 n : ℤ)+1) (jump n - jump (n-1)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have he := term_double (m+1) (by omega)
  have ho := term_odd (m+1)
  have le : Nat.log 2 (m+1) + 1 ≤ Nat.log 2 (2*(m+1)+1) := by
    rw [← Nat.log_mul_base (by decide : 1 < 2) (by omega : m+1 ≠ 0)]
    apply Nat.log_mono_right; omega
  have ho' : Deep ((Nat.log 2 (m+1) : ℤ)+1) (term (2*(m+1)+1)) :=
    ho.imp_right (fun h => by exact_mod_cast (show (Nat.log 2 (m+1) : ℤ)+1 ≤ _ by omega))
  convert deep_add he ho' using 1
  dsimp [jump]
  rw [show 2*(m+1) = 2*m+1+1 by omega, secondSum_step (2*m+1+1), secondSum_step (2*m+1), secondSum_step m]
  ring

private theorem weaken {s t : ℤ} {x : ℚ} (hst : s ≤ t) (h : Deep t x) : Deep s x :=
  h.imp_right (hst.trans ·)

theorem jump_stable (m n : ℕ) (hmn : m ≤ n) :
    Deep ((Nat.log 2 m : ℤ) + 1) (jump n - jump m) := by
  induction n, hmn using Nat.le_induction with
  | base => exact Or.inl (sub_self _)
  | succ n hmn ih =>
    have hi := jump_step (n+1) (by omega)
    simp only [Nat.add_sub_cancel] at hi
    have hlog := Nat.log_mono_right (b := 2) (show m ≤ n+1 by omega)
    have hval : (Nat.log 2 m : ℤ)+1 ≤ (Nat.log 2 (n+1) : ℤ)+1 := by omega
    convert deep_add (weaken hval hi) ih using 1
    ring

private theorem base_jump : Deep 4 (jump 8 - 1) := by
  unfold Deep
  decide +kernel

theorem odd_child (n : ℕ) (hn : 8 ≤ n) : Deep 4 (secondSum (2*n+1) - secondSum n - 1) := by
  have h : Deep 4 (jump n - jump 8) := jump_stable 8 n hn
  change Deep 4 (jump n - 1)
  convert deep_add h base_jump using 1
  ring

theorem even_child (n : ℕ) (hn : 8 ≤ n) : Deep 4 (secondSum (2*n) - secondSum n - 1) := by
  have h := odd_child n hn
  rw [secondSum_step] at h
  have ho := term_odd n
  have hlog := Nat.log_mono_right (b := 2) (show 16 ≤ 2*n+1 by omega)
  have h4 : (4:ℤ) ≤ Nat.log 2 (2*n+1) := by
    exact_mod_cast (show 4 ≤ Nat.log 2 (2*n+1) from hlog)
  have neg : Deep 4 (-term (2*n+1)) := by
    rcases weaken h4 ho with hz | hz
    · exact Or.inl (by rw [hz, neg_zero])
    · exact Or.inr (by simpa using hz)
  convert deep_add h neg using 1
  ring

open OMA.S_arxiv_2303_02832

private theorem firstProduct (k : ℕ) : P 1 k = harmonic k := by
  simp only [P, mul_one, one_mul, one_div, harmonic]
  rw [← Finset.Ico_succ_right_eq_Icc 1 k, Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

theorem secondSum_eq (n : ℕ) : h 2 n = secondSum n := by
  simp only [h, show 2-1=1 by decide, firstProduct, one_div]
  rw [← Finset.Ico_succ_right_eq_Icc 1 n, Finset.sum_Ico_eq_sum_range]
  simp [secondSum, term, Nat.add_comm]

private def seed (p : ℕ) : ℤ := ([14,6,2,10,8,0,12,4] : List ℤ).getD (p-8) 0

private theorem seed_residue (p : ℕ) (hp : 8 ≤ p) (hp' : p < 16) :
    Deep 4 (secondSum p - (seed p : ℚ)) := by
  interval_cases p <;> unfold Deep <;> decide +kernel

theorem descendant (p d r : ℕ) (hp : 8 ≤ p) (hp' : p < 16) (hr : r < 2^d) :
    Deep 4 (secondSum (2^d*p+r) - (d:ℚ) - (seed p:ℚ)) := by
  induction d generalizing r with
  | zero =>
    have : r = 0 := by simpa using hr
    simpa [this] using seed_residue p hp hp'
  | succ d ih =>
    rw [pow_succ] at hr ⊢
    let m := 2^d*p + r/2
    have hpos : 0 < 2^d := by positivity
    have hm : 8 ≤ m := by dsimp [m]; nlinarith only [hp, hpos, Nat.zero_le (r/2)]
    have hi := ih (r/2) (by omega)
    have he : 2^d*2*p+r = 2*m + r%2 := by dsimp [m]; have := Nat.mod_add_div r 2; linarith only [this]
    rw [he]
    have hc : Deep 4 (secondSum (2*m+r%2) - secondSum m - 1) := by
      rcases (show r%2=0 ∨ r%2=1 by omega) with ht | ht
      · simpa [ht] using even_child m hm
      · simpa [ht] using odd_child m hm
    change Deep 4 (secondSum m - (d:ℚ) - (seed p:ℚ)) at hi
    push_cast
    convert deep_add hc hi using 1
    ring

private theorem integer_residue (k : ℤ) (hk : Deep 4 (k : ℚ)) : 16 ∣ k := by
  rcases hk with hz | hv
  · have : k = 0 := by exact_mod_cast hz
    simp [this]
  by_cases hz : k = 0
  · simp [hz]
  rw [padicValRat.of_int] at hv
  have hd : 4 ≤ padicValNat 2 k.natAbs := by exact_mod_cast hv
  have hpow := (Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1) (Int.natAbs_ne_zero.mpr hz)).mpr hd
  exact Int.ofNat_dvd_left.mpr hpow

theorem integer_candidate (p d r : ℕ) (hp : 8 ≤ p) (hp' : p < 16) (hr : r < 2^d)
    (z : ℤ) (hz : h 2 (2^d*p+r) = z) : 16 ∣ z - d - seed p := by
  have hv := descendant p d r hp hp' hr
  rw [← secondSum_eq, hz] at hv
  apply integer_residue
  push_cast
  exact hv

private theorem leading_bits (n : ℕ) (hn : 8 ≤ n) :
    ∃ p d r : ℕ, 8 ≤ p ∧ p < 16 ∧ r < 2^d ∧ n = 2^d*p+r := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 16
    · exact ⟨n,0,0,hn,small,by decide,by simp⟩
    obtain ⟨p,d,r,hp,hp',hr,eq⟩ := ih (n/2) (by omega) (by omega)
    refine ⟨p,d+1,2*r+n%2,hp,hp',?_,?_⟩
    · rw [pow_succ]; omega
    · rw [pow_succ]
      have e := Nat.mod_add_div n 2
      rw [eq] at e
      linarith only [e]

/-- Order two only needs the integer class specified by the leading four binary digits
and the number of subsequent digits. -/
def H1 : Prop := ∀ p d r : ℕ, 8 ≤ p → p < 16 → r < 2^d → ∀ z : ℤ,
  16 ∣ z - d - ([14,6,2,10,8,0,12,4] : List ℤ).getD (p-8) 0 →
  h 2 (2^d*p+r) ≠ (z:ℚ)

/-- Higher iterates retain the original nonintegrality question. -/
def H2 : Prop := ∀ j n : ℕ, 3 ≤ j → 2 ≤ n → ∀ z : ℤ, h j n ≠ (z:ℚ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2303_02832.main := by
  intro h1 h2 j hj n hn ⟨z,hz⟩
  by_cases upper : 3 ≤ j
  · exact h2 j n upper hn z hz
  obtain rfl : j = 2 := by omega
  by_cases large : 8 ≤ n
  · obtain ⟨p,d,r,hp,hp',hr,rfl⟩ := leading_bits n large
    exact h1 p d r hp hp' hr z (integer_candidate p d r hp hp' hr z hz) hz
  have hd : (h 2 n).den ≠ 1 := by interval_cases n <;> decide +kernel
  exact hd (by rw [hz]; simp)

end OMA.R_arxiv_2303_02832_R3
