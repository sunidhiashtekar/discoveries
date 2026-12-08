import OMAReductions.R_mo_268590_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-!
For sufficiently large bases and odd lengths of at least seventeen, an index-one
palindrome has fixed leading corrections and first carry at least two.
Through thirty-seven digits the normalized second-order gap is nonpositive.

Credit: @sunidhiashtekar
-/

namespace FourBasePalindromes

open scoped BigOperators

/-- A checked high-prefix quotient in a palindrome gives the congruence
modulo the corresponding power of the base. -/
theorem power_dvd_sub_top_digits {base n i m : ℕ} {topDigits : List ℕ}
    (base_valid : 2 ≤ base) (length : (base.digits n).length = i + m)
    (palindrome : (base.digits n).reverse = base.digits n)
    (top : n / base ^ i = Nat.ofDigits base topDigits)
    (topLength : topDigits.length = m) (valid : ∀ digit ∈ topDigits, digit < base) :
    (base : ℤ)^m ∣ (n : ℤ) - (Nat.ofDigits base topDigits.reverse : ℕ) := by
  have drop_eq : (base.digits n).drop i = topDigits := by
    apply Nat.ofDigits_inj_of_len_eq (by omega : 1 < base)
    · simp [length, topLength]
    · intro digit member
      exact Nat.digits_lt_base base_valid (List.mem_of_mem_drop member)
    · exact valid
    · rw [← Nat.self_div_pow_eq_ofDigits_drop i n base_valid, top]
  have take_eq : (base.digits n).take m = topDigits.reverse := by
    rw [← palindrome, List.take_reverse, length, Nat.add_sub_cancel, drop_eq]
  have whole := List.take_append_drop m (base.digits n)
  rw [take_eq] at whole
  have hn : n = Nat.ofDigits base (topDigits.reverse ++ (base.digits n).drop m) := by
    rw [whole, Nat.ofDigits_digits]
  use (Nat.ofDigits base ((base.digits n).drop m) : ℤ)
  nth_rw 1 [hn]
  rw [Nat.ofDigits_append, List.length_reverse, topLength]
  push_cast
  ring

/-- For a palindrome, the two leading digits in a prefix quotient are
also the two least significant digits, in reverse order of significance. -/
theorem square_dvd_sub_top_two {base n i x y : ℕ}
    (base_valid : 2 ≤ base) (length : (base.digits n).length = i + 2)
    (palindrome : (base.digits n).reverse = base.digits n)
    (top : n / base ^ i = base * x + y) (hx : x < base) (hy : y < base) :
    (base : ℤ)^2 ∣ (n : ℤ) - ((x : ℤ) + (base : ℤ) * (y : ℤ)) := by
  have high : n / base ^ i = Nat.ofDigits base [y, x] := by
    rw [top]
    simp [Nat.ofDigits_cons, add_comm]
  have valid (digit : ℕ) (member : digit ∈ [y, x]) : digit < base := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact hy
    · exact hx
  simpa [Nat.ofDigits_cons, Nat.cast_add, Nat.cast_mul] using
    power_dvd_sub_top_digits base_valid length palindrome high (by simp) valid

private theorem symmetric_odd_sum {k : ℕ} {a : ℕ → ℤ}
    (symmetry : ∀ i ≤ 2 * k, a (2 * k - i) = a i) (f : ℤ → ℤ)
    (odd : ∀ v, f (2 * (k : ℤ) - v) = -f v) :
    ∑ i ∈ Finset.range (2 * k + 1), f i * a i = 0 := by
  have reflected := Finset.sum_range_reflect (fun i => f (i : ℤ) * a i) (2 * k + 1)
  simp only [Nat.add_sub_cancel] at reflected
  have signed :
      (∑ i ∈ Finset.range (2 * k + 1), f ((2 * k - i : ℕ) : ℤ) * a (2 * k - i)) =
        -(∑ i ∈ Finset.range (2 * k + 1), f i * a i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ 2 * k := by simpa [Finset.mem_range] using hi
    have cast_index : ((2 * k - i : ℕ) : ℤ) = 2 * (k : ℤ) - i := by
      push_cast [Nat.cast_sub hi']
      rfl
    rw [cast_index, symmetry i hi', odd, neg_mul]
  omega

private theorem indexed_digit_sum (base : ℕ) (row : List ℕ) :
    ((Nat.ofDigits base row : ℕ) : ℤ) =
      ∑ i ∈ Finset.range row.length, (base : ℤ)^i * (row.getD i 0 : ℤ) := by
  induction row with
  | nil => simp [Nat.ofDigits]
  | cons d row ih =>
    simp only [Nat.ofDigits_cons, Nat.cast_add, Nat.cast_mul, List.length_cons,
      Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ, pow_zero, one_mul]
    rw [ih, Finset.mul_sum]
    simp only [pow_succ', mul_assoc, add_comm (d : ℤ)]

private theorem indexed_palindrome_symmetry {row : List ℕ} {k : ℕ}
    (length : row.length = 2 * k + 1) (pal : row.reverse = row) :
    ∀ i ≤ 2 * k, row.getD (2 * k - i) 0 = row.getD i 0 := by
  intro i hi
  have inside : i < row.length := by omega
  have eq := congrFun (List.getD_reverse i inside) (0 : ℕ)
  rw [pal, length, Nat.add_sub_cancel] at eq
  exact eq.symm

private theorem shifted_power_mod_square (q : ℤ) (i : ℕ) :
    q^2 ∣ (q + 1)^i - (1 + (i : ℤ) * q) := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨w, eq⟩ := ih
    refine ⟨w * (q + 1) + i, ?_⟩
    rw [pow_succ, Nat.cast_succ]
    linear_combination (q + 1) * eq

/-- The first two outer digit pairs of an odd palindrome of at least five
digits give a lower bound on its digit sum. The sum gives the residue modulo `q²`. -/
theorem odd_palindrome_successor_sum_with_outer_digits {q n k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k)
    (length : ((q + 1).digits n).length = 2 * k + 1)
    (pal : ((q + 1).digits n).reverse = (q + 1).digits n) :
    ∃ A : ℤ, (2 : ℤ) * (n % (q + 1) : ℕ) ≤ A ∧
      (2 ≤ k → (2 : ℤ) * (((q + 1).digits n).getD 0 0 + ((q + 1).digits n).getD 1 0 : ℕ) ≤ A) ∧
      A ≤ (2 * (k : ℤ) + 1) * q ∧
      (q : ℤ)^2 ∣ (n : ℤ) - (1 + (k : ℤ) * q) * A := by
  let row := (q + 1).digits n
  let a (i : ℕ) : ℤ := row.getD i 0
  let A := ∑ i ∈ Finset.range (2 * k + 1), a i
  have repr : (n : ℤ) = ∑ i ∈ Finset.range (2 * k + 1), ((q : ℤ) + 1)^i * a i := by
    have eq := indexed_digit_sum (q + 1) row
    rw [show Nat.ofDigits (q + 1) row = n from Nat.ofDigits_digits _ _] at eq
    simpa [row, a, length] using eq
  have symm (i : ℕ) (hi : i ≤ 2 * k) : a (2 * k - i) = a i := by
    dsimp [a, row]
    exact_mod_cast indexed_palindrome_symmetry length pal i hi
  have nonneg (i : ℕ) : 0 ≤ a i := by dsimp [a]; positivity
  have top (i : ℕ) (hi : i ∈ Finset.range (2 * k + 1)) : a i ≤ q := by
    have inside : i < row.length := by simpa [row, length] using Finset.mem_range.mp hi
    have mem : row.getD i 0 ∈ row := by rw [List.getD_eq_getElem row 0 inside]; exact List.getElem_mem _
    have small := Nat.digits_lt_base (by omega : 2 ≤ q + 1) mem
    dsimp [a]
    exact_mod_cast (show row.getD i 0 ≤ q by omega)
  have Aupper : A ≤ (2 * (k : ℤ) + 1) * q := by
    dsimp only [A]
    calc
      _ ≤ ∑ _i ∈ Finset.range (2 * k + 1), (q : ℤ) := Finset.sum_le_sum top
      _ = _ := by simp
  have subset : ({0, 2 * k} : Finset ℕ) ⊆ Finset.range (2 * k + 1) := by
    intro i mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl <;> simp
  have lower := Finset.sum_le_sum_of_subset_of_nonneg (f := a) subset (fun i _ _ => nonneg i)
  have a0 : a 0 = (n % (q + 1) : ℕ) := by
    have head : row.getD 0 0 = n % (q + 1) := by
      simpa [row] using Nat.getD_digits n 0 (by omega : 2 ≤ q + 1)
    dsimp [a]
    exact_mod_cast head
  have Alower : (2 : ℤ) * (n % (q + 1) : ℕ) ≤ A := by
    dsimp only [A]
    rw [← a0]
    have neq : (0 : ℕ) ∉ ({2 * k} : Finset ℕ) := by simp only [Finset.mem_singleton]; omega
    rw [Finset.sum_insert neq, Finset.sum_singleton, show a (2 * k) = a 0 by simpa using symm 0 (by omega)] at lower
    linarith
  have outer_lower (hk2 : 2 ≤ k) : 2 * (a 0 + a 1) ≤ A := by
    have subset : ({0, 1, 2 * k - 1, 2 * k} : Finset ℕ) ⊆ Finset.range (2 * k + 1) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_range]
      omega
    have lower := Finset.sum_le_sum_of_subset_of_nonneg (f := a) subset (fun i _ _ => nonneg i)
    have distinct₀ : (0 : ℕ) ∉ ({1, 2 * k - 1, 2 * k} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have distinct₁ : (1 : ℕ) ∉ ({2 * k - 1, 2 * k} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have distinct₂ : (2 * k - 1 : ℕ) ∉ ({2 * k} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      omega
    rw [Finset.sum_insert distinct₀, Finset.sum_insert distinct₁, Finset.sum_insert distinct₂,
      Finset.sum_singleton, symm 1 (by omega), show a (2 * k) = a 0 by simpa using symm 0 (by omega)] at lower
    linarith only [lower]
  refine ⟨A, Alower, ?_, Aupper, ?_⟩
  · intro hk2
    simpa only [Nat.cast_add] using outer_lower hk2
  have weighted := symmetric_odd_sum symm (fun i => i - (k : ℤ)) (by intro i; ring)
  have first : (∑ i ∈ Finset.range (2 * k + 1), (i : ℤ) * a i) = (k : ℤ) * A := by
    change (∑ i ∈ Finset.range (2 * k + 1), ((i : ℤ) - k) * a i) = 0 at weighted
    simpa [A, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_eq_zero] using weighted
  have collapsed :
      (∑ i ∈ Finset.range (2 * k + 1), (1 + (i : ℤ) * q) * a i) = (1 + (k : ℤ) * q) * A := by
    simp_rw [add_mul, one_mul, mul_right_comm _ (q : ℤ) (a _), Finset.sum_add_distrib,
      ← Finset.sum_mul, first]
    dsimp [A]
    ring
  have grouped :
      (q : ℤ)^2 ∣ ∑ i ∈ Finset.range (2 * k + 1),
        (((q : ℤ) + 1)^i - (1 + (i : ℤ) * q)) * a i :=
    Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_left (shifted_power_mod_square _ i) _)
  simpa only [sub_mul, Finset.sum_sub_distrib, ← repr, collapsed] using grouped

private theorem prefix_window {n base exponent digits : ℕ} (base_pos : 0 < base)
    (quotient : n / base^exponent = digits) :
    digits * base^exponent ≤ n ∧ n < digits * base^exponent + base^exponent := by
  constructor
  · rw [← quotient]
    exact Nat.div_mul_le_self _ _
  · rw [← add_one_mul]
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos base_pos)).mp
    omega

/-- The first two low digits in the smaller base determine the
successor palindrome's digit sum if the sum lies below the modulus. -/
theorem successor_digit_sum_eq_carry {q k n x y t A : ℤ}
    (hq : 0 < q) (hx : 0 ≤ x ∧ x < q) (ht : 0 ≤ t ∧ t < q)
    (hsum : 0 ≤ A ∧ A < q^2)
    (low : q^2 ∣ n - (x + y * q))
    (successor : q^2 ∣ n - (1 + k * q) * A)
    (digit : q ∣ y - (k * x + t)) :
    A = x + q * t := by
  obtain ⟨c, hc⟩ := digit
  have matchLow : q^2 ∣ x + y * q - (1 + k * q) * (x + q * t) := by
    exact ⟨c - k * t, by linear_combination q * hc⟩
  have forward : (1 + k * q) * A ≡ (1 + k * q) * (x + q * t) [ZMOD q^2] :=
    (Int.modEq_of_dvd successor).trans
      ((Int.modEq_of_dvd low).symm.trans (Int.modEq_of_dvd matchLow).symm)
  have inverse : (1 - k * q) * (1 + k * q) ≡ 1 [ZMOD q^2] :=
    Int.modEq_of_dvd ⟨k^2, by ring⟩
  have cancel : A ≡ x + q * t [ZMOD q^2] := by
    have factored : ((1 - k * q) * (1 + k * q)) * A ≡
        ((1 - k * q) * (1 + k * q)) * (x + q * t) [ZMOD q^2] := by
      simpa only [mul_assoc] using forward.mul_left (1 - k * q)
    simpa only [one_mul] using (inverse.mul_right A).symm.trans
      (factored.trans (inverse.mul_right (x + q * t)))
  have t_le : t + 1 ≤ q := by omega
  have wide : q * (t + 1) ≤ q * q := mul_le_mul_of_nonneg_left t_le hq.le
  have target_low : 0 ≤ x + q * t := add_nonneg hx.1 (mul_nonneg hq.le ht.1)
  have target_high : x + q * t < q^2 := by nlinarith only [wide, hx.2]
  change A % (q^2) = (x + q * t) % (q^2) at cancel
  rwa [Int.emod_eq_of_lt hsum.1 hsum.2, Int.emod_eq_of_lt target_low target_high] at cancel

end FourBasePalindromes

namespace FourBasePalindromes

open scoped BigOperators Nat

private noncomputable def tail (d m : ℕ) (x : ℝ) : ℝ :=
  (1 + x)^d - ∑ i ∈ Finset.range m, (d.choose i : ℝ) * x^i

theorem tail_at_most_twice {d m : ℕ} {x : ℝ}
    (hm : m ≤ d + 1) (hx : 0 ≤ x) (small : (d : ℝ) * x ≤ 1 / 2) :
    0 ≤ tail d m x ∧ tail d m x ≤ 2 * ((d : ℝ) * x)^m / (m.factorial : ℝ) := by
  obtain ⟨nonneg, upper⟩ := binomialTail_bounds hm hx (by linarith : (d : ℝ) * x < 1)
  have factor : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have compare : (m.factorial : ℝ) / 2 ≤ (m.factorial : ℝ) * (1 - (d : ℝ) * x) := by
    have h := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - (d : ℝ) * x by linarith) factor.le
    linarith
  refine ⟨nonneg, ?_⟩
  calc
    tail d m x ≤ ((d : ℝ) * x)^m / ((m.factorial : ℝ) * (1 - (d : ℝ) * x)) := upper
    _ ≤ ((d : ℝ) * x)^m / ((m.factorial : ℝ) / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) compare
    _ = _ := by ring

/-- In the index-two prefix gap, the terms below the integral constant
are too small to let a constant of `-2` or less meet the other window. -/
theorem indexTwo_constant_at_least_neg_one {k : ℕ} {x a s : ℝ} {constant : ℤ}
    (hk : 4 ≤ k) (hx : 0 < x) (small : (k : ℝ)^2 * x ≤ 1 / 100)
    (ha : a ≤ 5 / 2) (hs : s ≤ 5 / 2 * (k : ℝ))
    (window : -(1 + x)^(2 * k - 1) < (constant : ℝ) +
      tail (2 * k + 1) 3 x / ((k : ℝ) * x^2) + a * tail (2 * k) 2 x / x +
      s * tail (2 * k - 1) 1 x) :
    -1 ≤ constant := by
  let K : ℝ := k
  have large : 4 ≤ K := by dsimp [K]; exact_mod_cast hk
  have pos : 0 < K := by linarith
  have kx : K * x ≤ 1 / 100 := calc
    _ ≤ K^2 * x := mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg pos.le (show 0 ≤ K - 1 by linarith)]) hx.le
    _ ≤ _ := small
  have d₃ : ((2 * k + 1 : ℕ) : ℝ) ≤ 3 * K := by
    push_cast
    change 2 * K + 1 ≤ 3 * K
    linarith
  have d₂ : ((2 * k : ℕ) : ℝ) = 2 * K := by push_cast; rfl
  have d₁ : ((2 * k - 1 : ℕ) : ℝ) ≤ 2 * K := by
    have cast_le : ((2 * k - 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
      exact_mod_cast (Nat.sub_le (2 * k) 1)
    exact cast_le.trans_eq d₂
  have dx₃ := mul_le_mul_of_nonneg_right d₃ hx.le
  have dx₁ := mul_le_mul_of_nonneg_right d₁ hx.le
  have small₃ : ((2 * k + 1 : ℕ) : ℝ) * x ≤ 1 / 2 := by nlinarith only [dx₃, kx]
  have small₂ : ((2 * k : ℕ) : ℝ) * x ≤ 1 / 2 := by rw [d₂]; nlinarith only [kx]
  have small₁ : ((2 * k - 1 : ℕ) : ℝ) * x ≤ 1 / 2 := by nlinarith only [dx₁, kx]
  obtain ⟨_, upper₃⟩ := tail_at_most_twice (m := 3) (by omega) hx.le small₃
  obtain ⟨nonneg₂, upper₂⟩ := tail_at_most_twice (m := 2) (by omega) hx.le small₂
  obtain ⟨nonneg₁, upper₁⟩ := tail_at_most_twice (m := 1) (by omega) hx.le small₁
  have cube : tail (2 * k + 1) 3 x ≤ 9 * K^3 * x^3 := calc
    _ ≤ 2 * (((2 * k + 1 : ℕ) : ℝ) * x)^3 / 6 := by norm_num at upper₃ ⊢; exact upper₃
    _ ≤ 2 * (3 * K * x)^3 / 6 := by
      have h := pow_le_pow_left₀ (by positivity) dx₃ 3
      linarith
    _ = _ := by ring
  have square : tail (2 * k) 2 x ≤ 4 * K^2 * x^2 := calc
    _ ≤ 2 * ((2 * K) * x)^2 / 2 := by rw [← d₂]; norm_num at upper₂ ⊢; exact upper₂
    _ = _ := by ring
  have linear : tail (2 * k - 1) 1 x ≤ 4 * K * x := by
    norm_num at upper₁
    nlinarith only [upper₁, dx₁]
  have err₃ : tail (2 * k + 1) 3 x / (K * x^2) ≤ 9 * K^2 * x := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ 9 * K^3 * x^3 := cube
      _ = _ := by ring
  have err₂ : a * tail (2 * k) 2 x / x ≤ 10 * K^2 * x := by
    apply (div_le_iff₀ hx).mpr
    calc
      _ ≤ (5 / 2 : ℝ) * tail (2 * k) 2 x := mul_le_mul_of_nonneg_right ha nonneg₂
      _ ≤ (5 / 2 : ℝ) * (4 * K^2 * x^2) := mul_le_mul_of_nonneg_left square (by positivity)
      _ = _ := by ring
  have err₁ : s * tail (2 * k - 1) 1 x ≤ 10 * K^2 * x := calc
    _ ≤ (5 / 2 : ℝ) * K * tail (2 * k - 1) 1 x := mul_le_mul_of_nonneg_right hs nonneg₁
    _ ≤ (5 / 2 : ℝ) * K * (4 * K * x) := mul_le_mul_of_nonneg_left linear (by positivity)
    _ = _ := by ring
  have width : (1 + x)^(2 * k - 1) ≤ 1 + 4 * K * x := by
    have h : (1 + x)^(2 * k - 1) - 1 ≤ 4 * K * x := by
      simpa [tail, Finset.sum_range_succ] using linear
    linarith
  by_contra! neg
  have const : (constant : ℝ) ≤ -2 := by exact_mod_cast (show constant ≤ -2 by omega)
  change K^2 * x ≤ 1 / 100 at small
  change -(1 + x)^(2 * k - 1) < (constant : ℝ) +
    tail (2 * k + 1) 3 x / (K * x^2) + a * tail (2 * k) 2 x / x +
    s * tail (2 * k - 1) 1 x at window
  linarith only [window, width, const, err₃, err₂, err₁, kx, small]

theorem normalized_indexTwo_prefix_gap {q aB aC sB sC : ℝ}
    {k : ℕ} {constant : ℤ} (hk : 0 < k) (qpos : 0 < q)
    (leading : (1 / (k : ℝ)) * (2 * k + 1 : ℕ) + aC - aB = 0)
    (constant_eq : (constant : ℝ) = (1 / (k : ℝ)) * ((2 * k + 1).choose 2 : ℕ) +
      aC * (2 * k : ℕ) + sC - sB) :
    let x := 1 / q
    let lowB := (1 / (k : ℝ)) * q^(2 * k + 1) + aB * q^(2 * k) + sB * q^(2 * k - 1)
    let lowC := (1 / (k : ℝ)) * (q + 1)^(2 * k + 1) + aC * (q + 1)^(2 * k) +
      sC * (q + 1)^(2 * k - 1)
    (lowC - lowB) / q^(2 * k - 1) = (constant : ℝ) +
      tail (2 * k + 1) 3 x / ((k : ℝ) * x^2) + aC * tail (2 * k) 2 x / x +
      sC * tail (2 * k - 1) 1 x := by
  let K : ℝ := k
  let x : ℝ := 1 / q
  let ratio : ℝ := 1 / K
  let lowB := ratio * q^(2 * k + 1) + aB * q^(2 * k) + sB * q^(2 * k - 1)
  let lowC := ratio * (q + 1)^(2 * k + 1) + aC * (q + 1)^(2 * k) + sC * (q + 1)^(2 * k - 1)
  have kpos : 0 < K := by dsimp [K]; exact_mod_cast hk
  have xpos : 0 < x := one_div_pos.mpr qpos
  change (lowC - lowB) / q^(2 * k - 1) = (constant : ℝ) +
    tail (2 * k + 1) 3 x / (K * x^2) + aC * tail (2 * k) 2 x / x +
    sC * tail (2 * k - 1) 1 x
  have gap := normalized_prefix_gap qpos (show 0 < k by omega) ratio aB aC sB sC
  change (lowC - lowB) / q^(2 * k) = ratio * (2 * k + 1 : ℕ) + aC - aB +
    ratio / x * tail (2 * k + 1) 2 x + aC * ((1 + x)^(2 * k) - 1) +
    x * (sC * (1 + x)^(2 * k - 1) - sB) at gap
  change ratio * (2 * k + 1 : ℕ) + aC - aB = 0 at leading
  rw [leading, zero_add] at gap
  have exponent : q^(2 * k) = q^(2 * k - 1) * q := by
    rw [← pow_succ]
    congr 1
    omega
  have adjusted : (lowC - lowB) / q^(2 * k - 1) = q * ((lowC - lowB) / q^(2 * k)) := by
    rw [exponent]
    field_simp
  have tail₃ (d : ℕ) :
      tail d 2 x = tail d 3 x + (d.choose 2 : ℝ) * x^2 := by
    simp [tail, Finset.sum_range_succ]
    ring
  have tail₂ : (1 + x)^(2 * k) - 1 = (2 * k : ℕ) * x + tail (2 * k) 2 x := by
    simp [tail, Finset.sum_range_succ]
    ring
  have tail₁ : (1 + x)^(2 * k - 1) = 1 + tail (2 * k - 1) 1 x := by
    simp [tail]
  have inv : q = 1 / x := by dsimp [x]; simp
  rw [adjusted, gap, tail₃, tail₂, tail₁]
  nth_rw 1 [inv]
  rw [constant_eq]
  dsimp only [ratio, K]
  field_simp
  ring

end FourBasePalindromes

namespace FourBasePalindromes

private theorem low_digits_of_square_dvd {base n x y : ℕ} (base_valid : 2 ≤ base)
    (hx : x < base) (hy : y < base)
    (congruent : (base : ℤ)^2 ∣ (n : ℤ) - ((x : ℤ) + (base : ℤ) * y)) :
    (base.digits n).getD 0 0 = x ∧ (base.digits n).getD 1 0 = y := by
  have block_bound : x + base * y < base^2 := by
    have product := Nat.mul_le_mul_left base (show y + 1 ≤ base by omega)
    rw [Nat.mul_add, Nat.mul_one] at product
    rw [pow_two]
    omega
  have congruence := Int.modEq_of_dvd congruent
  change ((x : ℤ) + (base : ℤ) * y) % (base : ℤ)^2 = (n : ℤ) % (base : ℤ)^2 at congruence
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast block_bound)] at congruence
  have remainder : n % base^2 = x + base * y := by exact_mod_cast congruence.symm
  have first : n % base = x := by
    calc
      n % base = (n % base^2) % base := (Nat.mod_mod_of_dvd n (dvd_pow_self base (by decide))).symm
      _ = x := by rw [remainder, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have second : n / base % base = y := by
    calc
      n / base % base = (n % base^2) / base := by rw [pow_two, Nat.mod_mul_right_div_self]
      _ = y := by
        rw [remainder, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, zero_add]
  constructor
  · rw [Nat.getD_digits n 0 base_valid, pow_zero, Nat.div_one]
    exact first
  · rw [Nat.getD_digits n 1 base_valid, pow_one]
    exact second

/-- The four outer digits of the successor palindrome force a lower
bound on the smaller base's second-digit carry. -/
theorem adjacent_palindrome_carry_lower {q n k x y X Y t : ℕ}
    (hk : 2 ≤ k) (large : 2 * k + 1 < q)
    (lengthB : (q.digits n).length = 2 * k + 1)
    (lengthC : ((q + 1).digits n).length = 2 * k + 1)
    (palB : (q.digits n).reverse = q.digits n)
    (palC : ((q + 1).digits n).reverse = (q + 1).digits n)
    (topB : n / q^(2 * k - 1) = q * x + y)
    (topC : n / (q + 1)^(2 * k - 1) = (q + 1) * X + Y)
    (hx : x < q) (hy : y < q) (hX : X < q + 1) (hY : Y < q + 1)
    (carry : y = (k * x + t) % q) (ht : t < q) :
    (2 : ℤ) * ((X : ℤ) + Y) ≤ (x : ℤ) + q * t := by
  have lowB : (q : ℤ)^2 ∣ (n : ℤ) - ((x : ℤ) + y * q) := by
    simpa [mul_comm (q : ℤ)] using
      square_dvd_sub_top_two (by omega : 2 ≤ q) (by omega : (q.digits n).length = (2 * k - 1) + 2)
        palB topB hx hy
  have lowC : ((q + 1 : ℕ) : ℤ)^2 ∣ (n : ℤ) - ((X : ℤ) + ((q + 1 : ℕ) : ℤ) * Y) :=
    square_dvd_sub_top_two (by omega : 2 ≤ q + 1)
      (by omega : ((q + 1).digits n).length = (2 * k - 1) + 2) palC topC hX hY
  obtain ⟨leading, next⟩ := low_digits_of_square_dvd (by omega) hX hY lowC
  obtain ⟨A, nonneg, lower, upper, successor⟩ :=
    odd_palindrome_successor_sum_with_outer_digits (show 1 ≤ q by omega) (by omega : 1 ≤ k) lengthC palC
  have qpos : 0 < (q : ℤ) := by exact_mod_cast (show 0 < q by omega)
  have Aq : A < (q : ℤ)^2 := by
    have large' : (2 * (k : ℤ) + 1) < q := by exact_mod_cast large
    exact upper.trans_lt (by simpa [pow_two] using mul_lt_mul_of_pos_right large' qpos)
  let u : ℤ := ((k * x + t) / q : ℕ)
  have hu : (y : ℤ) + q * u = (k : ℤ) * x + t := by
    have equation : y + q * ((k * x + t) / q) = k * x + t := by
      rw [carry]
      exact Nat.mod_add_div _ _
    dsimp [u]
    exact_mod_cast equation
  have digit : (q : ℤ) ∣ (y : ℤ) - ((k : ℤ) * x + t) :=
    ⟨-u, by linear_combination hu⟩
  have eq := successor_digit_sum_eq_carry qpos ⟨by positivity, by exact_mod_cast hx⟩
    ⟨by positivity, by exact_mod_cast ht⟩ ⟨by linarith, Aq⟩ lowB successor digit
  have outer := lower hk
  rw [leading, next, Nat.cast_add] at outer
  rwa [← eq]

end FourBasePalindromes

namespace FourBasePalindromes.IndexOne

open scoped BigOperators Nat

private noncomputable def tail (d m : ℕ) (x : ℝ) : ℝ :=
  (1 + x)^d - ∑ i ∈ Finset.range m, (d.choose i : ℝ) * x^i

private theorem tail_succ (d m : ℕ) (x : ℝ) :
    tail d m x = tail d (m + 1) x + (d.choose m : ℝ) * x^m := by
  simp only [tail, Finset.sum_range_succ]
  ring

/-- The first-order coefficient after inserting the index-one leading digit
and second digit of the successor palindrome. -/
theorem linear_coefficient {k : ℕ} {offset t T D : ℤ} (hk : 4 ≤ k)
    (constant : D = (k : ℤ) + offset + T - t) :
    let K : ℝ := k
    let a := (offset : ℝ) / (2 * K) + 1 / 2
    let s := (offset : ℝ) / 2 + T
    ((2 * k + 1).choose 3 : ℕ) / (2 * K) + a * ((2 * k).choose 2 : ℕ) +
      s * (2 * k - 1 : ℕ) =
      (2 * K - 1) * ((t : ℝ) + D + (1 - K) / 6) := by
  let K : ℝ := k
  have pos : 0 < K := by dsimp [K]; exact_mod_cast (show 0 < k by omega)
  have cast_sub : ((2 * k - 1 : ℕ) : ℝ) = 2 * K - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
    push_cast
    rfl
  have two : (((2 * k).choose 2 : ℕ) : ℝ) = K * (2 * K - 1) := by
    have eq := congrArg (fun n : ℕ => (n : ℝ)) (Nat.descFactorial_eq_factorial_mul_choose (2 * k) 2)
    rw [Nat.descFactorial_succ (2 * k) 1, Nat.descFactorial_one] at eq
    push_cast at eq
    norm_num [Nat.factorial, cast_sub] at eq
    nlinarith only [eq]
  have three : (((2 * k + 1).choose 3 : ℕ) : ℝ) = K * ((2 * K + 1) * (2 * K - 1) / 3) := by
    have eq := congrArg (fun n : ℕ => (n : ℝ)) (Nat.descFactorial_eq_factorial_mul_choose (2 * k + 1) 3)
    rw [Nat.descFactorial_succ (2 * k + 1) 2, Nat.descFactorial_succ (2 * k + 1) 1,
      Nat.descFactorial_one, show 2 * k + 1 - 2 = 2 * k - 1 by omega, Nat.add_sub_cancel] at eq
    push_cast at eq
    norm_num [Nat.factorial, cast_sub] at eq
    nlinarith only [eq]
  have castConstant : (D : ℝ) = K + offset + T - t := by
    dsimp [K]
    exact_mod_cast constant
  dsimp only
  rw [two, three, cast_sub, castConstant]
  change _ / (2 * K) + ((offset : ℝ) / (2 * K) + 1 / 2) * (K * (2 * K - 1)) +
    ((offset : ℝ) / 2 + T) * (2 * K - 1) = _
  field_simp
  ring

/-- At shared index one, the normalized fractional gap constrains each of
the two edge values of its integral term. The coefficient identity records
the first-order expansion on the corresponding edge. -/
theorem restrict_edge_constants {k : ℕ} {t D : ℤ} {x a s : ℝ}
    (hk : 4 ≤ k) (hx : 0 < x) (small : (k : ℝ)^2 * x ≤ 1 / 100)
    (ha : -2 ≤ a ∧ a ≤ 1) (hs : -(5 / 2) * (k : ℝ) ≤ s ∧ s ≤ (5 / 2) * (k : ℝ))
    (window :
      let F := (D : ℝ) + tail (2 * k + 1) 3 x / (2 * (k : ℝ) * x^2) +
        a * tail (2 * k) 2 x / x + s * tail (2 * k - 1) 1 x
      (-(1 + x)^(2 * k - 1)) < F ∧ F < 1)
    (coefficient : D = 1 ∨ D = -1 →
      ((2 * k + 1).choose 3 : ℕ) / (2 * (k : ℝ)) + a * ((2 * k).choose 2 : ℕ) +
        s * (2 * k - 1 : ℕ) =
      (2 * (k : ℝ) - 1) * ((t : ℝ) + D + (1 - (k : ℝ)) / 6)) :
    -1 ≤ D ∧ D ≤ 1 ∧ (D = 1 → 6 * (t + 1) ≤ (k : ℤ) - 1) ∧
      (D = -1 → (k : ℤ) - 1 ≤ 6 * t) := by
  let K : ℝ := k
  have large : 4 ≤ K := by dsimp [K]; exact_mod_cast hk
  have pos : 0 < K := by linarith
  have kx : K * x ≤ 1 / 100 := calc
    _ ≤ K^2 * x :=
      mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg pos.le (show 0 ≤ K - 1 by linarith)]) hx.le
    _ ≤ _ := small
  have castSub : ((2 * k - 1 : ℕ) : ℝ) = 2 * K - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
    push_cast
    rfl
  have d₃ : ((2 * k + 1 : ℕ) : ℝ) * x ≤ 3 * (K * x) := by
    have d : ((2 * k + 1 : ℕ) : ℝ) ≤ 3 * K := by
      push_cast
      change 2 * K + 1 ≤ 3 * K
      linarith
    nlinarith only [mul_le_mul_of_nonneg_right d hx.le]
  have d₂ : ((2 * k : ℕ) : ℝ) = 2 * K := by push_cast; rfl
  have d₁ : ((2 * k - 1 : ℕ) : ℝ) * x ≤ 2 * (K * x) := by
    rw [castSub]
    nlinarith only [hx]
  have small₃ : ((2 * k + 1 : ℕ) : ℝ) * x ≤ 1 / 2 := by linarith
  have small₂ : ((2 * k : ℕ) : ℝ) * x ≤ 1 / 2 := by rw [d₂]; nlinarith only [kx]
  have small₁ : ((2 * k - 1 : ℕ) : ℝ) * x ≤ 1 / 2 := by linarith
  obtain ⟨p₃, _⟩ := tail_at_most_twice (m := 3) (by omega) hx.le small₃
  obtain ⟨p₄, good₄⟩ := tail_at_most_twice (m := 4) (by omega) hx.le small₃
  obtain ⟨p₂₂, good₂₂⟩ := tail_at_most_twice (m := 2) (by omega) hx.le small₂
  obtain ⟨p₂₃, good₂₃⟩ := tail_at_most_twice (m := 3) (by omega) hx.le small₂
  obtain ⟨p₁₁, good₁₁⟩ := tail_at_most_twice (m := 1) (by omega) hx.le small₁
  obtain ⟨p₁₂, good₁₂⟩ := tail_at_most_twice (m := 2) (by omega) hx.le small₁
  change 0 ≤ tail (2 * k + 1) 3 x at p₃
  change 0 ≤ tail (2 * k + 1) 4 x at p₄
  change tail (2 * k + 1) 4 x ≤ _ at good₄
  change 0 ≤ tail (2 * k) 2 x at p₂₂
  change tail (2 * k) 2 x ≤ _ at good₂₂
  change 0 ≤ tail (2 * k) 3 x at p₂₃
  change tail (2 * k) 3 x ≤ _ at good₂₃
  change 0 ≤ tail (2 * k - 1) 1 x at p₁₁
  change tail (2 * k - 1) 1 x ≤ _ at good₁₁
  change 0 ≤ tail (2 * k - 1) 2 x at p₁₂
  change tail (2 * k - 1) 2 x ≤ _ at good₁₂
  have q₄ : tail (2 * k + 1) 4 x ≤ 7 * K^4 * x^4 := by
    have raised := pow_le_pow_left₀ (by positivity) d₃ 4
    push_cast at raised
    norm_num at good₄
    nlinarith only [raised, good₄, show 0 ≤ K^4 * x^4 by positivity]
  have q₂₂ : tail (2 * k) 2 x ≤ 4 * K^2 * x^2 := by
    rw [d₂] at good₂₂
    norm_num at good₂₂
    nlinarith only [good₂₂]
  have q₂₃ : tail (2 * k) 3 x ≤ 3 * K^3 * x^3 := by
    rw [d₂] at good₂₃
    norm_num at good₂₃
    nlinarith only [good₂₃, show 0 ≤ K^3 * x^3 by positivity]
  have q₁₁ : tail (2 * k - 1) 1 x ≤ 4 * K * x := by
    norm_num at good₁₁
    nlinarith only [good₁₁, d₁]
  have q₁₂ : tail (2 * k - 1) 2 x ≤ 4 * K^2 * x^2 := by
    have raised := pow_le_pow_left₀ (by positivity) d₁ 2
    norm_num at good₁₂
    nlinarith only [raised, good₁₂]
  have below : -1 ≤ D := by
    apply indexTwo_constant_at_least_neg_one hk hx small (ha.2.trans (by norm_num)) hs.2
    change -(1 + x)^(2 * k - 1) < (D : ℝ) + tail (2 * k + 1) 3 x / (K * x^2) +
      a * tail (2 * k) 2 x / x + s * tail (2 * k - 1) 1 x
    have smaller :
        tail (2 * k + 1) 3 x / (2 * K * x^2) ≤ tail (2 * k + 1) 3 x / (K * x^2) :=
      div_le_div_of_nonneg_left p₃ (by positivity) (by nlinarith [show 0 ≤ K * x^2 by positivity])
    have left := window.1
    change _ < (D : ℝ) + tail (2 * k + 1) 3 x / (2 * K * x^2) +
      a * tail (2 * k) 2 x / x + s * tail (2 * k - 1) 1 x at left
    linarith only [left, smaller]
  have above : D ≤ 1 := by
    have a_lower : -(8 * K^2 * x) ≤ a * tail (2 * k) 2 x / x := by
      apply (le_div_iff₀ hx).mpr
      calc
        _ = (-2 : ℝ) * (4 * K^2 * x^2) := by ring
        _ ≤ (-2 : ℝ) * tail (2 * k) 2 x := mul_le_mul_of_nonpos_left q₂₂ (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_right ha.1 p₂₂
    have s_lower : -(10 * K^2 * x) ≤ s * tail (2 * k - 1) 1 x := calc
      _ = (-(5 / 2) * K) * (4 * K * x) := by ring
      _ ≤ (-(5 / 2) * K) * tail (2 * k - 1) 1 x :=
        mul_le_mul_of_nonpos_left q₁₁ (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right hs.1 p₁₁
    have first : 0 ≤ tail (2 * k + 1) 3 x / (2 * K * x^2) := div_nonneg p₃ (by positivity)
    by_contra! high
    have high' : (2 : ℝ) ≤ D := by exact_mod_cast (show 2 ≤ D by omega)
    have right := window.2
    change (D : ℝ) + tail (2 * k + 1) 3 x / (2 * K * x^2) +
      a * tail (2 * k) 2 x / x + s * tail (2 * k - 1) 1 x < 1 at right
    change K^2 * x ≤ 1 / 100 at small
    linarith only [right, high', first, a_lower, s_lower, small]
  let F (c : ℝ) := tail (2 * k + 1) 3 x / (2 * K * x^2) +
    a * tail (2 * k) 2 x / x + c * tail (2 * k - 1) 1 x
  let linear (c : ℝ) := ((2 * k + 1).choose 3 : ℕ) / (2 * K) +
    a * ((2 * k).choose 2 : ℕ) + c * (2 * k - 1 : ℕ)
  let error (c : ℝ) := tail (2 * k + 1) 4 x / (2 * K * x^2) +
    a * tail (2 * k) 3 x / x + c * tail (2 * k - 1) 2 x
  have expand (c : ℝ) : F c = linear c * x + error c := by
    dsimp [F, linear, error]
    rw [tail_succ (2 * k + 1) 3, tail_succ (2 * k) 2, tail_succ (2 * k - 1) 1]
    simp only [Nat.choose_one_right, pow_one]
    field_simp
    ring
  have err_scale : K^3 * x^2 ≤ K * x / 100 := by
    have scaled := mul_le_mul_of_nonneg_right small (show 0 ≤ K * x by positivity)
    nlinarith only [scaled]
  have x_le : 4 * x ≤ K * x := mul_le_mul_of_nonneg_right large hx.le
  have err_lower : -(16 * K^3 * x^2) ≤ error s := by
    have e₁ : 0 ≤ tail (2 * k + 1) 4 x / (2 * K * x^2) := div_nonneg p₄ (by positivity)
    have e₂ : -(6 * K^3 * x^2) ≤ a * tail (2 * k) 3 x / x := by
      apply (le_div_iff₀ hx).mpr
      calc
        _ = (-2 : ℝ) * (3 * K^3 * x^3) := by ring
        _ ≤ (-2 : ℝ) * tail (2 * k) 3 x := mul_le_mul_of_nonpos_left q₂₃ (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_right ha.1 p₂₃
    have e₃ : -(10 * K^3 * x^2) ≤ s * tail (2 * k - 1) 2 x := calc
      _ = (-(5 / 2) * K) * (4 * K^2 * x^2) := by ring
      _ ≤ (-(5 / 2) * K) * tail (2 * k - 1) 2 x :=
        mul_le_mul_of_nonpos_left q₁₂ (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right hs.1 p₁₂
    dsimp only [error]
    linarith only [e₁, e₂, e₃]
  have err_upper : error (s + 1) ≤ 18 * K^3 * x^2 := by
    have e₁ : tail (2 * k + 1) 4 x / (2 * K * x^2) ≤ 4 * K^3 * x^2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      calc
        _ ≤ 7 * K^4 * x^4 := q₄
        _ ≤ _ := by nlinarith only [show 0 ≤ K^4 * x^4 by positivity]
    have e₂ : a * tail (2 * k) 3 x / x ≤ 3 * K^3 * x^2 := by
      apply (div_le_iff₀ hx).mpr
      calc
        _ ≤ 1 * tail (2 * k) 3 x := mul_le_mul_of_nonneg_right ha.2 p₂₃
        _ ≤ 3 * K^3 * x^3 := by simpa using q₂₃
        _ = _ := by ring
    have e₃ : (s + 1) * tail (2 * k - 1) 2 x ≤ 11 * K^3 * x^2 := calc
      _ ≤ (11 / 4 * K) * tail (2 * k - 1) 2 x :=
        mul_le_mul_of_nonneg_right (by linarith only [hs.2, large]) p₁₂
      _ ≤ (11 / 4 * K) * (4 * K^2 * x^2) := mul_le_mul_of_nonneg_left q₁₂ (by positivity)
      _ = _ := by ring
    dsimp only [error]
    linarith only [e₁, e₂, e₃]
  refine ⟨below, above, ?_, ?_⟩
  · intro one
    by_contra! violation
    have integer : (k : ℤ) ≤ 6 * (t + 1) := by omega
    have real : K ≤ 6 * ((t : ℝ) + 1) := by dsimp [K]; exact_mod_cast integer
    have c : (2 * K - 1) / 6 ≤ linear s := by
      have eq := coefficient (Or.inl one)
      rw [one, Int.cast_one] at eq
      change linear s = _ at eq
      rw [eq]
      have p := mul_le_mul_of_nonneg_left
        (show (1 / 6 : ℝ) ≤ (t : ℝ) + 1 + (1 - K) / 6 by linarith only [real])
        (show 0 ≤ 2 * K - 1 by linarith)
      linarith only [p]
    have right : (D : ℝ) + F s < 1 := by
      have inequality := window.2
      change (D : ℝ) + tail (2 * k + 1) 3 x / (2 * K * x^2) +
        a * tail (2 * k) 2 x / x + s * tail (2 * k - 1) 1 x < 1 at inequality
      dsimp only [F]
      linarith only [inequality]
    rw [one, Int.cast_one, expand] at right
    have scaled := mul_le_mul_of_nonneg_right c hx.le
    nlinarith only [right, scaled, err_lower, err_scale, x_le, show 0 < K * x by positivity]
  · intro neg
    by_contra! violation
    have integer : 6 * t + 2 ≤ (k : ℤ) := by omega
    have real : 6 * (t : ℝ) + 2 ≤ K := by dsimp [K]; exact_mod_cast integer
    have c : linear (s + 1) ≤ -(2 * K - 1) / 6 := by
      have eq := coefficient (Or.inr neg)
      rw [neg, Int.cast_neg, Int.cast_one] at eq
      change linear s = _ at eq
      have plus : linear (s + 1) = linear s + (2 * k - 1 : ℕ) := by dsimp [linear]; ring
      rw [plus, eq, castSub]
      have p := mul_le_mul_of_nonneg_left
        (show (t : ℝ) + (1 - K) / 6 ≤ -(1 / 6) by linarith only [real])
        (show 0 ≤ 2 * K - 1 by linarith)
      linarith only [p]
    have width : (1 + x)^(2 * k - 1) = 1 + tail (2 * k - 1) 1 x := by simp [tail]
    have left := window.1
    change _ < (D : ℝ) + tail (2 * k + 1) 3 x / (2 * K * x^2) +
      a * tail (2 * k) 2 x / x + s * tail (2 * k - 1) 1 x at left
    rw [neg, Int.cast_neg, Int.cast_one, width] at left
    have positive : 0 < F (s + 1) := by dsimp only [F] at left ⊢; linarith only [left]
    rw [expand] at positive
    have scaled := mul_le_mul_of_nonneg_right c hx.le
    nlinarith only [positive, scaled, err_upper, err_scale, x_le, show 0 < K * x by positivity]

/-- Apply the edge restrictions to the unnormalized two-digit windows. -/
theorem restrict_overlapping_prefixes {q aB aC sB sC : ℝ} {k : ℕ} {t D : ℤ}
    (hk : 4 ≤ k) (hq : 100 * (k : ℝ)^2 ≤ q)
    (ha : -2 ≤ aC ∧ aC ≤ 1) (hs : -(5 / 2) * (k : ℝ) ≤ sC ∧ sC ≤ (5 / 2) * (k : ℝ))
    (leading : (1 / (2 * (k : ℝ))) * (2 * k + 1 : ℕ) + aC - aB = 0)
    (constant : (D : ℝ) = (1 / (2 * (k : ℝ))) * ((2 * k + 1).choose 2 : ℕ) +
      aC * (2 * k : ℕ) + sC - sB)
    (coefficient :
      ((2 * k + 1).choose 3 : ℕ) / (2 * (k : ℝ)) + aC * ((2 * k).choose 2 : ℕ) +
        sC * (2 * k - 1 : ℕ) = (2 * (k : ℝ) - 1) * ((t : ℝ) + D + (1 - (k : ℝ)) / 6))
    (overlap :
      let rho : ℝ := 1 / (2 * (k : ℝ))
      let lowB := rho * q^(2 * k + 1) + aB * q^(2 * k) + sB * q^(2 * k - 1)
      let lowC := rho * (q + 1)^(2 * k + 1) + aC * (q + 1)^(2 * k) + sC * (q + 1)^(2 * k - 1)
      (-(q + 1)^(2 * k - 1)) < lowC - lowB ∧ lowC - lowB < q^(2 * k - 1)) :
    -1 ≤ D ∧ D ≤ 1 ∧ (D = 1 → 6 * (t + 1) ≤ (k : ℤ) - 1) ∧
      (D = -1 → (k : ℤ) - 1 ≤ 6 * t) := by
  let K : ℝ := k
  let x : ℝ := 1 / q
  let rho : ℝ := 1 / (2 * K)
  let lowB := rho * q^(2 * k + 1) + aB * q^(2 * k) + sB * q^(2 * k - 1)
  let lowC := rho * (q + 1)^(2 * k + 1) + aC * (q + 1)^(2 * k) + sC * (q + 1)^(2 * k - 1)
  have kpos : 0 < K := by dsimp [K]; exact_mod_cast (show 0 < k by omega)
  have qpos : 0 < q := lt_of_lt_of_le (by positivity) hq
  have xpos : 0 < x := one_div_pos.mpr qpos
  have small : (k : ℝ)^2 * x ≤ 1 / 100 := by
    dsimp [x]
    rw [mul_one_div, div_le_iff₀ qpos]
    linarith only [hq]
  have double : 1 / K = 2 * rho := by dsimp [rho]; field_simp
  have leading2 : (1 / K) * (2 * k + 1 : ℕ) + 2 * aC - 2 * aB = 0 := by
    rw [double]
    change rho * (2 * k + 1 : ℕ) + aC - aB = 0 at leading
    linarith only [leading]
  have constant2 : ((2 * D : ℤ) : ℝ) = (1 / K) * ((2 * k + 1).choose 2 : ℕ) +
      2 * aC * (2 * k : ℕ) + 2 * sC - 2 * sB := by
    rw [double]
    push_cast
    change (D : ℝ) = rho * ((2 * k + 1).choose 2 : ℕ) + aC * (2 * k : ℕ) + sC - sB at constant
    push_cast at constant
    linarith only [constant]
  have gap2 := normalized_indexTwo_prefix_gap (by omega : 0 < k) qpos leading2 constant2
  have gap : (lowC - lowB) / q^(2 * k - 1) = (D : ℝ) +
      tail (2 * k + 1) 3 x / (2 * K * x^2) + aC * tail (2 * k) 2 x / x +
      sC * tail (2 * k - 1) 1 x := by
    have eq := congrArg (fun v : ℝ => v / 2) gap2
    convert eq using 1
    · dsimp [lowB, lowC]
      rw [double]
      ring
    · change (D : ℝ) + tail (2 * k + 1) 3 x / (2 * K * x^2) + aC * tail (2 * k) 2 x / x +
        sC * tail (2 * k - 1) 1 x =
        (((2 * D : ℤ) : ℝ) + tail (2 * k + 1) 3 x / (K * x^2) + 2 * aC * tail (2 * k) 2 x / x +
          2 * sC * tail (2 * k - 1) 1 x) / 2
      push_cast
      field_simp
  have width : (q + 1)^(2 * k - 1) / q^(2 * k - 1) = (1 + x)^(2 * k - 1) := by
    rw [← div_pow]
    congr 1
    dsimp [x]
    field_simp
  have positive : 0 < q^(2 * k - 1) := pow_pos qpos _
  have left := div_lt_div_of_pos_right overlap.1 positive
  have right := div_lt_div_of_pos_right overlap.2 positive
  rw [neg_div, width, gap] at left
  rw [gap, div_self positive.ne'] at right
  exact restrict_edge_constants hk xpos small ha hs ⟨left, right⟩ (fun _ => coefficient)

end FourBasePalindromes.IndexOne

namespace FourBasePalindromes.IndexOne

open scoped BigOperators Nat

/-- For the index-one prefix forms, the leading digits differ by one
and the two edge cases of the next coefficient restrict the carry. -/
theorem actual_prefixes {q n k e E t T : ℕ}
    (hk : 4 ≤ k) (large : 100 * k^2 ≤ q) (he : e ≤ 2) (hE : E ≤ 2)
    (ht : t ≤ 2 * k) (hT : T ≤ 2 * k)
    (topB :
      let x := (q + k) / (2 * k) - e
      n / q^(2 * k - 1) = q * x + (k * x + t) % q)
    (topC :
      let x := (q + 1 + k) / (2 * k) - E
      n / (q + 1)^(2 * k - 1) = (q + 1) * x + (k * x + T) % (q + 1)) :
    let x := (q + k) / (2 * k) - e
    let X := (q + 1 + k) / (2 * k) - E
    let offset : ℤ := 2 * (k : ℤ) * X - ((q + 1 : ℕ) : ℤ)
    let D : ℤ := k + offset + T - t
    X + 1 = x ∧ -1 ≤ D ∧ D ≤ 1 ∧
      (D = 1 → 6 * (t + 1) ≤ k - 1) ∧ (D = -1 → k - 1 ≤ 6 * t) ∧
      (0 < t → e = 0 ∧ (8 ≤ k → E = 1)) := by
  let K : ℝ := k
  let rho : ℝ := 1 / (2 * K)
  let x (b correction : ℕ) := (b + k) / (2 * k) - correction
  let y (b correction carry : ℕ) := (k * x b correction + carry) % b
  let alpha (b correction : ℕ) : ℝ := (x b correction : ℝ) - (b : ℝ) / (2 * K)
  let a (b correction : ℕ) : ℝ := alpha b correction + 1 / 2
  let s (b correction carry : ℕ) : ℝ := K * alpha b correction + carry
  let low (b correction carry : ℕ) := rho * (b : ℝ)^(2 * k + 1) +
    a b correction * (b : ℝ)^(2 * k) + s b correction carry * (b : ℝ)^(2 * k - 1)
  let C := q + 1
  let offset : ℤ := 2 * (k : ℤ) * x C E - (C : ℤ)
  let D : ℤ := k + offset + T - t
  let g : ℤ := 1 + (x C E : ℤ) - (x q e : ℤ)
  have Kpos : 0 < K := by dsimp [K]; exact_mod_cast (show 0 < k by omega)
  have short : 6 * k * (k + 1) ≤ q := by
    nlinarith only [large, hk, show 0 ≤ k^2 by positivity]
  have data {b correction carry : ℕ} (hb : 6 * k * (k + 1) ≤ b)
      (hc : correction ≤ 2) (ht' : carry ≤ 2 * k)
      (top : n / b^(2 * k - 1) = b * x b correction + y b correction carry) :
      a b correction ∈ Set.Icc (-2 : ℝ) 1 ∧
      s b correction carry ∈ Set.Icc (-(5 / 2) * K) ((5 / 2) * K) ∧
      low b correction carry ≤ n ∧
      (n : ℝ) < low b correction carry + (b : ℝ)^(2 * k - 1) := by
    obtain ⟨aLo, aHi, sLo, sHi, yform, _, _, odd⟩ :=
      FourBasePrefix.natPrefixBounds (j := 1) (e := correction) (t := carry) (by omega : 2 ≤ k)
        hb (by decide) hc ht'
    have αlo : -(5 / 2 : ℝ) ≤ alpha b correction := by simpa [alpha, x, K] using aLo
    have αhi : alpha b correction ≤ 1 / 2 := by simpa [alpha, x, K] using aHi
    have sLo' : -(5 : ℝ) * K / 2 ≤ s b correction carry := by simpa [s, alpha, x, K] using sLo
    have sHi' : s b correction carry ≤ (5 : ℝ) * K / 2 := by simpa [s, alpha, x, K] using sHi
    have second : (y b correction carry : ℝ) = (1 / 2 : ℝ) * b + s b correction carry := by
      have odd_one : Odd (1 : ℕ) := ⟨0, by decide⟩
      have ident := odd odd_one
      rw [ident] at yform
      simpa [s, y, alpha, x, K] using yform
    have first : (x b correction : ℝ) = rho * b + alpha b correction := by
      dsimp [rho, alpha]
      rw [one_div, div_eq_mul_inv _ (2 * K)]
      ring
    have exponent : (b : ℝ)^(2 * k) = (b : ℝ)^(2 * k - 1) * b := by
      rw [← pow_succ]
      congr 1
      omega
    have low_eq :
        (((b * x b correction + y b correction carry) * b^(2 * k - 1) : ℕ) : ℝ) =
          low b correction carry := by
      dsimp only [low, a]
      push_cast
      rw [first, second, pow_succ (b : ℝ) (2 * k), exponent]
      ring
    obtain ⟨lo, hi⟩ := prefix_window (by nlinarith : 0 < b) top
    refine ⟨⟨?_, ?_⟩, ⟨by linarith only [sLo'], by linarith only [sHi']⟩, ?_, ?_⟩
    · dsimp only [a]; linarith only [αlo]
    · dsimp only [a]; linarith only [αhi]
    · rw [← low_eq]; exact_mod_cast lo
    · rw [← low_eq]; exact_mod_cast hi
  obtain ⟨aB, sB, loB, hiB⟩ := data short he ht topB
  obtain ⟨aC, sC, loC, hiC⟩ := data (show 6 * k * (k + 1) ≤ C by dsimp [C]; omega) hE hT topC
  have Ccast : (C : ℝ) = (q : ℝ) + 1 := by simp [C]
  have overlap :
      let startB := rho * (q : ℝ)^(2 * k + 1) + a q e * (q : ℝ)^(2 * k) + s q e t * (q : ℝ)^(2 * k - 1)
      let startC := rho * (q + 1 : ℝ)^(2 * k + 1) + a C E * (q + 1 : ℝ)^(2 * k) +
        s C E T * (q + 1 : ℝ)^(2 * k - 1)
      (-(q + 1 : ℝ)^(2 * k - 1)) < startC - startB ∧ startC - startB < (q : ℝ)^(2 * k - 1) := by
    dsimp only [low] at loB hiB loC hiC
    rw [Ccast] at loC hiC
    exact ⟨by linarith only [loB, hiC], by linarith only [loC, hiB]⟩
  have leading : (g : ℝ) = rho * (2 * k + 1 : ℕ) + a C E - a q e := by
    dsimp only [g, rho, a, alpha]
    rw [Ccast]
    push_cast
    field_simp
    ring
  have rBound : rho ∈ Set.Icc (0 : ℝ) 1 := by
    have big : 1 ≤ K := by dsimp [K]; exact_mod_cast (show 1 ≤ k by omega)
    refine ⟨by positivity, ?_⟩
    dsimp [rho]
    apply (div_le_iff₀ (by positivity : 0 < 2 * K)).mpr
    linarith
  have gone : g = 0 :=
    overlapping_affine_prefixes (by omega : 2 ≤ k) (by exact_mod_cast short) rBound
      ⟨le_trans (by norm_num) aC.1, aC.2.trans (by norm_num)⟩ sB sC leading overlap
  have leadingZero : rho * (2 * k + 1 : ℕ) + a C E - a q e = 0 := by rw [← leading, gone, Int.cast_zero]
  have one : x C E + 1 = x q e := by dsimp [g] at gone; omega
  have offsetCast : (offset : ℝ) = 2 * K * (x C E : ℝ) - (C : ℝ) := by
    dsimp [offset]
    push_cast <;> rfl
  have offsetAlpha : alpha C E = (offset : ℝ) / (2 * K) := by
    dsimp only [alpha]
    rw [offsetCast]
    field_simp
  have successorA : a C E = (offset : ℝ) / (2 * K) + 1 / 2 := by
    dsimp only [a]
    rw [offsetAlpha]
  have successorS : s C E T = (offset : ℝ) / 2 + T := by
    dsimp only [s]
    rw [offsetAlpha]
    field_simp
  have choose : (((2 * k + 1).choose 2 : ℕ) : ℝ) = K * (2 * K + 1) := by
    have eq := congrArg (fun n : ℕ => (n : ℝ)) (Nat.descFactorial_eq_factorial_mul_choose (2 * k + 1) 2)
    rw [Nat.descFactorial_succ (2 * k + 1) 1, Nat.descFactorial_one] at eq
    norm_num [Nat.cast_sub (by omega : 1 ≤ 2 * k + 1), Nat.factorial] at eq
    nlinarith only [eq]
  have constant : (D : ℝ) = rho * ((2 * k + 1).choose 2 : ℕ) +
      a C E * (2 * k : ℕ) + s C E T - s q e t := by
    have digit : (x C E : ℝ) + 1 = (x q e : ℝ) := by exact_mod_cast one
    have alphaDifference : alpha C E - alpha q e = -1 - 1 / (2 * K) := by
      dsimp only [alpha]
      rw [← digit, Ccast]
      field_simp
      ring
    have difference : s C E T - s q e t = -K - 1 / 2 + (T : ℝ) - t := by
      calc
        _ = K * (alpha C E - alpha q e) + (T : ℝ) - t := by dsimp [s]; ring
        _ = _ := by rw [alphaDifference]; field_simp
    rw [show rho * ((2 * k + 1).choose 2 : ℕ) + a C E * (2 * k : ℕ) + s C E T - s q e t =
        rho * ((2 * k + 1).choose 2 : ℕ) + a C E * (2 * k : ℕ) + (s C E T - s q e t) by ring,
      difference, choose, successorA]
    dsimp only [D, rho]
    push_cast
    field_simp
    ring
  have coefficient := linear_coefficient (t := (t : ℤ)) hk (rfl : D = (k : ℤ) + offset + T - t)
  dsimp only at coefficient
  push_cast at coefficient
  rw [← successorA, ← successorS] at coefficient
  have edges := restrict_overlapping_prefixes hk (by exact_mod_cast large) aC sC
    leadingZero constant coefficient overlap
  refine ⟨one, edges.1, edges.2.1, ?_, ?_, ?_⟩
  · intro edge
    have result := edges.2.2.1 edge
    omega
  · intro edge
    have result := edges.2.2.2 edge
    omega
  · intro tpos
    let d := (q + k) / (2 * k)
    let dC := (C + k) / (2 * k)
    have kpos : 0 < 2 * k := by omega
    have bound : 2 ≤ d := (Nat.le_div_iff_mul_le kpos).mpr (by
      have product := Nat.mul_le_mul_left k hk
      nlinarith only [short, product])
    have addB : x q e + e = d := Nat.sub_add_cancel (by omega)
    have addC : x C E + E = dC := by
      have inc : d ≤ dC := Nat.div_le_div_right (by dsimp [C]; omega)
      exact Nat.sub_add_cancel (by omega)
    have division : d * (2 * k) ≤ q + k := Nat.div_mul_le_self _ _
    let firstOffset : ℤ := 2 * (k : ℤ) * x q e - q
    have offsetShift : firstOffset = offset + 2 * (k : ℤ) + 1 := by
      have castOne : (x C E : ℤ) + 1 = x q e := by exact_mod_cast one
      have successor : (C : ℤ) = (q : ℤ) + 1 := by simp [C]
      dsimp [firstOffset, offset]
      rw [← castOne, successor]
      ring
    have targetCarry : (T : ℤ) = (k : ℤ) + 1 - firstOffset + t + D := by
      dsimp only [D]
      omega
    have zero : e = 0 := by
      by_contra! nonzero
      have prod : 2 * k ≤ (2 * k) * e :=
        by simpa using Nat.mul_le_mul_left (2 * k) (show 1 ≤ e by omega)
      have offsetBound : firstOffset ≤ -(k : ℤ) := by
        have inequality : 2 * k * x q e + 2 * k ≤ q + k := by
          nlinarith only [division, prod, addB, congrArg (fun i : ℕ => i * (2 * k)) addB]
        have castIneq : (2 : ℤ) * k * (x q e : ℤ) + 2 * k ≤ (q : ℤ) + k := by
          exact_mod_cast inequality
        dsimp [firstOffset]
        omega
      have tPositive : (0 : ℤ) < t := by exact_mod_cast tpos
      have nextBound : (T : ℤ) ≤ 2 * k := by exact_mod_cast hT
      have least := edges.1
      omega
    refine ⟨zero, ?_⟩
    intro big
    have posE : 1 ≤ E := by
      have inc : d ≤ dC := Nat.div_le_div_right (by dsimp [C]; omega)
      omega
    by_contra! other
    have two : E = 2 := by omega
    have nextD : x q e + 1 = dC := by omega
    have lowerRound : (x q e + 1) * (2 * k) ≤ C + k := by
      rw [nextD]
      exact Nat.div_mul_le_self _ _
    have upperRound : q + k < (x q e + 1) * (2 * k) := by
      apply (Nat.div_lt_iff_lt_mul kpos).mp
      change d < x q e + 1
      omega
    have exactRound : (x q e + 1) * (2 * k) = q + k + 1 := by
      dsimp [C] at lowerRound
      omega
    have offsetFinal : firstOffset = 1 - (k : ℤ) := by
      have roundCast : ((x q e : ℤ) + 1) * (2 * (k : ℤ)) = (q : ℤ) + k + 1 := by
        exact_mod_cast exactRound
      dsimp [firstOffset]
      nlinarith only [roundCast]
    have tPositive : (0 : ℤ) < t := by exact_mod_cast tpos
    have nextBound : (T : ℤ) ≤ 2 * k := by exact_mod_cast hT
    have least := edges.1
    have same : D = -1 := by omega
    have tone : (t : ℤ) = 1 := by omega
    have final := edges.2.2.2 same
    omega

end FourBasePalindromes.IndexOne

namespace FourBasePalindromes.IndexOne

/-- Large shared-index-one candidates have at least two complete units
of the first interior base in the successor digit-sum carry. -/
theorem actual_prefixes_carry_at_least_two {q n k e E t T : ℕ}
    (hk : 4 ≤ k) (large : 100 * k^2 ≤ q) (he : e ≤ 2) (hE : E ≤ 2)
    (ht : t ≤ 2 * k) (hT : T ≤ 2 * k)
    (lengthB : (q.digits n).length = 2 * k + 1)
    (lengthC : ((q + 1).digits n).length = 2 * k + 1)
    (palB : (q.digits n).reverse = q.digits n)
    (palC : ((q + 1).digits n).reverse = (q + 1).digits n)
    (topB :
      let x := (q + k) / (2 * k) - e
      n / q^(2 * k - 1) = q * x + (k * x + t) % q)
    (topC :
      let x := (q + 1 + k) / (2 * k) - E
      n / (q + 1)^(2 * k - 1) = (q + 1) * x + (k * x + T) % (q + 1)) : 2 ≤ t := by
  let x := (q + k) / (2 * k) - e
  let X := (q + 1 + k) / (2 * k) - E
  let Y := (k * X + T) % (q + 1)
  have step : 10 * k ≤ q :=
    (Nat.mul_le_mul_right k (by omega : 10 ≤ 100 * k)).trans
      (by simpa only [pow_two, Nat.mul_assoc] using large)
  have x_bound (b correction : ℕ) (hb : 10 * k ≤ b) : (b + k) / (2 * k) - correction < b := by
    apply (Nat.sub_le _ _).trans_lt
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * k)).mpr
    have multiplied := Nat.mul_le_mul_left b (show 8 ≤ 2 * k by omega)
    omega
  have lower := adjacent_palindrome_carry_lower (by omega) (by omega : 2 * k + 1 < q)
    lengthB lengthC palB palC topB topC (x_bound q e step) (Nat.mod_lt _ (by omega))
    (x_bound (q + 1) E (by omega)) (Nat.mod_lt _ (by omega)) rfl (by omega : t < q)
  change (2 : ℤ) * ((X : ℤ) + Y) ≤ (x : ℤ) + q * t at lower
  obtain ⟨drops, _, _, _, _, _⟩ := actual_prefixes hk large he hE ht hT topB topC
  change X + 1 = x at drops
  have drops_int : (X : ℤ) + 1 = (x : ℤ) := by exact_mod_cast drops
  have short : 6 * k * (k + 1) ≤ q := by nlinarith only [large, hk, show 0 ≤ k^2 by positivity]
  obtain ⟨first, _, _, _, _, _, _, _⟩ := FourBasePrefix.natPrefixBounds
    (j := 1) (e := e) (t := t) (by omega : 2 ≤ k) short (by decide) he ht
  obtain ⟨_, _, second, _, form, _, _, odd⟩ := FourBasePrefix.natPrefixBounds
    (j := 1) (e := E) (t := T) (by omega : 2 ≤ k) (by omega : 6 * k * (k + 1) ≤ q + 1)
    (by decide) hE hT
  rw [odd (by decide : Odd (1 : ℕ))] at form
  have digit_lower : (q : ℝ)/(2 * k) - (5/2 : ℝ) ≤ x := by
    have estimate : -(5/2 : ℝ) ≤ (x : ℝ) - (q : ℝ)/(2 * k) := by
      simpa only [x, Nat.mul_one, Nat.cast_one, one_mul] using first
    linarith only [estimate]
  have next_lower : (q : ℝ) + 1 - 5 * k ≤ 2 * (Y : ℝ) := by
    dsimp [Y, X]
    norm_num at form second ⊢
    linarith only [form, second]
  have big : (100 : ℝ) * (k : ℝ)^2 ≤ q := by exact_mod_cast large
  have fraction : 50 * (k : ℝ) ≤ (q : ℝ)/(2 * k) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * (k : ℝ))).mpr
    nlinarith only [big]
  by_contra! small
  have qt : (q : ℤ) * (t : ℤ) ≤ q := by
    simpa using mul_le_mul_of_nonneg_left (show (t : ℤ) ≤ 1 by omega) (show 0 ≤ (q : ℤ) by positivity)
  have outer_real : (2 : ℝ) * ((X : ℝ) + Y) ≤ (x : ℝ) + q := by
    have bound : (2 : ℤ) * ((X : ℤ) + Y) ≤ (x : ℤ) + q := by linarith only [lower, qt]
    exact_mod_cast bound
  have same : (X : ℝ) + 1 = (x : ℝ) := by exact_mod_cast drops_int
  have hk_real : (4 : ℝ) ≤ k := by exact_mod_cast hk
  linarith only [outer_real, same, digit_lower, next_lower, fraction, hk_real]

end FourBasePalindromes.IndexOne

namespace OMA.R_mo_268590_R1_H1_R1_H3_R1_H2_R1_H1_R1

open OMA.S_mo_268590

/-- The cases below the uniform index-one carry threshold. -/
def H1 : Prop := ∀ k b e E t T z : ℕ, 4 ≤ k → 2 ≤ b →
  let B := b + 1
  let C := B + 1
  let x (q e : ℕ) := (q * 1 + k) / (2 * k) - e
  let y (q e t : ℕ) := (k * x q e + t) % q
  let low (q e t : ℕ) := x q e + q * y q e t
  let top (q e t : ℕ) := q * x q e + y q e t
  let co : (B^2).Coprime (C^2) := ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right B)).pow_left 2).pow_right 2
  let N := (Nat.chineseRemainder co (low B e t) (low C E T)).val + B^2 * C^2 * z
  6 * k * (k + 1) < B → (B < 100 * k^2 ∨ k < 8) →
  e ≤ 2 → E ≤ 2 → t ≤ 2 * k → T ≤ 2 * k →
  (b + 3)^(2 * k) ≤ N → N < b^(2 * k + 1) →
  N / B^(2 * k - 1) = top B e t → N / C^(2 * k - 1) = top C E T →
  ¬ (∀ i < 4, NontrivPalindrome (b + i) N)

/-- At larger bases and lengths, each leading correction is fixed.
The second-order integral term and carry satisfy the overlap bounds. -/
def H2 : Prop := ∀ k b t T z : ℕ, 8 ≤ k → 2 ≤ b →
  let B := b + 1
  let C := B + 1
  let x (q e : ℕ) := (q * 1 + k) / (2 * k) - e
  let y (q e t : ℕ) := (k * x q e + t) % q
  let low (q e t : ℕ) := x q e + q * y q e t
  let top (q e t : ℕ) := q * x q e + y q e t
  let D : ℤ := (k : ℤ) + (2 * (k : ℤ) * x C 1 - (C : ℤ)) + T - t
  let co : (B^2).Coprime (C^2) := ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right B)).pow_left 2).pow_right 2
  let N := (Nat.chineseRemainder co (low B 0 t) (low C 1 T)).val + B^2 * C^2 * z
  100 * k^2 ≤ B → x C 1 + 1 = x B 0 → 2 ≤ t → t ≤ 2 * k → T ≤ 2 * k →
  -1 ≤ D → D ≤ 1 → (D = 1 → 6 * (t + 1) ≤ k - 1) → (D = -1 → k - 1 ≤ 6 * t) →
  (k ≤ 18 → D ≤ 0) →
  (b + 3)^(2 * k) ≤ N → N < b^(2 * k + 1) →
  N / B^(2 * k - 1) = top B 0 t → N / C^(2 * k - 1) = top C 1 T →
  ¬ (∀ i < 4, NontrivPalindrome (b + i) N)

theorem main : H1 → H2 → OMA.R_mo_268590_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro intermediate large k b e E t T z hk hb
  let B := b + 1
  let C := B + 1
  let x (q e : ℕ) := (q * 1 + k) / (2 * k) - e
  let y (q e t : ℕ) := (k * x q e + t) % q
  let low (q e t : ℕ) := x q e + q * y q e t
  let top (q e t : ℕ) := q * x q e + y q e t
  let co : (B^2).Coprime (C^2) := ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right B)).pow_left 2).pow_right 2
  let N := (Nat.chineseRemainder co (low B e t) (low C E T)).val + B^2 * C^2 * z
  have h : 6 * k * (k + 1) < B → e ≤ 2 → E ≤ 2 → t ≤ 2 * k → T ≤ 2 * k →
      (b + 3)^(2 * k) ≤ N → N < b^(2 * k + 1) →
      N / B^(2 * k - 1) = top B e t → N / C^(2 * k - 1) = top C E T →
      ¬ (∀ i < 4, NontrivPalindrome (b + i) N) := by
    intro threshold he hE ht hT lower upper topB topC
    by_cases hsize : B < 100 * k^2 ∨ k < 8
    · exact intermediate k b e E t T z hk hb threshold hsize he hE ht hT lower upper topB topC
    intro pals
    have length (i : ℕ) (hi : i ≤ 3) : ((b + i).digits N).length = 2 * k + 1 := by
      have base : 1 < b + i := by omega
      have below : (b + i)^(2 * k) ≤ N :=
        (Nat.pow_le_pow_left (by omega : b + i ≤ b + 3) _).trans lower
      have above : N < (b + i)^(2 * k + 1) :=
        upper.trans_le (Nat.pow_le_pow_left (by omega : b ≤ b + i) _)
      have l := (Nat.lt_digits_length_iff base N).mpr below
      have u := (Nat.digits_length_le_iff base N).mpr above
      omega
    have tbound := FourBasePalindromes.IndexOne.actual_prefixes_carry_at_least_two
      hk (Nat.le_of_not_gt (not_or.mp hsize).1) he hE ht hT
      (length 1 (by decide)) (length 2 (by decide))
      (pals 1 (by decide)).2 (pals 2 (by decide)).2
      (by simpa only [top, y, x, Nat.mul_one] using topB)
      (by simpa only [top, y, x, Nat.mul_one, C] using topC)
    have tpos : 0 < t := by omega
    obtain ⟨xdiff, lo, hi, edgeRight, edgeLeft, corrections⟩ :=
      FourBasePalindromes.IndexOne.actual_prefixes hk
        (Nat.le_of_not_gt (not_or.mp hsize).1) he hE ht hT
          (by simpa only [top, y, x, Nat.mul_one] using topB)
          (by simpa only [top, y, x, Nat.mul_one] using topC)
    have klarge : 8 ≤ k := Nat.le_of_not_gt (not_or.mp hsize).2
    obtain ⟨ezero, Eone⟩ := corrections tpos
    have fixedE := Eone klarge
    subst e
    subst E
    refine large k b t T z klarge hb (Nat.le_of_not_gt (not_or.mp hsize).1)
      (by simpa only [x, Nat.mul_one] using xdiff) tbound ht hT ?_ ?_ ?_ ?_ ?_
      lower upper topB topC pals
    · simpa only [x, Nat.mul_one] using lo
    · simpa only [x, Nat.mul_one] using hi
    · simpa only [x, Nat.mul_one] using edgeRight
    · simpa only [x, Nat.mul_one] using edgeLeft
    · intro small
      let D : ℤ := (k : ℤ) + (2 * (k : ℤ) * x C 1 - (C : ℤ)) + T - t
      change D ≤ 0
      have cap : D ≤ 1 := by simpa only [D, x, Nat.mul_one] using hi
      have edge : D = 1 → 6 * (t + 1) ≤ k - 1 := by simpa only [D, x, Nat.mul_one] using edgeRight
      by_contra! positive
      have one : D = 1 := by omega
      have bound := edge one
      omega
  exact h

end OMA.R_mo_268590_R1_H1_R1_H3_R1_H2_R1_H1_R1
