import OMAReductions.R_mo_268590_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-!
The large-base index-two case forces two possible values for the second carry.
For a sufficiently large first interior base, the shared index two also forces
at least fifteen digits. The remaining hypotheses cover intermediate bases
and the restricted large-base branch.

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

/-- The digit sum of an odd palindrome in base `q+1` gives its residue
modulo `q²`. Its two end digits also give a lower bound on that sum. -/
theorem odd_palindrome_successor_sum {q n k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k)
    (length : ((q + 1).digits n).length = 2 * k + 1)
    (pal : ((q + 1).digits n).reverse = (q + 1).digits n) :
    ∃ A : ℤ, (2 : ℤ) * (n % (q + 1) : ℕ) ≤ A ∧ A ≤ (2 * (k : ℤ) + 1) * q ∧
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
  refine ⟨A, Alower, Aupper, ?_⟩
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

end FourBasePalindromes

namespace FourBasePalindromes

/-- Rounding the index-two leading digit depends only on the residue
of the base modulo the half length. -/
theorem indexTwo_rounded_digit (q k : ℕ) (hk : 0 < k) :
    (2 * q + k) / (2 * k) = q / k + if k ≤ 2 * (q % k) then 1 else 0 := by
  have split : 2 * q + k = (2 * (q % k) + k) + (2 * k) * (q / k) := by
    have decomposition := Nat.mod_add_div q k
    nlinarith only [decomposition]
  have residue := Nat.mod_lt q hk
  rw [split, Nat.add_mul_div_left _ _ (by omega : 0 < 2 * k)]
  by_cases rounds : k ≤ 2 * (q % k)
  · have quotient : (2 * (q % k) + k) / (2 * k) = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    simpa only [quotient, if_pos rounds] using (Nat.add_comm 1 (q / k))
  · have quotient : (2 * (q % k) + k) / (2 * k) = 0 := Nat.div_eq_of_lt (by omega)
    simp [rounds, quotient]

/-- For index two, the second digit uses the signed residue of the
rounded first digit and a single possible carry. -/
theorem indexTwo_digit_forms {q k e t : ℕ}
    (hk : 0 < k) (large : 4 * k ≤ q) (he : e ≤ 2) (ht : t ≤ 2 * k) :
    let r := q % k
    let u : ℕ := if k ≤ 2 * r then 1 else 0
    let first := (2 * q + k) / (2 * k) - e
    let s : ℤ := (k : ℤ) * ((u : ℤ) - e) - r + t
    let beta : ℤ := if s < 0 then 1 else 0
    (first : ℤ) = (q / k : ℕ) + u - e ∧
      ((k * first + t) % q : ℕ) = (beta * q + s : ℤ) := by
  let r := q % k
  let u : ℕ := if k ≤ 2 * r then 1 else 0
  let first := (2 * q + k) / (2 * k) - e
  let s : ℤ := (k : ℤ) * ((u : ℤ) - e) - r + t
  let beta : ℤ := if s < 0 then 1 else 0
  have round : (2 * q + k) / (2 * k) = q / k + u := indexTwo_rounded_digit q k hk
  have enough : 4 ≤ q / k := (Nat.le_div_iff_mul_le hk).mpr large
  have first_eq : (first : ℤ) = (q / k : ℕ) + u - e := by
    dsimp only [first]
    rw [round, Nat.cast_sub (by omega), Nat.cast_add]
  have split : (r : ℤ) + (k : ℤ) * (q / k : ℕ) = q := by
    exact_mod_cast Nat.mod_add_div q k
  have identity : ((k * first + t : ℕ) : ℤ) = (q : ℤ) + s := by
    rw [Nat.cast_add, Nat.cast_mul, first_eq]
    calc
      _ = ((r : ℤ) + (k : ℤ) * (q / k : ℕ)) + s := by dsimp [s]; ring
      _ = _ := by rw [split]
  have r_small : (r : ℤ) < (k : ℤ) := by exact_mod_cast Nat.mod_lt q hk
  have range : -(q : ℤ) < s ∧ s < (q : ℤ) := by
    have kpos : (0 : ℤ) < k := by exact_mod_cast hk
    have krange : (4 : ℤ) * k ≤ q := by exact_mod_cast large
    have hr : (0 : ℤ) ≤ r := by positivity
    have hr₀ : (0 : ℤ) ≤ t := by positivity
    have trange : (t : ℤ) ≤ 2 * k := by exact_mod_cast ht
    have u_upper : (u : ℤ) ≤ 1 := by
      by_cases h : k ≤ 2 * r <;> simp [u, h]
    have u_lower : 0 ≤ (u : ℤ) := by positivity
    have e_upper : (e : ℤ) ≤ 2 := by exact_mod_cast he
    have e_lower : 0 ≤ (e : ℤ) := by positivity
    have product_lower : (k : ℤ) * (-2) ≤ (k : ℤ) * ((u : ℤ) - e) :=
      mul_le_mul_of_nonneg_left (by omega) kpos.le
    have product_upper : (k : ℤ) * ((u : ℤ) - e) ≤ (k : ℤ) * 1 :=
      mul_le_mul_of_nonneg_left (by omega) kpos.le
    dsimp only [s]
    constructor <;> nlinarith only [kpos, krange, r_small, hr, hr₀, trange, product_lower, product_upper]
  have residue : ((k * first + t) % q : ℕ) = (s % (q : ℤ) : ℤ) := by
    rw [Int.natCast_mod, identity]
    simp
  refine ⟨first_eq, ?_⟩
  change ((k * first + t) % q : ℕ) = (beta * q + s : ℤ)
  rw [residue]
  by_cases negative : s < 0
  · have bounds : 0 ≤ (q : ℤ) + s ∧ (q : ℤ) + s < q := by
      constructor <;> omega
    have eq : s % (q : ℤ) = (q : ℤ) + s := by
      rw [← Int.emod_eq_of_lt bounds.1 bounds.2]
      simp
    simpa [beta, negative] using eq
  · rw [Int.emod_eq_of_lt (by omega) range.2]
    simp [beta, negative]

set_option maxHeartbeats 3000000 in
/-- Once the leading coefficient vanishes and the constant coefficient is
at least `-1`, an overlapping index-two pair must cross a carry boundary. -/
theorem indexTwo_carry_transition
    {k r R wrap u U e E t T beta Beta : ℤ}
    (hk : 4 ≤ k) (hr : 0 ≤ r ∧ r < k) (hR : 0 ≤ R ∧ R < k)
    (hwrap : (wrap = 0 ∧ R = r + 1) ∨ (wrap = 1 ∧ R = 0 ∧ r = k - 1))
    (roundB : (u = 0 ∧ 2 * r < k) ∨ (u = 1 ∧ k ≤ 2 * r))
    (roundC : (U = 0 ∧ 2 * R < k) ∨ (U = 1 ∧ k ≤ 2 * R))
    (he₀ : 0 ≤ e) (he₂ : e ≤ 2) (hE₀ : 0 ≤ E) (hE₂ : E ≤ 2)
    (ht : 0 ≤ t ∧ t ≤ 2 * k) (hT : 0 ≤ T ∧ T ≤ 2 * k)
    (carryB : (beta = 0 ∧ 0 ≤ k * (u - e) - r + t) ∨
      (beta = 1 ∧ k * (u - e) - r + t < 0))
    (carryC : (Beta = 0 ∧ 0 ≤ k * (U - E) - R + T) ∨
      (Beta = 1 ∧ k * (U - E) - R + T < 0))
    (leading : 2 + wrap + U - u + e - E + Beta - beta = 0)
    (constant : -1 ≤ 2 * (k * (U - E) - R) + k * (beta + Beta) + T - t) :
    e = 0 ∧ wrap = 0 ∧ u = 0 ∧ beta = 1 ∧ Beta = 0 ∧
      1 ≤ r ∧ 2 * r < k ∧ E = U + 1 ∧ t < r ∧ k + 2 * r + 1 + t ≤ T := by
  rcases hwrap with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩ <;>
    rcases roundB with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    rcases roundC with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    rcases carryB with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    rcases carryC with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    interval_cases e <;> interval_cases E <;> norm_num at * <;> omega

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

private theorem tail_at_most_twice {d m : ℕ} {x : ℝ}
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

private theorem normalized_indexTwo_prefix_gap {q aB aC sB sC : ℝ}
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

/-- A second-order restriction on the overlap of two index-two prefixes. -/
theorem overlapping_indexTwo_prefixes_constant {q aB aC sB sC : ℝ}
    {k : ℕ} {constant : ℤ} (hk : 4 ≤ k) (hq : 100 * (k : ℝ)^2 ≤ q)
    (ha : aC ≤ 5 / 2) (hs : sC ≤ 5 / 2 * (k : ℝ))
    (leading : (1 / (k : ℝ)) * (2 * k + 1 : ℕ) + aC - aB = 0)
    (constant_eq : (constant : ℝ) = (1 / (k : ℝ)) * ((2 * k + 1).choose 2 : ℕ) +
      aC * (2 * k : ℕ) + sC - sB)
    (overlap :
      let lowB := (1 / (k : ℝ)) * q^(2 * k + 1) + aB * q^(2 * k) + sB * q^(2 * k - 1)
      let lowC := (1 / (k : ℝ)) * (q + 1)^(2 * k + 1) + aC * (q + 1)^(2 * k) +
        sC * (q + 1)^(2 * k - 1)
      (-(q + 1)^(2 * k - 1)) < lowC - lowB) : -1 ≤ constant := by
  let K : ℝ := k
  let x : ℝ := 1 / q
  let ratio : ℝ := 1 / K
  let lowB := ratio * q^(2 * k + 1) + aB * q^(2 * k) + sB * q^(2 * k - 1)
  let lowC := ratio * (q + 1)^(2 * k + 1) + aC * (q + 1)^(2 * k) + sC * (q + 1)^(2 * k - 1)
  have qpos : 0 < q := lt_of_lt_of_le (by positivity) hq
  have xpos : 0 < x := one_div_pos.mpr qpos
  have small : K^2 * x ≤ 1 / 100 := by
    change K^2 * (1 / q) ≤ 1 / 100
    rw [mul_one_div]
    apply (div_le_iff₀ qpos).mpr
    linarith only [hq]
  have as_constant := normalized_indexTwo_prefix_gap (by omega : 0 < k) qpos leading constant_eq
  have width : (q + 1)^(2 * k - 1) / q^(2 * k - 1) = (1 + x)^(2 * k - 1) := by
    rw [← div_pow]
    congr 1
    dsimp [x]
    field_simp
  change -(q + 1)^(2 * k - 1) < lowC - lowB at overlap
  have normalized := div_lt_div_of_pos_right overlap (pow_pos qpos (2 * k - 1))
  rw [neg_div, width, as_constant] at normalized
  exact indexTwo_constant_at_least_neg_one hk xpos small ha hs normalized

private theorem tail_succ (d m : ℕ) (x : ℝ) :
    tail d m x = tail d (m + 1) x + (d.choose m : ℝ) * x^m := by
  simp only [tail, Finset.sum_range_succ]
  ring

private theorem indexTwo_constant_zero_or_one {k : ℕ} {x a s : ℝ} {constant : ℤ}
    (hk : 4 ≤ k) (hx : 0 < x) (small : (k : ℝ)^2 * x ≤ 1 / 100)
    (ha : -(5 / 2) ≤ a ∧ a ≤ 0) (hs : 0 ≤ s)
    (linear :
      constant = -1 →
        s + 1 ≤ (k : ℝ) ∧
        ((2 * k + 1).choose 3 : ℕ) / (k : ℝ) +
          a * ((2 * k).choose 2 : ℕ) + (s + 1) * (2 * k - 1 : ℕ) ≤
          -(2 / 3) * (2 * (k : ℝ) - 1))
    (hconstant : -1 ≤ constant)
    (window :
      let F := (constant : ℝ) + tail (2 * k + 1) 3 x / ((k : ℝ) * x^2) +
        a * tail (2 * k) 2 x / x + s * tail (2 * k - 1) 1 x
      (-(1 + x)^(2 * k - 1)) < F ∧ F < 1) :
    constant = 0 ∨ constant = 1 := by
  let K : ℝ := k
  have large : 4 ≤ K := by dsimp [K]; exact_mod_cast hk
  have pos : 0 < K := by linarith
  have kx : K * x ≤ 1 / 100 := calc
    _ ≤ K^2 * x :=
      mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg pos.le (show 0 ≤ K - 1 by linarith)]) hx.le
    _ ≤ _ := small
  have d₃ : ((2 * k + 1 : ℕ) : ℝ) ≤ 3 * K := by
    push_cast
    change 2 * K + 1 ≤ 3 * K
    linarith
  have d₂ : ((2 * k : ℕ) : ℝ) = 2 * K := by push_cast; rfl
  have d₁ : ((2 * k - 1 : ℕ) : ℝ) ≤ 2 * K := by
    rw [← d₂]
    exact_mod_cast Nat.sub_le (2 * k) 1
  have dx₃ : ((2 * k + 1 : ℕ) : ℝ) * x ≤ 3 * (K * x) := by
    nlinarith only [mul_le_mul_of_nonneg_right d₃ hx.le]
  have dx₁ : ((2 * k - 1 : ℕ) : ℝ) * x ≤ 2 * (K * x) := by
    nlinarith only [mul_le_mul_of_nonneg_right d₁ hx.le]
  have small₃ : ((2 * k + 1 : ℕ) : ℝ) * x ≤ 1 / 2 := by linarith
  have small₂ : ((2 * k : ℕ) : ℝ) * x ≤ 1 / 2 := by rw [d₂]; nlinarith only [kx]
  have small₁ : ((2 * k - 1 : ℕ) : ℝ) * x ≤ 1 / 2 := by linarith
  obtain ⟨nonneg₃, _⟩ := tail_at_most_twice (m := 3) (by omega) hx.le small₃
  obtain ⟨nonneg₂, upper₂⟩ := tail_at_most_twice (m := 2) (by omega) hx.le small₂
  obtain ⟨nonneg₁, _⟩ := tail_at_most_twice (m := 1) (by omega) hx.le small₁
  have square : tail (2 * k) 2 x ≤ 4 * K^2 * x^2 := by
    rw [d₂] at upper₂
    norm_num at upper₂
    nlinarith only [upper₂]
  have err₂ : -(10 * K^2 * x) ≤ a * tail (2 * k) 2 x / x := by
    apply (le_div_iff₀ hx).mpr
    calc
      _ = -(5 / 2 : ℝ) * (4 * K^2 * x^2) := by ring
      _ ≤ -(5 / 2 : ℝ) * tail (2 * k) 2 x :=
        mul_le_mul_of_nonpos_left square (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right ha.1 nonneg₂
  have not_two : constant < 2 := by
    by_contra! high
    have high' : (2 : ℝ) ≤ constant := by exact_mod_cast high
    have nonneg₃' := div_nonneg nonneg₃ (show 0 ≤ (k : ℝ) * x^2 by positivity)
    have nonneg₁' := mul_nonneg hs nonneg₁
    change K^2 * x ≤ 1 / 100 at small
    change -(10 * (k : ℝ)^2 * x) ≤ _ at err₂
    linarith only [high', nonneg₃', nonneg₁', err₂, small, window.2]
  have not_neg_one : constant ≠ -1 := by
    intro neg
    obtain ⟨supper, coefficient⟩ := linear neg
    obtain ⟨_, upper₄⟩ := tail_at_most_twice (m := 4) (by omega) hx.le small₃
    obtain ⟨nonnegMiddle, _⟩ := tail_at_most_twice (m := 3) (by omega) hx.le small₂
    obtain ⟨nonnegLast, upperLast⟩ := tail_at_most_twice (m := 2) (by omega) hx.le small₁
    have quartic : tail (2 * k + 1) 4 x ≤ 7 * K^4 * x^4 := by
      have h := pow_le_pow_left₀ (by positivity) dx₃ 4
      norm_num at upper₄
      push_cast at h
      nlinarith only [upper₄, h, show 0 ≤ K^4 * x^4 by positivity]
    have first : tail (2 * k + 1) 4 x / (K * x^2) ≤ 7 * K^3 * x^2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      calc
        _ ≤ 7 * K^4 * x^4 := quartic
        _ = _ := by ring
    have middle : a * tail (2 * k) 3 x / x ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ha.2 nonnegMiddle) hx.le
    have lastSquare : tail (2 * k - 1) 2 x ≤ 4 * K^2 * x^2 := by
      have h := pow_le_pow_left₀ (by positivity) dx₁ 2
      norm_num at upperLast
      nlinarith only [upperLast, h]
    have last : (s + 1) * tail (2 * k - 1) 2 x ≤ 4 * K^3 * x^2 := calc
      _ ≤ K * tail (2 * k - 1) 2 x := mul_le_mul_of_nonneg_right supper nonnegLast
      _ ≤ K * (4 * K^2 * x^2) := mul_le_mul_of_nonneg_left lastSquare pos.le
      _ = _ := by ring
    have width : (1 + x)^(2 * k - 1) = 1 + tail (2 * k - 1) 1 x := by simp [tail]
    have split :
        tail (2 * k + 1) 3 x / (K * x^2) + a * tail (2 * k) 2 x / x +
            (s + 1) * tail (2 * k - 1) 1 x =
          (((2 * k + 1).choose 3 : ℕ) / K +
            a * ((2 * k).choose 2 : ℕ) + (s + 1) * (2 * k - 1 : ℕ)) * x +
            tail (2 * k + 1) 4 x / (K * x^2) + a * tail (2 * k) 3 x / x +
            (s + 1) * tail (2 * k - 1) 2 x := by
      rw [tail_succ (2 * k + 1) 3, tail_succ (2 * k) 2, tail_succ (2 * k - 1) 1]
      simp only [Nat.choose_one_right, pow_one]
      field_simp
      ring
    have positive : 0 <
        tail (2 * k + 1) 3 x / (K * x^2) + a * tail (2 * k) 2 x / x +
          (s + 1) * tail (2 * k - 1) 1 x := by
      have left := window.1
      rw [neg, Int.cast_neg, Int.cast_one, width] at left
      change _ < -1 + tail (2 * k + 1) 3 x / (K * x^2) + _ + _ at left
      linarith only [left]
    rw [split] at positive
    have error : K^3 * x^2 ≤ K * x / 100 := by
      have scaled := mul_le_mul_of_nonneg_right small (show 0 ≤ K * x by positivity)
      nlinarith only [scaled]
    have linearBound := mul_le_mul_of_nonneg_right coefficient hx.le
    change _ ≤ -(2 / 3) * (2 * K - 1) * x at linearBound
    have x_le : x ≤ K * x :=
      by simpa using mul_le_mul_of_nonneg_right (show 1 ≤ K by linarith) hx.le
    nlinarith only [positive, first, middle, last, error, linearBound, x_le, show 0 ≤ K * x by positivity]
  omega

/-- The two overlapping windows force the normalized integral term to
be zero or one in the carry-transition case. -/
theorem overlapping_indexTwo_prefixes_sharp {q aB aC sB sC : ℝ}
    {k : ℕ} {constant : ℤ} (hk : 4 ≤ k) (hq : 100 * (k : ℝ)^2 ≤ q)
    (ha : -(5 / 2) ≤ aC ∧ aC ≤ 0) (hs : 0 ≤ sC)
    (leading : (1 / (k : ℝ)) * (2 * k + 1 : ℕ) + aC - aB = 0)
    (constant_eq : (constant : ℝ) = (1 / (k : ℝ)) * ((2 * k + 1).choose 2 : ℕ) +
      aC * (2 * k : ℕ) + sC - sB)
    (linear :
      constant = -1 →
        sC + 1 ≤ (k : ℝ) ∧
        ((2 * k + 1).choose 3 : ℕ) / (k : ℝ) +
          aC * ((2 * k).choose 2 : ℕ) + (sC + 1) * (2 * k - 1 : ℕ) ≤
          -(2 / 3) * (2 * (k : ℝ) - 1))
    (hconstant : -1 ≤ constant)
    (overlap :
      let lowB := (1 / (k : ℝ)) * q^(2 * k + 1) + aB * q^(2 * k) + sB * q^(2 * k - 1)
      let lowC := (1 / (k : ℝ)) * (q + 1)^(2 * k + 1) + aC * (q + 1)^(2 * k) +
        sC * (q + 1)^(2 * k - 1)
      (-(q + 1)^(2 * k - 1)) < lowC - lowB ∧ lowC - lowB < q^(2 * k - 1)) :
    constant = 0 ∨ constant = 1 := by
  let x : ℝ := 1 / q
  have qpos : 0 < q := lt_of_lt_of_le (by positivity) hq
  have xpos : 0 < x := one_div_pos.mpr qpos
  have small : (k : ℝ)^2 * x ≤ 1 / 100 := by
    dsimp [x]
    rw [mul_one_div]
    apply (div_le_iff₀ qpos).mpr
    linarith only [hq]
  have width : (q + 1)^(2 * k - 1) / q^(2 * k - 1) = (1 + x)^(2 * k - 1) := by
    rw [← div_pow]
    congr 1
    dsimp [x]
    field_simp
  have gap := normalized_indexTwo_prefix_gap (by omega : 0 < k) qpos leading constant_eq
  have scale : 0 < q^(2 * k - 1) := pow_pos qpos _
  have left := div_lt_div_of_pos_right overlap.1 scale
  have right := div_lt_div_of_pos_right overlap.2 scale
  rw [neg_div, width, gap] at left
  rw [gap, div_self scale.ne'] at right
  exact indexTwo_constant_zero_or_one hk xpos small ha hs linear hconstant ⟨left, right⟩

end FourBasePalindromes

namespace FourBasePalindromes

open scoped BigOperators Nat

private theorem indexTwo_linear_bound {k : ℕ} {R t : ℤ}
    (hk : 4 ≤ k) (residue : t + 2 ≤ R)
    (bound : t + 2 * R - 1 ≤ (k : ℤ)) :
    (((2 * k + 1).choose 3 : ℕ) : ℝ) / k +
        (-1 - (R : ℝ) / k) * ((2 * k).choose 2 : ℕ) +
        ((R : ℝ) + t) * (2 * k - 1 : ℕ) ≤ -(2 / 3) * (2 * (k : ℝ) - 1) := by
  let K : ℝ := k
  have hK : 4 ≤ K := by dsimp [K]; exact_mod_cast hk
  have Kpos : 0 < K := by linarith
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
  have three : (((2 * k + 1).choose 3 : ℕ) : ℝ) =
      K * ((2 * K + 1) * (2 * K - 1) / 3) := by
    have eq := congrArg (fun n : ℕ => (n : ℝ)) (Nat.descFactorial_eq_factorial_mul_choose (2 * k + 1) 3)
    rw [Nat.descFactorial_succ (2 * k + 1) 2, Nat.descFactorial_succ (2 * k + 1) 1,
      Nat.descFactorial_one, show 2 * k + 1 - 2 = 2 * k - 1 by omega, Nat.add_sub_cancel] at eq
    push_cast at eq
    norm_num [Nat.factorial, cast_sub] at eq
    nlinarith only [eq]
  have arithmetic : (3 : ℝ) * (t : ℝ) + 3 ≤ K := by
    dsimp [K]
    exact_mod_cast (show 3 * t + 3 ≤ (k : ℤ) by omega)
  calc
    _ = (2 * K - 1) * ((t : ℝ) - (K - 1) / 3) := by
      rw [two, three, cast_sub]
      change K * (_ / 3) / K + (-1 - (R : ℝ) / K) * (K * (2 * K - 1)) +
        ((R : ℝ) + t) * (2 * K - 1) = _
      field_simp
      ring
    _ ≤ (2 * K - 1) * (-(2 / 3)) :=
      mul_le_mul_of_nonneg_left (by linarith only [arithmetic]) (by linarith)
    _ = _ := by ring

/-- In the large-base index-two case, the second digit of the first
interior base is near that base and the next second digit is near zero.
This applies at every odd length `2*k+1` once the first interior base
is at least `100*k^2`. -/
theorem indexTwo_transition_of_overlapping_prefixes
    {k : ℕ} {q : ℝ} {r R wrap u U e E t T beta Beta : ℤ}
    (hk : 4 ≤ k) (hq : 100 * (k : ℝ)^2 ≤ q)
    (hr : 0 ≤ r ∧ r < k) (hR : 0 ≤ R ∧ R < k)
    (hwrap : (wrap = 0 ∧ R = r + 1) ∨ (wrap = 1 ∧ R = 0 ∧ r = (k : ℤ) - 1))
    (roundB : (u = 0 ∧ 2 * r < k) ∨ (u = 1 ∧ (k : ℤ) ≤ 2 * r))
    (roundC : (U = 0 ∧ 2 * R < k) ∨ (U = 1 ∧ (k : ℤ) ≤ 2 * R))
    (he₀ : 0 ≤ e) (he₂ : e ≤ 2) (hE₀ : 0 ≤ E) (hE₂ : E ≤ 2)
    (ht : 0 ≤ t ∧ t ≤ 2 * (k : ℤ)) (hT : 0 ≤ T ∧ T ≤ 2 * (k : ℤ))
    (carryB : (beta = 0 ∧ 0 ≤ (k : ℤ) * (u - e) - r + t) ∨
      (beta = 1 ∧ (k : ℤ) * (u - e) - r + t < 0))
    (carryC : (Beta = 0 ∧ 0 ≤ (k : ℤ) * (U - E) - R + T) ∨
      (Beta = 1 ∧ (k : ℤ) * (U - E) - R + T < 0))
    (leading : 2 + wrap + U - u + e - E + Beta - beta = 0)
    (overlap :
      let aB : ℝ := (u : ℝ) - e - (r : ℝ) / k + beta
      let aC : ℝ := (U : ℝ) - E - (R : ℝ) / k + Beta
      let sB : ℝ := (k : ℝ) * ((u : ℝ) - e) - r + t
      let sC : ℝ := (k : ℝ) * ((U : ℝ) - E) - R + T
      let lowB := (1 / (k : ℝ)) * q^(2 * k + 1) + aB * q^(2 * k) + sB * q^(2 * k - 1)
      let lowC := (1 / (k : ℝ)) * (q + 1)^(2 * k + 1) + aC * (q + 1)^(2 * k) +
        sC * (q + 1)^(2 * k - 1)
      aC ≤ 5 / 2 ∧ sC ≤ 5 / 2 * (k : ℝ) ∧
        -(q + 1)^(2 * k - 1) < lowC - lowB ∧ lowC - lowB < q^(2 * k - 1)) :
    e = 0 ∧ wrap = 0 ∧ u = 0 ∧ beta = 1 ∧ Beta = 0 ∧
      1 ≤ r ∧ 2 * r < k ∧ E = U + 1 ∧ t < r ∧
      (T = (k : ℤ) + 2 * r + 2 + t ∨ T = (k : ℤ) + 2 * r + 3 + t) ∧
      (0 < t → 2 ≤ r ∧ 7 ≤ k ∧ U = 0 ∧ E = 1) := by
  let K : ℝ := k
  let aB : ℝ := (u : ℝ) - e - (r : ℝ) / K + beta
  let aC : ℝ := (U : ℝ) - E - (R : ℝ) / K + Beta
  let sB : ℝ := K * ((u : ℝ) - e) - r + t
  let sC : ℝ := K * ((U : ℝ) - E) - R + T
  let constant : ℤ := 2 * ((k : ℤ) * (U - E) - R) + (k : ℤ) * (beta + Beta) + T - t
  have Kpos : 0 < K := by dsimp [K]; exact_mod_cast (show 0 < k by omega)
  have hlead : (2 : ℝ) + wrap + U - u + e - E + Beta - beta = 0 := by exact_mod_cast leading
  have remainder : (R : ℝ) = r + 1 - K * wrap := by
    have eq : R = r + 1 - (k : ℤ) * wrap := by
      rcases hwrap with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩ <;> omega
    have cast_eq := congrArg (fun z : ℤ => (z : ℝ)) eq
    simpa [K] using cast_eq
  have leadingReal : (1 / K) * (2 * k + 1 : ℕ) + aC - aB = 0 := by
    dsimp [aC, aB, K]
    push_cast
    field_simp
    nlinarith only [remainder, congrArg (fun z : ℝ => K * z) hlead]
  have choose : (((2 * k + 1).choose 2 : ℕ) : ℝ) = K * (2 * K + 1) := by
    have eq := congrArg (fun n : ℕ => (n : ℝ)) (Nat.descFactorial_eq_factorial_mul_choose (2 * k + 1) 2)
    rw [Nat.descFactorial_succ (2 * k + 1) 1, Nat.descFactorial_one] at eq
    norm_num [Nat.cast_sub (by omega : 1 ≤ 2 * k + 1), Nat.factorial] at eq
    nlinarith only [eq]
  have choosePart : (1 / K) * ((2 * k + 1).choose 2 : ℕ) = 2 * K + 1 := by
    rw [choose]
    field_simp
  have centerPart : aC * (2 * k : ℕ) = 2 * K * ((U : ℝ) - E + Beta) - 2 * R := by
    dsimp [aC]
    push_cast
    change _ * (2 * K) = _
    field_simp
    ring
  have constantReal : (constant : ℝ) =
      (1 / K) * ((2 * k + 1).choose 2 : ℕ) + aC * (2 * k : ℕ) + sC - sB := by
    rw [choosePart, centerPart]
    dsimp [constant, sB, sC]
    push_cast
    nlinarith only [remainder, congrArg (fun z : ℝ => K * z) hlead]
  have hconstant : -1 ≤ constant :=
    overlapping_indexTwo_prefixes_constant hk hq overlap.1 overlap.2.1 leadingReal constantReal overlap.2.2.1
  obtain ⟨e₀, wrap₀, u₀, beta₁, Beta₀, rpos, rsmall, correction, tsmall, _⟩ :=
    indexTwo_carry_transition (by exact_mod_cast hk) hr hR hwrap roundB roundC
    he₀ he₂ hE₀ hE₂ ht hT carryB carryC leading hconstant
  have next : R = r + 1 := by rcases hwrap with ⟨_, value⟩ | ⟨_, _, _⟩ <;> omega
  have adjustment : (E : ℝ) = U + 1 := by exact_mod_cast correction
  have betaC : (Beta : ℝ) = 0 := by exact_mod_cast Beta₀
  have aC_eq : aC = -1 - (R : ℝ) / K := by dsimp [aC]; rw [adjustment, betaC]; ring
  have sC_eq : sC = (T : ℝ) - K - R := by dsimp [sC]; rw [adjustment]; ring
  have integral : constant = T - t - (k : ℤ) - 2 * R := by
    dsimp [constant]
    rw [correction, beta₁, Beta₀]
    ring
  have aC_bounds : -(5 / 2) ≤ aC ∧ aC ≤ 0 := by
    rw [aC_eq]
    have below : (R : ℝ) ≤ K := by dsimp [K]; exact_mod_cast hR.2.le
    have above : 0 ≤ (R : ℝ) := by exact_mod_cast hR.1
    have unit : (R : ℝ) / K ≤ 1 :=
      (div_le_iff₀ Kpos).mpr (by simpa using below)
    have nonneg := div_nonneg above Kpos.le
    constructor <;> linarith only [unit, nonneg]
  have sC_nonneg : 0 ≤ sC := by
    rcases carryC with ⟨_, bound⟩ | ⟨one, _⟩
    · rw [correction] at bound
      have rearranged : 0 ≤ T - (k : ℤ) - R := by
        have eq : (k : ℤ) * (U - (U + 1)) - R + T = T - (k : ℤ) - R := by ring
        rwa [eq] at bound
      rw [sC_eq]
      dsimp [K]
      exact_mod_cast rearranged
    · omega
  have possibilities := overlapping_indexTwo_prefixes_sharp hk hq aC_bounds sC_nonneg
    leadingReal constantReal (fun neg => by
      have negEq : T = t + (k : ℤ) + 2 * R - 1 := by omega
      have eqCast : (T : ℝ) = t + K + 2 * R - 1 := by
        dsimp [K]
        exact_mod_cast negEq
      have sRewrite : sC + 1 = (R : ℝ) + t := by rw [sC_eq, eqCast]; ring
      have bound : t + 2 * R - 1 ≤ (k : ℤ) := by omega
      have residue : t + 2 ≤ R := by omega
      have cap : (R : ℝ) + t ≤ K := by
        dsimp [K]
        exact_mod_cast (show R + t ≤ (k : ℤ) by omega)
      rw [aC_eq, sRewrite]
      exact ⟨cap, indexTwo_linear_bound hk residue bound⟩) hconstant overlap.2.2
  have Tform : T = (k : ℤ) + 2 * r + 2 + t ∨ T = (k : ℤ) + 2 * r + 3 + t := by
    rcases possibilities with h | h <;> omega
  refine ⟨e₀, wrap₀, u₀, beta₁, Beta₀, rpos, rsmall, correction, tsmall, Tform, ?_⟩
  intro tpos
  have cap : 2 * R + t ≤ (k : ℤ) := by rcases Tform with h | h <;> omega
  have Uzero : U = 0 := by rcases roundC with h | h <;> omega
  exact ⟨by omega, by omega, Uzero, by omega⟩

end FourBasePalindromes

namespace FourBasePalindromes

/-- In two equal odd-length adjacent palindromes, the smaller base's
second-digit carry is positive if its first digit is less than twice
the successor palindrome's first digit. -/
theorem adjacent_palindrome_positive_carry {q n k x y X Y t : ℕ}
    (hk : 1 ≤ k) (large : 2 * k + 1 < q)
    (lengthB : (q.digits n).length = 2 * k + 1)
    (lengthC : ((q + 1).digits n).length = 2 * k + 1)
    (palB : (q.digits n).reverse = q.digits n)
    (palC : ((q + 1).digits n).reverse = (q + 1).digits n)
    (topB : n / q^(2 * k - 1) = q * x + y)
    (topC : n / (q + 1)^(2 * k - 1) = (q + 1) * X + Y)
    (hx : x < q) (hy : y < q) (hX : X < q + 1) (hY : Y < q + 1)
    (carry : y = (k * x + t) % q) (ht : t < q) (smallLead : x < 2 * X) :
    0 < t := by
  have lowB : (q : ℤ)^2 ∣ (n : ℤ) - ((x : ℤ) + y * q) := by
    simpa [mul_comm (q : ℤ)] using
      square_dvd_sub_top_two (by omega : 2 ≤ q) (by omega : (q.digits n).length = (2 * k - 1) + 2)
        palB topB hx hy
  let C : ℤ := ((q + 1 : ℕ) : ℤ)
  have lowC : C^2 ∣ (n : ℤ) - ((X : ℤ) + C * Y) :=
    square_dvd_sub_top_two (by omega : 2 ≤ q + 1)
      (by omega : ((q + 1).digits n).length = (2 * k - 1) + 2) palC topC hX hY
  have leadingC : n % (q + 1) = X := by
    have lowC' : C ∣ (n : ℤ) - ((X : ℤ) + C * Y) :=
      dvd_trans (by exact ⟨C, by ring⟩) lowC
    have leading_dvd : C ∣ (n : ℤ) - X := by
      have eq : (n : ℤ) - X = ((n : ℤ) - ((X : ℤ) + C * Y)) + C * Y := by ring
      rw [eq]
      exact dvd_add lowC' (dvd_mul_right C (Y : ℤ))
    have congruence := Int.modEq_of_dvd leading_dvd
    change (X : ℤ) % C = (n : ℤ) % C at congruence
    have hX' : (X : ℤ) < C := by dsimp [C]; exact_mod_cast hX
    rw [Int.emod_eq_of_lt (by positivity) hX'] at congruence
    dsimp [C] at congruence
    exact_mod_cast congruence.symm
  obtain ⟨A, lower, upper, successor⟩ :=
    odd_palindrome_successor_sum (show 1 ≤ q by omega) hk lengthC palC
  rw [leadingC] at lower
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
  by_contra! zero
  have tz : t = 0 := by omega
  have smallLead' : (x : ℤ) < 2 * (X : ℤ) := by exact_mod_cast smallLead
  rw [tz] at eq
  push_cast at eq
  linarith only [eq, lower, smallLead']

/-- Both remaining shared indices satisfy the leading-digit comparison
needed for the positive carry rule. -/
theorem smallIndex_shared_prefix_positive_carry {q n k j e E t T : ℕ}
    (hk : 4 ≤ k) (hj : 1 ≤ j ∧ j ≤ 2) (large : 10 * k ≤ q) (hE : E ≤ 2) (ht : t ≤ 2 * k)
    (lengthB : (q.digits n).length = 2 * k + 1)
    (lengthC : ((q + 1).digits n).length = 2 * k + 1)
    (palB : (q.digits n).reverse = q.digits n)
    (palC : ((q + 1).digits n).reverse = (q + 1).digits n)
    (topB :
      let x := (q * j + k) / (2 * k) - e
      n / q^(2 * k - 1) = q * x + (k * x + t) % q)
    (topC :
      let x := ((q + 1) * j + k) / (2 * k) - E
      n / (q + 1)^(2 * k - 1) = (q + 1) * x + (k * x + T) % (q + 1)) :
    0 < t := by
  let p := (q * j + k) / (2 * k)
  let P := ((q + 1) * j + k) / (2 * k)
  let x := p - e
  let X := P - E
  have kpos : 0 < 2 * k := by omega
  have increase : p ≤ P := by
    dsimp [p, P]
    exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right j (by omega)) k)
  have enough : 5 ≤ P := (Nat.le_div_iff_mul_le kpos).mpr (by
    have product := Nat.mul_le_mul_left (q + 1) hj.1
    simp only [Nat.mul_one] at product
    omega)
  have divide_bound {b : ℕ} (hb : 10 * k ≤ b) : (b * j + k) / (2 * k) < b := by
    apply (Nat.div_lt_iff_lt_mul kpos).mpr
    have product : 8 * b ≤ b * (2 * k) := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left b (show 8 ≤ 2 * k by omega)
    have numerator : b * j ≤ 2 * b := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left b hj.2
    omega
  have hx : x < q := (Nat.sub_le p e).trans_lt (divide_bound large)
  have hX : X < q + 1 := (Nat.sub_le P E).trans_lt (divide_bound (by omega))
  have smallLead : x < 2 * X := by
    dsimp [x, X]
    omega
  exact adjacent_palindrome_positive_carry (by omega) (by omega) lengthB lengthC palB palC
    topB topC hx (Nat.mod_lt _ (by omega)) hX (Nat.mod_lt _ (by omega)) rfl (by omega) smallLead

/-- The positive carry rule for the index-two prefix formulas. -/
theorem indexTwo_shared_prefix_positive_carry {q n k e E t T : ℕ}
    (hk : 4 ≤ k) (large : 10 * k ≤ q) (hE : E ≤ 2) (ht : t ≤ 2 * k)
    (lengthB : (q.digits n).length = 2 * k + 1)
    (lengthC : ((q + 1).digits n).length = 2 * k + 1)
    (palB : (q.digits n).reverse = q.digits n)
    (palC : ((q + 1).digits n).reverse = (q + 1).digits n)
    (topB :
      let x := (2 * q + k) / (2 * k) - e
      n / q^(2 * k - 1) = q * x + (k * x + t) % q)
    (topC :
      let x := (2 * (q + 1) + k) / (2 * k) - E
      n / (q + 1)^(2 * k - 1) = (q + 1) * x + (k * x + T) % (q + 1)) :
    0 < t :=
  smallIndex_shared_prefix_positive_carry (j := 2) hk (by decide) large hE ht lengthB lengthC
    palB palC (by simpa only [Nat.mul_comm q 2] using topB)
    (by simpa only [Nat.mul_comm (q + 1) 2] using topC)

end FourBasePalindromes

namespace FourBasePalindromes

private theorem indexTwo_window_data {q n k e t : ℕ}
    (hk : 4 ≤ k) (hq : 6 * k * (k + 1) ≤ q) (he : e ≤ 2) (ht : t ≤ 2 * k)
    (top :
      let x := (2 * q + k) / (2 * k) - e
      n / q^(2 * k - 1) = q * x + (k * x + t) % q) :
    let r : ℤ := (q % k : ℕ)
    let u : ℤ := ((if k ≤ 2 * (q % k) then 1 else 0 : ℕ) : ℤ)
    let carry : ℤ := (k : ℤ) * (u - e) - r + t
    let beta : ℤ := if carry < 0 then 1 else 0
    let a : ℝ := (u : ℝ) - e - (r : ℝ) / k + beta
    let s : ℝ := (k : ℝ) * ((u : ℝ) - e) - r + t
    let low := (1 / (k : ℝ)) * (q : ℝ)^(2 * k + 1) + a * (q : ℝ)^(2 * k) +
      s * (q : ℝ)^(2 * k - 1)
    (0 ≤ r ∧ r < k) ∧
      ((u = 0 ∧ 2 * r < k) ∨ (u = 1 ∧ (k : ℤ) ≤ 2 * r)) ∧
      ((beta = 0 ∧ 0 ≤ carry) ∨ (beta = 1 ∧ carry < 0)) ∧
      a ∈ Set.Icc (-5 / 2 : ℝ) (3 / 2) ∧
      s ∈ Set.Icc (-(5 / 2) * (k : ℝ)) ((5 / 2) * (k : ℝ)) ∧
      low ≤ (n : ℝ) ∧ (n : ℝ) < low + (q : ℝ)^(2 * k - 1) := by
  let K : ℝ := k
  let r : ℤ := (q % k : ℕ)
  let un : ℕ := if k ≤ 2 * (q % k) then 1 else 0
  let u : ℤ := un
  let carry : ℤ := (k : ℤ) * (u - e) - r + t
  let beta : ℤ := if carry < 0 then 1 else 0
  let a : ℝ := (u : ℝ) - e - (r : ℝ) / K + beta
  let s : ℝ := K * ((u : ℝ) - e) - r + t
  let x := (2 * q + k) / (2 * k) - e
  let y := (k * x + t) % q
  let low := (1 / K) * (q : ℝ)^(2 * k + 1) + a * (q : ℝ)^(2 * k) +
    s * (q : ℝ)^(2 * k - 1)
  have kpos : 0 < k := by omega
  have Kpos : 0 < K := by dsimp [K]; exact_mod_cast kpos
  have qpos : 0 < q := by nlinarith
  have qlarge : 4 * k ≤ q := by nlinarith
  change (0 ≤ r ∧ r < k) ∧
    ((u = 0 ∧ 2 * r < k) ∨ (u = 1 ∧ (k : ℤ) ≤ 2 * r)) ∧
    ((beta = 0 ∧ 0 ≤ carry) ∨ (beta = 1 ∧ carry < 0)) ∧
    a ∈ Set.Icc (-5 / 2 : ℝ) (3 / 2) ∧ s ∈ Set.Icc (-(5 / 2) * K) ((5 / 2) * K) ∧
    low ≤ (n : ℝ) ∧ (n : ℝ) < low + (q : ℝ)^(2 * k - 1)
  have rBound : 0 ≤ r ∧ r < k := ⟨by positivity, by dsimp [r]; exact_mod_cast Nat.mod_lt q kpos⟩
  have rounding : (u = 0 ∧ 2 * r < k) ∨ (u = 1 ∧ (k : ℤ) ≤ 2 * r) := by
    by_cases h : k ≤ 2 * (q % k)
    · exact Or.inr ⟨by simp [u, un, h], by dsimp [r]; exact_mod_cast h⟩
    · exact Or.inl ⟨by simp [u, un, h], by dsimp [r]; exact_mod_cast (show 2 * (q % k) < k by omega)⟩
  have carryForm : (beta = 0 ∧ 0 ≤ carry) ∨ (beta = 1 ∧ carry < 0) := by
    by_cases h : carry < 0
    · exact Or.inr ⟨by simp [beta, h], h⟩
    · exact Or.inl ⟨by simp [beta, h], by omega⟩
  obtain ⟨first, second⟩ := indexTwo_digit_forms (q := q) (e := e) (t := t) kpos qlarge he ht
  change (x : ℤ) = (q / k : ℕ) + u - e at first
  change (y : ℤ) = beta * q + carry at second
  have division : (r : ℝ) + K * (q / k : ℕ) = (q : ℝ) := by
    have cast_eq := congrArg (fun z : ℕ => (z : ℝ)) (Nat.mod_add_div q k)
    simpa only [r, K, Int.cast_natCast, Nat.cast_add, Nat.cast_mul] using cast_eq
  have firstCast : (x : ℝ) = (q / k : ℕ) + (u : ℝ) - e := by
    have cast_eq := congrArg (fun z : ℤ => (z : ℝ)) first
    simpa only [Int.cast_natCast, Int.cast_add, Int.cast_sub] using cast_eq
  have alpha : (x : ℝ) - (q : ℝ) / K = (u : ℝ) - e - (r : ℝ) / K := by
    rw [firstCast]
    field_simp
    linarith only [division]
  have s_eq : s = K * ((x : ℝ) - (q : ℝ) / K) + t := by
    dsimp [s]
    rw [alpha]
    field_simp
  have secondCast : (y : ℝ) = (beta : ℝ) * (q : ℝ) + s := by
    have cast_eq := congrArg (fun z : ℤ => (z : ℝ)) second
    simpa [carry, s, K] using cast_eq
  obtain ⟨alphaLo, alphaHi, sLo, sHi, _⟩ :=
    FourBasePrefix.natPrefixBounds (j := 2) (e := e) (t := t) (by omega : 2 ≤ k) hq (by decide) he ht
  have divide : (2 : ℝ) * q / (2 * (k : ℝ)) = (q : ℝ) / k := by field_simp
  have alphaLo' : -(5 / 2 : ℝ) ≤ (x : ℝ) - (q : ℝ) / K := by
    simpa [x, K, Nat.mul_comm q 2, divide] using alphaLo
  have alphaHi' : (x : ℝ) - (q : ℝ) / K ≤ 1 / 2 := by
    simpa [x, K, Nat.mul_comm q 2, divide] using alphaHi
  have sBounds : s ∈ Set.Icc (-(5 / 2) * K) ((5 / 2) * K) := by
    rw [s_eq]
    change _ ≤ _ ∧ _ ≤ _
    constructor
    · have h : -(5 : ℝ) * K / 2 ≤ K * ((x : ℝ) - (q : ℝ) / K) + t := by
        simpa [x, K, Nat.mul_comm q 2, divide] using sLo
      linarith only [h]
    · have h : K * ((x : ℝ) - (q : ℝ) / K) + t ≤ (5 : ℝ) * K / 2 := by
        simpa [x, K, Nat.mul_comm q 2, divide] using sHi
      linarith only [h]
  have betaBounds : (0 : ℝ) ≤ (beta : ℝ) ∧ (beta : ℝ) ≤ 1 := by
    rcases carryForm with ⟨zero, _⟩ | ⟨one, _⟩
    · norm_num [zero]
    · norm_num [one]
  have aBounds : a ∈ Set.Icc (-5 / 2 : ℝ) (3 / 2) := by
    change _ ≤ a ∧ a ≤ _
    dsimp only [a]
    rw [← alpha]
    constructor <;> linarith only [alphaLo', alphaHi', betaBounds.1, betaBounds.2]
  have low_eq : (((q * x + y) * q^(2 * k - 1) : ℕ) : ℝ) = low := by
    have x_eq : (x : ℝ) = (q : ℝ) / K + ((u : ℝ) - e - (r : ℝ) / K) := by
      linarith only [alpha]
    have exponent : (q : ℝ)^(2 * k) = (q : ℝ)^(2 * k - 1) * q := by
      rw [← pow_succ]
      congr 1
      omega
    dsimp only [low, a]
    push_cast
    rw [x_eq, secondCast, pow_succ (q : ℝ) (2 * k), exponent]
    ring
  obtain ⟨lo, hi⟩ := prefix_window qpos top
  change (q * x + y) * q^(2 * k - 1) ≤ n at lo
  change n < (q * x + y) * q^(2 * k - 1) + q^(2 * k - 1) at hi
  refine ⟨rBound, rounding, carryForm, aBounds, sBounds, ?_, ?_⟩
  · rw [← low_eq]
    exact_mod_cast lo
  · rw [← low_eq]
    exact_mod_cast hi

/-- With shared index two, two actual adjacent odd-length palindromes
at sufficiently large bases need at least fifteen digits. Their two
prefix carries satisfy one of two exact equations. -/
theorem indexTwo_actual_palindromes {q n k e E t T : ℕ}
    (hk : 4 ≤ k) (large : 100 * k^2 ≤ q) (he : e ≤ 2) (hE : E ≤ 2)
    (ht : t ≤ 2 * k) (hT : T ≤ 2 * k)
    (lengthB : (q.digits n).length = 2 * k + 1)
    (lengthC : ((q + 1).digits n).length = 2 * k + 1)
    (palB : (q.digits n).reverse = q.digits n)
    (palC : ((q + 1).digits n).reverse = (q + 1).digits n)
    (topB :
      let x := (2 * q + k) / (2 * k) - e
      n / q^(2 * k - 1) = q * x + (k * x + t) % q)
    (topC :
      let x := (2 * (q + 1) + k) / (2 * k) - E
      n / (q + 1)^(2 * k - 1) = (q + 1) * x + (k * x + T) % (q + 1)) :
    e = 0 ∧ E = 1 ∧ 0 < t ∧ t < q % k ∧ 7 ≤ k ∧
      (T = k + 2 * (q % k) + 2 + t ∨ T = k + 2 * (q % k) + 3 + t) := by
  let K : ℝ := k
  let r : ℤ := (q % k : ℕ)
  let R : ℤ := ((q + 1) % k : ℕ)
  let u : ℤ := ((if k ≤ 2 * (q % k) then 1 else 0 : ℕ) : ℤ)
  let U : ℤ := ((if k ≤ 2 * ((q + 1) % k) then 1 else 0 : ℕ) : ℤ)
  let b : ℤ := if (k : ℤ) * (u - e) - r + t < 0 then 1 else 0
  let B : ℤ := if (k : ℤ) * (U - E) - R + T < 0 then 1 else 0
  let aB : ℝ := (u : ℝ) - e - (r : ℝ) / K + b
  let aC : ℝ := (U : ℝ) - E - (R : ℝ) / K + B
  let sB : ℝ := K * ((u : ℝ) - e) - r + t
  let sC : ℝ := K * ((U : ℝ) - E) - R + T
  let ratio : ℝ := 1 / K
  let wrap : ℤ := if (q % k) + 1 < k then 0 else 1
  let g : ℤ := 2 + wrap + U - u + e - E + B - b
  have kpos : 0 < k := by omega
  have Kpos : 0 < K := by dsimp [K]; exact_mod_cast kpos
  have short : 6 * k * (k + 1) ≤ q := by
    nlinarith only [large, hk, show 0 ≤ k^2 by positivity]
  obtain ⟨hr, roundB, carryB, aBbound, sBbound, lowerB, upperB⟩ :=
    indexTwo_window_data hk short he ht topB
  obtain ⟨hR, roundC, carryC, aCbound, sCbound, lowerC, upperC⟩ :=
    indexTwo_window_data hk (show 6 * k * (k + 1) ≤ q + 1 by omega) hE hT topC
  have hwrap : (wrap = 0 ∧ R = r + 1) ∨ (wrap = 1 ∧ R = 0 ∧ r = (k : ℤ) - 1) := by
    have small := Nat.mod_lt q kpos
    have mod_one : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
    have rem : (q + 1) % k = ((q % k) + 1) % k := by
      rw [Nat.add_mod q 1 k, mod_one]
    by_cases h : q % k + 1 < k
    · rw [Nat.mod_eq_of_lt h] at rem
      exact Or.inl ⟨by simp [wrap, h], by dsimp [R, r]; exact_mod_cast rem⟩
    · have sum : q % k + 1 = k := by omega
      rw [sum, Nat.mod_self] at rem
      exact Or.inr ⟨by simp [wrap, h], by dsimp [R]; exact_mod_cast rem, by
        dsimp [r]
        have cast := congrArg (fun i : ℕ => (i : ℤ)) sum
        push_cast at cast
        omega⟩
  have rCast : (R : ℝ) = r + 1 - K * wrap := by
    have eq : R = r + 1 - (k : ℤ) * wrap := by
      rcases hwrap with ⟨z, value⟩ | ⟨z, value, small⟩ <;> rw [z, value] <;> simp_all
    dsimp [K]
    exact_mod_cast eq
  have coefficient : (g : ℝ) = ratio * (2 * k + 1 : ℕ) + aC - aB := by
    dsimp only [g, ratio, aC, aB]
    push_cast
    field_simp
    nlinarith only [rCast]
  have overlap :
      let lowB := ratio * (q : ℝ)^(2 * k + 1) + aB * (q : ℝ)^(2 * k) + sB * (q : ℝ)^(2 * k - 1)
      let lowC := ratio * ((q : ℝ) + 1)^(2 * k + 1) + aC * ((q : ℝ) + 1)^(2 * k) +
        sC * ((q : ℝ) + 1)^(2 * k - 1)
      (-(q + 1 : ℝ)^(2 * k - 1)) < lowC - lowB ∧ lowC - lowB < (q : ℝ)^(2 * k - 1) := by
    change ratio * (q : ℝ)^(2 * k + 1) + aB * (q : ℝ)^(2 * k) + sB * (q : ℝ)^(2 * k - 1) ≤ (n : ℝ) at lowerB
    change (n : ℝ) < ratio * (q : ℝ)^(2 * k + 1) + aB * (q : ℝ)^(2 * k) +
      sB * (q : ℝ)^(2 * k - 1) + (q : ℝ)^(2 * k - 1) at upperB
    change ratio * ((q + 1 : ℕ) : ℝ)^(2 * k + 1) + aC * ((q + 1 : ℕ) : ℝ)^(2 * k) +
      sC * ((q + 1 : ℕ) : ℝ)^(2 * k - 1) ≤ (n : ℝ) at lowerC
    change (n : ℝ) < ratio * ((q + 1 : ℕ) : ℝ)^(2 * k + 1) + aC * ((q + 1 : ℕ) : ℝ)^(2 * k) +
      sC * ((q + 1 : ℕ) : ℝ)^(2 * k - 1) + ((q + 1 : ℕ) : ℝ)^(2 * k - 1) at upperC
    push_cast at lowerC upperC
    dsimp only
    exact ⟨by linarith only [lowerB, upperC], by linarith only [lowerC, upperB]⟩
  have ratioBound : ratio ∈ Set.Icc (0 : ℝ) 1 := by
    have big : 1 ≤ K := by dsimp [K]; exact_mod_cast (show 1 ≤ k by omega)
    exact ⟨by positivity, (div_le_iff₀ Kpos).mpr (by simpa using big)⟩
  have leading : g = 0 :=
    overlapping_affine_prefixes (by omega) (by exact_mod_cast short) ratioBound aCbound
      sBbound sCbound coefficient overlap
  have largeReal : 100 * (k : ℝ)^2 ≤ (q : ℝ) := by exact_mod_cast large
  have ten : 10 * k ≤ q := by
    have product := Nat.mul_le_mul_left k hk
    nlinarith only [short, product]
  have tpos : 0 < t :=
    indexTwo_shared_prefix_positive_carry hk ten hE ht lengthB lengthC palB palC topB topC
  obtain ⟨ez, _, _, _, _, _, _, _, tsmall, choices, stronger⟩ :=
    indexTwo_transition_of_overlapping_prefixes (u := u) (U := U) (beta := b) (Beta := B)
      hk largeReal hr hR hwrap roundB roundC
      (by positivity : 0 ≤ (e : ℤ)) (by exact_mod_cast he)
      (by positivity : 0 ≤ (E : ℤ)) (by exact_mod_cast hE)
      ⟨by positivity, by exact_mod_cast ht⟩ ⟨by positivity, by exact_mod_cast hT⟩
      carryB carryC leading ⟨aCbound.2.trans (by norm_num), sCbound.2, overlap⟩
  obtain ⟨_, kmin, _, Eone⟩ := stronger (by exact_mod_cast tpos)
  refine ⟨by exact_mod_cast ez, by exact_mod_cast Eone, tpos, by exact_mod_cast tsmall, kmin, ?_⟩
  rcases choices with h | h
  · left; exact_mod_cast h
  · right; exact_mod_cast h

end FourBasePalindromes

namespace OMA.R_mo_268590_R1_H1_R1_H3_R1_H2_R1_H2_R1

open OMA.S_mo_268590

/-- Intermediate bases between the original threshold and the carry bound. -/
def H1 : Prop := ∀ k b e E t T z : ℕ, 4 ≤ k → 2 ≤ b →
  let B := b + 1
  let C := B + 1
  let x (q e : ℕ) := (q * 2 + k) / (2 * k) - e
  let y (q e t : ℕ) := (k * x q e + t) % q
  let low (q e t : ℕ) := x q e + q * y q e t
  let top (q e t : ℕ) := q * x q e + y q e t
  let co : (B^2).Coprime (C^2) := ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right B)).pow_left 2).pow_right 2
  let N := (Nat.chineseRemainder co (low B e t) (low C E T)).val + B^2 * C^2 * z
  6 * k * (k + 1) < B → B < 100 * k^2 →
  e ≤ 2 → E ≤ 2 → t ≤ 2 * k → T ≤ 2 * k →
  (b + 3)^(2 * k) ≤ N → N < b^(2 * k + 1) →
  N / B^(2 * k - 1) = top B e t → N / C^(2 * k - 1) = top C E T →
  ¬ (∀ i < 4, NontrivPalindrome (b + i) N)

/-- At larger bases the corrections are fixed, with two possibilities for
the second carry. -/
def H2 : Prop := ∀ k b t T z : ℕ, 7 ≤ k → 2 ≤ b →
  let B := b + 1
  let C := B + 1
  let x (q e : ℕ) := (q * 2 + k) / (2 * k) - e
  let y (q e t : ℕ) := (k * x q e + t) % q
  let low (q e t : ℕ) := x q e + q * y q e t
  let top (q e t : ℕ) := q * x q e + y q e t
  let co : (B^2).Coprime (C^2) := ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right B)).pow_left 2).pow_right 2
  let N := (Nat.chineseRemainder co (low B 0 t) (low C 1 T)).val + B^2 * C^2 * z
  100 * k^2 ≤ B →
  0 < t → t < B % k → t ≤ 2 * k → T ≤ 2 * k →
  (T = k + 2 * (B % k) + 2 + t ∨ T = k + 2 * (B % k) + 3 + t) →
  (b + 3)^(2 * k) ≤ N → N < b^(2 * k + 1) →
  N / B^(2 * k - 1) = top B 0 t → N / C^(2 * k - 1) = top C 1 T →
  ¬ (∀ i < 4, NontrivPalindrome (b + i) N)

theorem main : H1 → H2 → OMA.R_mo_268590_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro intermediate large k b e E t T z hk hb
  let B := b + 1
  let C := B + 1
  let x (q e : ℕ) := (q * 2 + k) / (2 * k) - e
  let y (q e t : ℕ) := (k * x q e + t) % q
  let low (q e t : ℕ) := x q e + q * y q e t
  let top (q e t : ℕ) := q * x q e + y q e t
  let co : (B^2).Coprime (C^2) := ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right B)).pow_left 2).pow_right 2
  let N := (Nat.chineseRemainder co (low B e t) (low C E T)).val + B^2 * C^2 * z
  change 6 * k * (k + 1) < B → e ≤ 2 → E ≤ 2 → t ≤ 2 * k → T ≤ 2 * k →
    (b + 3)^(2 * k) ≤ N → N < b^(2 * k + 1) →
    N / B^(2 * k - 1) = top B e t → N / C^(2 * k - 1) = top C E T →
    ¬ (∀ i < 4, NontrivPalindrome (b + i) N)
  intro threshold he hE ht hT lower upper topB topC
  by_cases hsize : B < 100 * k^2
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
  have topB' :
      let first := (2 * B + k) / (2 * k) - e
      N / B^(2 * k - 1) = B * first + (k * first + t) % B := by
    simpa only [top, y, x, Nat.mul_comm B 2] using topB
  have topC' :
      let first := (2 * C + k) / (2 * k) - E
      N / C^(2 * k - 1) = C * first + (k * first + T) % C := by
    simpa only [top, y, x, Nat.mul_comm C 2] using topC
  obtain ⟨ezero, Eone, tpos, tsmall, klarge, carry⟩ :=
    FourBasePalindromes.indexTwo_actual_palindromes hk (Nat.le_of_not_gt hsize) he hE ht hT
      (length 1 (by decide)) (length 2 (by decide))
      (pals 1 (by decide)).2 (pals 2 (by decide)).2 topB' topC'
  subst e
  subst E
  exact large k b t T z klarge hb (Nat.le_of_not_gt hsize) tpos tsmall ht hT carry lower upper topB topC pals

end OMA.R_mo_268590_R1_H1_R1_H3_R1_H2_R1_H2_R1
