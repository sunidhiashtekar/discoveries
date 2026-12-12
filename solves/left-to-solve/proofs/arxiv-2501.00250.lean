import OMAStatements.S_arxiv_2501_00250
import Mathlib.Tactic

-- Credit: @sunidhiashtekar
-- Formalization of Garoufalidis and Yu, Lemma 3.8.
open scoped BigOperators

namespace OMA

private def correction (a : ℤ) (n i : ℕ) : ℤ :=
  2 * i * ((a * i) / n) + (a * i) % n

private theorem prefixValue (a : ℤ) (n : ℕ) (hn : (n : ℚ) ≠ 0) (b : ℕ) :
    6 * (n : ℚ) * (∑ i ∈ Finset.range b,
      ((i : ℚ) / n - 1 / 2) * ((((a * (i : ℤ)) % (n : ℤ) : ℤ) : ℚ) / n - 1 / 2)) =
    (a : ℚ) / n * b * (b - 1 : ℚ) * (2 * b - 1) -
    3 * ((∑ i ∈ Finset.range b, correction a n i : ℤ) : ℚ) -
    3 * b * (b - 1 : ℚ) / 2 + 3 * n * b / 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    simp only [Finset.sum_range_succ, mul_add, Nat.cast_succ, Int.cast_add] 
    rw [ih]
    have h := Int.emod_add_mul_ediv (a * (b : ℤ)) (n : ℤ)
    have hq := congrArg (fun z : ℤ => (z : ℚ)) h
    push_cast at hq
    simp only [correction, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    rw [show (((a * (b : ℤ)) % (n : ℤ) : ℤ) : ℚ) =
      a * (b : ℚ) - n * (((a * (b : ℤ)) / n : ℤ) : ℚ) by linarith only [hq]]
    field_simp
    ring

end OMA

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_00250.main := by
  intro k a
  let n := 2 * k + 1
  change IsCoprime a (n : ℤ) → _
  intro _
  change ∃ m : ℤ, (m : ℚ) = 6 * (n : ℚ) * S_arxiv_2501_00250.dedekind a n ∧ _
  have hn : (n : ℚ) ≠ 0 := by dsimp [n]; positivity
  refine ⟨a * ((n : ℤ) - 1) * (2 * n - 1) -
    3 * (∑ i ∈ Finset.range n, correction a n i), ?_, ?_⟩
  · simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, Int.cast_ofNat]
    unfold S_arxiv_2501_00250.dedekind
    conv_rhs => rw [mul_sub, prefixValue a n hn n]
    field_simp
    ring
  · change (_ : ZMod 3) = if 3 ∣ n then (a : ZMod 3) else 0
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, Int.cast_ofNat]
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [h3, zero_mul, sub_zero]
    by_cases h : 3 ∣ n
    · rw [if_pos h, (ZMod.natCast_eq_zero_iff n 3).2 h]
      ring
    · rw [if_neg h]
      have hn' : (n : ZMod 3) ≠ 0 := mt (ZMod.natCast_eq_zero_iff n 3).1 h
      have residue : ∀ r : ZMod 3, r ≠ 0 → (r - 1) * (2 * r - 1) = 0 := by decide
      rw [mul_assoc, residue _ hn', mul_zero]
