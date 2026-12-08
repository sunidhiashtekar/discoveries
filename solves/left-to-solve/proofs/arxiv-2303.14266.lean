import OMAStatements.S_arxiv_2303_14266

open Polynomial

private theorem falling_block (x : ℤ) (k m : ℕ) :
    (descPochhammer ℤ k).smeval x * (descPochhammer ℤ m).smeval (x - k) =
      (descPochhammer ℤ (k + m)).smeval x := by
  simpa [← Polynomial.eval_eq_smeval, Polynomial.eval_mul, Polynomial.eval_comp] using
    congrArg (Polynomial.eval x) (descPochhammer_mul ℤ k m)

private theorem split_choose (x : ℤ) (k m : ℕ) :
    (descPochhammer ℤ k).smeval x * Ring.choose (x - k) m =
      (descPochhammer ℤ k).smeval (x - m) * Ring.choose x m := by
  have fac (y : ℤ) :
      Ring.choose y m * (m.factorial : ℤ) = (descPochhammer ℤ m).smeval y := by
    simpa [nsmul_eq_mul, mul_comm] using (Ring.descPochhammer_eq_factorial_smul_choose y m).symm
  apply mul_left_injective₀ (show (m.factorial : ℤ) ≠ 0 by positivity)
  dsimp only
  rw [mul_assoc, fac, mul_assoc, fac, falling_block, mul_comm, falling_block, Nat.add_comm]

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_14266.main := by
  intro n N k r hn hN hk _
  have hprod := Nat.mul_pos hn hN
  have hk' : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have hm : ((n * N - 1 : ℕ) : ℤ) = (n : ℤ) * N - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n * N), Nat.cast_mul, Nat.cast_one]
  have shiftK : (n : ℤ) * r - 1 - ((k - 1 : ℕ) : ℤ) = n * r - k := by rw [hk']; ring
  have shiftM : (n : ℤ) * r - 1 - ((n * N - 1 : ℕ) : ℤ) = n * (r - N) := by rw [hm]; ring
  simpa only [shiftK, shiftM] using split_choose ((n : ℤ) * r - 1) (k - 1) (n * N - 1)
