module

public import Class110RightMoves
public import Class110Kernel
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

namespace Class110

open PowerSeries

private theorem sumRange {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem sumReverse {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ((List.range n).map (fun j => f (n - j + 1))).sum =
      ((List.range n).map (fun j => f (j + 2))).sum := by
  rw [sumRange, sumRange, ← Finset.sum_range_reflect (fun j => f (j + 2)) n]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  congr 1
  omega

theorem right_walk_after (k lo g : ℕ) (z : Bool) (hlo : 0 < lo) :
    walkCount rightEncoding.branches k (.after lo g z) = rightCount k g z := by
  induction k generalizing lo g z with
  | zero => rfl
  | succ k ih =>
    simp only [rightEncoding] at ih
    have h (z : Bool) : ((List.range g).map (fun j =>
        walkCount RightCursor.branches k (.after (lo + j) (g - j + 1) z))).sum =
        ((List.range g).map (fun j => rightCount k (j + 2) z)).sum := by
      rw [← sumReverse g (fun j => rightCount k j z)]
      apply congrArg List.sum
      apply List.map_congr_left
      intro j _
      exact ih _ _ z (by omega)
    cases z
    · simp [walkCount, rightEncoding, RightCursor.branches, rightCount, List.map_map,
        Function.comp_def, h false]
    · simp only [walkCount, rightEncoding, RightCursor.branches, true_and, hlo,
        if_true, List.singleton_append, List.map_cons, List.sum_cons, List.map_map,
        Function.comp_def, rightCount]
      rw [ih _ _ false (by omega)]
      rw [h true, add_comm]

private def p (g : ℕ) : Series := mk fun k => (rightCount k g false : ℚ)
private def q (g : ℕ) : Series := mk fun k => (rightCount k g true : ℚ)
private def blanks (m : ℕ) : Series :=
  mk fun k => (walkCount rightEncoding.branches k (.zeros m) : ℚ)

private theorem blankCount_succ (k m : ℕ) :
    walkCount rightEncoding.branches (k + 1) (.zeros m) =
      walkCount rightEncoding.branches k (.zeros (m + 1)) +
      ((List.range m).map (fun j => rightCount k (j + 2) true)).sum := by
  simp only [walkCount, rightEncoding, RightCursor.branches, List.map_cons, List.sum_cons,
    List.map_map, Function.comp_def]
  have h : ((List.range m).map (fun j =>
      walkCount RightCursor.branches k (.after (j + 1) (m - j + 1) true))).sum =
      ((List.range m).map (fun j => rightCount k (m - j + 1) true)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    exact right_walk_after _ _ _ _ (by omega)
  rw [h, sumReverse m (fun j => rightCount k j true)]

private theorem coeff_sum {I : Type*} (n : ℕ) (xs : List I) (f : I → Series) :
    coeff n (xs.map f).sum = (xs.map (fun i => coeff n (f i))).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp [ih]

private theorem p_step (g : ℕ) :
    p g = 1 + X * ((List.range g).map (fun k => p (k + 2))).sum := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [p, rightCount, coeff_zero_eq_constantCoeff_apply]
  | succ n => simp [p, rightCount, coeff_succ_X_mul, coeff_sum, Function.comp_def]

private theorem blanks_step (m : ℕ) :
    blanks m = 1 + X * (blanks (m + 1) + ((List.range m).map (fun j => q (j + 2))).sum) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [blanks, walkCount, coeff_zero_eq_constantCoeff_apply]
  | succ n => simp [blanks, q, blankCount_succ, coeff_succ_X_mul, coeff_sum, Function.comp_def]

private noncomputable def K : Series := map (Nat.castRingHom ℚ) catalanSeries

private theorem K_equation : K - 1 = X * K ^ 2 := by
  have h := congrArg (map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_X, map_one] at h
  unfold K
  linear_combination -h

private theorem K_geom (g : ℕ) :
    K ^ g = 1 + X * ((List.range g).map (fun j => K ^ (j + 2))).sum := by
  induction g with
  | zero => simp
  | succ g ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    rw [pow_succ, pow_add K g 2]
    linear_combination ih + K ^ g * K_equation

private theorem p_closed (g : ℕ) : p g = K ^ g := by
  suffices h : ∀ n g, coeff n (p g) = coeff n (K ^ g) from PowerSeries.ext (fun n => h n g)
  intro n
  induction n with
  | zero =>
    intro g
    rw [p_step, K_geom]
    simp
  | succ n ih =>
    intro g
    rw [p_step, K_geom]
    simp [coeff_succ_X_mul, coeff_sum, ih]

private theorem q_closed (g : ℕ) :
    q g = p g + X * PowerSeries.derivative (R := ℚ) (X * p g) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [q, p, rightCount, coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    simp only [map_add, coeff_succ_X_mul, coeff_derivative, q, p, coeff_mk,
      rightCount_insert_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    ring

private theorem derivative_list {I : Type*} (l : List I) (f : I → Series) :
    PowerSeries.derivative (R := ℚ) (l.map f).sum = (l.map (fun i => PowerSeries.derivative (R := ℚ) (f i))).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private theorem blanks_simplified (m : ℕ) :
    blanks m = K ^ m + X ^ 2 * PowerSeries.derivative (R := ℚ) (K ^ m) + X * blanks (m + 1) := by
  have he := K_geom m
  have hder := congrArg (PowerSeries.derivative (R := ℚ)) he
  simp only [map_add, derivative_one, zero_add] at hder
  rw [blanks_step]
  simp only [q_closed, p_closed, List.sum_map_add, List.sum_map_mul_left]
  have hsum : ((List.range m).map (fun j => PowerSeries.derivative (R := ℚ) (X * K ^ (j + 2)))).sum =
      PowerSeries.derivative (R := ℚ) (X * ((List.range m).map (fun j => K ^ (j + 2))).sum) := by
    rw [← List.sum_map_mul_left, derivative_list]
  rw [hsum]
  linear_combination -he - X ^ 2 * hder

private noncomputable def blankCandidate (m : ℕ) : Series :=
  K ^ (m + 1) + X ^ 2 * PowerSeries.derivative (R := ℚ) K *
    ((m : Series) * K ^ m + X * K ^ (m + 2))

private theorem blankCandidate_step (m : ℕ) :
    blankCandidate (m + 1) = K ^ (m + 1) + X ^ 2 * PowerSeries.derivative (R := ℚ) (K ^ (m + 1)) +
      X * blankCandidate (m + 2) := by
  unfold blankCandidate
  simp only [derivative_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  simp only [pow_add K m]
  linear_combination (K ^ m * K + X ^ 2 * PowerSeries.derivative (R := ℚ) K * K ^ m *
    ((m : Series) + 1 + X * K ^ 2)) * K_equation

private theorem blanks_closed (m : ℕ) : blanks (m + 1) = blankCandidate (m + 1) := by
  suffices h : ∀ n m, coeff n (blanks (m + 1)) = coeff n (blankCandidate (m + 1)) from
    PowerSeries.ext (fun n => h n m)
  intro n
  induction n with
  | zero =>
    intro m
    rw [blanks_simplified, blankCandidate_step]
    simp
  | succ n ih =>
    intro m
    rw [blanks_simplified, blankCandidate_step]
    simp [coeff_succ_X_mul, ih]

private theorem K_root : (1 - kernelRoot) * K = 1 := by
  change (1 - X * K) * K = 1
  linear_combination K_equation

private theorem K_derivative : (1 - 2 * kernelRoot) * PowerSeries.derivative (R := ℚ) K = K ^ 2 := by
  have h := congrArg (PowerSeries.derivative (R := ℚ)) K_root
  simp only [Derivation.leibniz, map_sub, derivative_one, zero_sub, smul_eq_mul] at h
  calc
    _ = (1 - 2 * kernelRoot) * (K * (K * PowerSeries.derivative (R := ℚ) kernelRoot)) := by
      linear_combination (1 - 2 * kernelRoot) * K * h -
        (1 - 2 * kernelRoot) * PowerSeries.derivative (R := ℚ) K * K_root
    _ = _ := by
      linear_combination K ^ 2 * kernelRoot_derivative

private theorem blanks_kernelIdentity : (1 - 2 * kernelRoot) * (X * blanks 1) = X := by
  have he : blankCandidate 1 = K ^ 2 + X ^ 2 * PowerSeries.derivative (R := ℚ) K * K ^ 2 := by
    unfold blankCandidate
    simp only [Nat.cast_one, pow_one, one_mul]
    linear_combination -X ^ 2 * PowerSeries.derivative (R := ℚ) K * K * K_equation
  rw [show blanks 1 = blankCandidate 1 from blanks_closed 0, he]
  have ht : kernelRoot = X * K := rfl
  have hsq := congrArg (fun s : Series => s ^ 2) K_root
  linear_combination X * hsq + X ^ 3 * K ^ 2 * K_derivative -
    X * K ^ 2 * (kernelRoot + X * K) * ht

/-- The right-hand avoidance class also has central binomial size. -/
theorem right_count (n : ℕ) :
    avoiderCount rightBad (n + 1) = n.centralBinom := by
  have h := coeff_of_kernel_identity (X * blanks 1) blanks_kernelIdentity n
  rw [coeff_succ_X_mul] at h
  rw [rightEncoding.count_initial n (.zeros 1) right_initial]
  simpa [blanks] using h

end Class110
