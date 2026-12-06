module

public import Mathlib.RingTheory.PowerSeries.Catalan
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Class110

/-- The elimination after the substitution t(1−t)=z. All four equations
have their denominators cleared, so the argument applies to power series. -/
theorem eliminate_kernel {R : Type*} [CommRing R] [IsDomain R]
    (t z a b c d d₁ : R)
    (hz : t * (1 - t) = z) (hz0 : z ≠ 0) (ht1 : 1 - t ≠ 0)
    (ha : (1 - t) * a = 1 + z * t * (1 - t) * a ^ 2)
    (hb : (1 - t) * (b - z * a - z * t * a * b) = z * b)
    (hc : (1 - t) * (c - z * (c - 1) * a) = 1)
    (hd : t * (1 - t) * d =
       z * (1 - t) * (c + d - 1 - d₁) +
       z * t * (1 - t) * (c - 1) * b + z * t * (d - d₁)) :
    (1 - 2 * t) * d₁ = z := by
  let y := (1 - t) * a
  have hy : y - 1 = t ^ 2 * y ^ 2 := by
    dsimp [y]
    rw [← hz] at ha
    linear_combination ha
  have hb' : (1 - t - t ^ 2 * y) * b = t * y := by
    have h : (1 - t) * ((1 - t - t ^ 2 * y) * b - t * y) = 0 := by
      dsimp [y]
      rw [← hz] at hb
      linear_combination hb
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ht1)
  have hc' : (1 - t) * (1 - t * y) * (c - 1) = t := by
    dsimp [y]
    rw [← hz] at hc
    linear_combination hc
  have hd' : d₁ = (c - 1) * (1 - t + z * b) := by
    have h : z * (d₁ - (c - 1) * (1 - t + z * b)) = 0 := by
      calc
        _ = t * (1 - t) * d -
          (z * (1 - t) * (c + d - 1 - d₁) +
            z * t * (1 - t) * (c - 1) * b + z * t * (d - d₁)) := by
          linear_combination (z * (c - 1) * b - d) * hz
        _ = 0 := sub_eq_zero.mpr hd
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hz0)
  have hprod : (1 - t * y) * (1 - t - t ^ 2 * y) = 1 - 2 * t := by
    linear_combination -t * hy
  have hfactor : (1 - t - t ^ 2 * y) * (1 - t + z * b) = (1 - t) ^ 2 := by
    rw [← hz]
    linear_combination (t * (1 - t)) * hb'
  have h : (1 - t) * ((1 - 2 * t) * d₁ - z) = 0 := by
    rw [← hprod, hd']
    have hmul := congrArg₂ (· * ·) hc' hfactor
    linear_combination hmul + (1 - t) * hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ht1)

open PowerSeries
open scoped PowerSeries.WithPiTopology

abbrev Series := PowerSeries ℚ
abbrev DoubleSeries := PowerSeries Series

/-- The root of t(1−t)=X with zero constant coefficient. -/
noncomputable def kernelRoot : Series := X * map (Nat.castRingHom ℚ) catalanSeries

theorem kernelRoot_constant : constantCoeff kernelRoot = 0 := by
  simp [kernelRoot]

theorem kernelRoot_equation : kernelRoot * (1 - kernelRoot) = X := by
  have hc := congrArg (map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_X, map_one] at hc
  unfold kernelRoot
  linear_combination - (X : Series) * hc

theorem kernelRoot_derivative :
    (1 - 2 * kernelRoot) * PowerSeries.derivative (R := ℚ) kernelRoot = 1 := by
  have h := congrArg (PowerSeries.derivative (R := ℚ)) kernelRoot_equation
  simp only [Derivation.leibniz, map_sub, derivative_one, derivative_X, smul_eq_mul] at h
  linear_combination h

theorem coeff_of_kernel_identity (f : Series)
    (hf : (1 - 2 * kernelRoot) * f = X) (n : ℕ) :
    coeff (n + 1) f = (n.centralBinom : ℚ) := by
  have hm : 1 - 2 * kernelRoot ≠ 0 := by
    intro h
    have h0 := congrArg (constantCoeff (R := ℚ)) h
    simp [kernelRoot_constant] at h0
  have h : f = X * PowerSeries.derivative (R := ℚ) kernelRoot := by
    apply mul_left_cancel₀ hm
    rw [hf]
    calc
      X = X * ((1 - 2 * kernelRoot) * PowerSeries.derivative (R := ℚ) kernelRoot) := by
        rw [kernelRoot_derivative, mul_one]
      _ = (1 - 2 * kernelRoot) * (X * PowerSeries.derivative (R := ℚ) kernelRoot) := by ring
  rw [h, coeff_succ_X_mul, coeff_derivative, kernelRoot, coeff_succ_X_mul, coeff_map,
    catalanSeries_coeff]
  change (catalan n : ℚ) * ((n : ℚ) + 1) = _
  rw [mul_comm]
  exact_mod_cast succ_mul_catalan_eq_centralBinom n

/-- Substitute the actual formal-series root into the cleared equations. -/
theorem substitute_kernel (a b c d : DoubleSeries) (d₁ : Series)
    (ha : (1 - X) * a = 1 + C (X : Series) * X * (1 - X) * a ^ 2)
    (hb : (1 - X) * (b - C (X : Series) * a - C (X : Series) * X * a * b) =
      C (X : Series) * b)
    (hc : (1 - X) * (c - C (X : Series) * (c - 1) * a) = 1)
    (hd : X * (1 - X) * d =
       C (X : Series) * (1 - X) * (c + d - 1 - C d₁) +
       C (X : Series) * X * (1 - X) * (c - 1) * b +
       C (X : Series) * X * (d - C d₁)) :
    (1 - 2 * kernelRoot) * d₁ = X := by
  let : UniformSpace ℚ := ⊥
  let : DiscreteTopology ℚ := ⟨rfl⟩
  have ht : HasEval kernelRoot :=
    PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero kernelRoot_constant
  let ev := eval₂Hom (φ := RingHom.id Series) (a := kernelRoot) continuous_id ht
  have evX : ev X = kernelRoot := by simp [ev, coe_eval₂Hom]
  have evC (v : Series) : ev (C v) = v := by simp [ev, coe_eval₂Hom]
  have ht1 : 1 - kernelRoot ≠ 0 := by
    intro h
    have h0 := congrArg (constantCoeff (R := ℚ)) h
    simp [kernelRoot_constant] at h0
  apply eliminate_kernel kernelRoot X (ev a) (ev b) (ev c) (ev d) d₁
    kernelRoot_equation X_ne_zero ht1
  all_goals
    first
    | simpa only [map_mul, map_add, map_sub, map_one, map_pow, evX, evC] using congrArg ev ha
    | simpa only [map_mul, map_add, map_sub, map_one, map_pow, evX, evC] using congrArg ev hb
    | simpa only [map_mul, map_add, map_sub, map_one, map_pow, evX, evC] using congrArg ev hc
    | simpa only [map_mul, map_add, map_sub, map_one, map_pow, evX, evC] using congrArg ev hd

/-- Drop the constant coefficient of a formal series and shift left. -/
noncomputable def shift {R : Type*} [Semiring R] (f : PowerSeries R) : PowerSeries R :=
  mk fun n => coeff (n + 1) f

theorem X_mul_shift {R : Type*} [Ring R] (f : PowerSeries R) :
    X * shift f = f - C (constantCoeff f) := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n => simp [shift, coeff_succ_X_mul]

def ones {R : Type*} [Semiring R] : PowerSeries R := mk fun _ => 1

theorem one_sub_X_mul_ones {R : Type*} [Ring R] : (1 - X) * (ones : PowerSeries R) = 1 := by
  rw [sub_mul, one_mul]
  ext n
  cases n with
  | zero => simp [ones, coeff_zero_eq_constantCoeff_apply]
  | succ n => simp [ones, coeff_succ_X_mul]

/-- The bivariate series identities imply the closed count, before extracting
the corresponding coefficients of the actual finite-avoidance enumeration. -/
theorem coefficients_from_series
    (a b c d : DoubleSeries) (hc0 : constantCoeff c = 1)
    (ha : a = ones + C (X : Series) * X * a ^ 2)
    (hb : b = C (X : Series) * a + C (X : Series) * ones * b + C (X : Series) * X * a * b)
    (hc : c = ones + C (X : Series) * (c - 1) * a)
    (hd : d = C (X : Series) * shift (c + d) + C (X : Series) * (c - 1) * b +
      C (X : Series) * ones * (d - C (constantCoeff d))) (n : ℕ) :
    coeff (n + 1) (constantCoeff d) = (n.centralBinom : ℚ) := by
  apply coeff_of_kernel_identity
  apply substitute_kernel a b c d (constantCoeff d)
  · linear_combination (1 - X) * ha + (one_sub_X_mul_ones (R := Series))
  · linear_combination (1 - X) * hb + C (X : Series) * b * (one_sub_X_mul_ones (R := Series))
  · linear_combination (1 - X) * hc + (one_sub_X_mul_ones (R := Series))
  · have hshift := X_mul_shift (c + d)
    simp only [map_add, hc0, map_one] at hshift
    linear_combination X * (1 - X) * hd + C (X : Series) * (1 - X) * hshift +
      C (X : Series) * X * (d - C (constantCoeff d)) * (one_sub_X_mul_ones (R := Series))

private theorem range_sums {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem coeff_shift_mul (f g : DoubleSeries) (n : ℕ) :
    coeff n (X * (f * g)) =
      ((List.range n).map (fun j => coeff j f * coeff (n - (j + 1)) g)).sum := by
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      range_sums]
    simp

private theorem ones_expand : (ones : DoubleSeries) = 1 + X * ones := by
  have h := one_sub_X_mul_ones (R := Series)
  linear_combination h

theorem coefficients_from_recurrences (a b c d : ℕ → Series)
    (ha : ∀ g, a g = 1 + X *
      ((List.range g).map (fun j => a (g - (j + 1)) * a j)).sum)
    (hb : ∀ g, b g = X * (a g + b g +
      ((List.range g).map (fun j => a (g - (j + 1)) * b j + b (g - (j + 1)))).sum))
    (hc : ∀ g, c g = 1 + X *
      ((List.range g).map (fun j => c (g - j) * a j)).sum)
    (hd : ∀ g, d g = X * (c (g + 1) + d (g + 1) +
      ((List.range g).map (fun j => c (g - j) * b j + d (g - j))).sum))
    (n : ℕ) : coeff (n + 1) (d 0) = (n.centralBinom : ℚ) := by
  have hc0 : constantCoeff (mk c) = 1 := by simpa using hc 0
  have hcshift : mk c - 1 = X * shift (mk c) := by rw [X_mul_shift, hc0, map_one]
  apply coefficients_from_series (mk a) (mk b) (mk c) (mk d) hc0
  · apply PowerSeries.ext
    intro g
    rw [mul_assoc (C _), pow_two]
    simp only [coeff_mk, map_add, coeff_C_mul, coeff_shift_mul, ones]
    rw [ha g]
    simp [mul_comm]
  · have hgeom : (ones : DoubleSeries) * mk b = mk b + X * (ones * mk b) := by
      conv_lhs => rw [ones_expand]
      ring
    rw [mul_assoc (C _ * X), mul_assoc (C _) X, mul_assoc (C _) ones, hgeom]
    apply PowerSeries.ext
    intro g
    simp only [coeff_mk, map_add, coeff_C_mul, coeff_shift_mul, ones, one_mul]
    conv_lhs => rw [hb g, List.sum_map_add]
    have hm : ((List.range g).map (fun j => a j * b (g - (j + 1)))).sum =
        ((List.range g).map (fun j => a (g - (j + 1)) * b j)).sum := by
      have h₁ := coeff_shift_mul (mk a) (mk b) g
      have h₂ := coeff_shift_mul (mk b) (mk a) g
      rw [mul_comm (mk b)] at h₂
      simpa [mul_comm] using h₁.symm.trans h₂
    rw [hm]
    ring
  · rw [hcshift, mul_assoc (C _), mul_assoc X, mul_comm (shift _) (mk a)]
    apply PowerSeries.ext
    intro g
    simp only [coeff_mk, map_add, coeff_C_mul, coeff_shift_mul, ones, shift]
    rw [hc g]
    congr 2
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    have hjg := List.mem_range.mp hj
    rw [show g - (j + 1) + 1 = g - j by omega, mul_comm]
  · rw [hcshift, ← X_mul_shift (mk d)]
    rw [mul_assoc (C _) (X * _), mul_assoc X,
      mul_comm (shift (mk c)) (mk b), mul_assoc (C _) ones,
      mul_left_comm ones X]
    apply PowerSeries.ext
    intro g
    simp only [coeff_mk, map_add, coeff_C_mul, coeff_shift_mul, ones, shift, one_mul]
    rw [hd g, List.sum_map_add]
    have hs (f : ℕ → Series) (u : ℕ → Series) :
        ((List.range g).map (fun j => u j * f (g - (j + 1) + 1))).sum =
          ((List.range g).map (fun j => f (g - j) * u j)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro j hj
      have hjg := List.mem_range.mp hj
      rw [show g - (j + 1) + 1 = g - j by omega, mul_comm]
    rw [hs c b]
    have hs' : ((List.range g).map (fun j => d (g - (j + 1) + 1))).sum =
        ((List.range g).map (fun j => d (g - j))).sum := by
      simpa using hs d (fun _ => 1)
    rw [hs']
    ring

end Class110
