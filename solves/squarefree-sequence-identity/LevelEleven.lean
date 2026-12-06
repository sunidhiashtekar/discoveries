import OMAStatements.S_oeis_a366417

/-!
The only prime of bad reduction for y² + y = x³ − x² is 11.
These calculations check the Frobenius coefficient at 11 directly
using the definitions in the Left to Solve statement for OEIS A366417.
-/

namespace LevelEleven

open PowerSeries OMA.S_oeis_a366417

/-- Multiplication by the factor 1 − Xᵉ on coefficient sequences. -/
private def shiftSub (e : ℕ) (c : ℕ → ℤ) (d : ℕ) : ℤ :=
  c d - if e ≤ d then c (d - e) else 0

private lemma shiftSub_coeff (F : PowerSeries ℤ) (e d : ℕ) :
    coeff d (F * (1 - X ^ e)) = shiftSub e (fun j => coeff j F) d := by
  simp [shiftSub, mul_sub, PowerSeries.coeff_mul_X_pow']

private def etaCoeffs : ℕ → ℕ → ℤ
  | 0 => fun d => if d = 0 then 1 else 0
  | k + 1 =>
      let e := k + 1
      shiftSub (11 * e) (shiftSub (11 * e) (shiftSub e (shiftSub e (etaCoeffs k))))

private noncomputable def coeffs (F : PowerSeries ℤ) : ℕ → ℤ := fun d => coeff d F

private lemma coeffs_factor (F : PowerSeries ℤ) (e : ℕ) :
    coeffs (F * (1 - X ^ e)) = shiftSub e (coeffs F) :=
  funext (shiftSub_coeff F e)

private lemma etaCoeffs_correct (k : ℕ) :
    coeffs (∏ i ∈ Finset.range k, (1 - X ^ (i+1)) ^ 2 *
      (1 - X ^ (11 * (i+1))) ^ 2 : PowerSeries ℤ) = etaCoeffs k := by
  induction k with
  | zero => funext d; simp [coeffs, etaCoeffs, PowerSeries.coeff_one]
  | succ k ih =>
    simp only [Finset.prod_range_succ, pow_two, ← mul_assoc, coeffs_factor, etaCoeffs] at *
    rw [ih]

theorem eta_coefficient_eleven : A006571 11 = 1 := by
  change coeffs (∏ i ∈ Finset.range 11, (1 - X ^ (i+1)) ^ 2 *
    (1 - X ^ (11 * (i+1))) ^ 2 : PowerSeries ℤ) 10 = 1
  rw [etaCoeffs_correct]
  decide +kernel

theorem affine_points_eleven :
    (Finset.univ.filter fun u : ZMod 11 × ZMod 11 =>
      u.1 ^ 3 - u.1 ^ 2 - u.2 ^ 2 - u.2 = 0).card = 10 := by
  decide +kernel

theorem bad_prime_identity :
    A006571 11 = (11 : ℤ) - ((Finset.univ.filter fun u : ZMod 11 × ZMod 11 =>
      u.1 ^ 3 - u.1 ^ 2 - u.2 ^ 2 - u.2 = 0).card : ℤ) := by
  rw [eta_coefficient_eleven, affine_points_eleven]
  decide

end LevelEleven
