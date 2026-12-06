import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Polynomial.Degree.Support
namespace SparseContactTen
open Polynomial
noncomputable section

def arm (a b c : ℝ) (i j : ℕ) : ℝ[X] := C a + C b * X^i + C c * X^j
def A := arm 5 (-6) 1 1 6
def B := arm 1 (-4) 3 3 4
def D := arm 3 (-5) 2 2 5
def P : ℝ[X] := 4*A^3 + 125*B^3 - 12*D^3
def Q : ℝ[X] := 301+1210*X+2335*X^2+2656*X^3+1900*X^4+784*X^5+220*X^6+40*X^7+4*X^8

theorem factorization : P = Q*(X-C 1)^10 := by
  simp [P,Q,A,B,D,arm,C_ofNat]
  ring

theorem order : P.rootMultiplicity 1 = 10 := by
  have val : eval 1 Q = 9450 := by norm_num [Q]
  have hQ : Q ≠ 0 := by intro h; simp [h] at val
  have hv : ¬ IsRoot Q 1 := by change eval 1 Q ≠ 0; rw [val]; norm_num
  rw [factorization,rootMultiplicity_mul_X_sub_C_pow hQ,rootMultiplicity_eq_zero hv]

theorem arm_support (a b c : ℝ) (i j : ℕ) : (arm a b c i j).support.card ≤ 3 := by
  have h : (arm a b c i j).support ⊆ {0,i,j} := by
    intro k hk
    rcases Finset.mem_union.mp (support_add hk) with uv | w
    · rcases Finset.mem_union.mp (support_add uv) with u | v
      · have := support_C_subset a u
        have zero : k = 0 := Finset.mem_singleton.mp this
        simp [zero]
      · have := mem_support_C_mul_X_pow v
        simp [this]
    · have := mem_support_C_mul_X_pow w
      simp [this]
  exact (Finset.card_le_card h).trans Finset.card_le_three

def g : Fin 3 → ℝ[X] := ![C ((4:ℝ)^(((3:ℕ):ℝ)⁻¹)) * A, C (5:ℝ) * B, C ((12:ℝ)^(((3:ℕ):ℝ)⁻¹)) * D]
def sign : Fin 3 → ℝ := ![1,1,-1]

theorem realization : ∑ i, C (sign i) * (g i)^3 = P := by
  have h4 := Real.rpow_inv_natCast_pow (x := (4:ℝ)) (n := 3) (by norm_num) (by decide)
  have h12 := Real.rpow_inv_natCast_pow (x := (12:ℝ)) (n := 3) (by norm_num) (by decide)
  have c4 : C ((4:ℝ)^(((3:ℕ):ℝ)⁻¹)) ^ 3 = (4:ℝ[X]) := by
    rw [← map_pow, h4, C_ofNat]
  have c12 : C ((12:ℝ)^(((3:ℕ):ℝ)⁻¹)) ^ 3 = (12:ℝ[X]) := by
    rw [← map_pow, h12, C_ofNat]
  rw [Fin.sum_univ_three]
  change C (1:ℝ) * (C ((4:ℝ)^(((3:ℕ):ℝ)⁻¹))*A)^3 +
    C (1:ℝ) * (C (5:ℝ)*B)^3 + C (-1:ℝ) * (C ((12:ℝ)^(((3:ℕ):ℝ)⁻¹))*D)^3 = P
  simp only [map_one, map_neg, one_mul, neg_one_mul, mul_pow, c4, c12, C_ofNat, P]
  ring

theorem normalized_support (c : ℝ) (p : ℝ[X]) : (C c * p).support.card ≤ p.support.card := by
  apply Finset.card_le_card
  intro k hk
  exact mem_support_iff.mpr (right_ne_zero_of_mul (by simpa [mem_support_iff, coeff_C_mul] using hk : c * p.coeff k ≠ 0))

theorem within_budget (i : Fin 3) : (g i).support.card ≤ 3 := by
  fin_cases i <;> apply (normalized_support _ _).trans <;> exact arm_support _ _ _ _ _

theorem example_order : (∀ i, sign i = 1 ∨ sign i = -1) ∧
    (∀ i, (g i).support.card ≤ 3) ∧ (∑ i, C (sign i) * (g i)^3).rootMultiplicity 1 = 10 := by
  exact ⟨by intro i; fin_cases i <;> simp [sign], within_budget, realization ▸ order⟩
end
end SparseContactTen
#print axioms SparseContactTen.example_order
