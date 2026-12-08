import OMAReductions.R_oeis_a260947_R2

-- uses note #1937577
namespace OMA.R_oeis_a260947_R2_H1_R1

open Finset

/-- Residual order certificates in the central interval. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 4096 < p → p-1 < 2^46 →
    ¬(37 ≤ p ∧ (∃ J : Finset ℕ, J ⊆ (p-1).primeFactors.erase 2 ∧
      3*Real.sqrt p*(1+Real.log p)/(2*((p-1 : ℕ) : ℝ)) *
        (∏ q ∈ J, (1+Real.sqrt (((q-1 : ℕ) : ℝ)*(min 4 (q-1) : ℕ)/(q-min 4 (q-1) : ℕ)))) <
        1/2 - ∑ q ∈ (p-1).primeFactors.erase 2 \ J, ((min 4 (q-1) : ℕ) : ℝ)/q)) →
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a+b < p ∧
      ∀ v ∈ [a,b,a+b,a*b*(a+b)], (v : ZMod p)^(p-1) = 1 ∧
        ∀ q ∈ (p-1).primeFactors, (v : ZMod p)^((p-1)/q) ≠ 1

/-- The dyadic sieve and the directly checked witness blocks cover the outer ranges. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 13 < p → p-1 < 2^80 → (p ≤ 4096 ∨ 2^46 ≤ p-1) →
    ¬(37 ≤ p ∧ (∃ J : Finset ℕ, J ⊆ (p-1).primeFactors.erase 2 ∧
      3*Real.sqrt p*(1+Real.log p)/(2*((p-1 : ℕ) : ℝ)) *
        (∏ q ∈ J, (1+Real.sqrt (((q-1 : ℕ) : ℝ)*(min 4 (q-1) : ℕ)/(q-min 4 (q-1) : ℕ)))) <
        1/2 - ∑ q ∈ (p-1).primeFactors.erase 2 \ J, ((min 4 (q-1) : ℕ) : ℝ)/q)) →
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a+b < p ∧
      ∀ v ∈ [a,b,a+b,a*b*(a+b)], (v : ZMod p)^(p-1) = 1 ∧
        ∀ q ∈ (p-1).primeFactors, (v : ZMod p)^((p-1)/q) ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a260947_R2.H1 := by
  intro middle outer p hp h13 h80 bad
  by_cases small : p ≤ 4096
  · exact outer p hp h13 h80 (Or.inl small) bad
  by_cases high : 2^46 ≤ p-1
  · exact outer p hp h13 h80 (Or.inr high) bad
  exact middle p hp (by omega) (by omega) bad

end OMA.R_oeis_a260947_R2_H1_R1
