import OMAReductions.R_oeis_a260947_R2_H1_R1

-- uses note #1937577
namespace OMA.R_oeis_a260947_R2_H1_R1_H1_R1
open Finset

/-- The low range can be checked consecutively, without assuming sieve failure. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 4096 < p → p-1 < 2^18 →
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a+b < p ∧
      ∀ v ∈ [a,b,a+b,a*b*(a+b)], (v : ZMod p)^(p-1) = 1 ∧
        ∀ q ∈ (p-1).primeFactors, (v : ZMod p)^((p-1)/q) ≠ 1

/-- The middle bands have the bulk of the residual arithmetic progressions. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2^18 ≤ p-1 → p-1 < 2^42 →
    ¬(37 ≤ p ∧ (∃ J : Finset ℕ, J ⊆ (p-1).primeFactors.erase 2 ∧
      3*Real.sqrt p*(1+Real.log p)/(2*((p-1 : ℕ) : ℝ)) *
        (∏ q ∈ J, (1+Real.sqrt (((q-1 : ℕ) : ℝ)*(min 4 (q-1) : ℕ)/(q-min 4 (q-1) : ℕ)))) <
        1/2 - ∑ q ∈ (p-1).primeFactors.erase 2 \ J, ((min 4 (q-1) : ℕ) : ℝ)/q)) →
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a+b < p ∧
      ∀ v ∈ [a,b,a+b,a*b*(a+b)], (v : ZMod p)^(p-1) = 1 ∧
        ∀ q ∈ (p-1).primeFactors, (v : ZMod p)^((p-1)/q) ≠ 1

/-- Above this cutoff only 41 progression leaves survive in the four outer bands. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 2^42 ≤ p-1 → p-1 < 2^46 →
    ¬(37 ≤ p ∧ (∃ J : Finset ℕ, J ⊆ (p-1).primeFactors.erase 2 ∧
      3*Real.sqrt p*(1+Real.log p)/(2*((p-1 : ℕ) : ℝ)) *
        (∏ q ∈ J, (1+Real.sqrt (((q-1 : ℕ) : ℝ)*(min 4 (q-1) : ℕ)/(q-min 4 (q-1) : ℕ)))) <
        1/2 - ∑ q ∈ (p-1).primeFactors.erase 2 \ J, ((min 4 (q-1) : ℕ) : ℝ)/q)) →
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a+b < p ∧
      ∀ v ∈ [a,b,a+b,a*b*(a+b)], (v : ZMod p)^(p-1) = 1 ∧
        ∀ q ∈ (p-1).primeFactors, (v : ZMod p)^((p-1)/q) ≠ 1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a260947_R2_H1_R1.H1 := by
  intro direct middle outer p hp small large excluded
  by_cases low : p-1 < 2^18
  · exact direct p hp small low
  by_cases high : 2^42 ≤ p-1
  · exact outer p hp high large excluded
  exact middle p hp (by omega) (by omega) excluded

end OMA.R_oeis_a260947_R2_H1_R1_H1_R1
