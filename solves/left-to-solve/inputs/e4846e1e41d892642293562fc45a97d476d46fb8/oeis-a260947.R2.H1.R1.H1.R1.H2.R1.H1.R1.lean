import OMAReductions.R_oeis_a260947_R2_H1_R1_H1_R1_H2_R1

-- uses note #1937577
namespace OMA.R_oeis_a260947_R2_H1_R1_H1_R1_H2_R1_H1_R1
open Finset

/-- At most 848 arithmetic progressions suffice per dyadic band in this interval. -/
def H1 : Prop :=
  ∀ i : ℕ, 18 ≤ i → i < 25 → ∃ ds : List ℕ, ds.length ≤ 848 ∧
    (∀ p : ℕ, p.Prime → 2^i ≤ p-1 → p-1 < 2^(i+1) → p%4 ≠ 1 →
      (∃ J : Finset ℕ, J ⊆ (p-1).primeFactors.erase 2 ∧
      3*Real.sqrt p*(1+Real.log p)/(2*((p-1 : ℕ) : ℝ)) *
        (∏ q ∈ J, (1+Real.sqrt (((q-1 : ℕ) : ℝ)*(min 4 (q-1) : ℕ)/(q-min 4 (q-1) : ℕ)))) <
        1/2 - ∑ q ∈ (p-1).primeFactors.erase 2 \ J, ((min 4 (q-1) : ℕ) : ℝ)/q) ∨ ∃ d ∈ ds, d ∣ p-1) ∧
    (∀ d ∈ ds, ∀ k : ℕ, 2^i ≤ d*k → d*k < 2^(i+1) →
      let p := d*k+1
      p.Prime → p%4 ≠ 1 → ∃ a b : ℕ, 0 < a ∧ a < b ∧ a+b < p ∧
        ∀ q ∈ (p-1).primeFactors, let e := (p-1)/q
                                  let u := a^e%p
                                  let v := b^e%p
                                  let w := (a+b)^e%p
                                  u ≠ 1 ∧ v ≠ 1 ∧ w ≠ 1 ∧ u*v*w%p ≠ 1)

/-- At most 1285 arithmetic progressions suffice per dyadic band in this interval. -/
def H2 : Prop :=
  ∀ i : ℕ, 25 ≤ i → i < 29 → ∃ ds : List ℕ, ds.length ≤ 1285 ∧
    (∀ p : ℕ, p.Prime → 2^i ≤ p-1 → p-1 < 2^(i+1) → p%4 ≠ 1 →
      (∃ J : Finset ℕ, J ⊆ (p-1).primeFactors.erase 2 ∧
      3*Real.sqrt p*(1+Real.log p)/(2*((p-1 : ℕ) : ℝ)) *
        (∏ q ∈ J, (1+Real.sqrt (((q-1 : ℕ) : ℝ)*(min 4 (q-1) : ℕ)/(q-min 4 (q-1) : ℕ)))) <
        1/2 - ∑ q ∈ (p-1).primeFactors.erase 2 \ J, ((min 4 (q-1) : ℕ) : ℝ)/q) ∨ ∃ d ∈ ds, d ∣ p-1) ∧
    (∀ d ∈ ds, ∀ k : ℕ, 2^i ≤ d*k → d*k < 2^(i+1) →
      let p := d*k+1
      p.Prime → p%4 ≠ 1 → ∃ a b : ℕ, 0 < a ∧ a < b ∧ a+b < p ∧
        ∀ q ∈ (p-1).primeFactors, let e := (p-1)/q
                                  let u := a^e%p
                                  let v := b^e%p
                                  let w := (a+b)^e%p
                                  u ≠ 1 ∧ v ≠ 1 ∧ w ≠ 1 ∧ u*v*w%p ≠ 1)

/-- At most 1044 arithmetic progressions suffice per dyadic band in this interval. -/
def H3 : Prop :=
  ∀ i : ℕ, 29 ≤ i → i < 33 → ∃ ds : List ℕ, ds.length ≤ 1044 ∧
    (∀ p : ℕ, p.Prime → 2^i ≤ p-1 → p-1 < 2^(i+1) → p%4 ≠ 1 →
      (∃ J : Finset ℕ, J ⊆ (p-1).primeFactors.erase 2 ∧
      3*Real.sqrt p*(1+Real.log p)/(2*((p-1 : ℕ) : ℝ)) *
        (∏ q ∈ J, (1+Real.sqrt (((q-1 : ℕ) : ℝ)*(min 4 (q-1) : ℕ)/(q-min 4 (q-1) : ℕ)))) <
        1/2 - ∑ q ∈ (p-1).primeFactors.erase 2 \ J, ((min 4 (q-1) : ℕ) : ℝ)/q) ∨ ∃ d ∈ ds, d ∣ p-1) ∧
    (∀ d ∈ ds, ∀ k : ℕ, 2^i ≤ d*k → d*k < 2^(i+1) →
      let p := d*k+1
      p.Prime → p%4 ≠ 1 → ∃ a b : ℕ, 0 < a ∧ a < b ∧ a+b < p ∧
        ∀ q ∈ (p-1).primeFactors, let e := (p-1)/q
                                  let u := a^e%p
                                  let v := b^e%p
                                  let w := (a+b)^e%p
                                  u ≠ 1 ∧ v ≠ 1 ∧ w ≠ 1 ∧ u*v*w%p ≠ 1)

/-- At most 583 arithmetic progressions suffice per dyadic band in this interval. -/
def H4 : Prop :=
  ∀ i : ℕ, 33 ≤ i → i < 42 → ∃ ds : List ℕ, ds.length ≤ 583 ∧
    (∀ p : ℕ, p.Prime → 2^i ≤ p-1 → p-1 < 2^(i+1) → p%4 ≠ 1 →
      (∃ J : Finset ℕ, J ⊆ (p-1).primeFactors.erase 2 ∧
      3*Real.sqrt p*(1+Real.log p)/(2*((p-1 : ℕ) : ℝ)) *
        (∏ q ∈ J, (1+Real.sqrt (((q-1 : ℕ) : ℝ)*(min 4 (q-1) : ℕ)/(q-min 4 (q-1) : ℕ)))) <
        1/2 - ∑ q ∈ (p-1).primeFactors.erase 2 \ J, ((min 4 (q-1) : ℕ) : ℝ)/q) ∨ ∃ d ∈ ds, d ∣ p-1) ∧
    (∀ d ∈ ds, ∀ k : ℕ, 2^i ≤ d*k → d*k < 2^(i+1) →
      let p := d*k+1
      p.Prime → p%4 ≠ 1 → ∃ a b : ℕ, 0 < a ∧ a < b ∧ a+b < p ∧
        ∀ q ∈ (p-1).primeFactors, let e := (p-1)/q
                                  let u := a^e%p
                                  let v := b^e%p
                                  let w := (a+b)^e%p
                                  u ≠ 1 ∧ v ≠ 1 ∧ w ≠ 1 ∧ u*v*w%p ≠ 1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a260947_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro a b c d i lo hi
  by_cases h25 : i < 25
  · obtain ⟨ds,_,cover,rows⟩ := a i (by omega) (by omega)
    exact ⟨ds,cover,rows⟩
  by_cases h29 : i < 29
  · obtain ⟨ds,_,cover,rows⟩ := b i (by omega) (by omega)
    exact ⟨ds,cover,rows⟩
  by_cases h33 : i < 33
  · obtain ⟨ds,_,cover,rows⟩ := c i (by omega) (by omega)
    exact ⟨ds,cover,rows⟩
  obtain ⟨ds,_,cover,rows⟩ := d i (by omega) (by omega)
  exact ⟨ds,cover,rows⟩

end OMA.R_oeis_a260947_R2_H1_R1_H1_R1_H2_R1_H1_R1
