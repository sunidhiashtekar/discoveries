import OMAReductions.R_oeis_a260947_R2_H1_R1_H1_R1_H2_R1_H1_R1

-- uses note #1937577
namespace OMA.R_oeis_a260947_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
open Finset

/-- Give the exact length of each cover and certify that every divisor is positive and even. -/
def H1 : Prop :=
  ∀ i n : ℕ, (i,n) ∈ ([(18,237),(19,258)] : List (ℕ × ℕ)) →
    ∃ ds : List ℕ, ds.length = n ∧ ds.all (fun d => decide (2 ≤ d ∧ d%2=0)) = true ∧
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

/-- Give the exact length of each cover and certify that every divisor is positive and even. -/
def H2 : Prop :=
  ∀ i n : ℕ, (i,n) ∈ ([(20,124),(21,567)] : List (ℕ × ℕ)) →
    ∃ ds : List ℕ, ds.length = n ∧ ds.all (fun d => decide (2 ≤ d ∧ d%2=0)) = true ∧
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

/-- Give the exact length of each cover and certify that every divisor is positive and even. -/
def H3 : Prop :=
  ∀ i n : ℕ, (i,n) ∈ ([(22,848),(23,627)] : List (ℕ × ℕ)) →
    ∃ ds : List ℕ, ds.length = n ∧ ds.all (fun d => decide (2 ≤ d ∧ d%2=0)) = true ∧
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

/-- Give the exact length of each cover and certify that every divisor is positive and even. -/
def H4 : Prop :=
  ∀ i n : ℕ, (i,n) ∈ ([(24,550)] : List (ℕ × ℕ)) →
    ∃ ds : List ℕ, ds.length = n ∧ ds.all (fun d => decide (2 ≤ d ∧ d%2=0)) = true ∧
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a260947_R2_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro a b c d i lo hi
  interval_cases i
  · obtain ⟨ds,sz,_,cover,rows⟩ := a 18 237 (by decide)
    exact ⟨ds,by omega,cover,rows⟩
  · obtain ⟨ds,sz,_,cover,rows⟩ := a 19 258 (by decide)
    exact ⟨ds,by omega,cover,rows⟩
  · obtain ⟨ds,sz,_,cover,rows⟩ := b 20 124 (by decide)
    exact ⟨ds,by omega,cover,rows⟩
  · obtain ⟨ds,sz,_,cover,rows⟩ := b 21 567 (by decide)
    exact ⟨ds,by omega,cover,rows⟩
  · obtain ⟨ds,sz,_,cover,rows⟩ := c 22 848 (by decide)
    exact ⟨ds,by omega,cover,rows⟩
  · obtain ⟨ds,sz,_,cover,rows⟩ := c 23 627 (by decide)
    exact ⟨ds,by omega,cover,rows⟩
  · obtain ⟨ds,sz,_,cover,rows⟩ := d 24 550 (by decide)
    exact ⟨ds,by omega,cover,rows⟩

end OMA.R_oeis_a260947_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
