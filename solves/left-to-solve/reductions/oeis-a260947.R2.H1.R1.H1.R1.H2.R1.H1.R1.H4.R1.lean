import OMAReductions.R_oeis_a260947_R2_H1_R1_H1_R1_H2_R1_H1_R1

-- uses note #1937577
namespace OMA.R_oeis_a260947_R2_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
open Finset

/-- Give the exact length of each cover and certify that every divisor is positive and even. -/
def H1 : Prop :=
  ∀ i n : ℕ, (i,n) ∈ ([(33,583),(39,34)] : List (ℕ × ℕ)) →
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
  ∀ i n : ℕ, (i,n) ∈ ([(34,256),(35,117),(38,79)] : List (ℕ × ℕ)) →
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
  ∀ i n : ℕ, (i,n) ∈ ([(36,442),(41,52)] : List (ℕ × ℕ)) →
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
  ∀ i n : ℕ, (i,n) ∈ ([(37,221),(40,64)] : List (ℕ × ℕ)) →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a260947_R2_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro a b c d i lo hi
  interval_cases i
  · obtain ⟨ds,sz,_,cover,rows⟩ := a 33 583 (by decide)
    exact ⟨ds,by omega,cover,rows⟩
  · obtain ⟨ds,sz,_,cover,rows⟩ := b 34 256 (by decide)
    exact ⟨ds,by omega,cover,rows⟩
  · obtain ⟨ds,sz,_,cover,rows⟩ := b 35 117 (by decide)
    exact ⟨ds,by omega,cover,rows⟩
  · obtain ⟨ds,sz,_,cover,rows⟩ := c 36 442 (by decide)
    exact ⟨ds,by omega,cover,rows⟩
  · obtain ⟨ds,sz,_,cover,rows⟩ := d 37 221 (by decide)
    exact ⟨ds,by omega,cover,rows⟩
  · obtain ⟨ds,sz,_,cover,rows⟩ := b 38 79 (by decide)
    exact ⟨ds,by omega,cover,rows⟩
  · obtain ⟨ds,sz,_,cover,rows⟩ := a 39 34 (by decide)
    exact ⟨ds,by omega,cover,rows⟩
  · obtain ⟨ds,sz,_,cover,rows⟩ := d 40 64 (by decide)
    exact ⟨ds,by omega,cover,rows⟩
  · obtain ⟨ds,sz,_,cover,rows⟩ := c 41 52 (by decide)
    exact ⟨ds,by omega,cover,rows⟩

end OMA.R_oeis_a260947_R2_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
