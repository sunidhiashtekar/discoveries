import OMAReductions.R_oeis_a260947_R2_H1_R1_H1_R1

-- uses note #1937577
-- uses note #50078
namespace OMA.R_oeis_a260947_R2_H1_R1_H1_R1_H2_R1
open Finset

/-- A finite cover and its arithmetic certificates can be supplied independently for each band. -/
def H1 : Prop :=
  ∀ i : ℕ, 18 ≤ i → i < 42 → ∃ ds : List ℕ,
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

/-- Negation handles primes congruent to one modulo four. For the other primes,
three modular powers per prime factor suffice, since the fourth is their product. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 37 ≤ p → (p%4=1 ∨ (∃ a b : ℕ, 0 < a ∧ a < b ∧ a+b < p ∧
        ∀ q ∈ (p-1).primeFactors, let e := (p-1)/q
                                  let u := a^e%p
                                  let v := b^e%p
                                  let w := (a+b)^e%p
                                  u ≠ 1 ∧ v ≠ 1 ∧ w ≠ 1 ∧ u*v*w%p ≠ 1)) →
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a+b < p ∧
      ∀ v ∈ [a,b,a+b,a*b*(a+b)], (v : ZMod p)^(p-1) = 1 ∧
        ∀ q ∈ (p-1).primeFactors, (v : ZMod p)^((p-1)/q) ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a260947_R2_H1_R1_H1_R1.H2 := by
  intro bands unpack p hp lo hi excluded
  apply unpack p hp (by omega)
  by_cases sym : p%4=1
  · exact Or.inl sym
  right
  let i := Nat.log 2 (p-1)
  have pos : 0 < p-1 := by omega
  have il : 18 ≤ i := (Nat.le_log_iff_pow_le (by decide) pos.ne').mpr lo
  have ih : i < 42 := (Nat.log_lt_iff_lt_pow (by decide) pos.ne').mpr hi
  have nl : 2^i ≤ p-1 := Nat.pow_log_le_self 2 pos.ne'
  have nh : p-1 < 2^(i+1) := Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨ds,cover,cert⟩ := bands i il ih
  rcases cover p hp nl nh sym with good | ⟨d,mem,k,eq⟩
  · exact False.elim (excluded ⟨by omega,good⟩)
  · have ep : d*k+1=p := by omega
    have found := cert d mem k (eq ▸ nl) (eq ▸ nh)
    simpa only [ep] using (found (ep ▸ hp) (ep ▸ sym))

end OMA.R_oeis_a260947_R2_H1_R1_H1_R1_H2_R1
