import OMAStatements.S_oeis_a260947

-- uses note #1937577
-- uses note #50078
/-! The infinite range follows by a Fourier estimate on the ordinary sums
of a fixed modular primitive triple. The remaining hypothesis is a finite
order-certificate problem below an explicit cutoff. -/
namespace OMA.R_oeis_a260947_R2

open Finset

/-- Finite exceptional primes admit directly verifiable order certificates. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 13 < p → p-1 < 2^80 →
    ¬(37 ≤ p ∧ (∃ J : Finset ℕ, J ⊆ (p-1).primeFactors.erase 2 ∧
      3*Real.sqrt p*(1+Real.log p)/(2*((p-1 : ℕ) : ℝ)) *
        (∏ q ∈ J, (1+Real.sqrt (((q-1 : ℕ) : ℝ)*(min 4 (q-1) : ℕ)/(q-min 4 (q-1) : ℕ)))) <
        1/2 - ∑ q ∈ (p-1).primeFactors.erase 2 \ J, ((min 4 (q-1) : ℕ) : ℝ)/q)) →
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a+b < p ∧
      ∀ v ∈ [a,b,a+b,a*b*(a+b)], (v : ZMod p)^(p-1) = 1 ∧
        ∀ q ∈ (p-1).primeFactors, (v : ZMod p)^((p-1)/q) ≠ 1

/-- Above the cutoff, or whenever a retained-prime inequality succeeds,
a modular pair of full order adds without a carry. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 37 ≤ p → (2^80 ≤ p-1 ∨ (∃ J : Finset ℕ, J ⊆ (p-1).primeFactors.erase 2 ∧
      3*Real.sqrt p*(1+Real.log p)/(2*((p-1 : ℕ) : ℝ)) *
        (∏ q ∈ J, (1+Real.sqrt (((q-1 : ℕ) : ℝ)*(min 4 (q-1) : ℕ)/(q-min 4 (q-1) : ℕ)))) <
        1/2 - ∑ q ∈ (p-1).primeFactors.erase 2 \ J, ((min 4 (q-1) : ℕ) : ℝ)/q)) →
    ∃ a b : ZMod p, a ≠ b ∧ IsPrimitiveRoot a (p-1) ∧ IsPrimitiveRoot b (p-1) ∧
      IsPrimitiveRoot (a+b) (p-1) ∧ IsPrimitiveRoot (a*b*(a+b)) (p-1) ∧ a.val+b.val < p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260947.main := by
  intro finite analytic p hp h13
  let : Fact p.Prime := ⟨hp⟩
  let ok := ∃ J : Finset ℕ, J ⊆ (p-1).primeFactors.erase 2 ∧
      3*Real.sqrt p*(1+Real.log p)/(2*((p-1 : ℕ) : ℝ)) *
        (∏ q ∈ J, (1+Real.sqrt (((q-1 : ℕ) : ℝ)*(min 4 (q-1) : ℕ)/(q-min 4 (q-1) : ℕ)))) <
        1/2 - ∑ q ∈ (p-1).primeFactors.erase 2 \ J, ((min 4 (q-1) : ℕ) : ℝ)/q
  by_cases h : 37 ≤ p ∧ (2^80 ≤ p-1 ∨ ok)
  · obtain ⟨a,b,hne,ha,hb,hc,hd,hs⟩ := analytic p hp h.1 h.2
    have hp0 : 0 < p-1 := by omega
    have haz : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha.ne_zero hp0.ne' ((ZMod.val_eq_zero a).mp h))
    have hbz : 0 < b.val := Nat.pos_of_ne_zero (fun h => hb.ne_zero hp0.ne' ((ZMod.val_eq_zero b).mp h))
    have havb : a.val ≠ b.val := fun h => hne (ZMod.val_injective p h)
    rcases lt_or_gt_of_ne havb with hl | hl
    · refine ⟨a.val, b.val, haz, hl, hs, ?_, ?_, ?_, ?_⟩ <;>
        first | simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using ha
              | simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using hb
              | simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using hc
              | simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using hd
    · refine ⟨b.val, a.val, hbz, hl, by omega, ?_, ?_, ?_, ?_⟩ <;>
        first | simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using ha
              | simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using hb
              | simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, add_comm] using hc
              | simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, add_comm, mul_comm b a] using hd
  · have hsmall : p-1 < 2^80 := by by_contra! hh; exact h ⟨by omega,Or.inl hh⟩
    obtain ⟨a,b,ha,hab,hs,cert⟩ := finite p hp h13 hsmall (fun hh => h ⟨hh.1,Or.inr hh.2⟩)
    have root (v : ℕ) (hv : v ∈ [a,b,a+b,a*b*(a+b)]) : IsPrimitiveRoot (v : ZMod p) (p-1) := by
      obtain ⟨hpow,hq⟩ := cert v hv
      exact IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_of_pow_and_pow_div_prime
        (by omega) hpow (fun q hprime hd => hq q (Nat.mem_primeFactors.mpr ⟨hprime,hd,by omega⟩)))
    exact ⟨a,b,ha,hab,hs,root a (by simp),root b (by simp),root (a+b) (by simp),
      root (a*b*(a+b)) (by simp)⟩

end OMA.R_oeis_a260947_R2
