import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-- Exponent margins for propagating a band of reachable primes using
Matomäki's exceptional-interval exponent 5/4 - 2γ + ε. -/
theorem band_exponents {c : ℝ} (hc : 4 / 3 < c) (hc' : c ≤ 2) :
    ∃ b γ ε : ℝ, 0 < b ∧ b < 1 ∧ 0 < γ ∧ γ < 1 ∧ 0 < ε ∧
      c * γ < c - 1 ∧ c * (5 / 4 - 2 * γ + ε) < b ∧
      c * b < b + c * γ := by
  let m := 3 * c / 4 - 1
  have hm : 0 < m := by dsimp [m]; linarith
  have hm' : m ≤ 1/2 := by dsimp [m]; linarith
  have hc0 : 0 < c := by linarith
  have hcc : 0 < c - 1 := by linarith
  let b := 1 - m / 2
  let γ := (c - 1) * (1 - m / 16) / c
  let ε := m / (16*c)
  have hγ : c * γ = (c - 1) * (1 - m/16) := by dsimp [γ]; field_simp [ne_of_gt hc0]
  have hε : c * ε = m / 16 := by dsimp [ε]; field_simp [ne_of_gt hc0]
  have hsmall : 0 < 1 - m/16 := by linarith
  have hprod : 0 < m*(c-1) := mul_pos hm hcc
  have hlim : 0 ≤ m*(2-c) := mul_nonneg hm.le (by linarith)
  have hmdef : m = 3*c/4-1 := rfl
  refine ⟨b, γ, ε, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [b]; linarith
  · dsimp [b]; linarith
  · exact div_pos (mul_pos hcc hsmall) hc0
  · apply (div_lt_iff₀ hc0).2
    nlinarith [hprod]
  · exact div_pos hm (by positivity)
  · nlinarith only [hγ, hprod]
  · dsimp [b]
    nlinarith only [hγ,hε,hmdef,hlim,hm]
  · dsimp [b]
    nlinarith only [hγ,hprod]
