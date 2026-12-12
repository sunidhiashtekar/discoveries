import Mathlib

-- The statement follows @azmiozgen for https://oeis.org/A248035.
-- Define the proposed statement without assuming it.
def SunConjecture : Prop :=
    (∀ n : ℕ, 0 < n → ∃ m : ℕ, 0 < m ∧ m + n ∣ Nat.totient m ^ 2 + Nat.totient n ^ 2) ∧
      ∀ n : ℕ, 0 < n → ((∃ m : ℕ, 0 < m ∧ m ≤ n ^ 2 ∧ m + n ∣ Nat.totient m ^ 2 + Nat.totient n ^ 2) ↔
        n ≠ 33)

namespace TotientCounterexample

def N : ℕ := 482254

def Witness (m : ℕ) : Prop :=
  0 < m ∧ m ≤ N^2 ∧ m + N ∣ m.totient ^ 2 + N.totient ^ 2

theorem disproof_of_exclusion (exclude : ∀ m, ¬ Witness m) :
    ¬ SunConjecture := by
  intro h
  obtain ⟨m, hm⟩ := (h.2 N (by decide)).2 (by decide)
  exact exclude m hm

/-- Every single-occurrence prime factor yields a divisor of a fixed
integer depending only on its cofactor and the input. -/
theorem cofactor_divisor {n t q : ℕ} (hq : q.Prime) (hqt : ¬q ∣ t)
    (w : t*q+n ∣ (t*q).totient^2+n.totient^2) :
    t*q+n ∣ (t*n.totient)^2 + (t.totient*(n+t))^2 := by
  rw [Nat.mul_comm t q, Nat.totient_mul_of_prime_of_not_dvd hq hqt,
    Nat.mul_comm q t] at w
  obtain ⟨k, hk⟩ := w
  have hq1 := hq.one_le
  have hq' : (q : ℤ) - 1 = ((q - 1 : ℕ) : ℤ) := by omega
  have he : (((q : ℤ)-1)*t.totient)^2+(n.totient:ℤ)^2 =
      ((t:ℤ)*q+n)*k := by
    rw [hq']
    exact_mod_cast hk
  have hd : ((t:ℤ)*q+n) ∣ (t*n.totient:ℤ)^2+(t.totient*(n+t):ℤ)^2 := by
    use (t:ℤ)^2*k+(t.totient:ℤ)^2*((n:ℤ)+2*t-t*q)
    linear_combination (t:ℤ)^2*he
  exact_mod_cast hd

/-- The three classes in the candidate search cover every positive integer,
including one, which has no prime factors. -/
theorem sufficient
    (smooth : ∀ m, (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 10000) → ¬ Witness m)
    (repeated : ∀ t q : ℕ, q.Prime → 10000 < q → q ∣ t → ¬ Witness (t*q))
    (large : ∀ t q : ℕ, q.Prime → 10000 < q → ¬ q ∣ t → 1000000 < t → ¬ Witness (t*q))
    (small : ∀ t q : ℕ, q.Prime → 10000 < q → ¬ q ∣ t → t ≤ 1000000 →
      t*q+N ∣ (t*N.totient)^2 + (t.totient*(N+t))^2 → ¬ Witness (t*q)) :
    ¬ SunConjecture := by
  apply disproof_of_exclusion
  intro m h
  by_cases hs : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 10000
  · exact smooth m hs h
  · push Not at hs
    obtain ⟨q, hq, ⟨t,rfl⟩, hbig⟩ := hs
    rw [Nat.mul_comm q t] at h
    by_cases hr : q ∣ t
    · exact repeated t q hq hbig hr h
    by_cases ht : t ≤ 1000000
    · exact small t q hq hbig hr ht (cofactor_divisor hq hr h.2.2) h
    exact large t q hq hbig hr (by omega) h

end TotientCounterexample

namespace TotientCounterexample

set_option maxRecDepth 100000

theorem totient_N : N.totient = 241126 := by
  change Nat.totient (2 * 241127) = _
  rw [Nat.totient_mul (by decide +kernel), Nat.totient_prime Nat.prime_two,
    Nat.totient_prime (by norm_num : Nat.Prime 241127)]

/-- Even without the quadratic bound, a prime m cannot be a witness for this input. -/
theorem no_prime_witness {q : ℕ} (hq : q.Prime)
    (w : q + N ∣ q.totient^2 + N.totient^2) : False := by
  have h := cofactor_divisor (n := N) (t := 1) hq hq.not_dvd_one (by simpa only [one_mul] using w)
  simp only [one_mul, Nat.totient_one, totient_N] at h
  change q + 482254 ∣ 290711632901 at h
  have hP : Nat.Prime 290711632901 := by norm_num
  rcases (Nat.dvd_prime hP).mp h with h | h
  · omega
  · have he : q = 290711150647 := by omega
    have hd : 89 ∣ q := by rw [he]; decide
    rcases (Nat.dvd_prime hq).mp hd with hl | hr <;> omega

/-- This input satisfies the unbounded existence clause. -/
theorem above_bound_witness :
    N^2 < 7657568896948 ∧ 7657568896948 + N ∣
      Nat.totient 7657568896948 ^ 2 + N.totient ^ 2 := by
  constructor
  · decide
  · have hφ : Nat.totient 7657568896948 = 3828337300152 := by
      change Nat.totient ((4 * 8563) * 223565599) = _
      rw [Nat.totient_mul (by decide +kernel), Nat.totient_mul (by decide +kernel),
        Nat.totient_prime (by norm_num : Nat.Prime 8563),
        Nat.totient_prime (by norm_num : Nat.Prime 223565599)]
      decide
    rw [hφ, totient_N]
    exact ⟨1913944981490, by decide⟩

end TotientCounterexample

#print axioms TotientCounterexample.sufficient
#print axioms TotientCounterexample.no_prime_witness
#print axioms TotientCounterexample.above_bound_witness
