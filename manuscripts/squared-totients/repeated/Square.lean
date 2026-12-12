import Candidate

namespace TotientCounterexample

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def divisors : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => let ds := divisors ps; ds ++ ds.map (p * ·)

theorem covers {ps : List ℕ} (primes : ∀ p ∈ ps, Nat.Prime p) {d : ℕ}
    (hd : d ∣ ps.prod) : d ∈ divisors ps := by
  induction ps generalizing d with
  | nil => simpa [divisors] using Nat.dvd_one.mp hd
  | cons p ps ih =>
    have hp := primes p (by simp)
    have rest : ∀ r ∈ ps, Nat.Prime r := fun r hr => primes r (by simp [hr])
    rw [List.prod_cons] at hd
    rw [divisors, List.mem_append]
    by_cases h : p ∣ d
    · obtain ⟨k,rfl⟩ := h
      exact Or.inr (List.mem_map.mpr ⟨k,ih rest ((Nat.mul_dvd_mul_iff_left hp.pos).mp hd),rfl⟩)
    · exact Or.inl (ih rest ((hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd))

/-- Eliminating the repeated prime from the quadratic totient expression. -/
theorem repeated_resultant {s q n f b : ℤ}
    (h : s*q^2+n ∣ (f*q*(q-1))^2+b^2) :
    let A := f^2*(n^2-s*n)+(s*b)^2
    let B := 2*s*n*f^2
    s*q^2+n ∣ s*A^2+n*B^2 := by
  dsimp only
  obtain ⟨k,hk⟩ := h
  use s*(s^2*k-f^2*(s*q^2-2*s*q+s-n))*
      ((f^2*(n^2-s*n)+(s*b)^2)-(2*s*n*f^2)*q)+(2*s*n*f^2)^2
  linear_combination s^3*((f^2*(n^2-s*n)+(s*b)^2)-(2*s*n*f^2)*q)*hk

private def factors : List ℕ := [2,2,5,5,17,53,113,277,281,970817,109849]

private def passes (d : ℕ) : Bool :=
  d ≤ 482254 || (d-482254).sqrt^2 != d-482254 ||
    ((d-482254).sqrt % 2 == 0 && (d-482254).sqrt != 2)

private theorem checks : (divisors factors).all passes = true := by decide +kernel

/-- No square of a prime can supply even an unbounded witness at this input. -/
theorem no_prime_square {q : ℕ} (hq : q.Prime)
    (w : q^2+N ∣ (q^2).totient^2 + N.totient^2) : False := by
  rw [show q^2 = q^(1+1) by rfl, Nat.totient_prime_pow_succ hq, pow_one, totient_N] at w
  obtain ⟨k,hk⟩ := w
  have hq1 := hq.one_le
  have castsub : (q:ℤ)-1 = ((q-1:ℕ):ℤ) := by omega
  have h : 1*(q:ℤ)^2+482254 ∣ (1*q*((q:ℤ)-1))^2+241126^2 := by
    use (k:ℤ)
    rw [castsub,one_mul,one_mul]
    exact_mod_cast hk
  have hd := repeated_resultant h
  norm_num1 at hd
  simp only [one_mul] at hd
  have hd' : q^2+482254 ∣ factors.prod := by
    change q^2+482254 ∣ 84512860953559385447300
    exact_mod_cast hd
  have primes : ∀ p ∈ factors, Nat.Prime p := by
    simp [factors]
    norm_num
  have good := List.all_eq_true.mp checks _ (covers primes hd')
  have pos : 0 < q^2 := by positivity
  have facts : q % 2 = 0 ∧ q ≠ 2 := by
    simpa [passes, Nat.not_le.mpr (by omega : 482254 < q^2+482254), Nat.sqrt_eq'] using good
  exact facts.2 ((Nat.dvd_prime hq).mp ((Nat.dvd_iff_mod_eq_zero).mpr facts.1) |>.resolve_left (by decide) |>.symm)

end TotientCounterexample
#print axioms TotientCounterexample.no_prime_square
