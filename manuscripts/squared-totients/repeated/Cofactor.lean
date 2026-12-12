import Square

namespace TotientCounterexample

def productOfPowers (fs : List (ℕ × ℕ)) : ℕ :=
  (fs.map fun pe => pe.1 ^ pe.2).prod

def divisorsOfPowers : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p,e)::ps =>
    let rest := divisorsOfPowers ps
    (List.range (e+1)).flatMap (fun i => rest.map (p^i * ·))

theorem coversPowers {fs : List (ℕ × ℕ)} (primes : ∀ pe ∈ fs, Nat.Prime pe.1)
    {d : ℕ} (hd : d ∣ productOfPowers fs) : d ∈ divisorsOfPowers fs := by
  induction fs generalizing d with
  | nil => simpa [divisorsOfPowers] using Nat.dvd_one.mp hd
  | cons pe ps ih =>
    obtain ⟨p,e⟩ := pe
    change d ∣ p^e * productOfPowers ps at hd
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    have hp : p.Prime := primes (p,e) (by simp)
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
    have rest := ih (fun r hr => primes r (by simp [hr])) hb
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨b,rest,rfl⟩⟩

def excludesDivisor (t f : ℕ) (smallFactors : List ℕ) (d : ℕ) : Bool :=
  let q := (d-N)/t
  decide (d ≤ N) || ((d-N)%t != 0) || decide (q ≤ 1) ||
    ((f*(q-1))^2+241126^2)%d != 0 ||
    smallFactors.any (fun r => decide (1 < r ∧ r < q ∧ r ∣ q))

theorem exclude_cofactor (t f : ℕ) (factors : List (ℕ × ℕ)) (smallFactors : List ℕ)
    (ht : 0 < t) (hf : t.totient=f)
    (primes : ∀ r ∈ factors, Nat.Prime r.1)
    (prod : productOfPowers factors=(t*241126)^2+(f*(N+t))^2)
    (checks : (divisorsOfPowers factors).all (excludesDivisor t f smallFactors) = true) :
    ∀ q : ℕ, q.Prime → ¬q ∣ t →
      ¬(t*q+N ∣ (t*q).totient^2 + N.totient^2) := by
  intro q hq hqt w
  have hd := cofactor_divisor hq hqt w
  rw [totient_N,hf,← prod] at hd
  have test := List.all_eq_true.mp checks _ (coversPowers primes hd)
  have div : (t*q)/t=q := Nat.mul_div_cancel_left _ ht
  have pos := Nat.mul_pos ht hq.pos
  have w' : ((f*(q-1))^2+241126^2) % (t*q+N)=0 := by
    rw [Nat.mul_comm t q, Nat.totient_mul_of_prime_of_not_dvd hq hqt,
      Nat.mul_comm q t, hf, totient_N, Nat.mul_comm (q-1) f] at w
    exact Nat.mod_eq_zero_of_dvd w
  change ((f*(q-1))^2+58141747876) % (t*q+N)=0 at w'
  have remaining : ∃ r ∈ smallFactors, 1 < r ∧ r < q ∧ r ∣ q := by
    simpa [excludesDivisor, Nat.not_le.mpr (by omega : N < t*q+N), div,
      Nat.not_le.mpr hq.one_lt,w'] using test
  obtain ⟨r,_,hr₁,hr₂,hr⟩ := remaining
  rcases (Nat.dvd_prime hq).mp hr with he|he <;> omega

end TotientCounterexample
