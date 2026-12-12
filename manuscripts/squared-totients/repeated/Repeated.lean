import Cofactor

namespace TotientCounterexample

def resultantN (u v f : ℕ) : ℕ :=
  u*(f^2*(v^2-u*v)+(u*241126)^2)^2 + v*(2*u*v*f^2)^2

def repeatedPass (s u v f d : ℕ) : Bool :=
  let y := (d-v)/u
  let q := y.sqrt
  decide (d ≤ v) || ((d-v)%u != 0) || (q^2 != y) || decide (q ≤ 10000) ||
    decide (N^2 < s*q^2) || ((f*q*(q-1))^2+241126^2)%(s*q^2+N) != 0

theorem repeatCertificate (s g u v f K e : ℕ) (factors : List (ℕ×ℕ))
    (hs : s=g*u) (hn : N=g*v) (hu : 0<u) (hsbound : s ≤ 10000)
    (huv : u ≤ v) (cop : v.Coprime u) (hf : s.totient=f) (hK : K ∣ u^e)
    (decomp : resultantN u v f=K*productOfPowers factors)
    (primes : ∀ r ∈ factors, Nat.Prime r.1)
    (checks : (divisorsOfPowers factors).all (repeatedPass s u v f)=true) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬ Witness (s*q^2) := by
  intro q hq hbig w
  obtain ⟨positive,bounded,div⟩ := w
  have hsg : 0<s := by contrapose! positive; simp [show s=0 by omega]
  have hqs : ¬q ∣ s := fun d => (by have := Nat.le_of_dvd hsg d; omega)
  have hc := (hq.coprime_iff_not_dvd.mpr hqs).symm.pow_right 2
  rw [Nat.totient_mul hc, hf, show q^2=q^(1+1) by rfl,
    Nat.totient_prime_pow_succ hq, pow_one, totient_N] at div
  have he : s*q^2+N = g*(u*q^2+v) := by rw [hs,hn]; ring
  have hdn : u*q^2+v ∣ (f*q*(q-1))^2+241126^2 := by
    rw [he, ← Nat.mul_assoc] at div
    exact (dvd_mul_left (u*q^2+v) g).trans div
  have hqsub : (q:ℤ)-1=((q-1:ℕ):ℤ) := by have := hq.one_le; omega
  have hdi : (u:ℤ)*(q:ℤ)^2+v ∣ ((f:ℤ)*q*((q:ℤ)-1))^2+241126^2 := by
    rw [hqsub]
    exact_mod_cast hdn
  have hd : u*q^2+v ∣ resultantN u v f := by
    have h := repeated_resultant hdi
    have hv : u*v ≤ v^2 := by rw [pow_two]; gcongr
    unfold resultantN
    rw [← Int.natCast_dvd_natCast]
    push_cast [Nat.cast_sub hv]
    exact h
  have hcop : (u*q^2+v).Coprime u := by
    rw [Nat.add_comm,Nat.coprime_add_mul_left_left]; exact cop
  rw [decomp] at hd
  have reduced := (Nat.Coprime.of_dvd_right hK (hcop.pow_right e)).dvd_of_dvd_mul_left hd
  have test := List.all_eq_true.mp checks _ (coversPowers primes reduced)
  have hz : ((f*q*(q-1))^2+58141747876)%(s*q^2+N)=0 :=
    Nat.mod_eq_zero_of_dvd (by simpa [Nat.mul_assoc] using div)
  have hp : 0<u*q^2 := by positivity
  have dv := Nat.mul_div_cancel_left (q^2) hu
  simp [repeatedPass, Nat.not_le.mpr (by omega : v < u*q^2+v),dv,Nat.sqrt_eq',
    Nat.not_le.mpr hbig, Nat.not_lt.mpr bounded,hz] at test

end TotientCounterexample

namespace TotientCounterexample

theorem repeated_from_rows
    (rows : ∀ s : ℕ, 1 ≤ s → s ≤ 2325 → ∀ q : ℕ, q.Prime → 10000 < q → ¬ Witness (s*q^2)) :
    ∀ t q : ℕ, q.Prime → 10000 < q → q ∣ t → ¬ Witness (t*q) := by
  rintro t q hq hlarge ⟨s, rfl⟩ w
  rw [show q*s*q=s*q^2 by ring] at w
  have positive := w.1
  have ps : 1 ≤ s := by contrapose! positive; simp [show s=0 by omega]
  have hsize := Nat.mul_le_mul_left s (Nat.pow_le_pow_left (by omega : 10001 ≤ q) 2)
  have bounded := hsize.trans w.2.1
  change s*100020001 ≤ 232568920516 at bounded
  exact rows s ps (by omega) q hq hlarge w

end TotientCounterexample
