module
public import Mathlib

@[expose] public section

namespace SquaredTotient

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

def N : ℕ := 482254
def M : ℕ := 249278581071
def Hit (n m : ℕ) : Prop := m+n ∣ m.totient^2 + n.totient^2

theorem totient_N : N.totient = 241126 := by
  change Nat.totient (2 * 241127) = _
  rw [Nat.totient_mul (by decide +kernel), Nat.totient_prime Nat.prime_two,
    Nat.totient_prime (by norm_num : Nat.Prime 241127)]

theorem totient_M : M.totient = 145576968768 := by
  change Nat.totient ((((9 * 13) * 23) * 127) * 729403) = _
  rw [Nat.totient_mul (by decide +kernel),
    Nat.totient_prime (by norm_num : Nat.Prime 729403),
    Nat.totient_mul (by decide +kernel : Nat.Coprime (9 * 13 * 23) 127),
    Nat.totient_mul (by decide +kernel : Nat.Coprime (9 * 13) 23),
    Nat.totient_mul (by decide +kernel : Nat.Coprime 9 13),
    Nat.totient_prime (by norm_num : Nat.Prime 13),
    Nat.totient_prime (by norm_num : Nat.Prime 23),
    Nat.totient_prime (by norm_num : Nat.Prime 127),
    show (9 : ℕ).totient = 6 by decide +kernel]

theorem witness : N^2 < M ∧ Hit N M := by
  refine ⟨by decide, ?_⟩
  unfold Hit
  rw [totient_M, totient_N]
  exact ⟨85015779316, by decide⟩

/-- Reduced cofactor test. No cancellation of a nonunit in the modulus. -/
theorem cofactor {n t q g a b : ℕ} (hn : n=g*a) (ht : t=g*b)
    (hq : q.Prime) (hqt : ¬q ∣ t) (w : Hit n (t*q)) :
    b*q+a ∣ (b*n.totient)^2 + (t.totient*(a+b))^2 := by
  unfold Hit at w
  rw [Nat.mul_comm t q, Nat.totient_mul_of_prime_of_not_dvd hq hqt,
    Nat.mul_comm q t] at w
  have eq : t*q+n=g*(b*q+a) := by rw [ht, hn]; ring
  rw [eq] at w
  obtain ⟨k,hk⟩ := (dvd_mul_left (b*q+a) g).trans w
  have hq' : (q : ℤ) - 1 = ((q - 1 : ℕ) : ℤ) := by have := hq.one_le; omega
  have he : (((q : ℤ)-1)*t.totient)^2+(n.totient:ℤ)^2 = ((b:ℤ)*q+a)*k := by
    rw [hq']
    exact_mod_cast hk
  have hd : ((b:ℤ)*q+a) ∣ (b*n.totient:ℤ)^2+(t.totient*(a+b):ℤ)^2 := by
    use (b:ℤ)^2*k+(t.totient:ℤ)^2*((a:ℤ)+2*b-b*q)
    linear_combination (b:ℤ)^2*he
  exact_mod_cast hd

/-- Removing any product of gcd factors supported on b is sound. -/
theorem strip {a b q K e R : ℕ} (cop : a.Coprime b) (hK : K ∣ b^e)
    (div : b*q+a ∣ K*R) : b*q+a ∣ R := by
  have h : (b*q+a).Coprime b := by
    rw [Nat.add_comm, Nat.coprime_add_mul_left_left]; exact cop
  exact (Nat.Coprime.of_dvd_right hK (h.pow_right e)).dvd_of_dvd_mul_left div

/-- The two finite exclusions are explicit assumptions of this implication. -/
theorem least_of_checks
    (smooth : ∀ m, 0 < m → m < M → (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 500000) → ¬ Hit N m)
    (large : ∀ t q : ℕ, 0 < t → t ≤ 498556 → q.Prime → 500000 < q →
      ¬ q ∣ t → t*q < M → ¬ Hit N (t*q)) :
    IsLeast {m : ℕ | 0 < m ∧ Hit N m} M := by
  refine ⟨⟨by decide, witness.2⟩, ?_⟩
  rintro m ⟨hp,hw⟩
  by_contra! h
  by_cases sm : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 500000
  · exact smooth m hp h sm hw
  push Not at sm
  obtain ⟨q,hq,⟨t,rfl⟩,hb⟩ := sm
  rw [Nat.mul_comm q t] at h hp hw
  have ht : 0 < t := Nat.pos_of_mul_pos_right hp
  have lim := (Nat.mul_le_mul_left t (show 500001 ≤ q by omega)).trans_lt h
  change t*500001 < 249278581071 at lim
  have small : t ≤ 498556 := by omega
  have hqt : ¬q ∣ t := fun hq' => (by have := Nat.le_of_dvd ht hq'; omega)
  exact large t q ht small hq hb hqt h hw

theorem refutes_bound (h : IsLeast {m : ℕ | 0 < m ∧ Hit N m} M) :
    ¬ (∀ n : ℕ, 0 < n → n ≠ 33 → ∃ m, 0 < m ∧ m ≤ n^2 ∧ Hit n m) := by
  intro bound
  obtain ⟨m,hm,hb,hw⟩ := bound N (by decide) (by decide)
  exact Nat.not_lt_of_le ((h.2 (show m ∈ {m : ℕ | 0 < m ∧ Hit N m} from ⟨hm,hw⟩)).trans hb) witness.1

end SquaredTotient
