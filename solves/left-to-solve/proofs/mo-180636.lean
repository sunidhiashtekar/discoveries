import OMAStatements.S_mo_180636

namespace SteenrodSymmetry

open OMA.S_mo_180636

private theorem regroup (u v p q a : R) :
    (u*v) * (p*q*a) = (u*q) * (v*p) * a := by ring

/-- Clear the same symmetric factor on both sides, including in the range
k > n where the comparison would otherwise have negative exponents. -/
private theorem bridge (n k : ℕ) (c : ℕ → ℕ → ZMod 2) (s t : R) :
    (s * (t * (s+t)))^k * bj n k c s t =
      (s * (t * (s+t)))^n * bm n k c t s := by
  unfold bj bm
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_filter.mp hj
  obtain ⟨hjn,hkj⟩ := hj'.2
  have hjk : j ≤ k := by have := Finset.mem_range.mp hj'.1; omega
  rw [show t^2 + t*s = t*(s+t) by ring]
  let q := t*(s+t)
  change (s*q)^k * (q^(n-j) * s^(n+j-(k-j)) * _) =
    (s*q)^n * (q^(k-j) * (s^2)^j * _)
  rw [mul_pow s q k, mul_pow s q n, ← pow_mul]
  have eqs : k+(n+j-(k-j)) = n+2*j := by omega
  have eqq : k+(n-j) = n+(k-j) := by omega
  let a := MvPolynomial.C (σ := Fin 2) (c (k-j) j)
  calc
    _ = (s^k*s^(n+j-(k-j))) * (q^k*q^(n-j)) * a := regroup _ _ _ _ _
    _ = (s^n*s^(2*j)) * (q^n*q^(k-j)) * a := by
      simp only [← pow_add, eqs, eqq]
    _ = _ := (regroup _ _ _ _ _).symm

theorem solve : type_of% @OMA.S_mo_180636.main := by
  intro n k c
  let s : R := MvPolynomial.X 0
  let t : R := MvPolynomial.X 1
  change (bm n k c s t = bm n k c t s) ↔ (bj n k c s t = bj n k c t s)
  let D := s * (t * (s+t))
  have hsum : s+t ≠ 0 := by
    intro h
    have e := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i=0 then (1 : ZMod 2) else 0)) h
    norm_num [s,t] at e
  have hD : D ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero _) (mul_ne_zero (MvPolynomial.X_ne_zero _) hsum)
  have h₁ : D^k * bj n k c s t = D^n * bm n k c t s := bridge n k c s t
  have h₂ : D^k * bj n k c t s = D^n * bm n k c s t := by
    have h := bridge n k c t s
    rwa [show t*(s*(t+s)) = D by dsimp only [D]; ring] at h
  constructor
  · intro h
    apply mul_left_cancel₀ (pow_ne_zero k hD)
    rw [h₁,h₂,h]
  · intro h
    apply mul_left_cancel₀ (pow_ne_zero n hD)
    rw [← h₂,← h₁,h]

end SteenrodSymmetry

theorem OMA.solution : type_of% @OMA.S_mo_180636.main := SteenrodSymmetry.solve
