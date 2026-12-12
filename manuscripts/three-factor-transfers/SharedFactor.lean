import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

namespace ConsecutiveProduct

/-- If two positive summands have product A(A+d), the Eisenstein norm
associated to their sum and A has two nontrivial positive factors. -/
theorem composite_norm (A d x y : ℕ) (hA : 0 < A) (hx : 0 < x) (hy : 0 < y)
    (eq : x*y = A*(A+d)) :
    ¬ ((A+x+y)^2 + d*(A+x+y) + d^2).Prime := by
  have dvd : A ∣ x*y := ⟨A+d, eq⟩
  obtain ⟨h,u,⟨v,hxv⟩,⟨j,hyj⟩,hAu⟩ := exists_dvd_and_dvd_of_dvd_mul dvd
  subst A x y
  have hhu : 0 < h ∧ 0 < u := ⟨Nat.pos_of_mul_pos_right hA, Nat.pos_of_mul_pos_left hA⟩
  have hv : 0 < v := Nat.pos_of_mul_pos_left hx
  have hj : 0 < j := Nat.pos_of_mul_pos_left hy
  have eq' : v*j = h*u+d := by
    apply Nat.eq_of_mul_eq_mul_left hA
    calc
      h*u*(v*j) = (h*v)*(u*j) := by ring
      _ = _ := eq
  have norm : (h*u+h*v+u*j)^2 + d*(h*u+h*v+u*j) + d^2 =
      (u^2+u*v+v^2)*(h^2+h*j+j^2) := by
    zify at eq' ⊢
    have hd : (d:ℤ) = v*j-h*u := by linarith
    rw [hd]
    ring
  rw [norm, Nat.prime_mul_iff]
  have h₁ : 1 ≤ u*v := Nat.mul_pos hhu.2 hv
  have h₂ : 1 ≤ h*j := Nat.mul_pos hhu.1 hj
  have h₃ : 0 < u^2 := pow_pos hhu.2 2
  have h₄ : 0 < h^2 := pow_pos hhu.1 2
  omega

/-- For odd total, a fixed middle factor forces all three remaining
variables to be even. Dividing by two gives the primitive norm. -/
theorem middle_odd (A x y : ℕ) (hA : 0 < A) (hx : 0 < x) (hy : 0 < y)
    (eq : x*y=A*(A+2)) (odd : (A+1+x+y)%2=1) :
    let m := (A+1+x+y)/2
    ¬ (m^2+m+1).Prime := by
  have parity := congrArg (fun t : ℕ => t%2) eq
  change (x*y)%2=(A*(A+2))%2 at parity
  rw [Nat.mul_mod, Nat.mul_mod A, Nat.add_mod A 2] at parity
  have mods : A%2=0 ∧ x%2=0 ∧ y%2=0 := by
    rcases Nat.mod_two_eq_zero_or_one A with h|h <;>
      rcases Nat.mod_two_eq_zero_or_one x with i|i <;>
      rcases Nat.mod_two_eq_zero_or_one y with j|j <;>
      simp [h,i,j] at parity ⊢ <;> omega
  obtain ⟨a,ha⟩ : ∃ a, A=2*a := ⟨A/2,by omega⟩
  obtain ⟨b,hb⟩ : ∃ b, x=2*b := ⟨x/2,by omega⟩
  obtain ⟨c,hc⟩ : ∃ c, y=2*c := ⟨y/2,by omega⟩
  subst A x y
  have small : b*c=a*(a+1) := by nlinarith only [eq]
  have hn := composite_norm a 1 b c (by omega) (by omega) (by omega) small
  have half : (2*a+1+2*b+2*c)/2=a+b+c := by omega
  dsimp only
  rw [half]
  simpa using hn

/-- Any representation sharing a consecutive factor forces one of the
three public quadratic tests to be composite. Permute summands to put
the shared one in the last position. -/
theorem shared_forces_composite (r x y z n : ℕ) (hr : 0<r) (hx : 0<x) (hy : 0<y)
    (sum : n=x+y+z) (eq : x*y*z=r*(r+1)*(r+2))
    (shared : z=r ∨ z=r+1 ∨ z=r+2) :
    ¬ (((n-2)^2+(n-2)+1).Prime ∧ ((n+1)^2+(n+1)+1).Prime ∧
      (if n%2=0 then n^2+3 else (n/2)^2+n/2+1).Prime) := by
  rintro ⟨lo,hi,mid⟩
  rcases shared with h|h|h <;> subst z
  · have xy : x*y=(r+1)*((r+1)+1) := by
      apply Nat.eq_of_mul_eq_mul_left hr
      calc
        r*(x*y) = x*y*r := by ring
        _ = _ := eq
        _ = _ := by ring
    have hn := composite_norm (r+1) 1 x y (by omega) hx hy xy
    apply hn
    simpa only [show r+1+x+y=n+1 by omega, one_mul, one_pow] using hi
  · have xy : x*y=r*(r+2) := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0<r+1)
      calc
        (r+1)*(x*y) = x*y*(r+1) := by ring
        _ = _ := eq
        _ = _ := by ring
    by_cases even : n%2=0
    · simp only [even,if_true] at mid
      have hn := composite_norm r 2 x y hr hx hy xy
      apply hn
      have ident : (r+x+y)^2+2*(r+x+y)+2^2=n^2+3 := by rw [sum]; ring
      rwa [ident]
    · simp only [even,if_false] at mid
      have hs : r+1+x+y=n := by omega
      have hn := middle_odd r x y hr hx hy xy (by rw [hs]; omega)
      dsimp only at hn
      rw [hs] at hn
      exact hn mid
  · have xy : x*y=r*(r+1) := by
      apply Nat.eq_of_mul_eq_mul_right (by omega : 0<r+2)
      exact eq
    have hn := composite_norm r 1 x y hr hx hy xy
    apply hn
    simpa only [show r+x+y=n-2 by omega, one_mul, one_pow] using lo

end ConsecutiveProduct

#print axioms ConsecutiveProduct.composite_norm
#print axioms ConsecutiveProduct.middle_odd
#print axioms ConsecutiveProduct.shared_forces_composite
