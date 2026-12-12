import OMAReductions.R_mo_515444_R1
/-!
Use the normalized Touchard polynomial from the parent reduction. In
characteristic two its differential recurrence iterates by Frobenius.
When the matrix size is 2^j-1 for even j and j+1 prime, its reduction
has all irreducible factors of degree j+1. Every monic integral factor
therefore has degree divisible by j+1.
-/
open Polynomial Finset
namespace OMA.R_mo_515444_R1_H2_R1
private abbrev F := ZMod 2
private noncomputable def T : ℕ → F[X]
  | 0 => 1
  | n+1 => X * (T n + derivative (T n))
private theorem coeff_T (n k : ℕ) : (T n).coeff k = (Nat.stirlingSecond n k : F) := by
  induction n generalizing k with
  | zero => cases k <;> simp [T, Nat.stirlingSecond, coeff_one]
  | succ n ih =>
    cases k with
    | zero => simp [T, Nat.stirlingSecond_succ_zero]
    | succ k =>
      rw [T, coeff_X_mul, coeff_add, coeff_derivative, ih, ih, Nat.stirlingSecond_succ_succ]
      push_cast
      ring
private theorem dd (P : F[X]) : derivative (derivative P) = 0 := by
  ext k
  simp only [coeff_derivative, coeff_zero]
  have hp : (k : F) = 0 ∨ (k : F) = 1 := (show ∀ a : F, a = 0 ∨ a = 1 by decide) _
  rcases hp with h | h <;> push_cast <;> simp [h, show (1:F)+1 = 0 by decide]
private lemma double_shift (n : ℕ) : T (n+2) = T (n+1) + X^2 * T n := by
  simp only [T, derivative_mul, map_add, derivative_X, one_mul, dd, add_zero]
  linear_combination (X^2 * derivative (T n)) * (CharP.cast_eq_zero (F[X]) 2)
private noncomputable def A : ℕ → F[X]
  | 0 => 0
  | j+1 => X^2 + A j ^ 2
private theorem shift (j n : ℕ) : T (n + 2^j) = T (n+1) + A j * T n := by
  induction j generalizing n with
  | zero => simp [A]
  | succ j ih =>
    rw [show n+2^(j+1) = (n+2^j)+2^j by rw [pow_succ]; omega, ih,
      show n+2^j+1=(n+1)+2^j by omega, ih, ih, double_shift, A]
    linear_combination (A j * T (n+1)) * (CharP.cast_eq_zero (F[X]) 2)
private theorem powers (j : ℕ) : T (2^j) = X + A j := by
  simpa [T] using shift j 0
private theorem frobenius_difference (j : ℕ) :
    (T (2^j))^2 - T (2^j) = X^(2^(j+1)) - X := by
  induction j with
  | zero => simp [T]
  | succ j ih =>
    have stepEq : T (2^(j+1)) = X + (T (2^j))^2 := by
      rw [powers, powers, A, add_pow_char]
    rw [stepEq, add_pow_char, pow_succ (2:ℕ) (j+1), pow_mul]
    have hsq := congrArg (fun v : F[X] => v ^ 2) ih
    simp only [sub_pow_char] at hsq
    linear_combination hsq
private noncomputable def normalized (n : ℕ) : ℤ[X] :=
  ∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : ℤ) * X^k

private theorem shift_normalized (n : ℕ) :
    X * (normalized n).map (Int.castRingHom F) = T (n+1) := by
  ext k
  cases k with
  | zero => simp [coeff_T, Nat.stirlingSecond_succ_zero]
  | succ k =>
    rw [coeff_X_mul, coeff_map, coeff_T]
    by_cases hk : k < n+1
    · simp [normalized,coeff_X_pow,hk]
    · simp [normalized,coeff_X_pow,hk,Nat.stirlingSecond_eq_zero_of_lt (show n+1<k+1 by omega)]

private theorem at_one (j : ℕ) : (T (2^j)).eval 1 = 1 + (j : F) := by
  rw [powers]
  suffices h : (A j).eval 1 = (j : F) by simp [h]
  induction j with
  | zero => simp [A]
  | succ j ih =>
    simp only [A,eval_add,eval_pow,eval_X,one_pow,ih,Nat.cast_add,Nat.cast_one]
    rw [(show ∀ a : F, a^2 = a by decide)]; exact add_comm _ _

private theorem factor_degree (j : ℕ) (hp : (j+1).Prime) (hj : Even j)
    (f : F[X]) (hf : Irreducible f)
    (hd : f ∣ (normalized (2^j-1)).map (Int.castRingHom F)) : f.natDegree = j+1 := by
  have idx : 2^j-1+1=2^j := by have := Nat.two_pow_pos j; omega
  have eq := shift_normalized (2^j-1)
  rw [idx] at eq
  have hT : f ∣ T (2^j) := eq ▸ dvd_mul_of_dvd_right hd X
  have extdiv : f ∣ X^(2^(j+1))-X := by
    rw [← frobenius_difference]
    exact dvd_sub (hT.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) hT
  have deg : f.natDegree ∣ j+1 := by
    apply hf.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X
    simpa [Nat.card_eq_fintype_card,F] using extdiv
  rcases (Nat.dvd_prime hp).mp deg with lin | ok
  · obtain ⟨a,ha⟩ := exists_root_of_degree_eq_one (by rw [degree_eq_natDegree hf.ne_zero,lin]; rfl)
    have hz := ha.dvd hd
    rcases (show ∀ a : F, a=0 ∨ a=1 by decide) a with rfl | rfl
    · have := hz.eq_zero
      rw [← coeff_zero_eq_eval_zero, coeff_map] at this
      simp [normalized,coeff_X_pow,Nat.stirlingSecond_one_right] at this
    · have : (T (2^j)).eval 1 = 0 := (ha.dvd hT).eq_zero
      rw [at_one] at this
      obtain ⟨k,hk⟩ := hj
      simp [hk,CharTwo.add_self_eq_zero] at this
  · exact ok

private theorem divisor_degree (j : ℕ) (hp : (j+1).Prime) (hj : Even j) (g : ℤ[X]) (hm : g.Monic)
    (hd : g ∣ normalized (2^j-1)) : j+1 ∣ g.natDegree := by
  let φ := Int.castRingHom F
  rw [← hm.natDegree_map φ]
  have hdiv := Polynomial.map_dvd φ hd
  generalize g.map φ = b at hdiv ⊢
  induction b using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit u hu => simp [natDegree_eq_zero_of_isUnit hu]
  | mul a i ha hi ih =>
    rw [natDegree_mul hi.ne_zero ha, factor_degree j hp hj i hi ((dvd_mul_right i a).trans hdiv)]
    exact dvd_add (dvd_refl _) (ih ((dvd_mul_left a i).trans hdiv))


/-- At dyadic indices only the multiples of the prime j+1 remain. -/
def H1 : Prop := ∀ (j : ℕ) (g : ℤ[X]), (j+1).Prime → Even j → 4 ≤ 2^j-1 →
  g.Monic → 2 ≤ g.natDegree → 2*g.natDegree ≤ 2^j-1 → g.coeff 0 = 1 →
  j+1 ∣ g.natDegree → ¬ g ∣ normalized (2^j-1)

/-- The remaining matrix sizes in the parent factor-exclusion problem. -/
def H2 : Prop := ∀ (n : ℕ) (g : ℤ[X]), 4 ≤ n →
  (¬ ∃ j : ℕ, (j+1).Prime ∧ Even j ∧ n = 2^j-1) →
  g.Monic → 2 ≤ g.natDegree → 2*g.natDegree ≤ n → g.coeff 0 = 1 →
  ((n+1).Prime → Even g.natDegree) → ¬ g ∣ normalized n

theorem main : H1 → H2 → OMA.R_mo_515444_R1.H2 := by
  intro h1 h2 n g hn hm hdeg hhalf hc he hd
  by_cases dyadic : ∃ j : ℕ, (j+1).Prime ∧ Even j ∧ n = 2^j-1
  · obtain ⟨j,hp,hj,rfl⟩ := dyadic
    exact h1 j g hp hj hn hm hdeg hhalf hc (divisor_degree j hp hj g hm hd) hd
  · exact h2 n g hn dyadic hm hdeg hhalf hc he hd

end OMA.R_mo_515444_R1_H2_R1
