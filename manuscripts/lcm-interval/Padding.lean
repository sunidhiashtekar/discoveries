import Mathlib

namespace FactorialLcmInterval

/-- Convert a short sum of divisors into an exact-length sum, raising the
total by the target length. The one correcting summand is the old length plus one. -/
theorem pad_divisors (M s : ℕ) (ds : List ℕ)
    (room : ds.length < s) (corrector : ds.length + 1 ∣ M)
    (good : ∀ x ∈ ds, 0 < x ∧ x ∣ M) :
    ∃ xs : List ℕ, xs.length = s ∧ xs.sum = s + ds.sum ∧
      ∀ x ∈ xs, 0 < x ∧ x ∣ M := by
  let rest := List.replicate (s - (ds.length + 1)) (1 : ℕ)
  refine ⟨ds ++ (ds.length + 1) :: rest, ?_, ?_, ?_⟩
  · simp [rest]
    omega
  · simp [rest]
    omega
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact good _ h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨by omega, corrector⟩
      · have hx : x = 1 := (List.mem_replicate.mp h).2
        simp [hx]

/-- Insert q copies of M to obtain the q-th consecutive interval. -/
theorem append_whole (M s q r : ℕ) (hM : 0 < M) (slots : q ≤ s)
    (body : List ℕ) (arity : body.length = s-q) (total : body.sum = (s-q)+r)
    (good : ∀ x ∈ body, 0 < x ∧ x ∣ M) :
    ∃ xs : List ℕ, xs.length = s ∧ xs.sum = s + q*(M-1) + r ∧
      (0 < q → M ∈ xs) ∧ ∀ x ∈ xs, 0 < x ∧ x ∣ M := by
  have hm : M = M-1+1 := by omega
  have prod : q*M = q*(M-1)+q := by
    conv_lhs => rw [hm]
    rw [Nat.mul_add, Nat.mul_one]
  refine ⟨List.replicate q M ++ body, ?_, ?_, ?_, ?_⟩
  · simp [arity]; omega
  · simp [List.sum_replicate, total, smul_eq_mul]
    omega
  · intro hq
    apply List.mem_append_left
    exact List.mem_replicate.mpr ⟨by omega, rfl⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain rfl := (List.mem_replicate.mp h).2
      exact ⟨hM, dvd_refl _⟩
    · exact good _ h

end FactorialLcmInterval

#print axioms FactorialLcmInterval.pad_divisors
#print axioms FactorialLcmInterval.append_whole
