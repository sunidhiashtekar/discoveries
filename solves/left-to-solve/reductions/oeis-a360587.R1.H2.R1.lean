import OMAReductions.R_oeis_a360587_R1

/-!
For a fixed product length n, split the starting positions into decimal decades.
Delete the last e*(n-1) digits of each product on the e-th decade. The resulting
prefix uniquely determines the start inside that decade. Only prefixes omitting
the digit 2 can possibly require an inspection of the discarded suffix.
-/
namespace OMA.R_oeis_a360587_R1_H2_R1

def H1 : Prop :=
  ∀ n e k : ℕ, 0 < n → 10^e ≤ k →
    let F := fun j : ℕ => ∏ i ∈ Finset.range n, (j+i)
    let D := 10^(e*(n-1))
    let q := F k / D
    sInf {j : ℕ | 10^e ≤ j ∧ q*D ≤ F j} = k ∧
      (2 ∈ Nat.digits 10 q → 2 ∈ Nat.digits 10 (F k))

def H2 : Prop :=
  ∀ n e q : ℕ, (n = 31 ∨ 33 ≤ n) → 2 ∉ Nat.digits 10 q →
    let F := fun j : ℕ => ∏ i ∈ Finset.range n, (j+i)
    let D := 10^(e*(n-1))
    let k := sInf {j : ℕ | 10^e ≤ j ∧ q*D ≤ F j}
    k < 10^(e+1) → (n = 31 → 40 < k) → F k / D = q →
      2 ∈ Nat.digits 10 (F k)

theorem main : H1 → H2 → OMA.R_oeis_a360587_R1.H2 := by
  intro h1 h2
  have cover (n k : ℕ) (hn : n = 31 ∨ 33 ≤ n) (hk : 0 < k)
      (hk31 : n = 31 → 40 < k) :
      2 ∈ Nat.digits 10 (∏ i ∈ Finset.range n, (k+i)) := by
    let e := Nat.log 10 k
    let q := (∏ i ∈ Finset.range n, (k+i)) / 10^(e*(n-1))
    have hp := h1 n e k (by omega) (Nat.pow_log_le_self 10 hk.ne')
    dsimp only at hp
    by_cases hq : 2 ∈ Nat.digits 10 q
    · exact hp.2 hq
    · have h := h2 n e q hn hq
      dsimp only at h
      change sInf {j : ℕ | 10^e ≤ j ∧ q * 10^(e*(n-1)) ≤ ∏ i ∈ Finset.range n, (j+i)} = k ∧ _ at hp
      rw [hp.1] at h
      exact h (Nat.lt_pow_succ_log_self (by decide) _) hk31 rfl
  exact ⟨fun k h => cover 33 k (by omega) h (by omega),
    fun k h => cover 34 k (by omega) h (by omega),
    fun k h hlarge => cover 31 k (by omega) h (by omega),
    fun n h k hk => cover n k (by omega) hk (by omega)⟩

end OMA.R_oeis_a360587_R1_H2_R1
