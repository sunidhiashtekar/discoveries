module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Central

@[expose] public section

/-!
Class 110 of Conjecture 2 in Callan, Jelínek, and Mansour,
Inversion Sequences Avoiding a Triple of Patterns of 3 Letters,
https://doi.org/10.37236/11603.

Indices start at zero. A pattern is forbidden on every triple of strictly
increasing indices. The two equalities count each original avoidance
class separately, and the equivalence also includes the empty sequence.
-/
namespace Class110

def leftBad (a b c : Nat) : Prop :=
  (b < a ∧ a = c) ∨ (b < a ∧ a < c) ∨ (a = b ∧ c < a)

def rightBad (a b c : Nat) : Prop :=
  (a < c ∧ c < b) ∨ (b = c ∧ b < a) ∨ (a = c ∧ b < a)

abbrev InversionSequence (n : Nat) := (i : Fin n) → Fin (i.val + 1)

def Avoiding (bad : Nat → Nat → Nat → Prop) {n : Nat}
    (e : InversionSequence n) : Prop :=
  ∀ i j k, i < j → j < k → ¬ bad (e i).val (e j).val (e k).val

def Conjecture : Prop :=
  ∀ n, ∃ f : {e : InversionSequence n // Avoiding leftBad e} →
    {e : InversionSequence n // Avoiding rightBad e},
    (∀ x y, f x = f y → x = y) ∧ (∀ z, ∃ x, f x = z)

abbrev Avoider (bad : ℕ → ℕ → ℕ → Prop) (n : ℕ) :=
  {e : InversionSequence n // Avoiding bad e}

noncomputable def avoiderCount (bad : ℕ → ℕ → ℕ → Prop) (n : ℕ) : ℕ := by
  classical
  exact Fintype.card (Avoider bad n)

theorem class110 : Conjecture := by sorry

theorem left_count (n : ℕ) : avoiderCount leftBad (n + 1) = n.centralBinom := by sorry

theorem right_count (n : ℕ) : avoiderCount rightBad (n + 1) = n.centralBinom := by sorry

end Class110
