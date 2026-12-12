module

public import Mathlib

@[expose] public section

namespace AffineSylow

/-- A finite group of order 2880 whose largest irreducible complex degree
is 45 and which has no normal abelian Sylow 2-subgroup. -/
theorem witness :
    ∃ (H : Type) (_grp : Group H) (_fin : Fintype H),
    Fintype.card H = 2880 ∧
    (∃ V : FDRep ℂ H, CategoryTheory.Simple V ∧ Module.finrank ℂ V = 45) ∧
    (∀ V : FDRep ℂ H, CategoryTheory.Simple V → Module.finrank ℂ V ≤ 45) ∧
    ¬ ∃ P : Sylow 2 H, (P : Subgroup H).Normal ∧
      ∀ x ∈ (P : Subgroup H), ∀ y ∈ (P : Subgroup H), x * y = y * x := by
  sorry

/-- Negation of the proposed implication in MathOverflow 304012. -/
theorem disproof :
    ¬ (∀ (H : Type) [Group H] [Fintype H] (a n : ℕ), 0 < a → Odd n →
    Fintype.card H = 2 ^ a * n →
    (∃ V : FDRep ℂ H, CategoryTheory.Simple V ∧ Module.finrank ℂ V = n) →
    (∀ V : FDRep ℂ H, CategoryTheory.Simple V → Module.finrank ℂ V ≤ n) →
    Fintype.card H < 2 * n ^ 2 →
    ∃ P : Sylow 2 H, (P : Subgroup H).Normal ∧
      ∀ x ∈ (P : Subgroup H), ∀ y ∈ (P : Subgroup H), x * y = y * x) := by
  sorry

end AffineSylow
