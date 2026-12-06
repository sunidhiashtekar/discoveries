module

public import Class110Left
public import Class110RightFormula

@[expose] public section

namespace Class110

/-- Conjecture 2(1) of Callan, Jelínek and Mansour. The original two
avoidance classes have equal size at every length. -/
theorem class110 : Conjecture := by
  classical
  intro n
  cases n with
  | zero =>
    let f : Avoider leftBad 0 → Avoider rightBad 0 :=
      fun e => ⟨e.val, fun i => Fin.elim0 i⟩
    exact ⟨f, fun a b _ => Subtype.ext (funext fun i => Fin.elim0 i),
      fun b => ⟨⟨b.val, fun i => Fin.elim0 i⟩, Subtype.ext rfl⟩⟩
  | succ n =>
    have ht : avoiderCount leftBad (n + 1) = avoiderCount rightBad (n + 1) :=
      (left_count n).trans (right_count n).symm
    let equiv := Fintype.equivOfCardEq (α := Avoider leftBad (n + 1))
      (β := Avoider rightBad (n + 1)) (by simpa only [avoiderCount] using ht)
    exact ⟨equiv, fun _ _ h => equiv.injective h, equiv.surjective⟩

end Class110
