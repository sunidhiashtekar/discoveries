module

public import Class110Cardinality
public import Class110GapFormula

@[expose] public section

namespace Class110

/-- Exact enumeration of the original 101, 102, 110 avoidance class. -/
theorem left_count (n : ℕ) :
    avoiderCount leftBad (n + 1) = n.centralBinom := by
  let root : GapCursor := ⟨0, none, [1]⟩
  calc
    _ = walkCount leftEncoding.branches n root :=
      leftEncoding.count_initial n root gapPrefix_initial
    _ = pathCount n root.state := gapCursor_walkCount n root
    _ = n.centralBinom := initial_gap_count n

end Class110
