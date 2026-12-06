module

public import Class110Counting
public import Class110FormalRecurrence
public import Class110Kernel

@[expose] public section

namespace Class110

open PowerSeries

/-- The abstract bounded/growing gap tree has a central binomial number
of paths of every length from the state after the initial zero. -/
theorem initial_gap_count (n : ℕ) :
    pathCount n (.growing [] 1) = n.centralBinom := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd⟩ := auxiliary_series_exist
  have h := coefficients_from_recurrences a b c d ha hb hc hd n
  have hinit := candidate_eq_paths a b c d ha hb hc hd (.growing [] 1)
  rw [initial_from_candidate a b c d hd hinit, coeff_succ_X_mul] at h
  simpa [paths] using h

end Class110
