module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Class110

open PowerSeries

/-- Each stored number is the number of unused values after one seen value.
Gaps are stored from highest to lowest. -/
inductive GapState where
  | bounded : List ℕ → GapState
  | growing : List ℕ → ℕ → GapState
  deriving DecidableEq, Repr

def boundedMoves : List ℕ → List GapState
  | [] => []
  | g :: earlier => boundedMoves earlier ++ [.bounded [g]] ++
      (List.range g).map (fun j => .bounded ((g - (j + 1)) :: j :: earlier))

def moves : GapState → List GapState
  | .bounded gaps => boundedMoves gaps
  | .growing earlier g => boundedMoves earlier ++ [.growing [] (g + 1)] ++
      (List.range g).map (fun j => .growing (j :: earlier) (g - j))

/-- The list preserves multiplicity when choices lead to the same state. -/
def pathCount : ℕ → GapState → ℕ
  | 0, _ => 1
  | steps + 1, s => ((moves s).map (pathCount steps)).sum

theorem pathCount_bounded_succ (n g : ℕ) (earlier : List ℕ) :
    pathCount (n + 1) (.bounded (g :: earlier)) =
      pathCount (n + 1) (.bounded earlier) + pathCount n (.bounded [g]) +
      ((List.range g).map (fun j => pathCount n (.bounded ((g - (j + 1)) :: j :: earlier)))).sum := by
  simp [pathCount, moves, boundedMoves, List.map_map, Function.comp_def, add_assoc]

theorem pathCount_growing_succ (n g : ℕ) (earlier : List ℕ) :
    pathCount (n + 1) (.growing earlier g) =
      pathCount (n + 1) (.bounded earlier) + pathCount n (.growing [] (g + 1)) +
      ((List.range g).map (fun j => pathCount n (.growing (j :: earlier) (g - j)))).sum := by
  simp [pathCount, moves, List.map_map, Function.comp_def, add_assoc]

def paths (s : GapState) : PowerSeries ℚ := mk fun n => (pathCount n s : ℚ)

private theorem coeff_listSum {R : Type*} [Semiring R] (n : ℕ)
    (fs : List (PowerSeries R)) : coeff n fs.sum = (fs.map (coeff n)).sum := by
  induction fs with
  | nil => simp
  | cons f fs ih => simp [ih]

theorem paths_bounded_empty : paths (.bounded []) = 1 := by
  ext n
  cases n with
  | zero => simp [paths, pathCount]
  | succ n => simp [paths, pathCount, moves, boundedMoves]

theorem paths_bounded_cons (earlier : List ℕ) (g : ℕ) :
    paths (.bounded (g :: earlier)) = paths (.bounded earlier) + X *
      (paths (.bounded [g]) +
        ((List.range g).map (fun j => paths (.bounded ((g - (j + 1)) :: j :: earlier)))).sum) := by
  ext n
  cases n with
  | zero => simp [paths, pathCount, coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    simp [paths, coeff_succ_X_mul, coeff_listSum, List.map_map, Function.comp_def,
      pathCount_bounded_succ, Nat.cast_add, add_assoc]

theorem paths_growing (earlier : List ℕ) (g : ℕ) :
    paths (.growing earlier g) = paths (.bounded earlier) + X *
      (paths (.growing [] (g + 1)) +
        ((List.range g).map (fun j => paths (.growing (j :: earlier) (g - j)))).sum) := by
  ext n
  cases n with
  | zero => simp [paths, pathCount, coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    simp [paths, coeff_succ_X_mul, coeff_listSum, List.map_map, Function.comp_def,
      pathCount_growing_succ, Nat.cast_add, add_assoc]

theorem paths_unique (series : GapState → PowerSeries ℚ)
    (h : ∀ s, series s = 1 + X * ((moves s).map series).sum) (s : GapState) :
    series s = paths s := by
  suffices ∀ n s, coeff n (series s) = (pathCount n s : ℚ) by
    ext n
    simpa [paths] using this n s
  intro n
  induction n with
  | zero =>
    intro s
    rw [h s]
    simp [pathCount, coeff_zero_eq_constantCoeff_apply]
  | succ n ih =>
    intro s
    rw [h s]
    simp [coeff_succ_X_mul, coeff_listSum, List.map_map, Function.comp_def, ih, pathCount]

/-- For each width, an affine map appends one bounded gap. -/
noncomputable def boundedCandidate (a b : ℕ → PowerSeries ℚ) : List ℕ → PowerSeries ℚ
  | [] => 1
  | g :: earlier => a g * boundedCandidate a b earlier + b g

noncomputable def candidate (a b c d : ℕ → PowerSeries ℚ) : GapState → PowerSeries ℚ
  | .bounded gaps => boundedCandidate a b gaps
  | .growing earlier g => c g * boundedCandidate a b earlier + d g

theorem candidate_eq_paths (a b c d : ℕ → PowerSeries ℚ)
    (ha : ∀ g, a g = 1 + X *
      ((List.range g).map (fun j => a (g - (j + 1)) * a j)).sum)
    (hb : ∀ g, b g = X * (a g + b g +
      ((List.range g).map (fun j => a (g - (j + 1)) * b j + b (g - (j + 1)))).sum))
    (hc : ∀ g, c g = 1 + X *
      ((List.range g).map (fun j => c (g - j) * a j)).sum)
    (hd : ∀ g, d g = X * (c (g + 1) + d (g + 1) +
      ((List.range g).map (fun j => c (g - j) * b j + d (g - j))).sum))
    (s : GapState) : candidate a b c d s = paths s := by
  apply paths_unique
  simp only [List.sum_map_add] at hb hd
  have bounded (earlier : List ℕ) :
      boundedCandidate a b earlier = 1 + X * ((boundedMoves earlier).map (candidate a b c d)).sum := by
    induction earlier with
    | nil => simp [boundedCandidate, boundedMoves]
    | cons g earlier ih =>
      simp only [boundedCandidate, boundedMoves, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.map_map, Function.comp_def, candidate]
      simp only [mul_add, ← mul_assoc, List.sum_map_add, List.sum_map_mul_right]
      linear_combination boundedCandidate a b earlier * ha g + hb g + ih
  intro s'
  cases s' with
  | bounded gaps => exact bounded gaps
  | growing earlier g =>
    simp only [candidate, moves, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.map_map, Function.comp_def]
    simp only [boundedCandidate, mul_add, ← mul_assoc, List.sum_map_add, List.sum_map_mul_right]
    linear_combination boundedCandidate a b earlier * hc g + hd g + bounded earlier

/-- The zeroth coefficient in the gap variable records all nonempty words.
The leading factor X accounts for the compulsory first zero. -/
theorem initial_from_candidate (a b c d : ℕ → PowerSeries ℚ)
    (hd : ∀ g, d g = X * (c (g + 1) + d (g + 1) +
      ((List.range g).map (fun j => c (g - j) * b j + d (g - j))).sum))
    (hinit : candidate a b c d (.growing [] 1) = paths (.growing [] 1)) :
    d 0 = X * paths (.growing [] 1) := by
  rw [← hinit]
  simpa [candidate, boundedCandidate] using hd 0

/-- Gap widths after the first positive entry in the right-hand class
are measured by the number of legal positive continuation values. -/
def rightCount : ℕ → ℕ → Bool → ℕ
  | 0, _, _ => 1
  | n + 1, g, canUseZero =>
    ((List.range g).map (fun k => rightCount n (k + 2) canUseZero)).sum +
      if canUseZero then rightCount n g false else 0

theorem rightCount_insert_zero (n g : ℕ) :
    rightCount (n + 1) g true =
      rightCount (n + 1) g false + (n + 1) * rightCount n g false := by
  induction n generalizing g with
  | zero => simp [rightCount]
  | succ n ih =>
    change ((List.range g).map (fun k => rightCount (n + 1) (k + 2) true)).sum +
      rightCount (n + 1) g false =
      ((List.range g).map (fun k => rightCount (n + 1) (k + 2) false)).sum +
      (n + 2) * rightCount (n + 1) g false
    simp_rw [ih, List.sum_map_add, List.sum_map_mul_left]
    rw [show rightCount (n + 1) g false =
      ((List.range g).map (fun k => rightCount n (k + 2) false)).sum by simp [rightCount]]
    ring

end Class110
