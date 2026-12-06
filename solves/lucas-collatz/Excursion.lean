import OMAStatements.S_oeis_a399308

/-! An explicit long excursion for the Lucas–Collatz map on multiples of five.
The certificate checks original Lucas representations at every step. -/

namespace LucasExcursion
open OMA.S_oeis_a399308

private def lucasPair : ℕ → ℕ × ℕ
  | 0 => (2, 1)
  | n + 1 => let p := lucasPair n; (p.2, p.1 + p.2)

private theorem lucasPair_eq (n : ℕ) :
    lucasPair n = (lucas n, lucas (n + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [lucasPair, ih, lucas, Nat.add_comm]

private def value (i : ℕ) : ℕ := (lucasPair i).1

private theorem value_eq (i : ℕ) : value i = lucas i := by simp [value, lucasPair_eq]

/-- Greedy candidate using enough digits for this particular certificate.
Each returned set is also checked directly against the defining constraints. -/
private def digits (n : ℕ) : Finset ℕ :=
  (((List.range 90).reverse.filter (2 ≤ ·)) ++ [0, 1]).foldl
    (fun pair : ℕ × Finset ℕ => fun i =>
      let (rest, used) := pair
      if value i ≤ rest && decide (i ≠ 0 ∨ 2 ∉ used) then
        (rest - value i, insert i used)
      else (rest, used))
    (n, (∅ : Finset ℕ)) |>.2

private def valid (n : ℕ) (s : Finset ℕ) : Prop :=
  (∀ i ∈ s, i + 1 ∉ s) ∧ ¬ (0 ∈ s ∧ 2 ∈ s) ∧ ∑ i ∈ s, value i = n

private instance (n : ℕ) (s : Finset ℕ) : Decidable (valid n s) := by
  unfold valid
  infer_instance

private instance (s : Finset ℕ) : Decidable (EndsInRemovableZero s) := by
  unfold EndsInRemovableZero
  infer_instance

private def successor (n : ℕ) (s : Finset ℕ) : ℕ :=
  if EndsInRemovableZero s then ∑ i ∈ s, value (i - 1) else 2 * n

private theorem stepOfValid {n : ℕ} {s : Finset ℕ} (h : valid n s) :
    Step n (successor n s) := by
  have hr : IsMinimalLucasRep s n := by
    simpa only [valid, IsMinimalLucasRep, value_eq] using h
  refine ⟨s, hr, ?_⟩
  by_cases hz : EndsInRemovableZero s
  · left
    simp [successor, hz, value_eq]
  · right
    simp [successor, hz]

private def replay : ℕ → ℕ → Option ℕ
  | 0, n => some n
  | k + 1, n =>
    let s := digits n
    if valid n s then replay k (successor n s) else none

private theorem replay_sound {fuel start finish : ℕ}
    (h : replay fuel start = some finish) : Relation.ReflTransGen Step start finish := by
  induction fuel generalizing start with
  | zero =>
    change some start = some finish at h
    obtain rfl := Option.some.inj h
    exact .refl
  | succ fuel ih =>
    simp only [replay] at h
    split at h
    · rename_i hv
      exact (Relation.ReflTransGen.single (stepOfValid hv)).trans (ih h)
    · cases h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem reaches_high : Relation.ReflTransGen Step 13838815 2034704335577806130 :=
  replay_sound (fuel := 154) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem then_reaches_seventy : Relation.ReflTransGen Step 2034704335577806130 70 :=
  replay_sound (fuel := 684) (by decide +kernel)

#print axioms reaches_high
#print axioms then_reaches_seventy

end LucasExcursion
