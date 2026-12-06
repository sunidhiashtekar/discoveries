module

public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section

open PowerSeries

namespace Class110

private abbrev QSeries := PowerSeries ℚ

private def SameThrough {I : Type*} (n : ℕ) (a b : I → QSeries) : Prop :=
  ∀ i k, k < n → coeff k (a i) = coeff k (b i)

/-- An operator that advances coefficient agreement by one degree has a
fixed point. The resulting series is assembled one coefficient at a time. -/
private theorem fixedPoint {I : Type*} (F : (I → QSeries) → (I → QSeries))
    (guard : ∀ n a b, SameThrough n a b → SameThrough (n + 1) (F a) (F b)) :
    ∃ f, F f = f := by
  let it : ℕ → I → QSeries := fun n => (F^[n]) 0
  have it_succ (n : ℕ) : it (n + 1) = F (it n) := by simp [it, Function.iterate_succ_apply']
  have stable (n : ℕ) : SameThrough n (it n) (it (n + 1)) := by
    induction n with
    | zero => intro i k hk; omega
    | succ n ih =>
      have h := guard n _ _ ih
      rw [← it_succ n, ← it_succ (n + 1)] at h
      exact h
  let diag : I → QSeries := fun i => mk fun n => coeff n (it (n + 1) i)
  have agrees (n : ℕ) : SameThrough n (it n) diag := by
    induction n with
    | zero => intro i k hk; omega
    | succ n ih =>
      intro i k hk
      by_cases hkn : k < n
      · exact (stable n i k hkn).symm.trans (ih i k hkn)
      · have h : k = n := by omega
        subst k
        simp [diag]
  refine ⟨diag, funext fun i => ?_⟩
  ext k
  have h := guard k _ _ (agrees k) i k (by omega)
  rw [← it_succ k] at h
  simpa only [diag, coeff_mk] using h.symm

private def agrees (n : ℕ) (a b : QSeries) : Prop :=
  ∀ k, k < n → coeff k a = coeff k b

private theorem agrees_add {n : ℕ} {a b c d : QSeries} (hab : agrees n a b)
    (hcd : agrees n c d) : agrees n (a + c) (b + d) := by
  intro k hk
  simp [hab k hk, hcd k hk]

private theorem agrees_mul {n : ℕ} {a b c d : QSeries} (hab : agrees n a b)
    (hcd : agrees n c d) : agrees n (a * c) (b * d) := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have h : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
  rw [hab p.1 (by omega), hcd p.2 (by omega)]

private theorem agrees_listSum {n : ℕ} {I : Type*} {f g : I → QSeries}
    (xs : List I) (h : ∀ i, agrees n (f i) (g i)) :
    agrees n (xs.map f).sum (xs.map g).sum := by
  induction xs with
  | nil => exact fun _ _ => rfl
  | cons i xs ih => simpa only [List.map_cons, List.sum_cons] using agrees_add (h i) ih

private theorem agrees_X_mul {n : ℕ} {a b : QSeries} (hab : agrees n a b) :
    agrees (n + 1) (X * a) (X * b) := by
  intro k hk
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_succ_X_mul, coeff_succ_X_mul]
    exact hab k (by omega)

private inductive Component where
  | A | B | C | D

private noncomputable def update (f : Component × ℕ → QSeries) (i : Component × ℕ) : QSeries :=
  let (part, g) := i
  let a j := f (.A, j)
  let b j := f (.B, j)
  let c j := f (.C, j)
  let d j := f (.D, j)
  match part with
  | .A => 1 + X * ((List.range g).map (fun j => a (g - (j + 1)) * a j)).sum
  | .B => X * (a g + b g +
      ((List.range g).map (fun j => a (g - (j + 1)) * b j + b (g - (j + 1)))).sum)
  | .C => 1 + X * ((List.range g).map (fun j => c (g - j) * a j)).sum
  | .D => X * (c (g + 1) + d (g + 1) +
      ((List.range g).map (fun j => c (g - j) * b j + d (g - j))).sum)

/-- The four recurrence equations have a simultaneous solution in formal
series. In each index, the actual gap width is g+1. -/
theorem auxiliary_series_exist :
    ∃ a b c d : ℕ → PowerSeries ℚ,
      (∀ g, a g = 1 + X * ((List.range g).map (fun j => a (g - (j + 1)) * a j)).sum) ∧
      (∀ g, b g = X * (a g + b g +
        ((List.range g).map (fun j => a (g - (j + 1)) * b j + b (g - (j + 1)))).sum)) ∧
      (∀ g, c g = 1 + X * ((List.range g).map (fun j => c (g - j) * a j)).sum) ∧
      (∀ g, d g = X * (c (g + 1) + d (g + 1) +
        ((List.range g).map (fun j => c (g - j) * b j + d (g - j))).sum)) := by
  have guard (n : ℕ) (f f' : Component × ℕ → QSeries) (h : SameThrough n f f') :
      SameThrough (n + 1) (update f) (update f') := by
    rintro ⟨i, g⟩
    cases i with
    | A =>
      exact agrees_add (fun _ _ => rfl) (agrees_X_mul
        (agrees_listSum _ fun j => agrees_mul (h (.A, _)) (h (.A, _))))
    | B =>
      exact agrees_X_mul (agrees_add (agrees_add (h (.A, g)) (h (.B, g)))
        (agrees_listSum _ fun j => agrees_add (agrees_mul (h (.A, _)) (h (.B, _))) (h (.B, _))))
    | C =>
      exact agrees_add (fun _ _ => rfl) (agrees_X_mul
        (agrees_listSum _ fun j => agrees_mul (h (.C, _)) (h (.A, _))))
    | D =>
      exact agrees_X_mul (agrees_add (agrees_add (h (.C, g + 1)) (h (.D, g + 1)))
        (agrees_listSum _ fun j => agrees_add (agrees_mul (h (.C, _)) (h (.B, _))) (h (.D, _))))
  obtain ⟨f, hf⟩ := fixedPoint update guard
  refine ⟨(fun g => f (.A, g)), (fun g => f (.B, g)),
    (fun g => f (.C, g)), (fun g => f (.D, g)), ?_, ?_, ?_, ?_⟩
  · intro g; exact (congrFun hf (.A, g)).symm
  · intro g; exact (congrFun hf (.B, g)).symm
  · intro g; exact (congrFun hf (.C, g)).symm
  · intro g; exact (congrFun hf (.D, g)).symm

end Class110
