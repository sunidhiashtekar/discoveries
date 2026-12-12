import OMAStatements.S_mo_86970

open MeasureTheory OMA.S_mo_86970

/-- Projection onto the first coordinate cannot distinguish point masses
that differ only in the second coordinate, at any order or parameter. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86970.main) := by
  intro reconstruct
  let a : positiveOrthant 2 := ⟨![1, 1], by intro i; fin_cases i <;> norm_num⟩
  let b : positiveOrthant 2 := ⟨![1, 2], by intro i; fin_cases i <;> norm_num⟩
  have convexity : Convex ℝ (positiveOrthant 2) := by
    intro x hx y hy s t hs ht hst i
    exact (convex_Ioi (𝕜 := ℝ) (0 : ℝ)) (hx i) (hy i) hs ht hst
  have same := reconstruct 2 (by decide) (fun x => x 0) (fun x hx => hx 0)
    (fun _ _ _ _ => rfl) ((LinearMap.proj 0).concaveOn convexity)
    (contDiff_apply ℝ ℝ (0 : Fin 2)).contDiffOn (Measure.dirac a) (Measure.dirac b)
    (by intro k p; simp [moment, a, b])
  have points := dirac_eq_dirac_iff.mp same
  have second := congrArg (fun x : positiveOrthant 2 => x.val 1) points
  norm_num [a, b] at second
