import OMAStatements.S_mo_266783

open MvPolynomial OMA.S_mo_266783

/-- Two linear forms exchange under the transforms at (1,1) and (1,u²). -/
theorem OMA.solution : type_of% @OMA.S_mo_266783.main := by
  intro K _ _ _
  classical
  obtain ⟨u, hu⟩ := ((Set.finite_singleton (1 : K)).insert 0).exists_notMem
  have hu0 : u ≠ 0 := fun h => hu (Or.inl h)
  have hu1 : u ≠ 1 := fun h => hu (Or.inr h)
  have hs : u ^ 2 ≠ 1 := fun h => hu1 (CharTwo.sq_injective (by simpa using h : u ^ 2 = (1 : K) ^ 2))
  let p : Fin 2 → K := ![1, 1]
  let q : Fin 2 → K := ![1, u ^ 2]
  let f : MvPolynomial (Fin 2) K := C (u ^ 2) * X 0 + X 1
  let g : MvPolynomial (Fin 2) K := C u * (X 0 + X 1)
  have ef (z : Fin 2 → K) : eval z f = u ^ 2 * z 0 + z 1 := by simp [f]
  have eg (z : Fin 2 → K) : eval z g = u * (z 0 + z 1) := by simp [g]
  have fp : eval p f ≠ 0 := by simpa [ef, p, CharTwo.add_eq_zero] using hs
  have gp : eval p g = 0 := by simp [eg, p, CharTwo.add_self_eq_zero]
  refine ⟨p, q, f, g, ?_, ?_, ?_, ?_, ?_, ?_, gp, fp, ?_⟩
  · intro i
    fin_cases i <;> simp [p, q, hu0]
  · intro h
    exact hs (congrFun h 1).symm
  · intro h
    exact fp (h ▸ gp)
  · intro z
    simp only [ef, eg, p, Matrix.cons_val_zero, Matrix.cons_val_one,
      div_one, mul_one, CharTwo.sub_eq_add, CharTwo.add_sq, mul_pow]
    ring
  · intro z
    simp only [ef, eg, q, Matrix.cons_val_zero, Matrix.cons_val_one,
      div_one, CharTwo.sub_eq_add, CharTwo.add_sq, mul_pow]
    field_simp
    ring
  · simp [ef, q, CharTwo.add_self_eq_zero]
  · simpa [eg, q, hu0, CharTwo.add_eq_zero] using Ne.symm hs
