import OMAStatements.S_mo_253990

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253990.main) := by
  rintro ⟨C, hC, bound⟩
  have h := bound (C + 1)
  simp only [OMA.S_mo_253990.rhoPsi, OMA.S_mo_253990.L, OMA.S_mo_253990.rhoPhi,
    abs_of_pos (show 0 < C + 1 by linarith)] at h
  nlinarith
