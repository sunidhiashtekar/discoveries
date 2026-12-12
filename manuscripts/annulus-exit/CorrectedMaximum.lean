import Mathlib

namespace AnnulusExitTime

/-- Maximum of the radial profile from equation (4.3) of Hernández-Hernández
and Padilla-Longoria, for both radii arbitrary. -/
theorem corrected_supremum (δ T : ℝ) (hδ : 0 < δ) (hT : δ < T) :
    sSup ((fun z : ℝ => (1 / 3) * (T^2 + T*δ + δ^2 - δ*T*(δ+T)/z - z^2)) ''
      Set.Ioo δ T) =
    (T^2 + T*δ + δ^2)/3 - (δ*T*(δ+T)/2)^((2 : ℝ)/3) := by
  let A := δ*T*(δ+T)/2
  let c := A^((1 : ℝ)/3)
  have hTpos := hδ.trans hT
  have hA : 0 < A := by dsimp [A]; positivity
  have hc : 0 < c := Real.rpow_pos_of_pos hA _
  have cube : c^3 = A := by
    dsimp [c]
    rw [← Real.rpow_mul_natCast hA.le]
    norm_num
  have square : c^2 = A^((2 : ℝ)/3) := by
    dsimp [c]
    rw [← Real.rpow_mul_natCast hA.le]
    congr 1
    norm_num
  have gapL : δ^3 < A := by
    dsimp [A]
    nlinarith [mul_pos (mul_pos hδ (sub_pos.mpr hT)) (show 0<T+2*δ by linarith)]
  have gapR : A < T^3 := by
    dsimp [A]
    nlinarith [mul_pos (mul_pos hTpos (sub_pos.mpr hT)) (show 0<2*T+δ by linarith)]
  have inside : c ∈ Set.Ioo δ T := by
    constructor
    · by_contra! hn
      have := pow_le_pow_left₀ hc.le hn 3
      linarith
    · by_contra! hn
      have := pow_le_pow_left₀ hTpos.le hn 3
      linarith
  let f := fun z : ℝ => (1 / 3) * (T^2 + T*δ + δ^2 - δ*T*(δ+T)/z - z^2)
  have factor {z : ℝ} (hz : 0 < z) :
      3*z*((T^2 + T*δ + δ^2)/3 - c^2 - f z) = (z-c)^2*(z+2*c) := by
    dsimp [f]
    field_simp
    dsimp [A] at cube
    nlinarith [cube]
  have maxAt : IsGreatest (f '' Set.Ioo δ T) ((T^2 + T*δ + δ^2)/3 - c^2) := by
    constructor
    · refine ⟨c, inside, ?_⟩
      have h := factor hc
      simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul] at h
      rcases mul_eq_zero.mp h with h | h
      · nlinarith
      · linarith
    · rintro _ ⟨z, hz, rfl⟩
      have hpos := hδ.trans hz.1
      have hnn : 0 ≤ (z-c)^2*(z+2*c) := by positivity
      rw [← factor hpos] at hnn
      have hd := nonneg_of_mul_nonneg_right hnn (show 0 < 3*z by positivity)
      linarith
  exact square ▸ maxAt.csSup_eq

end AnnulusExitTime
