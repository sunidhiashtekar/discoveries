import OMAStatements.S_mo_385762

open OMA.S_mo_385762

theorem OMA.solution : type_of% @OMA.S_mo_385762.main := by
  classical
  intro X H _ _ _ feature _ R κ δ η hR hκ S hS Q hQ
  let B := {f : H // ‖f‖ ≤ R}
  have quantize (f : B) (s : S) :
      ∃ q : Q, |value feature f s - (q : ℝ)| ≤ η := by
    have h : |value feature f s| ≤ κ * R := calc
      _ ≤ ‖feature s‖ * ‖(f : H)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖feature s‖ * R := mul_le_mul_of_nonneg_left f.property (norm_nonneg _)
      _ ≤ κ * R := mul_le_mul_of_nonneg_right (hκ _) hR
    obtain ⟨q, hq, near⟩ := hQ _ h
    exact ⟨⟨q, hq⟩, near⟩
  let code (f : B) (s : S) : Q := (quantize f s).choose
  let C := Set.range code
  let rep (c : C) : B := c.property.choose
  have rep_code (c : C) : code (rep c) = c.val := c.property.choose_spec
  let centers := Finset.univ.image (fun c : C => (rep c : H))
  refine ⟨centers, ?_, ?_, ?_⟩
  · calc
      centers.card ≤ Fintype.card C := by simpa [centers] using
        (Finset.card_image_le (s := Finset.univ) (f := fun c : C => (rep c : H)))
      _ ≤ Fintype.card (S → Q) := Fintype.card_le_of_injective _ Subtype.val_injective
      _ = Q.card ^ S.card := by simp
  · intro g hg
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hg
    exact (rep c).property
  · intro f hf
    let b : B := ⟨f, hf⟩
    let c : C := ⟨code b, b, rfl⟩
    refine ⟨(rep c : H), Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩, ?_⟩
    intro x
    obtain ⟨s, hs, hdist⟩ := hS x
    let sample : S := ⟨s, hs⟩
    have variation (u : B) : |value feature u x - value feature u s| ≤ R * δ := calc
      _ = |inner ℝ (feature x - feature s) (u : H)| := by rw [inner_sub_left]; rfl
      _ ≤ ‖feature x - feature s‖ * ‖(u : H)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖feature x - feature s‖ * R := mul_le_mul_of_nonneg_left u.property (norm_nonneg _)
      _ ≤ R * δ := (mul_le_mul_of_nonneg_right hdist hR).trans_eq (mul_comm _ _)
    have h₁ : |value feature b s - (code b sample : ℝ)| ≤ η := (quantize b sample).choose_spec
    have h₂ : |value feature (rep c) s - (code b sample : ℝ)| ≤ η := by
      have eq : code (rep c) sample = code b sample := congrFun (rep_code c) sample
      rw [← eq]
      exact (quantize (rep c) sample).choose_spec
    change |value feature b x - value feature (rep c) x| ≤ _
    rcases abs_le.mp (variation b) with ⟨h₃, h₄⟩
    rcases abs_le.mp (variation (rep c)) with ⟨h₅, h₆⟩
    rcases abs_le.mp h₁ with ⟨h₇, h₈⟩
    rcases abs_le.mp h₂ with ⟨h₉, h₁₀⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
