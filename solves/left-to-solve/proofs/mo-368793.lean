import OMAStatements.S_mo_368793
import Mathlib

-- Credit: @sunidhiashtekar
-- The crossing example is given by the upstream statement. A putative
-- defining function is identically zero on each axis near the origin.
-- Its derivative must therefore vanish on two complementary subspaces.
open Filter Topology OMA.S_mo_368793

private theorem killsAxis {f : P → ℂ} {L : P →L[ℂ] ℂ}
    (hd : HasFDerivAt f L 0) (germ : ∀ᶠ p in 𝓝 (0 : P), crossing p ↔ f p = 0)
    (A : ℂ →L[ℂ] P) (axis : ∀ z, crossing (A z)) :
    L.comp A = 0 := by
  have atOrigin : HasFDerivAt f L (A 0) := by simpa using hd
  have hz : (fun z => f (A z)) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 := by
    have ht : Tendsto A (𝓝 (0 : ℂ)) (𝓝 (A 0)) := A.continuous.continuousAt
    rw [map_zero] at ht
    filter_upwards [ht.eventually germ] with z hz
    exact hz.mp (axis z)
  have composed := atOrigin.comp 0 A.hasFDerivAt
  exact composed.unique ((hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hz)

theorem OMA.solution : type_of% @OMA.S_mo_368793.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p u v hp
    change p.1 * p.2 ≠ 0 at hp
    have h₁ := left_ne_zero_of_mul hp
    have h₂ := right_ne_zero_of_mul hp
    unfold omega
    dsimp
    field_simp
  · intro u v
    exact analyticAt_const
  · intro p u
    unfold omega
    ring
  · intro p u h
    apply Prod.ext
    · simpa [omega] using h (0,1)
    · simpa [omega] using h (1,0)
  · rintro (disjoint | ⟨f,L,_,hd,nonzero,germ⟩)
    · exact disjoint.self_of_nhds (by simp [crossing])
    · apply nonzero
      let A := ContinuousLinearMap.inl ℂ ℂ ℂ
      let B := ContinuousLinearMap.inr ℂ ℂ ℂ
      have ha := killsAxis hd germ A (by simp [A,crossing])
      have hb := killsAxis hd germ B (by simp [B,crossing])
      apply ContinuousLinearMap.ext
      intro ⟨x,y⟩
      have hx := DFunLike.congr_fun ha x
      have hy := DFunLike.congr_fun hb y
      change L (x,0) = 0 at hx
      change L (0,y) = 0 at hy
      change L (x,y) = 0
      calc
        L (x,y) = L ((x,0) + (0,y)) := by simp
        _ = 0 := by rw [map_add,hx,hy,zero_add]
