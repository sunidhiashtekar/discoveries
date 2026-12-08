import ReflectionEmbedding
import CoincidenceHomotopy

namespace TangentialOddSpheres
open OMA.S_mo_220619
noncomputable section

/-- This is the only topological input still needed by the checked construction.
Axial reflection on an odd sphere has degree -1 and the identity has degree 1. -/
def orientationObstruction : Prop := ∀ n : ℕ,
  ¬ (ContinuousMap.id (Sphere (2*n+1))).Homotopic (reflectionMap (2*n+1))

theorem original_of_orientation (h : orientationObstruction) :
    type_of% @OMA.S_mo_220619.main := by
  apply OMA.R_mo_220619_R1.main _ reflection_embedding
  intro n f hf
  obtain ⟨x,hx | hx⟩ := meet_of_nonhomotopic (h n) hf
  · exact ⟨x,Or.inl hx⟩
  · refine ⟨x,Or.inr ?_⟩
    have coords : split (2*n+1) (f x).val = (-(split (2*n+1) x.val).1,(split (2*n+1) x.val).2) := by
      rw [hx]
      exact (split (2*n+1)).apply_symm_apply _
    exact ⟨congrArg Prod.snd coords,fun i => congrArg (fun p : Space (2*n+1) × ℝ => p.1 i) coords⟩

end
end TangentialOddSpheres
