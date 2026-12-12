import DegreeTransport
import Hatcher.Sphere.AntipodalDegree

open CategoryTheory
open Hatcher.Sphere

namespace TangentialOddSpheres

/-- The external degree facts are due to Jack McCarthy's Hatcher formalization.
The embedding and the reduction to the two maps' degrees are proved locally. -/
theorem withSphereDegree : type_of% @OMA.S_mo_220619.main := by
  apply original_of_orientation
  intro n ⟨h⟩
  let d := 2*n+1
  have pos : 0 < d := by dsimp [d]; omega
  have obstruction := degree_eq_of_homotopy d pos (transportHomotopy d h)
  rw [degree_id,axial,degree_comp,degree_coordinateReflection_last,degree_antipodal] at obstruction
  have parity : Even (d+1) := ⟨n+1,by dsimp [d]; omega⟩
  rw [parity.neg_one_pow] at obstruction
  norm_num at obstruction

end TangentialOddSpheres
