import NativeGeometry
import Hatcher.Sphere.AntipodalDegree


open CategoryTheory
open Hatcher.Sphere
namespace TangentialOddSpheres
noncomputable section

def axial (d : ℕ) : TopCat.sphere.{0} d ⟶ TopCat.sphere.{0} d :=
  (coordinateReflectionIso d (Fin.last d)).hom ≫ (antipodalIso d).hom

private theorem raw_axial (d : ℕ) (x : TopCat.sphere.{0} d) :
    sphereULiftHomeomorph d (axial d x) = reflect (sphereULiftHomeomorph d x) := by
  change sphereULiftHomeomorph d ((antipodalIso d).hom ((coordinateReflectionIso d (Fin.last d)).hom x)) = _
  rw [sphereULiftHomeomorph_antipodalIso_apply]
  apply Subtype.ext
  apply (split d).injective
  change split d _ = split d ((split d).symm _)
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply Prod.ext
  · apply PiLp.ext
    intro i
    change -((sphereULiftHomeomorph d ((coordinateReflectionIso d (Fin.last d)).hom x)).val i.castSucc) = _
    rw [sphereULiftHomeomorph_coordinateReflectionIso_apply,if_neg (Fin.castSucc_ne_last i)]
    rfl
  · change -((sphereULiftHomeomorph d ((coordinateReflectionIso d (Fin.last d)).hom x)).val (Fin.last d)) = _
    rw [sphereULiftHomeomorph_coordinateReflectionIso_apply,if_pos rfl,neg_neg]
    rfl

/-- Transfer a homotopy of the exact project sphere across the standard raw-sphere
homeomorphism. The endpoint is the composition of two maps with known degree. -/
def transportHomotopy (d : ℕ)
    (h : (ContinuousMap.id (OMA.S_mo_220619.Sphere d)).Homotopy (reflectionMap d)) :
    TopCat.Homotopy (𝟙 (TopCat.sphere.{0} d)) (axial d) where
  toFun p := (sphereULiftHomeomorph d).symm (h (p.1,sphereULiftHomeomorph d p.2))
  continuous_toFun := (sphereULiftHomeomorph d).symm.continuous.comp (h.continuous.comp
    (continuous_fst.prodMk ((sphereULiftHomeomorph d).continuous.comp continuous_snd)))
  map_zero_left x := by
    exact (congrArg (sphereULiftHomeomorph d).symm
      (h.map_zero_left (sphereULiftHomeomorph d x))).trans
      ((sphereULiftHomeomorph d).symm_apply_apply x)
  map_one_left x := by
    apply (sphereULiftHomeomorph d).injective
    exact ((sphereULiftHomeomorph d).apply_symm_apply _).trans
      ((h.map_one_left (sphereULiftHomeomorph d x)).trans (raw_axial d x).symm)

end
end TangentialOddSpheres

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
#print axioms TangentialOddSpheres.withSphereDegree
