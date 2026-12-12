import SphereCoordinates
import OMAStatements.S_mo_220619

open scoped unitInterval
open OMA.S_mo_220619
namespace TangentialOddSpheres
noncomputable section

private def antipode {X : Type*} [TopologicalSpace X] {d : ℕ} (f : C(X,Sphere d)) :
    C(X,Sphere d) :=
  ⟨fun x => -f x, continuous_neg.comp f.continuous⟩

/-- A pair of maps with no coincidence supplies a normalized straight-line homotopy.
The same standard normalization is used for fixed-point-free maps in Hatcher,
Algebraic Topology, p. 134. Here either endpoint may vary independently. -/
theorem disjoint_homotopic {X : Type*} [TopologicalSpace X] {d : ℕ}
    (g f : C(X,Sphere d)) (no : ∀ x, g x ≠ f x) : g.Homotopic (antipode f) := by
  let seg : unitInterval × X → Space (d+1) := fun p =>
    (1-(p.1 : ℝ)) • (g p.2).val - (p.1 : ℝ) • (f p.2).val
  have cont : Continuous seg :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp (g.continuous.comp continuous_snd))).sub
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp (f.continuous.comp continuous_snd)))
  have nz (p : unitInterval × X) : seg p ≠ 0 := by
    intro h
    have eq := sub_eq_zero.mp h
    change (1-(p.1 : ℝ)) • (g p.2).val = (p.1 : ℝ) • (f p.2).val at eq
    have coeff := congrArg norm eq
    rw [norm_smul,norm_smul,mem_sphere_zero_iff_norm.mp (g p.2).property,
      mem_sphere_zero_iff_norm.mp (f p.2).property,mul_one,mul_one,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr p.1.property.2),
      abs_of_nonneg p.1.property.1] at coeff
    rw [coeff] at eq
    apply no p.2
    exact Subtype.ext (smul_right_injective (Space (d+1)) (show (p.1 : ℝ) ≠ 0 by linarith) eq)
  refine ⟨{ toFun := fun p => ⟨NormedSpace.normalize (seg p),
              mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (nz p))⟩
            continuous_toFun := Continuous.subtype_mk
              ((cont.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (nz p))).smul cont) _
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro x
    apply Subtype.ext
    simpa [seg] using NormedSpace.normalize_eq_self_of_norm_eq_one
      (mem_sphere_zero_iff_norm.mp (g x).property)
  · intro x
    apply Subtype.ext
    simpa [seg,antipode] using NormedSpace.normalize_eq_self_of_norm_eq_one
      (show ‖-(f x).val‖=1 by rw [norm_neg,mem_sphere_zero_iff_norm.mp (f x).property])

def reflect {d : ℕ} (x : Sphere d) : Sphere d := by
  let q := split d x.val
  let y := (split d).symm (-q.1,q.2)
  refine ⟨y,mem_sphere_zero_iff_norm.mpr ?_⟩
  have sq := (split_norm_sq y).symm
  simp only [y,ContinuousLinearEquiv.apply_symm_apply,norm_neg] at sq
  have own := split_norm_sq x.val
  rw [mem_sphere_zero_iff_norm.mp x.property,one_pow] at own
  exact (sq_eq_sq₀ (norm_nonneg y) zero_le_one).mp (by rw [sq]; simpa [q] using own)

def reflectionMap (d : ℕ) : C(Sphere d,Sphere d) where
  toFun := reflect
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (split d).symm.continuous.comp
      (((continuous_fst.comp ((split d).continuous.comp continuous_subtype_val)).neg).prodMk
        (continuous_snd.comp ((split d).continuous.comp continuous_subtype_val)))

theorem meet_of_nonhomotopic {d : ℕ}
    (orient : ¬ (ContinuousMap.id (Sphere d)).Homotopic (reflectionMap d))
    {f : Sphere d → Sphere d} (hf : Continuous f) :
    ∃ x, f x=x ∨ f x=reflect x := by
  by_contra! h
  let F : C(Sphere d,Sphere d) := ⟨f,hf⟩
  exact orient ((disjoint_homotopic (ContinuousMap.id _) F (fun x => (h x).1.symm)).trans
    (disjoint_homotopic (reflectionMap d) F (fun x => (h x).2.symm)).symm)

end
end TangentialOddSpheres
