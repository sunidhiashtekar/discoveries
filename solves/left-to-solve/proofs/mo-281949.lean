import OMAStatements.S_mo_281949
import Mathlib

-- Credit: @sunidhiashtekar
-- We use the fiber cones suggested in the original MathOverflow discussion.
-- A quotient map lifts each coefficient of a Rees polynomial in the correct
-- ideal power, so it induces a surjection of fiber rings.
open Polynomial OMA.S_mo_281949

namespace FiberComparison

variable {R S : Type*} [CommRing R] [CommRing S]

private noncomputable def reesMap (q : R →+* S) (I : Ideal R) :
    rees I →+* rees (I.map q) :=
  ((Polynomial.mapRingHom q).comp (rees I).subtype).codRestrict _ (by
    intro z n
    change (z.val.map q).coeff n ∈ I.map q ^ n
    rw [coeff_map, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem q (z.property n))

private theorem reesMap_surjective (q : R →+* S) (hq : Function.Surjective q) (I : Ideal R) :
    Function.Surjective (reesMap q I) := by
  classical
  intro z
  have lift (n : ℕ) : ∃ a : R, a ∈ I^n ∧ q a = z.val.coeff n := by
    apply (Ideal.mem_map_iff_of_surjective q hq).mp
    rw [Ideal.map_pow]
    exact z.property n
  choose a ha hq' using lift
  let P : R[X] := ∑ n ∈ z.val.support, monomial n (a n)
  have coeffP (n : ℕ) : P.coeff n = if n ∈ z.val.support then a n else 0 := by
    simp [P, coeff_monomial]
  refine ⟨⟨P, fun n => ?_⟩, ?_⟩
  · rw [coeffP]
    split
    · exact ha n
    · exact Ideal.zero_mem _
  · apply Subtype.ext
    apply Polynomial.ext
    intro n
    change (P.map q).coeff n = z.val.coeff n
    rw [coeff_map, coeffP]
    split
    · exact hq' n
    · rename_i hn
      simp [Polynomial.notMem_support_iff.mp hn]

private theorem fiberDim (q : R →+* S) (hq : Function.Surjective q) (I m : Ideal R) :
    ringKrullDim (Fiber (I.map q) (m.map q)) ≤ ringKrullDim (Fiber I m) := by
  let φ := reesMap q I
  have squares : φ.comp (constants I) = (constants (I.map q)).comp q := by
    ext x : 1
    apply Subtype.ext
    change (C x).map q = C (q x)
    exact map_C q
  let J := (m.map q).map (constants (I.map q))
  have leq : m.map (constants I) ≤ J.comap φ := by
    apply Ideal.map_le_iff_le_comap.mp
    change (m.map (constants I)).map φ ≤ (m.map q).map (constants (I.map q))
    rw [Ideal.map_map, Ideal.map_map, squares]
  exact ringKrullDim_le_of_surjective (Ideal.quotientMap J φ leq)
    (Ideal.quotientMap_surjective (reesMap_surjective q hq I))

end FiberComparison

theorem OMA.solution : type_of% @OMA.S_mo_281949.main := by
  intro R _ _ I x _
  exact FiberComparison.fiberDim (Ideal.Quotient.mk (Ideal.span {x}))
    Ideal.Quotient.mk_surjective I (IsLocalRing.maximalIdeal R)
