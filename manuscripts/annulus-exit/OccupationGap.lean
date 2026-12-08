import Mathlib

namespace OccupationGap

/-- The power bounds in (3.4) and (3.5) cannot hold in the presence of a
strict gap between the occupation lower statistic and the exit upper statistic. -/
theorem incompatible {p m M lam occupation lifetime : ℝ}
    (hp : 1 < p) (hm : 0 < m) (horder : m ≤ M) (hlam : 0 < lam)
    (hgap : occupation < lifetime) (hupper : lifetime ≤ M ^ (1-p) / lam)
    (hlower : m ^ (1-p) / lam ≤ occupation) : False := by
  have h := Real.rpow_le_rpow_of_nonpos hm horder (sub_nonpos.mpr hp.le)
  exact (not_lt_of_ge (hupper.trans ((div_le_div_of_nonneg_right h hlam.le).trans hlower))) hgap

/-- Normalized maximum in terms of the ratio of the maximizing radius to
the arithmetic mean of the inner and outer radii. -/
noncomputable def shape (y : ℝ) : ℝ := 1/12 + (1+y)/(4*(1+y+y^2))

theorem normalize {R h y : ℝ} (hR : 0 < R) (hh : 0 < h) (hy : 0 < y)
    (hcube : y^3 = 1 - (h/R)^2) :
    (h^2/3 + R^2*(1-y^2))/(2*h)^2 = shape y := by
  have denom : 0 < 1+y+y^2 := by positivity
  have eq : h^2 = R^2*(1-y^3) := by
    field_simp at hcube
    nlinarith [hcube]
  unfold shape
  field_simp
  ring_nf at eq ⊢
  first | linear_combination eq | grind

theorem shape_decreases {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    shape v < shape u := by
  have hv : 0 < v := lt_of_le_of_lt hu huv
  have du : 0 < 4*(1+u+u^2) := by positivity
  have dv : 0 < 4*(1+v+v^2) := by positivity
  unfold shape
  rw [add_lt_add_iff_left]
  apply (div_lt_div_iff₀ dv du).mpr
  nlinarith [mul_pos (sub_pos.mpr huv) (show 0 < u+v+u*v by positivity)]

theorem sharp_bounds {y : ℝ} (hy : 0 < y) (h : y < 1) :
    1/4 < shape y ∧ shape y < 1/3 := by
  constructor
  · have h' := shape_decreases hy.le h
    norm_num [shape] at h' ⊢
    exact h'
  · have h' := shape_decreases (u := 0) (by norm_num) hy
    norm_num [shape] at h' ⊢
    exact h'

end OccupationGap
