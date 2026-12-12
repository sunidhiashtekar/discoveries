import OMAStatements.S_mo_354948

/-!
A smooth test approaches the indicator of the region between the two
quadratic zeros of the time coefficient. Its spatial cutoff expands.
Both derivative pairings are bounded by a constant divided by the cutoff
scale, whereas the forcing pairs to the positive measure of its support.
-/

namespace DegenerateWave

open Set Filter
open scoped Topology


noncomputable def timeCut (R t : ℝ) : ℝ := Real.smoothTransition (R*t - 1) * Real.smoothTransition (R*(1-t) - 1)

noncomputable def spaceCut (R x : ℝ) : ℝ := Real.smoothTransition (2 - x/R) * Real.smoothTransition (2 + x/R)

noncomputable def test (R : ℝ) (z : ℝ × ℝ) : ℝ := timeCut R z.1 * spaceCut R z.2

theorem smooth_test (R : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (test R) := by
  unfold test timeCut spaceCut
  fun_prop

theorem transition_deriv_support {x : ℝ} (h : deriv Real.smoothTransition x ≠ 0) : 0 ≤ x ∧ x ≤ 1 := by
  constructor
  · by_contra! hl
    apply h
    have hh : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hl] with y hy using Real.smoothTransition.zero_of_nonpos hy.le
    rw [hh.deriv_eq, deriv_const]
  · by_contra! hh
    apply h
    have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [lt_mem_nhds hh] with y hy using Real.smoothTransition.one_of_one_le hy.le
    rw [he.deriv_eq, deriv_const]

theorem transition_deriv_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ C := by
  have hcont : Continuous (fun x => |deriv Real.smoothTransition x|) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv_one.abs
  have himage : IsCompact ((fun x => |deriv Real.smoothTransition x|) '' Icc 0 1) := isCompact_Icc.image hcont
  obtain ⟨C, hC⟩ := himage.bddAbove
  refine ⟨max 0 C, le_max_left .., fun x => ?_⟩
  by_cases h : deriv Real.smoothTransition x = 0
  · simp [h]
  · exact (hC ⟨x, transition_deriv_support h, rfl⟩).trans (le_max_right ..)

theorem time_deriv (R t : ℝ) : deriv (timeCut R) t =
    (deriv Real.smoothTransition (R*t-1) * R) * Real.smoothTransition (R*(1-t)-1) +
    Real.smoothTransition (R*t-1) * (deriv Real.smoothTransition (R*(1-t)-1) * (-R)) := by
  have hs : ∀ x : ℝ, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x := fun x =>
    ((Real.smoothTransition.contDiff (n := 1)).differentiable_one x).hasDerivAt
  have hl : HasDerivAt (fun x : ℝ => R*x-1) R t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul R).sub_const 1
  have hr : HasDerivAt (fun x : ℝ => R*(1-x)-1) (-R) t := by
    simpa only [id_eq, mul_neg, mul_one] using (((hasDerivAt_id t).const_sub 1).const_mul R).sub_const 1
  exact (((hs _).comp t hl).mul ((hs _).comp t hr)).deriv

theorem space_deriv (R x : ℝ) : deriv (spaceCut R) x =
    (deriv Real.smoothTransition (2-x/R) * (-(1/R))) * Real.smoothTransition (2+x/R) +
    Real.smoothTransition (2-x/R) * (deriv Real.smoothTransition (2+x/R) * (1/R)) := by
  have hs : ∀ x : ℝ, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x := fun x =>
    ((Real.smoothTransition.contDiff (n := 1)).differentiable_one x).hasDerivAt
  have hl : HasDerivAt (fun t : ℝ => 2-t/R) (-(1/R)) x :=
    ((hasDerivAt_id x).div_const R).const_sub 2
  have hr : HasDerivAt (fun t : ℝ => 2+t/R) (1/R) x :=
    ((hasDerivAt_id x).div_const R).const_add 2
  exact (((hs _).comp x hl).mul ((hs _).comp x hr)).deriv

theorem abs_shift (x : ℝ) : |Real.smoothTransition x| ≤ 1 := by
  rw [abs_of_nonneg (Real.smoothTransition.nonneg x)]
  exact Real.smoothTransition.le_one x

theorem abs_timeCut (R t : ℝ) : |timeCut R t| ≤ 1 := by
  rw [timeCut, abs_mul]
  exact mul_le_one₀ (abs_shift _) (abs_nonneg _) (abs_shift _)

theorem abs_spaceCut (R x : ℝ) : |spaceCut R x| ≤ 1 := by
  rw [spaceCut, abs_mul]
  exact mul_le_one₀ (abs_shift _) (abs_nonneg _) (abs_shift _)

theorem temporal_part (R : ℝ) (z : ℝ × ℝ) :
    fderiv ℝ (test R) z (1,0) = deriv (timeCut R) z.1 * spaceCut R z.2 := by
  have hl : DifferentiableAt ℝ (timeCut R) z.1 := by unfold timeCut; fun_prop
  have hr : DifferentiableAt ℝ (spaceCut R) z.2 := by unfold spaceCut; fun_prop
  have hf := hl.hasDerivAt.comp_hasFDerivAt z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have hg := hr.hasDerivAt.comp_hasFDerivAt z (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  change fderiv ℝ ((timeCut R ∘ Prod.fst) * (spaceCut R ∘ Prod.snd)) z (1,0) = _
  simpa [mul_comm] using
    congrArg (fun f : (ℝ × ℝ) →L[ℝ] ℝ => f (1,0)) (hf.mul hg).fderiv

theorem spatial_part (R : ℝ) (z : ℝ × ℝ) :
    fderiv ℝ (test R) z (0,1) = timeCut R z.1 * deriv (spaceCut R) z.2 := by
  have hl : DifferentiableAt ℝ (timeCut R) z.1 := by unfold timeCut; fun_prop
  have hr : DifferentiableAt ℝ (spaceCut R) z.2 := by unfold spaceCut; fun_prop
  have hf := hl.hasDerivAt.comp_hasFDerivAt z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have hg := hr.hasDerivAt.comp_hasFDerivAt z (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  change fderiv ℝ ((timeCut R ∘ Prod.fst) * (spaceCut R ∘ Prod.snd)) z (0,1) = _
  simpa [mul_comm] using
    congrArg (fun f : (ℝ × ℝ) →L[ℝ] ℝ => f (0,1)) (hf.mul hg).fderiv

theorem cutoff_plateau {R t x : ℝ} (hR : 8 ≤ R) (ht : t ∈ Ioo (1/4 : ℝ) (1/2))
    (hx : x ∈ Ioo (0 : ℝ) 1) : test R (t,x) = 1 := by
  have hRp : 0 < R := by linarith
  have ht₁ : 1 ≤ R*t-1 := by
    nlinarith [ht.1, mul_nonneg (sub_nonneg.mpr hR) (show 0 ≤ t by linarith [ht.1])]
  have ht₂ : 1 ≤ R*(1-t)-1 := by
    nlinarith [ht.2, mul_nonneg (sub_nonneg.mpr hR) (show 0 ≤ 1-t by linarith [ht.2])]
  have hx₁ : 1 ≤ 2-x/R := by
    have := (div_le_iff₀ hRp).mpr (show x ≤ 1 * R by linarith [hx.2])
    linarith
  have hx₂ : 1 ≤ 2+x/R := by linarith [div_nonneg hx.1.le hRp.le]
  simp [test, timeCut, spaceCut, Real.smoothTransition.one_of_one_le, ht₁, ht₂, hx₁, hx₂]

theorem support_test_subset {R : ℝ} (hR : 0 < R) :
    tsupport (test R) ⊆ Icc (1/R) (1-1/R) ×ˢ Icc (-2*R) (2*R) := by
  apply closure_minimal _ (isClosed_Icc.prod isClosed_Icc)
  intro z hz
  change test R z ≠ 0 at hz
  simp only [test, timeCut, spaceCut, mul_ne_zero_iff] at hz
  have hp {x : ℝ} (h : Real.smoothTransition x ≠ 0) : 0 < x :=
    lt_of_not_ge fun hx => h (Real.smoothTransition.zero_of_nonpos hx)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact (div_le_iff₀ hR).mpr (by linarith [hp hz.1.1, mul_comm R z.1])
  · have hh := (div_le_iff₀ hR).mpr (show 1 ≤ (1-z.1)*R by linarith [hp hz.1.2, mul_comm R (1-z.1)])
    linarith
  · have hh := (le_div_iff₀ hR).mp (show -2 ≤ z.2/R by linarith [hp hz.2.2])
    linarith
  · exact (div_le_iff₀ hR).mp (by linarith [hp hz.2.1])

theorem test_compact {R : ℝ} (hR : 0 < R) : HasCompactSupport (test R) :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure (support_test_subset hR)

theorem test_domain {R : ℝ} (hR : 0 < R) : tsupport (test R) ⊆ Ioo 0 2 ×ˢ univ := by
  intro z hz
  have h := support_test_subset hR hz
  have hh : 0 < 1/R := one_div_pos.mpr hR
  exact ⟨⟨hh.trans_le h.1.1, by linarith [h.1.2]⟩, trivial⟩

theorem time_deriv_norm {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (bound : ∀ x, |deriv Real.smoothTransition x| ≤ C) (t : ℝ) : |deriv (timeCut R) t| ≤ 2*R*C := by
  rw [time_deriv]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul, abs_neg, abs_of_pos hR]
  calc
    _ ≤ C*R*1 + 1*(C*R) := by gcongr <;> first | apply bound | apply abs_shift
    _ = _ := by ring

theorem space_deriv_norm {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (bound : ∀ x, |deriv Real.smoothTransition x| ≤ C) (x : ℝ) : |deriv (spaceCut R) x| ≤ 2*C/R := by
  rw [space_deriv]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hR)]
  calc
    _ ≤ C*(1/R)*1 + 1*(C*(1/R)) := by gcongr <;> first | apply bound | apply abs_shift
    _ = _ := by ring

theorem time_deriv_bounds {R t : ℝ} (hR : 0 < R) (hn : deriv (timeCut R) t ≠ 0) :
    0 < t ∧ t < 1 ∧ (t ≤ 2/R ∨ 1-t ≤ 2/R) := by
  rw [time_deriv] at hn
  have hleft : 0 < t := by
    by_contra! h
    have harg : R*t-1 < 0 := by linarith [mul_nonpos_of_nonneg_of_nonpos hR.le h]
    have hd : deriv Real.smoothTransition (R*t-1) = 0 := by
      by_contra hne
      exact harg.not_ge (transition_deriv_support hne).1
    exact hn (by simp [hd, Real.smoothTransition.zero_of_nonpos harg.le])
  have hright : t < 1 := by
    by_contra! h
    have harg : R*(1-t)-1 < 0 := by
      linarith [mul_nonpos_of_nonneg_of_nonpos hR.le (show 1-t ≤ 0 by linarith)]
    have hd : deriv Real.smoothTransition (R*(1-t)-1) = 0 := by
      by_contra hne
      exact harg.not_ge (transition_deriv_support hne).1
    exact hn (by simp [hd, Real.smoothTransition.zero_of_nonpos harg.le])
  refine ⟨hleft, hright, ?_⟩
  by_contra! hh
  have h1 : 1 < R*t-1 := by linarith [(div_lt_iff₀ hR).mp hh.1, mul_comm t R]
  have h2 : 1 < R*(1-t)-1 := by
    linarith [(div_lt_iff₀ hR).mp hh.2, mul_comm (1-t) R]
  have hzero {x : ℝ} (hx : 1 < x) : deriv Real.smoothTransition x = 0 := by
    by_contra hne
    exact hx.not_ge (transition_deriv_support hne).2
  exact hn (by simp [hzero h1, hzero h2])

noncomputable def weight (t : ℝ) : ℝ := if t = 1 then 1 else t^2*(t-1)^2

theorem weight_bound {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 2) : |weight t| ≤ 4 := by
  unfold weight
  split
  · norm_num
  · have hp : |t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
    have hq : |t-1| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [abs_mul, abs_pow, abs_pow]
    calc
      _ ≤ (2 : ℝ)^2 * 1^2 := by gcongr
      _ = 4 := by norm_num

theorem weighted_time {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (bound : ∀ x, |deriv Real.smoothTransition x| ≤ C) (t : ℝ) :
    |weight t * deriv (timeCut R) t| ≤ 8*C/R := by
  by_cases hn : deriv (timeCut R) t = 0
  · rw [hn, mul_zero, abs_zero]
    exact div_nonneg (mul_nonneg (by norm_num) hC) hR.le
  rcases time_deriv_bounds hR hn with ⟨ht, ht', hh⟩
  have hp : |t| ≤ 1 := by rw [abs_of_pos ht]; exact ht'.le
  have hq : |t-1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hweight : |weight t| ≤ (2/R)^2 := by
    rw [weight, if_neg ht'.ne, abs_mul, abs_pow, abs_pow]
    rcases hh with hh | hh
    · have ht1 : |t| ≤ 2/R := by rwa [abs_of_pos ht]
      calc
        _ ≤ (2/R)^2 * 1^2 := by gcongr
        _ = _ := by ring
    · have ht1 : |t-1| ≤ 2/R := by rw [abs_of_nonpos (sub_nonpos.mpr ht'.le)]; linarith
      calc
        _ ≤ 1^2 * (2/R)^2 := by gcongr
        _ = _ := by ring
  rw [abs_mul]
  calc
    _ ≤ (2/R)^2 * (2*R*C) := mul_le_mul hweight (time_deriv_norm hR hC bound t)
        (abs_nonneg _) (sq_nonneg _)
    _ = _ := by field_simp [hR.ne']; ring

end DegenerateWave

namespace OMA.S_mo_354948

open Set MeasureTheory

private noncomputable abbrev waveMeasure : Measure Plane := volume.restrict Domain

section CoefficientFacts



theorem measurableSet_domain : MeasurableSet Domain :=
  measurableSet_Ioo.prod MeasurableSet.univ

theorem coeff_pos (z : Plane) (hz : z ∈ Domain) : 0 < coeff z := by
  have hx : 0 < z.1 := hz.1.1
  unfold coeff
  apply mul_pos _ (Real.exp_pos _)
  split_ifs with heq
  · norm_num
  · exact mul_pos (sq_pos_of_pos hx) (sq_pos_of_ne_zero (sub_ne_zero.mpr heq))

theorem memLp_gaussian : MemLp (fun z : Plane => Real.exp (-(z.2 ^ 2))) 2 waveMeasure := by
  have hfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo 0 2)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  have hvol :
      waveMeasure = ((volume : Measure ℝ).restrict (Ioo 0 2)).prod volume := by
    rw [waveMeasure, Domain, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hgauss : Integrable (fun y : ℝ => Real.exp (-(y^2)) ^ 2) := by
    convert integrable_exp_neg_mul_sq (b := 2) (by norm_num) using 1
    ext y
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  rw [hvol]
  exact hgauss.comp_snd _

theorem coeff_memLp : MemLp coeff 2 waveMeasure := by
  have hm : Measurable coeff := by
    unfold coeff
    apply Measurable.mul
    · exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
        measurable_const (by fun_prop)
    · fun_prop
  refine (memLp_gaussian.const_mul 4).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_domain] with z hz
  rw [Real.norm_eq_abs, abs_of_pos (coeff_pos z hz)]
  unfold coeff
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  split_ifs
  · norm_num
  · have hx₀ : 0 < z.1 := hz.1.1
    have hx₂ : z.1 < 2 := hz.1.2
    have hxs : z.1 ^ 2 ≤ 4 := by nlinarith
    have hys : (z.1 - 1) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hx₀.le (sub_nonneg.mpr hx₂.le)]
    calc
      z.1 ^ 2 * (z.1 - 1) ^ 2 ≤ 4 * 1 :=
        mul_le_mul hxs hys (sq_nonneg _) (by norm_num)
      _ = 4 := by norm_num

private def forcingRect : Set Plane := Ioo (1/4 : ℝ) (1/2) ×ˢ Ioo (0 : ℝ) 1


theorem forcing_rectangle_subset : forcingRect ⊆ Domain := by
  intro z hz
  exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, mem_univ _⟩

private theorem measurableSet_forcing_rect : MeasurableSet forcingRect :=
  measurableSet_Ioo.prod measurableSet_Ioo

private theorem forcing_rectangle_measure : waveMeasure forcingRect = ENNReal.ofReal (1/4 : ℝ) := by
  rw [waveMeasure, Measure.restrict_apply measurableSet_forcing_rect,
    inter_eq_left.mpr forcing_rectangle_subset, Measure.volume_eq_prod]
  unfold forcingRect
  rw [Measure.prod_prod,
    Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  norm_num

theorem forcing_memLp : MemLp forcing 2 waveMeasure := by
  unfold forcing
  exact memLp_indicator_const 2 measurableSet_forcing_rect 1
    (Or.inr (forcing_rectangle_measure ▸ ENNReal.ofReal_ne_top))

theorem forcing_integrable : Integrable forcing waveMeasure := by
  apply memLp_one_iff_integrable.mp
  unfold forcing
  exact memLp_indicator_const 1 measurableSet_forcing_rect 1
    (Or.inr (forcing_rectangle_measure ▸ ENNReal.ofReal_ne_top))

theorem forcing_compactSupport : HasCompactSupport forcing := by
  refine HasCompactSupport.intro
    (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (1/4 : ℝ) (1/2) ×ˢ Icc (0 : ℝ) 1)) ?_
  intro z hz
  exact indicator_of_notMem (fun hr : z ∈ forcingRect =>
    hz ⟨Ioo_subset_Icc_self hr.1, Ioo_subset_Icc_self hr.2⟩) _

theorem forcing_integral_pos : 0 < ∫ z, forcing z ∂waveMeasure := by
  change (0 : ℝ) < ∫ z, forcingRect.indicator (1 : Plane → ℝ) z ∂waveMeasure
  rw [integral_indicator_one measurableSet_forcing_rect, measureReal_def,
    forcing_rectangle_measure, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

end CoefficientFacts

open DegenerateWave



private noncomputable def gaussian (z : Plane) : ℝ := Real.exp (-(z.2 ^ 2))


theorem pair_estimate {q u : Plane → ℝ} {K : ℝ}
    (hq : AEStronglyMeasurable q waveMeasure) (hu : AEStronglyMeasurable u waveMeasure)
    (hg : Integrable (fun z => gaussian z * |u z|) waveMeasure)
    (hbound : ∀ᵐ z ∂waveMeasure, |q z| ≤ K * gaussian z) :
    Integrable (fun z => q z * u z) waveMeasure ∧
      |∫ z, q z * u z ∂waveMeasure| ≤ K * ∫ z, gaussian z * |u z| ∂waveMeasure := by
  have hdom : Integrable (fun z => K * (gaussian z * |u z|)) waveMeasure := hg.const_mul K
  have hpoint : ∀ᵐ z ∂waveMeasure, ‖q z * u z‖ ≤ K * (gaussian z * |u z|) := by
    filter_upwards [hbound] with z hz
    rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  have hmul : Integrable (fun z => q z * u z) waveMeasure := hdom.mono' (hq.mul hu) hpoint
  refine ⟨hmul, ?_⟩
  calc
    |∫ z, q z * u z ∂waveMeasure| ≤ ∫ z, ‖q z * u z‖ ∂waveMeasure := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := waveMeasure) (fun z => q z * u z)
    _ ≤ ∫ z, K * (gaussian z * |u z|) ∂waveMeasure := integral_mono_ae hmul.norm hdom hpoint
    _ = K * ∫ z, gaussian z * |u z| ∂waveMeasure := integral_const_mul ..

theorem temporal_coeff_bound {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (bound : ∀ x, |deriv Real.smoothTransition x| ≤ C) (z : Plane) :
    |coeff z * fderiv ℝ (test R) z (1,0)| ≤ 8*C/R * gaussian z := by
  rw [temporal_part]
  change |(weight z.1 * gaussian z) * (deriv (timeCut R) z.1 * spaceCut R z.2)| ≤ _
  rw [show (weight z.1 * gaussian z) * (deriv (timeCut R) z.1 * spaceCut R z.2) =
    (weight z.1 * deriv (timeCut R) z.1) * spaceCut R z.2 * gaussian z by ring]
  rw [abs_mul, abs_mul, abs_of_pos (show 0 < gaussian z from Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  calc
    _ ≤ (8*C/R)*1 :=
      mul_le_mul (weighted_time hR hC bound z.1) (abs_spaceCut R z.2)
        (abs_nonneg _) (by positivity)
    _ = _ := mul_one _

theorem spatial_coeff_bound {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (bound : ∀ x, |deriv Real.smoothTransition x| ≤ C) {z : Plane} (hz : z ∈ Domain) :
    |coeff z * fderiv ℝ (test R) z (0,1)| ≤ 8*C/R * gaussian z := by
  rw [spatial_part]
  change |(weight z.1 * gaussian z) * (timeCut R z.1 * deriv (spaceCut R) z.2)| ≤ _
  rw [show (weight z.1 * gaussian z) * (timeCut R z.1 * deriv (spaceCut R) z.2) =
    (weight z.1 * timeCut R z.1) * deriv (spaceCut R) z.2 * gaussian z by ring]
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (show 0 < gaussian z from Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  calc
    _ ≤ 4*1*(2*C/R) := by
      gcongr
      · exact weight_bound hz.1
      · exact abs_timeCut R z.1
      · exact space_deriv_norm hR hC bound z.2
    _ = _ := by ring

theorem smooth_nonexistence :
    ¬ ∃ ut ux : Plane → ℝ,
      MemLp ut 2 waveMeasure ∧ MemLp ux 2 waveMeasure ∧
      ∀ φ : Plane → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
        tsupport φ ⊆ Domain →
        (∫ z, coeff z * (-ut z * (fderiv ℝ φ z) (1,0) +
                                     ux z * (fderiv ℝ φ z) (0,1)) + forcing z * φ z ∂waveMeasure) = 0 := by
  rintro ⟨ut,ux,ht,hx,hweak⟩
  obtain ⟨C,hC,hbound⟩ := transition_deriv_bound
  have hIt : Integrable (fun z => gaussian z * |ut z|) waveMeasure := by
    simpa only [gaussian, Pi.mul_def, Real.norm_eq_abs] using memLp_gaussian.integrable_mul ht.norm
  have hIx : Integrable (fun z => gaussian z * |ux z|) waveMeasure := by
    simpa only [gaussian, Pi.mul_def, Real.norm_eq_abs] using memLp_gaussian.integrable_mul hx.norm
  let I := (∫ z, gaussian z * |ut z| ∂waveMeasure) + ∫ z, gaussian z * |ux z| ∂waveMeasure
  have hI : 0 ≤ I := add_nonneg (integral_nonneg fun _ => by unfold gaussian; positivity)
    (integral_nonneg fun _ => by unfold gaussian; positivity)
  let F := ∫ z, forcing z ∂waveMeasure
  have hF : 0 < F := forcing_integral_pos
  let R := 8 + (8*C*I+1)/F
  have hR8 : 8 ≤ R := by
    exact le_add_of_nonneg_right (by positivity)
  have hR : 0 < R := by linarith
  let qt : Plane → ℝ := fun z => coeff z * fderiv ℝ (test R) z (1,0)
  let qx : Plane → ℝ := fun z => coeff z * fderiv ℝ (test R) z (0,1)
  have hdiff : ContDiff ℝ 1 (test R) := (smooth_test R).of_le (by norm_num)
  have hcont (v : Plane) : Continuous (fun z => fderiv ℝ (test R) z v) :=
    (hdiff.continuous_fderiv_apply (by decide)).comp (continuous_id.prodMk continuous_const)
  have hqt : AEStronglyMeasurable qt waveMeasure :=
    coeff_memLp.aestronglyMeasurable.mul (hcont (1,0)).aestronglyMeasurable
  have hqx : AEStronglyMeasurable qx waveMeasure :=
    coeff_memLp.aestronglyMeasurable.mul (hcont (0,1)).aestronglyMeasurable
  obtain ⟨hmt,hestt⟩ := pair_estimate hqt ht.aestronglyMeasurable hIt
    (ae_of_all _ (temporal_coeff_bound hR hC hbound))
  obtain ⟨hmx,hestx⟩ := pair_estimate hqx hx.aestronglyMeasurable hIx
    ((ae_restrict_mem measurableSet_domain).mono (fun _ => spatial_coeff_bound hR hC hbound))
  have hforce : ∀ z, forcing z * test R z = forcing z := by
    intro z
    unfold forcing
    by_cases hz : z ∈ Ioo (1/4 : ℝ) (1/2) ×ˢ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hz, cutoff_plateau hR8 hz.1 hz.2, mul_one]
    · rw [indicator_of_notMem hz, zero_mul]
  have hweak' := hweak (test R) (smooth_test R) (test_compact hR) (test_domain hR)
  have hs : (∫ z, -(qt z * ut z) + qx z * ux z + forcing z ∂waveMeasure) = 0 := by
    rw [← hweak']
    apply integral_congr_ae (ae_of_all _ fun z => ?_)
    rw [hforce z]
    dsimp [qt,qx]
    ring
  have hnt : Integrable (fun z => -(qt z * ut z)) waveMeasure := hmt.neg
  have hpair : Integrable (fun z => -(qt z * ut z) + qx z * ux z) waveMeasure := hnt.add hmx
  rw [integral_add hpair forcing_integrable, integral_add hnt hmx, integral_neg] at hs
  have hrepr : F = (∫ z, qt z * ut z ∂waveMeasure) - ∫ z, qx z * ux z ∂waveMeasure := by
    dsimp [F]
    linarith [hs]
  have hup : F ≤ (8*C/R)*I := by
    calc
      F = |F| := (abs_of_pos hF).symm
      _ ≤ |∫ z, qt z * ut z ∂waveMeasure| + |∫ z, qx z * ux z ∂waveMeasure| := by
        rw [hrepr]
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (∫ z, qt z * ut z ∂waveMeasure) (-∫ z, qx z * ux z ∂waveMeasure)
      _ ≤ (8*C/R)*I := by
        dsimp [I]
        rw [mul_add]
        exact add_le_add hestt hestx
  have hprod : F*R = 8*F + (8*C*I+1) := by
    dsimp [R]
    field_simp [hF.ne']
  have hcontra : F*R ≤ 8*C*I := by
    rw [div_mul_eq_mul_div] at hup
    exact (le_div_iff₀ hR).mp hup
  linarith

end OMA.S_mo_354948

open OMA.S_mo_354948 in
theorem OMA.solution : type_of% @OMA.S_mo_354948.main := by
  exact ⟨coeff_pos, coeff_memLp, forcing_memLp, forcing_compactSupport, smooth_nonexistence⟩
