import OMAStatements.S_mo_220619

/-!
The axial reflection fixes the last coordinate and reverses all the others.
In odd dimension it has degree minus one. A candidate smooth embedding is
(v + χ(s)j, a(s)v, b(s)v) on the unit sphere of pairs (v,s). The two tagged
blocks have disjoint supports, separated by a positive-height collar.
The following estimates control injectivity and immersion on that collar.
-/
namespace OMA.R_mo_220619_R1
open OMA.S_mo_220619

theorem collar_radius_gap {s t r q L : ℝ} (hs : L ≤ s) (hst : s < t)
    (hr : 0 ≤ r) (hq : 0 ≤ q) (hr1 : r ≤ 1) (hq1 : q ≤ 1) (hL : 0 < L)
    (u : r^2+s^2=1) (v : q^2+t^2=1) : L*(t-s) ≤ r-q := by
  have inc : 0 < (t-s)*(t+s) := mul_pos (by linarith) (by linarith)
  have positive : 0 < (r-q)*(r+q) := by nlinarith only [u,v,inc]
  have gap : 0 ≤ r-q := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h.le (add_nonneg hr hq)
    linarith
  have p := mul_nonneg (show 0 ≤ t-s by linarith) (show 0 ≤ t+s-2*L by linarith)
  have b := mul_nonneg gap (show 0 ≤ 2-(r+q) by linarith)
  nlinarith only [u,v,p,b]

theorem collar_disjoint {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x y j : V} {a b : ℝ} (unit : ‖j‖ = 1)
    (gap : |b-a| < ‖x‖-‖y‖) : x+a • j ≠ y+b • j := by
  intro eq
  have same : x-y = (b-a) • j := by
    rw [sub_smul]
    calc
      x-y = (x+a • j) - y - a • j := by abel
      _ = _ := by rw [eq]; abel
  have bound := norm_sub_norm_le x y
  rw [same, norm_smul, unit, mul_one, Real.norm_eq_abs] at bound
  linarith

theorem collar_kernel {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v w j : V} {s t slope : ℝ}
    (tangent : inner ℝ v w + s*t = 0)
    (small : |slope * inner ℝ v j| < s) (zero : w+(slope*t) • j = 0) :
    w = 0 ∧ t = 0 := by
  have hw := eq_neg_of_add_eq_zero_left zero
  rw [hw, inner_neg_right, inner_smul_right] at tangent
  have factor : (s-slope*inner ℝ v j)*t = 0 := by nlinarith only [tangent]
  have nz : 0 < s-slope*inner ℝ v j := by linarith [le_abs_self (slope*inner ℝ v j)]
  have ht := (mul_eq_zero.mp factor).resolve_left nz.ne'
  simp [ht] at hw
  exact ⟨hw,ht⟩

/-- Every self-map meets the identity or its axial reflection. -/
def H1 : Prop := ∀ (n : ℕ) (f : Sphere (2*n+1) → Sphere (2*n+1)), Continuous f →
  ∃ x, f x = x ∨
    ((f x).val (Fin.last (2*n+1)) = x.val (Fin.last (2*n+1)) ∧
     ∀ i : Fin (2*n+1), (f x).val i.castSucc = -(x.val i.castSucc))

/-- A smooth embedding with the reflection symmetry of its tangent directions. -/
def H2 : Prop := ∀ n : ℕ, ∃ N : ℕ, ∃ e : Sphere (2*n+1) → EuclideanSpace ℝ (Fin N),
  SmoothEmbedding e ∧ ∀ x y : Sphere (2*n+1),
    y.val (Fin.last (2*n+1)) = x.val (Fin.last (2*n+1)) →
    (∀ i : Fin (2*n+1), y.val i.castSucc = -(x.val i.castSucc)) →
    tangentDirection e x = tangentDirection e y

theorem main : H1 → H2 → type_of% @OMA.S_mo_220619.main := by
  intro coincide construct n
  obtain ⟨N,e,embedding,symmetric⟩ := construct n
  refine ⟨N,e,embedding,?_⟩
  intro f hf
  obtain ⟨x,h | ⟨hs,hv⟩⟩ := coincide n f hf
  · exact ⟨x, by rw [h]⟩
  · exact ⟨x,symmetric x (f x) hs hv⟩

end OMA.R_mo_220619_R1

/-!
# A sphere embedding with parallel tangent planes under axial reflection

The three Euclidean blocks are a translated latitude and two scalar tags.
The tags separate the caps. The translation separates the poles; bounding
its derivative keeps different collar latitudes disjoint. We compute the
differential on the sphere and lift every horizontal velocity on the collar.
Off the collar changing the sign of the vertical velocity transports the
same tangent vector to the reflected point.
-/

namespace TangentialOddSpheres

open scoped ContDiff
noncomputable section

def lower (s : ℝ) := expNegInvGlue (1/3-s)
def upper (s : ℝ) := expNegInvGlue (s-2/3)
def transition (s : ℝ) := Real.smoothTransition (3*s-1)

theorem lower_smooth : ContDiff ℝ ∞ lower :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)

theorem upper_smooth : ContDiff ℝ ∞ upper :=
  expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)

theorem transition_smooth : ContDiff ℝ ∞ transition :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem lower_zero {s : ℝ} : lower s = 0 ↔ 1/3 ≤ s := by
  rw [lower, expNegInvGlue.zero_iff_nonpos]; constructor <;> intro h <;> linarith

theorem upper_zero {s : ℝ} : upper s = 0 ↔ s ≤ 2/3 := by
  rw [upper, expNegInvGlue.zero_iff_nonpos]; constructor <;> intro h <;> linarith

theorem lower_inj : Set.InjOn lower (Set.Iio (1/3)) := by
  intro s hs t ht h
  change s < 1/3 at hs
  change t < 1/3 at ht
  unfold lower expNegInvGlue at h
  rw [if_neg (show ¬ (1/3-s ≤ 0) by linarith),
      if_neg (show ¬ (1/3-t ≤ 0) by linarith)] at h
  exact sub_right_inj.mp (inv_inj.mp (neg_inj.mp (Real.exp_injective h)))

theorem transition_off {s : ℝ} (h : s ≤ 1/3) : transition s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem transition_on {s : ℝ} (h : 2/3 ≤ s) : transition s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

def shift (ε s : ℝ) := ε * transition s

theorem shift_smooth (ε : ℝ) : ContDiff ℝ ∞ (shift ε) :=
  contDiff_const.mul transition_smooth

theorem shift_range {ε : ℝ} (h : 0 ≤ ε) (s : ℝ) :
    0 ≤ shift ε s ∧ shift ε s ≤ ε := by
  exact ⟨mul_nonneg h (Real.smoothTransition.nonneg _),
    mul_le_of_le_one_right h (Real.smoothTransition.le_one _)⟩

theorem exists_small_shift : ∃ ε : ℝ, 0 < ε ∧ ε < 1/6 ∧
    ∀ s ∈ Set.Icc (1/3 : ℝ) (2/3), ‖deriv (shift ε) s‖ ≤ 1/6 := by
  have hc := transition_smooth.continuous_deriv (by simp)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (1/3 : ℝ) (2/3)) hc.continuousOn
  let B := max 1 C
  have hB : 1 ≤ B := le_max_left _ _
  have hb : 0 < B := by linarith
  let ε := 1/(12*B)
  have he : 0 < ε := by dsimp [ε]; positivity
  have hmul : ε*(12*B) = 1 := by dsimp [ε]; field_simp
  have hsmall : ε ≤ 1/12 := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr hB)]
  refine ⟨ε,he,by linarith,?_⟩
  intro s hs
  have hd := (transition_smooth.differentiable (by simp)).differentiableAt (x := s)
  have eq : deriv (shift ε) s = ε * deriv transition s :=
    (hd.hasDerivAt.const_mul ε).deriv
  rw [eq, norm_mul, Real.norm_eq_abs, abs_of_pos he]
  have hbound := mul_le_mul_of_nonneg_left ((hC s hs).trans (le_max_right 1 C)) he.le
  nlinarith only [hbound,hmul]

theorem shift_gap {ε : ℝ} (bd : ∀ s ∈ Set.Icc (1/3 : ℝ) (2/3),
    ‖deriv (shift ε) s‖ ≤ 1/6) {s t : ℝ}
    (hs : 1/3 ≤ s) (hst : s ≤ t) (ht : t ≤ 2/3) :
    |shift ε t - shift ε s| ≤ (t-s)/6 := by
  have hd := (shift_smooth ε).differentiable (by simp)
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := s) (b := t) (fun x _ => (hd x).hasDerivAt.hasDerivWithinAt)
    (fun x hx => bd x ⟨hs.trans hx.1, hx.2.le.trans ht⟩) t ⟨hst,le_rfl⟩
  simpa [Real.norm_eq_abs, div_eq_mul_inv, mul_comm] using h

end
end TangentialOddSpheres

namespace TangentialOddSpheres

/-- On a tagged cap, the last two blocks can be used to test whether an image
comes from that cap, after which the first block determines the vector. -/
theorem lower_tag {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a χ : ℝ → ℝ} {L s t : ℝ} {v w j : V}
    (off : ∀ z, L ≤ z → a z = 0) (flat : ∀ z, z < L → χ z = 0)
    (inj : Set.InjOn a (Set.Iio L))
    (tag : a s • v ≠ 0)
    (first : v+χ s • j = w+χ t • j) (second : a s • v = a t • w) :
    v = w ∧ s = t := by
  have inside (z : ℝ) (u : V) (h : a z • u ≠ 0) : z < L := by
    by_contra! hz
    exact h (by rw [off z hz, zero_smul])
  have hs := inside s v tag
  have ht := inside t w (second ▸ tag)
  simp only [flat s hs, flat t ht, zero_smul, add_zero] at first
  subst w
  refine ⟨rfl, inj hs ht ?_⟩
  have nv : v ≠ 0 := fun h => tag (by rw [h, smul_zero])
  have prod : (a s-a t) • v = 0 := by rw [sub_smul, second, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp prod).resolve_right nv)

theorem upper_tag {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b χ : ℝ → ℝ} {U s t ε : ℝ} {v w j : V}
    (nonneg : 0 ≤ U) (off : ∀ z, z ≤ U → b z = 0)
    (flat : ∀ z, U < z → χ z = ε)
    (tag : b s • v ≠ 0) (first : v+χ s • j = w+χ t • j)
    (third : b s • v = b t • w) (hs : ‖v‖^2+s^2=1) (ht : ‖w‖^2+t^2=1) :
    v = w ∧ s = t := by
  have inside (z : ℝ) (u : V) (h : b z • u ≠ 0) : U < z := by
    by_contra! hz
    exact h (by rw [off z hz, zero_smul])
  have sl := inside s v tag
  have tl := inside t w (third ▸ tag)
  rw [flat s sl, flat t tl] at first
  have same := add_right_cancel first
  rw [← same] at ht
  exact ⟨same, (sq_eq_sq₀ (by linarith : 0 ≤ s) (by linarith : 0 ≤ t)).mp (by linarith)⟩

end TangentialOddSpheres

namespace TangentialOddSpheres
open OMA.R_mo_220619_R1

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def blocks (ε : ℝ) (j : V) (p : V × ℝ) : V × V × V :=
  (p.1 + shift ε p.2 • j, lower p.2 • p.1, upper p.2 • p.1)

def spherePairs (V : Type*) [Norm V] : Set (V × ℝ) :=
  {p | ‖p.1‖^2+p.2^2=1}

private theorem collar_height {v : V} {s : ℝ} (nv : v ≠ 0)
    (ha : lower s • v = 0) (hb : upper s • v = 0) :
    1/3 ≤ s ∧ s ≤ 2/3 :=
  ⟨lower_zero.mp ((smul_eq_zero.mp ha).resolve_right nv),
   upper_zero.mp ((smul_eq_zero.mp hb).resolve_right nv)⟩

private theorem collar_order {v w j : V} {ε s t : ℝ} (unit : ‖j‖=1)
    (bd : ∀ z ∈ Set.Icc (1/3 : ℝ) (2/3), ‖deriv (shift ε) z‖ ≤ 1/6)
    (hs : ‖v‖^2+s^2=1) (ht : ‖w‖^2+t^2=1)
    (sl : 1/3 ≤ s) (tu : t ≤ 2/3) (st : s<t) :
    v+shift ε s • j ≠ w+shift ε t • j := by
  have rv : ‖v‖ ≤ 1 := by nlinarith [sq_nonneg s, norm_nonneg v]
  have rw' : ‖w‖ ≤ 1 := by nlinarith [sq_nonneg t, norm_nonneg w]
  have gap := collar_radius_gap sl st (norm_nonneg v) (norm_nonneg w) rv rw'
    (by norm_num) hs ht
  apply collar_disjoint unit
  linarith [shift_gap bd sl st.le tu]

private theorem pole_forces_pole {v w j : V} {ε s t : ℝ} (unit : ‖j‖=1)
    (ep : 0 < ε) (small : ε < 1/6) (zero : v = 0)
    (ht : ‖w‖^2+t^2=1) (ha : lower t • w=0) (hb : upper t • w=0)
    (first : v+shift ε s • j = w+shift ε t • j) : w=0 := by
  subst v
  simp only [zero_add] at first
  by_contra nw
  obtain ⟨tl,tu⟩ := collar_height nw ha hb
  have eq : w = (shift ε s-shift ε t) • j := by
    rw [sub_smul,first]; abel
  have hnorm : ‖w‖ = |shift ε s-shift ε t| := by
    rw [eq,norm_smul,unit,mul_one,Real.norm_eq_abs]
  have x := shift_range ep.le s
  have y := shift_range ep.le t
  have hsmall : ‖w‖ ≤ ε := hnorm.le.trans (abs_le.mpr ⟨by linarith [x.1,y.2],by linarith [x.2,y.1]⟩)
  have sq := mul_nonneg (show 0 ≤ 2/3-t by linarith)
    (show 0 ≤ 2/3+t by linarith)
  nlinarith [mul_nonneg (show 0 ≤ 1/6-‖w‖ by linarith) (show 0 ≤ 1/6+‖w‖ by linarith [norm_nonneg w])]

private theorem pole_shift_inj {ε s t : ℝ} (ep : 0 < ε)
    (hs : s^2=1) (ht : t^2=1) (eq : shift ε s = shift ε t) : s=t := by
  have poles (z : ℝ) (h : z^2=1) : z= -1 ∨ z=1 := by
    have := mul_eq_zero.mp (show (z+1)*(z-1)=0 by nlinarith)
    rcases this with h | h <;> [left; right] <;> linarith
  rcases poles s hs with rfl | rfl <;> rcases poles t ht with rfl | rfl <;>
    norm_num [shift,transition_off (show (-1 : ℝ) ≤ 1/3 by norm_num),
      transition_on (show (2/3 : ℝ) ≤ 1 by norm_num)] at * <;> linarith

theorem blocks_injOn {ε : ℝ} {j : V} (unit : ‖j‖=1) (ep : 0<ε) (small : ε<1/6)
    (bd : ∀ z ∈ Set.Icc (1/3 : ℝ) (2/3), ‖deriv (shift ε) z‖ ≤ 1/6) :
    Set.InjOn (blocks ε j) (spherePairs V) := by
  rintro ⟨v,s⟩ hs ⟨w,t⟩ ht eq
  change ‖v‖^2+s^2=1 at hs
  change ‖w‖^2+t^2=1 at ht
  have first := congrArg Prod.fst eq
  have second := congrArg (fun q : V × V × V => q.2.1) eq
  have third := congrArg (fun q : V × V × V => q.2.2) eq
  change v+shift ε s • j = w+shift ε t • j at first
  change lower s • v = lower t • w at second
  change upper s • v = upper t • w at third
  apply Prod.ext_iff.mpr
  change v=w ∧ s=t
  by_cases ha : lower s • v = 0
  · by_cases hb : upper s • v = 0
    · have ha' := second.symm.trans ha
      have hb' := third.symm.trans hb
      by_cases nv : v=0
      · have nw := pole_forces_pole unit ep small nv ht ha' hb' first
        subst v; subst w
        simp only [zero_add] at first
        have nj : j ≠ 0 := by intro hj; simp [hj] at unit
        have prod : (shift ε s - shift ε t) • j=0 := by rw [sub_smul,first,sub_self]
        refine ⟨rfl,pole_shift_inj ep (by simpa using hs) (by simpa using ht) ?_⟩
        exact sub_eq_zero.mp ((smul_eq_zero.mp prod).resolve_right nj)
      · have nw : w≠0 := fun zw => nv (pole_forces_pole unit ep small zw hs ha hb first.symm)
        have sl := collar_height nv ha hb
        have tl := collar_height nw ha' hb'
        obtain st | st | st := lt_trichotomy s t
        · exact (collar_order unit bd hs ht sl.1 tl.2 st first).elim
        · subst t; exact ⟨add_right_cancel first,rfl⟩
        · exact (collar_order unit bd ht hs tl.1 sl.2 st first.symm).elim
    · exact upper_tag (U := 2/3) (ε := ε) (by norm_num) (fun _ h => upper_zero.mpr h)
        (fun _ h => by simp [shift,transition_on h.le]) hb first third hs ht
  · exact lower_tag (fun _ h => lower_zero.mpr h) (fun _ h => by simp [shift,transition_off h.le])
      lower_inj ha first second

end
end TangentialOddSpheres

namespace TangentialOddSpheres
noncomputable section

theorem lower_flat {s : ℝ} (h : 1/3 ≤ s) : deriv lower s = 0 := by
  apply IsLocalMin.deriv_eq_zero
  filter_upwards with z
  change lower s ≤ lower z
  rw [lower_zero.mpr h]
  exact expNegInvGlue.nonneg _

theorem upper_flat {s : ℝ} (h : s ≤ 2/3) : deriv upper s = 0 := by
  apply IsLocalMin.deriv_eq_zero
  filter_upwards with z
  change upper s ≤ upper z
  rw [upper_zero.mpr h]
  exact expNegInvGlue.nonneg _

theorem shift_flat_below {ε s : ℝ} (ep : 0 ≤ ε) (h : s ≤ 1/3) : deriv (shift ε) s = 0 := by
  apply IsLocalMin.deriv_eq_zero
  filter_upwards with z
  change shift ε s ≤ shift ε z
  simpa only [shift,transition_off h,mul_zero] using (shift_range ep z).1

theorem shift_flat_above {ε s : ℝ} (ep : 0 ≤ ε) (h : 2/3 ≤ s) : deriv (shift ε) s = 0 := by
  apply IsLocalMax.deriv_eq_zero
  filter_upwards with z
  change shift ε z ≤ shift ε s
  simpa only [shift,transition_on h,mul_one] using (shift_range ep z).2

theorem lower_deriv_zero_height : deriv lower 0 ≠ 0 := by
  have h₁ := (hasDerivAt_const (0 : ℝ) (1/3 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
  have hd := ((h₁.inv (by norm_num)).neg).exp
  have hg : lower =ᶠ[nhds (0 : ℝ)] (fun x : ℝ => Real.exp (-(1/3-x)⁻¹)) := by
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1/3 by norm_num)] with x hx
    simp only [lower,expNegInvGlue,if_neg (show ¬ (1/3-x ≤ 0) by linarith)]
  rw [hg.deriv_eq]
  apply hd.deriv.trans_ne
  exact mul_ne_zero (Real.exp_ne_zero _) (by norm_num [Pi.sub_apply])

end
end TangentialOddSpheres

namespace TangentialOddSpheres
open scoped ContDiff
open OMA.R_mo_220619_R1
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def velocity (ε : ℝ) (j v : V) (s : ℝ) (w : V) (t : ℝ) : V × V × V :=
  (w + (deriv (shift ε) s*t) • j,
   lower s • w + (deriv lower s*t) • v,
   upper s • w + (deriv upper s*t) • v)

theorem blocks_smooth (ε : ℝ) (j : V) : ContDiff ℝ ∞ (blocks ε j) :=
  (contDiff_fst.add (((shift_smooth ε).comp contDiff_snd).smul contDiff_const)).prodMk
    ((((lower_smooth.comp contDiff_snd).smul contDiff_fst)).prodMk
     ((upper_smooth.comp contDiff_snd).smul contDiff_fst))

theorem blocks_derivative (ε s t : ℝ) (j v w : V) :
    fderiv ℝ (blocks ε j) (v,s) (w,t) = velocity ε j v s w t := by
  have hf := hasFDerivAt_fst (𝕜 := ℝ) (p := (v,s))
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := (v,s))
  have ds (f : ℝ → ℝ) (h : ContDiff ℝ ∞ f) :=
    ((h.differentiable (by simp) s).hasDerivAt.hasFDerivAt).comp (v,s) hs
  have d := (hf.add ((ds (shift ε) (shift_smooth ε)).smul_const j)).prodMk
    (((ds lower lower_smooth).smul hf).prodMk ((ds upper upper_smooth).smul hf))
  rw [show fderiv ℝ (blocks ε j) (v,s) = _ from d.fderiv]
  simp [velocity, mul_comm]

private theorem slope_small {ε s : ℝ} {j v : V} (hj : ‖j‖ = 1)
    (hs : ‖v‖^2+s^2=1) (sl : 1/3 ≤ s)
    (bd : ‖deriv (shift ε) s‖ ≤ 1/6) : |deriv (shift ε) s * inner ℝ v j| < s := by
  have nv : ‖v‖ ≤ 1 := by nlinarith [sq_nonneg s,norm_nonneg v]
  have hj' := abs_real_inner_le_norm v j
  rw [hj,mul_one] at hj'
  rw [abs_mul]
  calc
    _ ≤ |deriv (shift ε) s| := mul_le_of_le_one_right (abs_nonneg _) (hj'.trans nv)
    _ < s := by rw [Real.norm_eq_abs] at bd; linarith

theorem velocity_zero {ε s t : ℝ} {j v w : V} (hj : ‖j‖=1) (ep : 0≤ε)
    (bd : ∀ z ∈ Set.Icc (1/3 : ℝ) (2/3), ‖deriv (shift ε) z‖ ≤ 1/6)
    (hs : ‖v‖^2+s^2=1) (tan : inner ℝ v w + s*t=0)
    (hz : velocity ε j v s w t=0) : w=0 ∧ t=0 := by
  have first := congrArg Prod.fst hz
  change w+(deriv (shift ε) s*t) • j = 0 at first
  by_cases h : s ∈ Set.Icc (1/3 : ℝ) (2/3)
  · exact collar_kernel tan (slope_small hj hs h.1 (bd s h)) first
  have dz : deriv (shift ε) s=0 := by
    by_cases hl : s≤1/3
    · exact shift_flat_below ep hl
    · exact shift_flat_above ep (le_of_not_ge (fun hu => h ⟨le_of_not_ge hl,hu⟩))
  have wz : w=0 := by simpa [dz] using first
  subst w
  simp only [inner_zero_right,zero_add,mul_eq_zero] at tan
  rcases tan with rfl | ht
  · have nv : v≠0 := by intro hv; simp [hv] at hs
    have second := congrArg (fun p : V × V × V => p.2.1) hz
    change lower 0 • (0 : V) + (deriv lower 0*t) • v=0 at second
    simp only [smul_zero,zero_add,smul_eq_zero,nv,or_false,mul_eq_zero,
      lower_deriv_zero_height,false_or] at second
    exact ⟨rfl,second⟩
  · exact ⟨rfl,ht⟩

private theorem collar_velocity (ε s t : ℝ) (v w j : V)
    (h : s ∈ Set.Icc (1/3 : ℝ) (2/3)) :
    velocity ε j v s w t = (w+(deriv (shift ε) s*t) • j,0,0) := by
  simp [velocity,lower_flat h.1,upper_flat h.2,lower_zero.mpr h.1,upper_zero.mpr h.2]

/-- Every horizontal vector has an explicit tangent preimage in the collar. -/
private theorem collar_lift {ε s : ℝ} {v j : V} (h : s ∈ Set.Icc (1/3 : ℝ) (2/3))
    (small : |deriv (shift ε) s * inner ℝ v j| < s) (z : V) :
    ∃ w t, inner ℝ v w + s*t=0 ∧ velocity ε j v s w t=(z,0,0) := by
  let a := deriv (shift ε) s
  have nz : s-a*inner ℝ v j ≠ 0 := by
    dsimp [a]; linarith [le_abs_self (deriv (shift ε) s*inner ℝ v j)]
  let t := -inner ℝ v z/(s-a*inner ℝ v j)
  have ht : t*(s-a*inner ℝ v j) = -inner ℝ v z := div_mul_cancel₀ _ nz
  refine ⟨z-(a*t) • j,t,?_,?_⟩
  · rw [inner_sub_right,inner_smul_right]
    nlinarith only [ht]
  · rw [collar_velocity _ _ _ _ _ _ h]
    simp [a]

theorem velocity_reflect {ε s t : ℝ} {j v w : V} (hj : ‖j‖=1) (ep : 0≤ε)
    (bd : ∀ z ∈ Set.Icc (1/3 : ℝ) (2/3), ‖deriv (shift ε) z‖ ≤ 1/6)
    (hs : ‖v‖^2+s^2=1) (tan : inner ℝ v w + s*t=0) :
    ∃ w' t', inner ℝ (-v) w' + s*t'=0 ∧
      velocity ε j (-v) s w' t' = velocity ε j v s w t := by
  by_cases h : s ∈ Set.Icc (1/3 : ℝ) (2/3)
  · rw [collar_velocity _ _ _ _ _ _ h]
    exact collar_lift h (slope_small hj (by simpa using hs) h.1 (bd s h)) _
  have dz : deriv (shift ε) s=0 := by
    by_cases hl : s≤1/3
    · exact shift_flat_below ep hl
    · exact shift_flat_above ep (le_of_not_ge (fun hu => h ⟨le_of_not_ge hl,hu⟩))
  refine ⟨w,-t,?_,?_⟩
  · rw [inner_neg_left,mul_neg]; linarith
  · simp [velocity,dz]

end
end TangentialOddSpheres

namespace TangentialOddSpheres

noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def split (d : ℕ) : Space (d+1) ≃L[ℝ] Space d × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (WithLp.toLp 2 (fun i : Fin d => x i.castSucc), x (Fin.last d))
      invFun := fun p => WithLp.toLp 2 (Fin.lastCases p.2 (fun i => p.1 i))
      left_inv := by
        intro x; ext i
        refine Fin.lastCases ?_ (fun k => ?_) i <;> simp
      right_inv := by
        rintro ⟨v,s⟩
        apply Prod.ext
        · ext i; simp
        · simp
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

theorem split_inner {d : ℕ} (x y : Space (d+1)) :
    inner ℝ x y = inner ℝ ((split d x).1) ((split d y).1) + (split d x).2*(split d y).2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_castSucc,PiLp.inner_apply]
  apply congrArg₂ (·+·)
  · rfl
  · change inner ℝ (x (Fin.last d)) (y (Fin.last d)) = x (Fin.last d)*y (Fin.last d)
    simp [RCLike.inner_apply,mul_comm]

theorem split_norm_sq {d : ℕ} (x : Space (d+1)) :
    ‖(split d x).1‖^2+(split d x).2^2=‖x‖^2 := by
  simpa [real_inner_self_eq_norm_sq,pow_two] using (split_inner x x).symm

def pack (d : ℕ) : (Space d × Space d × Space d) ≃L[ℝ] Space (d+(d+d)) :=
  ((EuclideanSpace.finAddEquivProd (n := d) (m := d+d) (𝕜 := ℝ)).trans
    ((ContinuousLinearEquiv.refl ℝ (Space d)).prodCongr
      (EuclideanSpace.finAddEquivProd (n := d) (m := d) (𝕜 := ℝ)))).symm

end
end TangentialOddSpheres

open scoped Manifold ContDiff EuclideanSpace
open OMA.S_mo_220619

namespace TangentialOddSpheres
noncomputable section

def restrictSphere {d N : ℕ} (g : Space (d+1) → Space N) (x : Sphere d) := g x.val

private abbrev inclusionD {d : ℕ} (x : Sphere d) :=
  mvfderiv (𝓡 d) (fun y : Sphere d => y.val) x

private theorem inclusion_range {d : ℕ} (x : Sphere d) (w : Space (d+1)) :
    (∃ u, inclusionD x u = w) ↔ inner ℝ x.val w = 0 := by
  change w ∈ (inclusionD x).range ↔ _
  rw [range_mvfderiv_subtypeVal,Submodule.mem_orthogonal_singleton_iff_inner_right]

private theorem restrict_diff {d N : ℕ} {g : Space (d+1) → Space N}
    (hg : ContDiff ℝ ∞ g) (x : Sphere d) (u : TangentSpace (𝓡 d) x) :
    mfderiv (𝓡 d) (𝓡 N) (restrictSphere g) x u = fderiv ℝ g x.val (inclusionD x u) := by
  have hval := (contMDiff_coe_sphere (n := d) (E := Space (d+1)) (m := ∞))
  change mfderiv (𝓡 d) (𝓡 N) (g ∘ (fun y : Sphere d => y.val)) x u = _
  rw [mfderiv_comp_apply x (hg.contMDiff.mdifferentiableAt (by simp)) (hval.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv]
  rfl

theorem smoothEmbedding_restrict {d N : ℕ} {g : Space (d+1) → Space N}
    (hg : ContDiff ℝ ∞ g) (hinj : Function.Injective (restrictSphere g : Sphere d → Space N))
    (ker : ∀ (x : Sphere d) w, inner ℝ x.val w=0 → fderiv ℝ g x.val w=0 → w=0) :
    SmoothEmbedding (restrictSphere g) := by
  have sm : ContMDiff (𝓡 d) (𝓡 N) ∞ (restrictSphere g) := hg.contMDiff.comp contMDiff_coe_sphere
  refine ⟨sm,(sm.continuous.isClosedEmbedding hinj).isEmbedding,?_⟩
  intro x u v h
  suffices z : u-v=0 by exact sub_eq_zero.mp z
  apply (injective_mvfderiv_subtypeVal_sphere x)
  rw [map_zero]
  apply ker x
  · exact (inclusion_range x _).mp ⟨u-v,rfl⟩
  · calc
      _ = mfderiv (𝓡 d) (𝓡 N) (restrictSphere g) x (u-v) := (restrict_diff hg x (u-v)).symm
      _ = 0 := by simp only [map_sub,h,sub_self]

theorem tangent_mem_restrict {d N : ℕ} {g : Space (d+1) → Space N}
    (hg : ContDiff ℝ ∞ g) (x : Sphere d) (z : Space N) :
    z ∈ tangentDirection (restrictSphere g) x ↔
    ∃ w, inner ℝ x.val w=0 ∧ fderiv ℝ g x.val w=z := by
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨inclusionD x u,(inclusion_range x _).mp ⟨u,rfl⟩,(restrict_diff hg x u).symm.trans hu⟩
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨u,rfl⟩ := (inclusion_range x w).mpr hw
    exact ⟨u,restrict_diff hg x u⟩

end
end TangentialOddSpheres

open scoped ContDiff EuclideanSpace
open OMA.S_mo_220619
open OMA.R_mo_220619_R1
namespace TangentialOddSpheres
noncomputable section

def ambient {d : ℕ} (ε : ℝ) (j : Space d) : Space (d+1) → Space (d+(d+d)) :=
  (pack d) ∘ blocks ε j ∘ (split d)

private theorem ambient_smooth {d : ℕ} (ε : ℝ) (j : Space d) : ContDiff ℝ ∞ (ambient ε j) :=
  (pack d).contDiff.comp ((blocks_smooth ε j).comp (split d).contDiff)

private theorem ambient_derivative {d : ℕ} (ε : ℝ) (j : Space d) (x y : Space (d+1)) :
    fderiv ℝ (ambient ε j) x y =
      pack d (velocity ε j (split d x).1 (split d x).2 (split d y).1 (split d y).2) := by
  have h := (pack d).hasFDerivAt.comp x
    (((blocks_smooth ε j).differentiable (by simp) (split d x)).hasFDerivAt.comp x (split d).hasFDerivAt)
  change fderiv ℝ ((pack d) ∘ blocks ε j ∘ (split d)) x y = _
  rw [h.fderiv]
  change pack d (fderiv ℝ (blocks ε j) (split d x) (split d y)) = _
  exact congrArg (pack d) (blocks_derivative _ _ _ _ _ _)

private theorem split_unit {d : ℕ} (x : Sphere d) : split d x.val ∈ spherePairs (Space d) := by
  change ‖(split d x.val).1‖^2+(split d x.val).2^2=1
  rw [split_norm_sq,mem_sphere_zero_iff_norm.mp x.property,one_pow]

private theorem ambient_reflect {d : ℕ} {x y : Sphere d} {ε : ℝ} {j : Space d}
    (unit : ‖j‖=1) (ep : 0 ≤ ε)
    (bd : ∀ z ∈ Set.Icc (1/3 : ℝ) (2/3), ‖deriv (shift ε) z‖ ≤ 1/6)
    (vneg : (split d y.val).1 = -(split d x.val).1)
    (height : (split d y.val).2 = (split d x.val).2) :
    tangentDirection (restrictSphere (ambient ε j)) x ≤
    tangentDirection (restrictSphere (ambient ε j)) y := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := (tangent_mem_restrict (ambient_smooth ε j) x z).mp hz
  rw [split_inner] at hu
  obtain ⟨w,t,tangent,same⟩ := velocity_reflect unit ep bd (split_unit x) hu
  let u' := (split d).symm (w,t)
  apply (tangent_mem_restrict (ambient_smooth ε j) y _).mpr
  refine ⟨u',?_,?_⟩
  · rw [split_inner, vneg,height]
    simpa only [u',ContinuousLinearEquiv.apply_symm_apply] using tangent
  · rw [ambient_derivative,ambient_derivative,vneg,height]
    simpa only [u',ContinuousLinearEquiv.apply_symm_apply] using congrArg (pack d) same

theorem reflection_embedding : OMA.R_mo_220619_R1.H2 := by
  intro n
  let d := 2*n+1
  let j : Space d := EuclideanSpace.single (Fin.last (2*n)) 1
  have unit : ‖j‖=1 := by simp [j]
  obtain ⟨ε,ep,small,bd⟩ := exists_small_shift
  let g := ambient ε j
  refine ⟨d+(d+d),restrictSphere g,?_,?_⟩
  · apply smoothEmbedding_restrict (ambient_smooth ε j)
    · intro x y eq
      apply Subtype.ext
      apply (split d).injective
      exact blocks_injOn unit ep small bd (split_unit x) (split_unit y) ((pack d).injective eq)
    · intro x u hu hz
      rw [split_inner] at hu
      rw [ambient_derivative] at hz
      have zero := (pack d).injective (hz.trans (map_zero (pack d)).symm)
      obtain ⟨hw,ht⟩ := velocity_zero unit ep.le bd (split_unit x) hu zero
      apply (split d).injective
      rw [map_zero]
      exact Prod.ext hw ht
  · intro x y height coord
    have hv : (split d y.val).1 = -(split d x.val).1 := by
      ext i
      exact coord i
    exact le_antisymm (ambient_reflect unit ep.le bd hv height)
      (ambient_reflect unit ep.le bd (by rw [hv,neg_neg]) height.symm)

end
end TangentialOddSpheres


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
