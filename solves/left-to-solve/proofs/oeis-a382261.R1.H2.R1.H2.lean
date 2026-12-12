import OMAReductions.R_oeis_a382261_R1_H2_R1

-- Credit: @sunidhiashtekar. Bernoulli gives a lower bound for the gap.
open OMA.S_oeis_a382261 Filter Real

private theorem phi_range : 1615/1000 < phi ∧ phi < 13/8 := by
  unfold phi
  constructor <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]

private theorem power_gap {p : ℝ} (hp : 0 < p) :
    p^phi + phi * p^(phi-1) ≤ (p+1)^phi := by
  have hb := one_add_mul_self_le_rpow_one_add (s := 1/p) (by have := one_div_pos.mpr hp; linarith : -(1:ℝ) ≤ 1/p)
    Real.one_lt_goldenRatio.le
  change 1 + phi * (1/p) ≤ (1+1/p)^phi at hb
  have hm := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hp.le phi)
  rw [← Real.mul_rpow hp.le (by positivity), show p*(1+1/p) = p+1 by field_simp] at hm
  rw [Real.rpow_sub_one hp.ne']
  linarith only [hm, show p^phi*(1+phi*(1/p)) = p^phi+phi*(p^phi/p) by ring]

theorem OMA.solution : OMA.R_oeis_a382261_R1_H2_R1.H2 := by
  let e := phi - 1 - phi*(3/8 : ℝ)
  have he : 0 < e := by dsimp [e]; linarith [phi_range.1]
  filter_upwards [eventually_ge_atTop (1:ℝ), (tendsto_rpow_atTop he).eventually
    (eventually_ge_atTop (8:ℝ))] with p hp hbig
  have hpos : 0 < p := by linarith
  have hpow := Real.one_le_rpow hp Real.goldenRatio_pos.le
  change 1 ≤ p^phi at hpow
  have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg hpos.le phi)
  have ha : (↑⌈p^phi⌉₊:ℝ) ≤ 2*p^phi := by linarith
  have h := Real.rpow_le_rpow (Nat.cast_nonneg _) ha (by norm_num : (0:ℝ) ≤ 3/8)
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hpos.le] at h
  have htwo : (2:ℝ)^(3/8:ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (3/8:ℝ) ≤ 1)
  have hu := Real.one_le_rpow hp (show 0 ≤ phi*(3/8:ℝ) by have := phi_range.1; linarith)
  have heq : p^e * p^(phi*(3/8:ℝ)) = p^(phi-1) := by rw [← Real.rpow_add hpos]; congr 1; dsimp [e]; ring
  have hgap := power_gap hpos
  have hscale := mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hpos.le (phi*(3/8:ℝ)))
  rw [heq] at hscale
  nlinarith only [hgap,h,hceil,hscale,hu,
    mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hpos.le (phi*(3/8:ℝ))),
    mul_le_mul_of_nonneg_right (show 1 ≤ phi from Real.one_lt_goldenRatio.le)
      (Real.rpow_nonneg hpos.le (phi-1))]
