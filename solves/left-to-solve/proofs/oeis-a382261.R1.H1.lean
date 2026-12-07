import OMAReductions.R_oeis_a382261_R1

-- Credit: @sunidhiashtekar. Use the elementary Chebyshev bounds on [x,4x].
open Filter Real

theorem OMA.solution : OMA.R_oeis_a382261_R1.H1 := by
  intro T
  have hup := Chebyshev.eventually_primeCounting_le (ε := (1/10 : ℝ)) (by norm_num)
  have hslow := (isLittleO_log_rpow_atTop (r := (1/10 : ℝ)) (by norm_num)).bound
    (show (0 : ℝ) < 1/2 by norm_num)
  obtain ⟨x, hT, hx, hlog, hupper, hsmall⟩ := ((eventually_ge_atTop T).and
    ((eventually_ge_atTop (10000 : ℝ)).and
    ((Real.tendsto_log_atTop.eventually (eventually_ge_atTop (20 : ℝ))).and
    (hup.and hslow)))).exists
  have hxpos : 0 < x := by linarith
  have hlogpos : 0 < log x := by linarith
  have hlog4 : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2 ^ (2:ℕ) by norm_num, Real.log_pow]; norm_num
  have hl4 : log (4*x) = log 4 + log x := log_mul (by norm_num) hxpos.ne'
  have hlog4pos : 0 < log (4*x) := log_pos (by linarith)
  have hbound := Real.log_le_sub_one_of_pos (show 0 < (4*x+2)/100 by linarith)
  rw [log_div (by linarith) (by norm_num)] at hbound
  have hlog100 : log 100 ≤ 99 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)]
  have hnum : (5/2 : ℝ)*x ≤ (4*x-1)*log 2 - log (4*x+2) := by
    nlinarith [Real.log_two_gt_d9, mul_nonneg (show 0 ≤ 4*x-1 by linarith)
      (show 0 ≤ log 2 - 0.69 by linarith [Real.log_two_gt_d9])]
  have hscale : 2 * log (4*x) ≤ (5/2 : ℝ)*log x := by
    rw [hl4,hlog4]; linarith [Real.log_two_lt_d9]
  have hlo : 2*x / log x ≤ (Nat.primeCounting ⌊4*x⌋₊ : ℝ) := by
    refine le_trans ((div_le_div_iff₀ hlogpos hlog4pos).mpr ?_) (Chebyshev.pi_ge' (by linarith : 1 < 4*x))
    nlinarith [mul_le_mul_of_nonneg_right hscale hxpos.le, mul_le_mul_of_nonneg_right hnum hlogpos.le]
  have hhi : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (3/2 : ℝ)*x/log x := by
    refine hupper.trans (div_le_div_of_nonneg_right ?_ hlogpos.le)
    apply mul_le_mul_of_nonneg_right _ hxpos.le
    rw [hlog4]; linarith [Real.log_two_lt_d9]
  have hsc : log x ≤ 1/2 * x ^ (1/10 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_pos hlogpos, abs_of_pos (Real.rpow_pos_of_pos hxpos _)] using hsmall
  have hexp : x ^ (9/10 : ℝ) * x ^ (1/10 : ℝ) = x := by
    rw [← Real.rpow_add hxpos]; norm_num
  have hd : x ^ (9/10 : ℝ) ≤ (1/2 : ℝ)*x/log x := by
    apply (le_div_iff₀ hlogpos).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hsc (Real.rpow_nonneg hxpos.le (9/10 : ℝ)), hexp]
  let s := Nat.primesLE ⌊4*x⌋₊ \ Nat.primesLE ⌊x⌋₊
  have hcard := Finset.card_sdiff_add_card_eq_card (Nat.primesLE_mono
    (Nat.floor_mono (show x ≤ 4*x by linarith)))
  rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hcard
  change s.card + Nat.primeCounting ⌊x⌋₊ = Nat.primeCounting ⌊4*x⌋₊ at hcard
  have hcard' : (s.card : ℝ) + Nat.primeCounting ⌊x⌋₊ = Nat.primeCounting ⌊4*x⌋₊ := by exact_mod_cast hcard
  have hmass : x ^ (9/10 : ℝ) ≤ (s.card : ℝ) := by
    linarith only [hcard',hlo,hhi,hd,show 2*x/log x = (3/2:ℝ)*x/log x + (1/2:ℝ)*x/log x by ring]
  refine ⟨x,hT,s,Finset.card_pos.mp ?_,hmass,?_⟩
  · exact_mod_cast (lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hmass)
  · intro p hp
    obtain ⟨hyes,hno⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp hyes
    have hlt : ⌊x⌋₊ < p := lt_of_not_ge (fun h => hno (Nat.mem_primesLE.mpr ⟨h,hp'⟩))
    exact ⟨hp', (Nat.lt_of_floor_lt hlt).le, (Nat.le_floor_iff (by positivity)).mp hle⟩
