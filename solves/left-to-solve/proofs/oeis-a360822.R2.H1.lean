import OMAReductions.R_oeis_a360822_R2

/-!
The upper and lower decimal blocks of a qualifying square share a budget of two
digits below eight. Either its upper block has at most one such digit, or the
entire lower block consists of eights and nines. The first case certifies
intervals of roots by checking both endpoint squares. The second case lifts
only clean suffixes. All numerical leaves are kernel-checked.
-/

namespace TwoExceptionSquaresCertificate

def listed : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 17, 22, 23, 27, 28, 29, 30, 31, 33, 43, 53, 63, 67, 77, 83, 91, 93, 94, 97, 99, 141, 167, 173, 197, 283, 293, 297, 298, 303, 313, 314, 316, 447, 583, 707, 767, 833, 836, 917, 943, 947, 1378, 2917, 2983, 3033, 5467, 9417, 9433, 29983, 31367, 94863, 141067, 298327, 299833, 314641, 316053, 3160583, 3162083, 9427083, 29983327, 940206833]

def bad (x : ℕ) := ((Nat.digits 10 x).filter fun d => d < 8).length

theorem bad_step {x : ℕ} (hx : 0 < x) :
    bad x = (if x % 10 < 8 then 1 else 0) + bad (x / 10) := by
  unfold bad
  rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : x ≠ 0)]
  by_cases h : x % 10 < 8 <;> simp [h, Nat.add_comm]

def fits : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, x, budget =>
    if x = 0 then true else if x % 10 < 8 then
      budget > 0 && fits fuel (x / 10) (budget - 1)
    else fits fuel (x / 10) budget

theorem fits_of_bad (fuel x budget : ℕ) (h : bad x ≤ budget) : fits fuel x budget := by
  induction fuel generalizing x budget with
  | zero => rfl
  | succ fuel ih =>
    simp only [fits]
    split
    · rfl
    · rename_i hx
      rw [bad_step (by omega : 0 < x)] at h
      split <;> rename_i hd
      · simp [hd] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, ih _ _ (by omega)⟩
      · simp [hd] at h
        exact ih _ _ h



def rootOK (n : ℕ) : Bool :=
  n == 0 || !(fits 18 (n^2) 2) || listed.contains n

theorem listed_of_rootOK {n : ℕ} (ok : rootOK n) (hn : 0 < n)
    (hb : bad (n^2) ≤ 2) : n ∈ listed := by
  simpa [rootOK, fits_of_bad 18 _ _ hb, Nat.ne_of_gt hn] using ok

/-- The supplied half-open integer interval covers every root in this square-prefix interval. -/
def window (p h s e : ℕ) : Bool :=
  decide ((s=0 ∨ (s-1)^2 < h*p) ∧ (h+1)*p ≤ e^2) &&
    (List.range (e-s)).all fun i => rootOK (s+i)

theorem window_sound {p h s e n : ℕ} (hw : window p h s e) (hn : 0<n)
    (hb : bad (n^2) ≤ 2) (hl : h*p ≤ n^2) (hu : n^2 < (h+1)*p) : n ∈ listed := by
  simp only [window, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hw
  obtain ⟨⟨hstart,hend⟩, hall⟩ := hw
  have left : s ≤ n := by
    rcases hstart with h | h
    · omega
    · by_contra! bad
      have cmp := Nat.pow_le_pow_left (show n ≤ s-1 by omega) 2
      omega
  have right : n < e := by
    by_contra! bad
    have cmp := Nat.pow_le_pow_left bad 2
    omega
  apply listed_of_rootOK _ hn hb
  simpa [Nat.add_sub_of_le left] using hall (n-s) (by omega)


/-- The two integer square roots suggest endpoints. The certificate checks both inequalities. -/
def prefixOK (p lo h : ℕ) : Bool :=
  if h < lo ∨ p ≤ h then true else
    window p h (Nat.sqrt (h*p-1)+1) (Nat.sqrt ((h+1)*p-1)+1)

def prefixes : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, p, lo, acc, _, _ => prefixOK p lo acc
  | fuel+1, p, lo, acc, place, b =>
    prefixOK p lo acc && (List.range 10).all fun i =>
      let c := if i < 8 then 1 else 0
      if c ≤ b then prefixes fuel p lo (acc+place*i) (place*10) (b-c) else true

private theorem prefix_stop {p lo acc place rem n : ℕ} (h : prefixOK p lo acc) (hz : rem=0)
    (hl : lo ≤ acc+place*rem) (hu : acc+place*rem < p)
    (hleft : (acc+place*rem)*p ≤ n^2) (hright : n^2 < (acc+place*rem+1)*p)
    (hn : 0<n) (hb : bad (n^2) ≤ 2) : n ∈ listed := by
  subst rem
  simp only [Nat.mul_zero,Nat.add_zero] at hl hu hleft hright
  simp only [prefixOK, Nat.not_lt.mpr hl, Nat.not_le.mpr hu, or_self, if_false] at h
  exact window_sound h hn hb hleft hright

theorem prefix_sound {fuel p lo acc place b rem n : ℕ}
    (hc : prefixes fuel p lo acc place b) (hd : bad rem ≤ b) (hlen : rem < 10^fuel)
    (hl : lo ≤ acc+place*rem) (hu : acc+place*rem < p)
    (hleft : (acc+place*rem)*p ≤ n^2) (hright : n^2 < (acc+place*rem+1)*p)
    (hn : 0<n) (hb : bad (n^2) ≤ 2) : n ∈ listed := by
  induction fuel generalizing acc place b rem with
  | zero => exact prefix_stop hc (by simpa using hlen) hl hu hleft hright hn hb
  | succ fuel ih =>
    simp only [prefixes, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
    by_cases hz : rem=0
    · exact prefix_stop hc.1 hz hl hu hleft hright hn hb
    let i := rem % 10
    let q := rem / 10
    have hv : acc+place*i+(place*10)*q = acc+place*rem := by
      rw [Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add]; exact congrArg _ (congrArg _ (Nat.mod_add_div rem 10))
    have hs := bad_step (Nat.pos_of_ne_zero hz)
    have cost : (if i<8 then 1 else 0) ≤ b := by dsimp [i]; omega
    have hk := hc.2 i (Nat.mod_lt _ (by decide))
    simp only [if_pos cost] at hk
    have hq : q < 10^fuel := by
      dsimp [q]; rw [Nat.div_lt_iff_lt_mul (by decide : 0<10)]; simpa [pow_succ] using hlen
    exact ih hk (by dsimp [q,i]; omega) hq (hv ▸ hl) (hv ▸ hu) (hv ▸ hleft) (hv ▸ hright)

private theorem bad_div_pow_le (x k : ℕ) : bad (x / 10^k) ≤ bad x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    apply (ih (x/10)).trans
    by_cases h : x=0
    · simp [h]
    · have hs := bad_step (Nat.pos_of_ne_zero h)
      omega

def clean : ℕ → ℕ → ℕ → Bool
  | 0, _, r => rootOK r
  | fuel+1, place, r => (List.range 10).all fun i =>
      let child := r+place*i
      if child^2 / place % 10 ≥ 8 then clean fuel (place*10) child else true

theorem clean_sound {fuel place r n : ℕ} (hc : clean fuel place r)
    (hp : 0<place) (hn : 0<n) (hr : n%place=r) (hz : n/place < 10^fuel)
    (hfull : bad (n^2) ≤ 2) (hb : bad (n^2/place) ≤ 2)
    (hhigh : 2 ≤ bad (n^2/(place*10^fuel))) : n ∈ listed := by
  induction fuel generalizing place r with
  | zero =>
    have hq : n/place=0 := by simpa using hz
    have h := Nat.mod_add_div n place
    have he : r=n := by simpa [hq,hr] using h
    exact listed_of_rootOK (he ▸ hc) hn hfull
  | succ fuel ih =>
    let i := n/place%10
    let child := r+place*i
    have hr' : n%(place*10)=child := by rw [Nat.mod_mul,hr]
    have hm : n^2%(place*10)=child^2%(place*10) := by rw [Nat.pow_mod n,hr']
    have hd : n^2/place%10=child^2/place%10 := by
      simpa only [Nat.mod_mul_right_div_self] using congrArg (fun z => z / place) hm
    have hscale : place*10^ (fuel+1) = (place*10)*10^fuel := by rw [pow_succ', Nat.mul_assoc]
    rw [hscale] at hhigh
    have hlow := bad_div_pow_le (n^2/(place*10)) fuel
    rw [Nat.div_div_eq_div_mul] at hlow
    have hnz : 0<n^2/place := by
      apply Nat.pos_of_ne_zero
      intro hzero
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hzero] at hhigh
      simp [bad] at hhigh
    have hstep := bad_step hnz
    rw [hd, Nat.div_div_eq_div_mul] at hstep
    have good : 8 ≤ child^2/place%10 := by split at hstep <;> omega
    have hk := (List.all_eq_true.mp hc) i (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    change (if child^2/place%10 ≥ 8 then _ else _) = true at hk
    rw [if_pos good] at hk
    apply ih hk (by positivity) hr' _ (by omega) hhigh
    rw [← Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by decide : 0<10)]
    simpa [pow_succ] using hz

theorem band_cover (d lo n : ℕ) (hpref : prefixes d (10^d) lo 0 1 1) (hsuf : clean d 1 0)
    (lower : lo*10^d ≤ n^2) (upper : n < 10^d) (hn : 0<n) (hb : bad (n^2) ≤ 2) : n ∈ listed := by
  let h := n^2 / 10^d
  have pos : 0<10^d := by positivity
  have lower' : lo ≤ h := (Nat.le_div_iff_mul_le pos).mpr lower
  have upper' : h < 10^d := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    simpa [pow_two] using (Nat.pow_lt_pow_left upper (by decide : 2 ≠ 0))
  by_cases few : bad h ≤ 1
  · apply prefix_sound (rem:=h) hpref few upper' (by simpa using lower') (by simpa using upper') _ _ hn hb
    · simpa [h] using Nat.div_mul_le_self (n^2) (10^d)
    · simpa [h, Nat.mul_comm (10^d)] using Nat.lt_mul_div_succ (n^2) pos
  · exact clean_sound hsuf (by decide) hn (Nat.mod_one _) (by simpa using upper) hb (by simpa using hb)
      (by simpa [h] using (show 2 ≤ bad h by omega))

private theorem join_prefix (f p lo a place b : ℕ) (h : prefixOK p lo a)
    (hc : ∀ i : ℕ, i < 10 →
      let c := if i < 8 then 1 else 0
      (if c ≤ b then prefixes f p lo (a+place*i) (place*10) (b-c) else true) = true) :
    prefixes (f+1) p lo a place b := by
  simpa only [prefixes, Bool.and_eq_true, List.all_eq_true, List.mem_range] using And.intro h hc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_0_0 : prefixes 2 100 1 0 1 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s_2 : clean 2 1 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_0_0 : prefixes 3 1000 10 0 1 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s_3 : clean 3 1 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_4_0_0 : prefixes 4 10000 100 0 1 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s_4 : clean 4 1 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_5_0_0 : prefixes 5 100000 1000 0 1 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s_5 : clean 5 1 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_6_0_0 : prefixes 6 1000000 10000 0 1 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s_6 : clean 6 1 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_7_0_0 : prefixes 7 10000000 100000 0 1 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s_7 : clean 7 1 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_8_1_0 : prefixes 7 100000000 1000000 0 10 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_8_1_1 : prefixes 7 100000000 1000000 1 10 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_8_1_2 : prefixes 7 100000000 1000000 2 10 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_8_1_3 : prefixes 7 100000000 1000000 3 10 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_8_1_4 : prefixes 7 100000000 1000000 4 10 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_8_1_5 : prefixes 7 100000000 1000000 5 10 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_8_1_6 : prefixes 7 100000000 1000000 6 10 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_8_1_7 : prefixes 7 100000000 1000000 7 10 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_8_1_8 : prefixes 7 100000000 1000000 8 10 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_8_1_9 : prefixes 7 100000000 1000000 9 10 1 := by decide +kernel

private theorem p_8_0_0 : prefixes 8 100000000 1000000 0 1 1 := by
  apply join_prefix _ _ _ _ _ _ (by decide +kernel)
  intro i hi
  interval_cases i
  · exact p_8_1_0
  · exact p_8_1_1
  · exact p_8_1_2
  · exact p_8_1_3
  · exact p_8_1_4
  · exact p_8_1_5
  · exact p_8_1_6
  · exact p_8_1_7
  · exact p_8_1_8
  · exact p_8_1_9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s_8 : clean 8 1 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_80 : prefixes 7 1000000000 10000000 80 100 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_90 : prefixes 7 1000000000 10000000 90 100 0 := by decide +kernel

private theorem p_9_1_0 : prefixes 8 1000000000 10000000 0 10 0 := by
  apply join_prefix _ _ _ _ _ _ (by decide +kernel)
  intro i hi
  interval_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact p_9_2_80
  · exact p_9_2_90

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_81 : prefixes 7 1000000000 10000000 81 100 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_91 : prefixes 7 1000000000 10000000 91 100 0 := by decide +kernel

private theorem p_9_1_1 : prefixes 8 1000000000 10000000 1 10 0 := by
  apply join_prefix _ _ _ _ _ _ (by decide +kernel)
  intro i hi
  interval_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact p_9_2_81
  · exact p_9_2_91

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_82 : prefixes 7 1000000000 10000000 82 100 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_92 : prefixes 7 1000000000 10000000 92 100 0 := by decide +kernel

private theorem p_9_1_2 : prefixes 8 1000000000 10000000 2 10 0 := by
  apply join_prefix _ _ _ _ _ _ (by decide +kernel)
  intro i hi
  interval_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact p_9_2_82
  · exact p_9_2_92

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_83 : prefixes 7 1000000000 10000000 83 100 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_93 : prefixes 7 1000000000 10000000 93 100 0 := by decide +kernel

private theorem p_9_1_3 : prefixes 8 1000000000 10000000 3 10 0 := by
  apply join_prefix _ _ _ _ _ _ (by decide +kernel)
  intro i hi
  interval_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact p_9_2_83
  · exact p_9_2_93

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_84 : prefixes 7 1000000000 10000000 84 100 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_94 : prefixes 7 1000000000 10000000 94 100 0 := by decide +kernel

private theorem p_9_1_4 : prefixes 8 1000000000 10000000 4 10 0 := by
  apply join_prefix _ _ _ _ _ _ (by decide +kernel)
  intro i hi
  interval_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact p_9_2_84
  · exact p_9_2_94

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_85 : prefixes 7 1000000000 10000000 85 100 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_95 : prefixes 7 1000000000 10000000 95 100 0 := by decide +kernel

private theorem p_9_1_5 : prefixes 8 1000000000 10000000 5 10 0 := by
  apply join_prefix _ _ _ _ _ _ (by decide +kernel)
  intro i hi
  interval_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact p_9_2_85
  · exact p_9_2_95

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_86 : prefixes 7 1000000000 10000000 86 100 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_96 : prefixes 7 1000000000 10000000 96 100 0 := by decide +kernel

private theorem p_9_1_6 : prefixes 8 1000000000 10000000 6 10 0 := by
  apply join_prefix _ _ _ _ _ _ (by decide +kernel)
  intro i hi
  interval_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact p_9_2_86
  · exact p_9_2_96

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_87 : prefixes 7 1000000000 10000000 87 100 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_97 : prefixes 7 1000000000 10000000 97 100 0 := by decide +kernel

private theorem p_9_1_7 : prefixes 8 1000000000 10000000 7 10 0 := by
  apply join_prefix _ _ _ _ _ _ (by decide +kernel)
  intro i hi
  interval_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact p_9_2_87
  · exact p_9_2_97

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_8 : prefixes 7 1000000000 10000000 8 100 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_18 : prefixes 7 1000000000 10000000 18 100 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_28 : prefixes 7 1000000000 10000000 28 100 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_38 : prefixes 7 1000000000 10000000 38 100 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_48 : prefixes 7 1000000000 10000000 48 100 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_58 : prefixes 7 1000000000 10000000 58 100 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_68 : prefixes 7 1000000000 10000000 68 100 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_78 : prefixes 7 1000000000 10000000 78 100 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_88 : prefixes 7 1000000000 10000000 88 100 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_98 : prefixes 7 1000000000 10000000 98 100 1 := by decide +kernel

private theorem p_9_1_8 : prefixes 8 1000000000 10000000 8 10 1 := by
  apply join_prefix _ _ _ _ _ _ (by decide +kernel)
  intro i hi
  interval_cases i
  · exact p_9_2_8
  · exact p_9_2_18
  · exact p_9_2_28
  · exact p_9_2_38
  · exact p_9_2_48
  · exact p_9_2_58
  · exact p_9_2_68
  · exact p_9_2_78
  · exact p_9_2_88
  · exact p_9_2_98

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_9 : prefixes 7 1000000000 10000000 9 100 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_19 : prefixes 7 1000000000 10000000 19 100 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_29 : prefixes 7 1000000000 10000000 29 100 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_39 : prefixes 7 1000000000 10000000 39 100 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_49 : prefixes 7 1000000000 10000000 49 100 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_59 : prefixes 7 1000000000 10000000 59 100 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_69 : prefixes 7 1000000000 10000000 69 100 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_79 : prefixes 7 1000000000 10000000 79 100 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_89 : prefixes 7 1000000000 10000000 89 100 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_9_2_99 : prefixes 7 1000000000 10000000 99 100 1 := by decide +kernel

private theorem p_9_1_9 : prefixes 8 1000000000 10000000 9 10 1 := by
  apply join_prefix _ _ _ _ _ _ (by decide +kernel)
  intro i hi
  interval_cases i
  · exact p_9_2_9
  · exact p_9_2_19
  · exact p_9_2_29
  · exact p_9_2_39
  · exact p_9_2_49
  · exact p_9_2_59
  · exact p_9_2_69
  · exact p_9_2_79
  · exact p_9_2_89
  · exact p_9_2_99

private theorem p_9_0_0 : prefixes 9 1000000000 10000000 0 1 1 := by
  apply join_prefix _ _ _ _ _ _ (by decide +kernel)
  intro i hi
  interval_cases i
  · exact p_9_1_0
  · exact p_9_1_1
  · exact p_9_1_2
  · exact p_9_1_3
  · exact p_9_1_4
  · exact p_9_1_5
  · exact p_9_1_6
  · exact p_9_1_7
  · exact p_9_1_8
  · exact p_9_1_9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s_9 : clean 9 1 0 := by decide +kernel

end TwoExceptionSquaresCertificate
open TwoExceptionSquaresCertificate OMA.S_oeis_a360822
theorem OMA.solution : OMA.R_oeis_a360822_R2.H1 := by
  intro n h hn
  change n ∈ listed
  have hb : bad (n^2) ≤ 2 := hn.2
  have hpos := hn.1
  by_cases h₁ : n < 10
  · interval_cases n <;> decide +kernel

  by_cases h2 : n < 100
  · exact band_cover 2 1 n p_2_0_0 s_2 (Nat.pow_le_pow_left (show 10 ≤ n by omega) 2) h2 hpos hb

  by_cases h3 : n < 1000
  · exact band_cover 3 10 n p_3_0_0 s_3 (Nat.pow_le_pow_left (show 100 ≤ n by omega) 2) h3 hpos hb

  by_cases h4 : n < 10000
  · exact band_cover 4 100 n p_4_0_0 s_4 (Nat.pow_le_pow_left (show 1000 ≤ n by omega) 2) h4 hpos hb

  by_cases h5 : n < 100000
  · exact band_cover 5 1000 n p_5_0_0 s_5 (Nat.pow_le_pow_left (show 10000 ≤ n by omega) 2) h5 hpos hb

  by_cases h6 : n < 1000000
  · exact band_cover 6 10000 n p_6_0_0 s_6 (Nat.pow_le_pow_left (show 100000 ≤ n by omega) 2) h6 hpos hb

  by_cases h7 : n < 10000000
  · exact band_cover 7 100000 n p_7_0_0 s_7 (Nat.pow_le_pow_left (show 1000000 ≤ n by omega) 2) h7 hpos hb

  by_cases h8 : n < 100000000
  · exact band_cover 8 1000000 n p_8_0_0 s_8 (Nat.pow_le_pow_left (show 10000000 ≤ n by omega) 2) h8 hpos hb

  by_cases h9 : n < 1000000000
  · exact band_cover 9 10000000 n p_9_0_0 s_9 (Nat.pow_le_pow_left (show 100000000 ≤ n by omega) 2) h9 hpos hb

  have he : n=1000000000 := by omega
  subst n
  have no : ¬ HasSmallSquareDigitCount 1000000000 := by
    unfold HasSmallSquareDigitCount
    decide +kernel
  exact (no hn.2).elim
