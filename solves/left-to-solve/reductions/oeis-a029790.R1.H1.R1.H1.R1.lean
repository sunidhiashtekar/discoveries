import OMAReductions.R_oeis_a029790_R1_H1_R1

/-! Repeated terminal blocks, including an arbitrary short tail. Decimal
places are numbered from zero at the units digit. The certificate compares
an input digit with a (possibly differently positioned) digit of either power. -/
namespace OMA.R_oeis_a029790_R1_H1_R1_H1_R1

open OMA.S_oeis_a029790
open OMA.R_oeis_a029790_R1 (digit_at_mem)

/-- The low digits consist of copies of the upper part of code followed by
the final t digits of code. Leading zeros in either part are retained. -/
private def ending (w t copies code : ℕ) : ℕ :=
  match copies with
  | 0 => code % 10^t
  | c+1 => ending w t c code + (code / 10^t) * 10^(w*c+t)

private def place (n i : ℕ) := n / 10^i % 10

private def collision (s k r : ℕ) : Bool :=
  (List.range s).any fun i => (List.range k).any fun j =>
    place r i == place (r^2) j || place r i == place (r^3) j

private theorem place_congr {n r k i : ℕ} (h : n ≡ r [MOD 10^k]) (hi : i < k) :
    place n i = place r i := by
  have h' := h.of_dvd (pow_dvd_pow 10 (show i+1 ≤ k by omega))
  rw [pow_succ] at h'
  simpa [place, Nat.mod_mul_right_div_self] using congrArg (fun v : ℕ => v / 10^i) h'

private theorem excludes {n r s k : ℕ} (h : qualifies n) (hk : 10^(k-1) ≤ n)
    (hs : s ≤ k) (hr : n ≡ r [MOD 10^k]) : collision s k r = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨i, hi, yes⟩ := List.any_eq_true.mp bad
  obtain ⟨j, hj, hit⟩ := List.any_eq_true.mp yes
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp hj
  have bound {i : ℕ} (h : i < k) : 10^i ≤ n :=
    (Nat.pow_le_pow_right (by decide) (by omega)).trans hk
  have first := h.2 _ (digit_at_mem i n (bound (by omega)))
  rcases Bool.or_eq_true_iff.mp hit with sq | cu
  · have eq : place n i = place (n^2) j :=
      (place_congr hr (by omega)).trans ((beq_iff_eq.mp sq).trans (place_congr (hr.pow 2) hj').symm)
    apply first.1
    change place n i ∈ _
    rw [eq]
    exact digit_at_mem j _ ((bound hj').trans (Nat.le_pow (by decide : 0 < 2)))
  · have eq : place n i = place (n^3) j :=
      (place_congr hr (by omega)).trans ((beq_iff_eq.mp cu).trans (place_congr (hr.pow 3) hj').symm)
    apply first.2
    change place n i ∈ _
    rw [eq]
    exact digit_at_mem j _ ((bound hj').trans (Nat.le_pow (by decide : 0 < 3)))

/-- Each entry is (block width, tail width, number of copies, places tested). -/
private def windows : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1,0,6,6), (2,0,4,7), (3,0,4,11), (1,1,11,12), (2,1,6,12), (1,2,10,12)]

private def checked (p : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (w,t,c,k) := p
  decide (w+t ≤ k) && (List.range (10^(w+t))).all fun code =>
    collision (w+t) k (ending w t c code)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem finite_check : windows.all checked = true := by decide +kernel

private def AvoidsEndings (n : ℕ) : Prop :=
  ∀ w t c k, (w,t,c,k) ∈ windows → 10^(k-1) ≤ n →
    ∀ code < 10^(w+t), ¬ n ≡ ending w t c code [MOD 10^k]

theorem avoids_of_qualifies {n : ℕ} (hn : qualifies n) : AvoidsEndings n := by
  intro w t c k hwindow hsize code hcode same
  have hcheck := List.all_eq_true.mp finite_check _ hwindow
  change (_ && _) = true at hcheck
  simp only [Bool.and_eq_true] at hcheck
  obtain ⟨dim, allCodes⟩ := hcheck
  have yes := List.all_eq_true.mp allCodes code (List.mem_range.mpr hcode)
  have no := excludes hn hsize (of_decide_eq_true dim) same
  change collision (w+t) k (ending w t c code) = true at yes
  simp [yes] at no

/-- Repetition starts with a genuine width-w block. Copies counts only full
blocks; the tail can still have leading zeros. -/
private def RepeatedNumber (n : ℕ) : Prop :=
  ∃ w t c k, (w,t,c,k) ∈ windows ∧ ∃ code < 10^(w+t),
    10^(w-1) ≤ code / 10^t ∧ ∃ copies ≥ 2, n = ending w t copies code

private def solutions : List ℕ := [22,77,552,558,772,17177,575757,1717177]

private def shared (n : ℕ) : Bool :=
  let square := Nat.digits 10 (n^2)
  let cube := Nat.digits 10 (n^3)
  (Nat.digits 10 n).any fun d => square.contains d || cube.contains d

private theorem no_shared {n : ℕ} (h : qualifies n) : shared n = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨d,hd,hit⟩ := List.any_eq_true.mp bad
  obtain hs | hc := Bool.or_eq_true_iff.mp hit
  · exact (h.2 d hd).1 (List.contains_iff_mem.mp hs)
  · exact (h.2 d hd).2 (List.contains_iff_mem.mp hc)

private def shortCases (p : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (w,t,c,k) := p
  decide (k ≤ w*c+t) && (List.range (10^(w+t))).all fun code =>
    decide (code / 10^t < 10^(w-1)) || (List.range (c+1)).all fun copies =>
      let n := ending w t copies code
      decide (copies < 2) || solutions.contains n || shared n

private theorem ending_stable {w t c k code r : ℕ} (bound : k ≤ w*c+t) (long : c ≤ r) :
    ending w t r code ≡ ending w t c code [MOD 10^k] := by
  induction r, long using Nat.le_induction with
  | base => exact Nat.ModEq.refl _
  | succ r hr ih =>
    have le : k ≤ w*r+t := bound.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hr) _)
    have dv : 10^k ∣ (code / 10^t) * 10^(w*r+t) :=
      dvd_mul_of_dvd_right (pow_dvd_pow 10 le) _
    simpa only [ending, Nat.add_zero] using ih.add (Nat.modEq_zero_iff_dvd.mpr dv)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem finite_short : windows.all shortCases = true := by decide +kernel

theorem repeated_cases {n : ℕ} (hn : qualifies n) (rep : RepeatedNumber n) : n ∈ solutions := by
  obtain ⟨w,t,c,k,hw,code,hcode,hfirst,r,hr,rfl⟩ := rep
  have chk := List.all_eq_true.mp finite_short _ hw
  change (_ && _) = true at chk
  simp only [Bool.and_eq_true] at chk
  obtain ⟨hbound, codes⟩ := chk
  have bound : k ≤ w*c+t := of_decide_eq_true hbound
  by_cases small : r ≤ c
  · have entry := List.all_eq_true.mp codes code (List.mem_range.mpr hcode)
    have items := (Bool.or_eq_true_iff.mp entry).resolve_left (by simpa using hfirst)
    have test := List.all_eq_true.mp items r (List.mem_range.mpr (by omega))
    simpa [Nat.not_lt.mpr hr, no_shared hn] using test
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    have le : c ≤ a := by omega
    have p : 0 < code / 10^t := lt_of_lt_of_le (by positivity) hfirst
    have low : 10^(k-1) ≤ ending w t (a+1) code := by
      calc
        10^(k-1) ≤ 10^(w*a+t) := Nat.pow_le_pow_right (by decide)
          ((Nat.sub_le k 1).trans (bound.trans (Nat.add_le_add_right (Nat.mul_le_mul_left w le) t)))
        _ ≤ (code / 10^t) * 10^(w*a+t) := Nat.le_mul_of_pos_left _ p
        _ ≤ _ := Nat.le_add_left _ _
    exact False.elim ((avoids_of_qualifies hn w t c k hw low code hcode)
      (ending_stable bound (by omega)))

/-- Complete classification for arbitrary repetition counts in the six windows. -/
theorem periodic_classification (n : ℕ) :
    qualifies n ∧ RepeatedNumber n ↔ n ∈ solutions := by
  constructor
  · rintro ⟨hn,hr⟩
    exact repeated_cases hn hr
  intro h
  simp only [solutions, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first | (unfold qualifies; decide +kernel) | skip
  · exact ⟨1, 0, 6, 6, by decide, 2, by decide, by decide, 2, by decide, by decide⟩
  · exact ⟨1, 0, 6, 6, by decide, 7, by decide, by decide, 2, by decide, by decide⟩
  · exact ⟨1, 1, 11, 12, by decide, 52, by decide, by decide, 2, by decide, by decide⟩
  · exact ⟨1, 1, 11, 12, by decide, 58, by decide, by decide, 2, by decide, by decide⟩
  · exact ⟨1, 1, 11, 12, by decide, 72, by decide, by decide, 2, by decide, by decide⟩
  · exact ⟨2, 1, 6, 12, by decide, 177, by decide, by decide, 2, by decide, by decide⟩
  · exact ⟨2, 0, 4, 7, by decide, 57, by decide, by decide, 3, by decide, by decide⟩
  · exact ⟨2, 1, 6, 12, by decide, 177, by decide, by decide, 3, by decide, by decide⟩

private def listed : List ℕ :=
  [2,3,7,8,22,47,53,77,92,157,187,188,192,552,558,577,707,772,922,
   2522,8338,17177,66888,575757,929522,1717177,8888588]

private def alphabet (n : ℕ) :=
  (List.range 10).filter (fun d => (Nat.digits 10 n).contains d)

private def withZero : List (List ℕ) := [[0,7],[0,8]]
private def withoutZero : List (List ℕ) :=
  [[1,2],[1,7],[1,8],[2,5],[2,6],[2,7],[3,8],[4,7],[5,7],[5,8],[6,8],[7,8]]

def H1 : Prop := ∀ n : ℕ, qualifies n → alphabet n ∈ withZero →
    AvoidsEndings n → ¬ RepeatedNumber n → n ∈ listed

def H2 : Prop := ∀ n : ℕ, qualifies n → alphabet n ∈ withoutZero →
    AvoidsEndings n → ¬ RepeatedNumber n → n ∈ listed

theorem main : H1 → H2 → OMA.R_oeis_a029790_R1_H1_R1.H1 := by
  intro zero nonzero n hn ha
  by_cases h : RepeatedNumber n
  · have sub : ∀ m ∈ solutions, m ∈ listed := by decide
    exact sub _ (repeated_cases hn h)
  change alphabet n ∈ withZero ++ withoutZero at ha
  rcases List.mem_append.mp ha with hz | hp
  · exact zero n hn hz (avoids_of_qualifies hn) h
  · exact nonzero n hn hp (avoids_of_qualifies hn) h

end OMA.R_oeis_a029790_R1_H1_R1_H1_R1
