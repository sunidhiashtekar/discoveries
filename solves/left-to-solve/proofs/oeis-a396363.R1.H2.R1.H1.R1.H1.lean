import OMAReductions.R_oeis_a396363_R1_H2_R1_H1_R1


open OMA.S_oeis_a396363

private def witness : ℕ → ℕ
  | 121 | 122 | 123 => 228641702123532962158042909076360905579712138696521437282555541191169506
  | 124 => 54204273266104842101780561787405780745155050380213655157871768302266425656
  | 125 => 172038749508418733379393020678760486871081559525645208404570899237785756774
  | 126 | 127 | 128 | 129 => 964704478188864914805829642209669203449478034086162880255130426016435055954
  | 130 => 415649693094403148031552738465006369656322579226084735678151646019063202683464
  | 131 | 132 => 875007578587689610490189767152385424907573217378498825389432348260941192111842
  | 133 => 29457188380294425019249241851367371827884161707013401617720411780491811565415074
  | 134 => 48307076902100100031158492071888880069376650764474129225124151339224062476413840
  | 135 => 282064039142180118964008066295367276072697264074784084225872806386224086597030836
  | _ => 0

private def valid (k : ℕ) : Bool :=
  decide (witness k < 4^(k-1) ∧ k ≤ (Nat.digits 2 (witness k)).length ∧
    k ≤ (Nat.digits 3 (witness k)).length ∧
    (Nat.digits 2 (witness k)).take k = (Nat.digits 3 (witness k)).take k)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked : (List.range 15).all (fun i => valid (121+i)) = true := by
  decide +kernel

private theorem finite_cover : OMA.R_oeis_a396363_R1_H2_R1_H1_R1.H1 := by
  intro k hlo hhi
  have idx : k-121 ∈ List.range 15 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp checked (k-121) idx
  rw [show 121+(k-121)=k by omega] at h
  have q := of_decide_eq_true h
  exact ⟨witness k,q.1,by decide,by decide,q.2⟩


/-- Any later record involving a base pair other than (2,3) starts at or above
this bound. The earlier witnesses through length 120 are from the parent reduction. -/
theorem matchingSuffixRecordBound {n : ℕ} (later : 65664 < n) (rec : OtherBaseRecord n) :
    4^135 ≤ n := by
  obtain ⟨pos,u,v,k,sh,other,_,earlier⟩ := rec
  have seed : SharesDigits 65664 3 4 9 := by unfold SharesDigits; decide
  have ten := earlier 65664 (by decide) later 3 4 9 seed
  have four : 4 ≤ v := by have := sh.1; have := sh.2.1; omega
  have vlen : k-1 < (Nat.digits v n).length := by have := sh.2.2.2.1; omega
  have size : 4^(k-1) ≤ n :=
    (Nat.pow_le_pow_left four _).trans ((Nat.lt_digits_length_iff (by omega : 1<v) n).mp vlen)
  by_cases big : 135 < k
  · exact (Nat.pow_le_pow_right (by decide : 0<4) (by omega : 135 ≤ k-1)).trans size
  obtain ⟨m,mb,ms⟩ : ∃ m, m < 4^(k-1) ∧ SharesDigits m 2 3 k := by
    by_cases old : k ≤ 120
    · obtain ⟨m,_,b,s⟩ := OMA.R_oeis_a396363_R1_H2_R1.short_witness k (by omega) old
      exact ⟨m,b,s⟩
    · exact finite_cover k (by omega) (by omega)
  have lower := ((OMA.R_oeis_a396363_R1_H2_R1.binary_witness_iff (by omega : 0 < k)).mp ms).1
  have mp : 0 < m := (by positivity : 0 < 3^(k-1)).trans_le lower
  exact False.elim ((Nat.lt_irrefl k) (earlier m mp (mb.trans_le size) 2 3 k ms))

theorem OMA.solution : OMA.R_oeis_a396363_R1_H2_R1_H1_R1.H1 := finite_cover
