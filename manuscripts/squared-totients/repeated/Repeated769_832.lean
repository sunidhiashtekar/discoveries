import Repeated
namespace TotientCounterexample.RepeatedRange_769_832
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def residue (a e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let half := residue a (e / 2) m
    (half * half * (if e % 2 = 0 then 1 else a)) % m
termination_by e
decreasing_by omega

theorem residue_correct (a e m : ℕ) : residue a e m = a ^ e % m := by
  by_cases he : e = 0
  · subst e
    rw [residue, if_pos rfl, pow_zero]
  rw [residue, if_neg he, residue_correct a (e / 2) m]
  have hsplit : e / 2 + e / 2 + e % 2 = e := by omega
  have hpower : a ^ e = a ^ (e / 2) * a ^ (e / 2) * a ^ (e % 2) := by
    rw [← pow_add, ← pow_add, hsplit]
  rw [hpower]
  have hbit : e % 2 = 0 ∨ e % 2 = 1 := by omega
  have hfactor : (if e % 2 = 0 then 1 else a) = a ^ (e % 2) := by
    rcases hbit with h | h <;> simp [h]
  rw [hfactor]
  exact ((Nat.mod_modEq (a ^ (e / 2)) m).mul (Nat.mod_modEq (a ^ (e / 2)) m)).mul
    (Nat.ModEq.refl _)
termination_by e
decreasing_by omega

theorem mem_factors_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hprime : ∀ r ∈ factors, Nat.Prime r) (hd : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons r rest ih =>
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have hr := hprime r List.mem_cons_self
      have h := (Nat.dvd_prime hr).1 hd
      exact List.mem_cons.mpr (Or.inl (h.resolve_left hq.ne_one))
    · exact List.mem_cons.mpr (Or.inr (ih (fun s hs => hprime s (List.mem_cons_of_mem _ hs)) hd))

theorem prime_of_lucas_residues (p a : ℕ) (factors : List ℕ)
    (hprod : factors.prod = p - 1)
    (hprime : ∀ r ∈ factors, Nat.Prime r)
    (hone : residue a (p - 1) p = 1 % p)
    (hproper : ∀ r ∈ factors, residue a ((p - 1) / r) p ≠ 1 % p) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · have hcast : ((1 : ℕ) : ZMod p) = 1 := Nat.cast_one
    rw [← hcast, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
    exact (residue_correct a (p - 1) p).symm.trans hone
  · intro q hq hd heq
    rw [← hprod] at hd
    have hmem := mem_factors_of_prime_dvd_prod hq factors hprime hd
    have hcast : ((1 : ℕ) : ZMod p) = 1 := Nat.cast_one
    rw [← hcast, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff] at heq
    exact hproper q hmem ((residue_correct a ((p - 1) / q) p).trans heq)


private theorem certP2 : Nat.Prime 2 := by norm_num
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP1153 : Nat.Prime 1153 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP68993 : Nat.Prime 68993 := by norm_num
private theorem certP13246657 : Nat.Prime 13246657 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 3, 68993]
  · decide
  · simp [certP2, certP3, certP68993]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP557 : Nat.Prime 557 := by norm_num
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP373 : Nat.Prime 373 := by norm_num
private theorem certP4893761 : Nat.Prime 4893761 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 5, 41, 373]
  · decide
  · simp [certP2, certP5, certP41, certP373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP58725133 : Nat.Prime 58725133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 4893761]
  · decide
  · simp [certP2, certP3, certP4893761]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP397 : Nat.Prime 397 := by norm_num
private theorem certP66653 : Nat.Prime 66653 := by norm_num
private theorem certP52922483 : Nat.Prime 52922483 := by
  apply prime_of_lucas_residues _ 2 [2, 397, 66653]
  · decide
  · simp [certP2, certP397, certP66653]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1855727491665245667857 : Nat.Prime 1855727491665245667857 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 67, 557, 58725133, 52922483]
  · decide
  · simp [certP2, certP67, certP557, certP58725133, certP52922483]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row769 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (769*q^2) := by
  apply repeatCertificate 769 1 769 482254 768 769 1 [(2,4), (5,1), (13,1), (1153,1), (13246657,1), (1855727491665245667857,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP1153, certP13246657, certP1855727491665245667857]
  · decide +kernel
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP547021 : Nat.Prime 547021 := by norm_num
private theorem certP682151 : Nat.Prime 682151 := by norm_num
private theorem certP8185813 : Nat.Prime 8185813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 682151]
  · decide
  · simp [certP2, certP3, certP682151]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP12511 : Nat.Prime 12511 := by norm_num
private theorem certP998017 : Nat.Prime 998017 := by norm_num
private theorem certP17280887910809 : Nat.Prime 17280887910809 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 173, 12511, 998017]
  · decide
  · simp [certP2, certP173, certP12511, certP998017]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row770 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (770*q^2) := by
  apply repeatCertificate 770 2 385 241127 240 1203125 6 [(2,4), (37,1), (547021,1), (8185813,1), (17280887910809,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP547021, certP8185813, certP17280887910809]
  · decide +kernel
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP1289 : Nat.Prime 1289 := by norm_num
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP4691 : Nat.Prime 4691 := by norm_num
private theorem certP8377 : Nat.Prime 8377 := by norm_num
private theorem certP235779043 : Nat.Prime 235779043 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 4691, 8377]
  · decide
  · simp [certP2, certP3, certP4691, certP8377]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9331191405769 : Nat.Prime 9331191405769 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 17, 97, 235779043]
  · decide
  · simp [certP2, certP3, certP17, certP97, certP235779043]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP599 : Nat.Prime 599 := by norm_num
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP47419 : Nat.Prime 47419 := by norm_num
private theorem certP1138057 : Nat.Prime 1138057 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 47419]
  · decide
  · simp [certP2, certP3, certP47419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP471155599 : Nat.Prime 471155599 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 23, 1138057]
  · decide
  · simp [certP2, certP3, certP23, certP1138057]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP777804393675557 : Nat.Prime 777804393675557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 53, 599, 471155599]
  · decide
  · simp [certP2, certP13, certP53, certP599, certP471155599]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row771 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (771*q^2) := by
  apply repeatCertificate 771 1 771 482254 512 771 1 [(2,4), (61,1), (1289,1), (9331191405769,1), (777804393675557,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP1289, certP9331191405769, certP777804393675557]
  · decide +kernel
private theorem certP21977 : Nat.Prime 21977 := by norm_num
private theorem certP251 : Nat.Prime 251 := by norm_num
private theorem certP907 : Nat.Prime 907 := by norm_num
private theorem certP359 : Nat.Prime 359 := by norm_num
private theorem certP941 : Nat.Prime 941 := by norm_num
private theorem certP11485847 : Nat.Prime 11485847 := by
  apply prime_of_lucas_residues _ 5 [2, 17, 359, 941]
  · decide
  · simp [certP2, certP17, certP359, certP941]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP538127 : Nat.Prime 538127 := by norm_num
private theorem certP19417774669 : Nat.Prime 19417774669 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 31, 97, 538127]
  · decide
  · simp [certP2, certP3, certP31, certP97, certP538127]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP77671098677 : Nat.Prime 77671098677 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 19417774669]
  · decide
  · simp [certP2, certP19417774669]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4061939770189935509125661 : Nat.Prime 4061939770189935509125661 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 251, 907, 11485847, 77671098677]
  · decide
  · simp [certP2, certP5, certP251, certP907, certP11485847, certP77671098677]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row772 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (772*q^2) := by
  apply repeatCertificate 772 2 386 241127 384 98816 9 [(13,1), (21977,1), (4061939770189935509125661,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP21977, certP4061939770189935509125661]
  · decide +kernel
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP7207 : Nat.Prime 7207 := by norm_num
private theorem certP34017041 : Nat.Prime 34017041 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 59, 7207]
  · decide
  · simp [certP2, certP5, certP59, certP7207]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP661 : Nat.Prime 661 := by norm_num
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP2861 : Nat.Prime 2861 := by norm_num
private theorem certP292302649 : Nat.Prime 292302649 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 3, 3, 3, 11, 43, 2861]
  · decide
  · simp [certP2, certP3, certP11, certP43, certP2861]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP3529 : Nat.Prime 3529 := by norm_num
private theorem certP2470301 : Nat.Prime 2470301 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 7, 3529]
  · decide
  · simp [certP2, certP5, certP7, certP3529]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP156903638317 : Nat.Prime 156903638317 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 67, 79, 2470301]
  · decide
  · simp [certP2, certP3, certP67, certP79, certP2470301]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP55295788950759604297415713 : Nat.Prime 55295788950759604297415713 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 19, 661, 292302649, 156903638317]
  · decide
  · simp [certP2, certP3, certP19, certP661, certP292302649, certP156903638317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row773 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (773*q^2) := by
  apply repeatCertificate 773 1 773 482254 772 773 1 [(2,4), (34017041,1), (55295788950759604297415713,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP34017041, certP55295788950759604297415713]
  · decide +kernel
private theorem certP55697 : Nat.Prime 55697 := by norm_num
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP337 : Nat.Prime 337 := by norm_num
private theorem certP1129 : Nat.Prime 1129 := by norm_num
private theorem certP1521893 : Nat.Prime 1521893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 337, 1129]
  · decide
  · simp [certP2, certP337, certP1129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP249703 : Nat.Prime 249703 := by norm_num
private theorem certP31110264639653856661 : Nat.Prime 31110264639653856661 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 3, 5, 19, 79, 101, 1521893, 249703]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP79, certP101, certP1521893, certP249703]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row774 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (774*q^2) := by
  apply repeatCertificate 774 2 387 241127 252 2539107 5 [(2,4), (5,1), (13,2), (55697,1), (31110264639653856661,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP55697, certP31110264639653856661]
  · decide +kernel
private theorem certP853 : Nat.Prime 853 := by norm_num
private theorem certP2909 : Nat.Prime 2909 := by norm_num
private theorem certP1780309 : Nat.Prime 1780309 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 3, 17, 2909]
  · decide
  · simp [certP2, certP3, certP17, certP2909]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP63629 : Nat.Prime 63629 := by norm_num
private theorem certP115041233 : Nat.Prime 115041233 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 113, 63629]
  · decide
  · simp [certP2, certP113, certP63629]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6869 : Nat.Prime 6869 := by norm_num
private theorem certP33547 : Nat.Prime 33547 := by norm_num
private theorem certP12904323209 : Nat.Prime 12904323209 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 6869, 33547]
  · decide
  · simp [certP2, certP7, certP6869, certP33547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row775 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (775*q^2) := by
  apply repeatCertificate 775 1 775 482254 600 302734375 5 [(2,4), (853,1), (1780309,1), (115041233,1), (12904323209,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP853, certP1780309, certP115041233, certP12904323209]
  · decide +kernel
private theorem certP977 : Nat.Prime 977 := by norm_num
private theorem certP1493 : Nat.Prime 1493 := by norm_num
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP1721 : Nat.Prime 1721 := by norm_num
private theorem certP5424593 : Nat.Prime 5424593 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 197, 1721]
  · decide
  · simp [certP2, certP197, certP1721]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP65095117 : Nat.Prime 65095117 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5424593]
  · decide
  · simp [certP2, certP3, certP5424593]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP859 : Nat.Prime 859 := by norm_num
private theorem certP1741 : Nat.Prime 1741 := by norm_num
private theorem certP823 : Nat.Prime 823 := by norm_num
private theorem certP1985077 : Nat.Prime 1985077 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 67, 823]
  · decide
  · simp [certP2, certP3, certP67, certP823]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP154373459238077 : Nat.Prime 154373459238077 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 13, 859, 1741, 1985077]
  · decide
  · simp [certP2, certP13, certP859, certP1741, certP1985077]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row776 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (776*q^2) := by
  apply repeatCertificate 776 2 388 241127 384 1589248 7 [(5,1), (977,1), (1493,1), (65095117,1), (154373459238077,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP977, certP1493, certP65095117, certP154373459238077]
  · decide +kernel
private theorem certP77359 : Nat.Prime 77359 := by norm_num
private theorem certP1392463 : Nat.Prime 1392463 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 3, 77359]
  · decide
  · simp [certP2, certP3, certP77359]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5569853 : Nat.Prime 5569853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1392463]
  · decide
  · simp [certP2, certP1392463]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP42083 : Nat.Prime 42083 := by norm_num
private theorem certP7487070697 : Nat.Prime 7487070697 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 7, 353, 42083]
  · decide
  · simp [certP2, certP3, certP7, certP353, certP42083]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP263 : Nat.Prime 263 := by norm_num
private theorem certP2029 : Nat.Prime 2029 := by norm_num
private theorem certP10099 : Nat.Prime 10099 := by norm_num
private theorem certP114054892780973 : Nat.Prime 114054892780973 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 11, 13, 37, 263, 2029, 10099]
  · decide
  · simp [certP2, certP11, certP13, certP37, certP263, certP2029, certP10099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row777 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (777*q^2) := by
  apply repeatCertificate 777 1 777 482254 432 62937 5 [(2,4), (5569853,1), (7487070697,1), (114054892780973,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5569853, certP7487070697, certP114054892780973]
  · decide +kernel
private theorem certP389 : Nat.Prime 389 := by norm_num
private theorem certP4733353 : Nat.Prime 4733353 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 13, 13, 389]
  · decide
  · simp [certP2, certP3, certP13, certP389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP283 : Nat.Prime 283 := by norm_num
private theorem certP857 : Nat.Prime 857 := by norm_num
private theorem certP142608229 : Nat.Prime 142608229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 7, 283, 857]
  · decide
  · simp [certP2, certP3, certP7, certP283, certP857]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP570432917 : Nat.Prime 570432917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 142608229]
  · decide
  · simp [certP2, certP142608229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP21739 : Nat.Prime 21739 := by norm_num
private theorem certP2043467 : Nat.Prime 2043467 := by
  apply prime_of_lucas_residues _ 2 [2, 47, 21739]
  · decide
  · simp [certP2, certP47, certP21739]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4119629473 : Nat.Prime 4119629473 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 3, 7, 2043467]
  · decide
  · simp [certP2, certP3, certP7, certP2043467]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row778 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (778*q^2) := by
  apply repeatCertificate 778 2 389 241127 388 389 1 [(2,4), (17,2), (53,1), (113,1), (4733353,1), (570432917,1), (4119629473,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP53, certP113, certP4733353, certP570432917, certP4119629473]
  · decide +kernel
private theorem certP593 : Nat.Prime 593 := by norm_num
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP1009 : Nat.Prime 1009 := by norm_num
private theorem certP9750977 : Nat.Prime 9750977 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 151, 1009]
  · decide
  · simp [certP2, certP151, certP1009]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP359621 : Nat.Prime 359621 := by norm_num
private theorem certP3329 : Nat.Prime 3329 := by norm_num
private theorem certP251297 : Nat.Prime 251297 := by norm_num
private theorem certP62160327346753 : Nat.Prime 62160327346753 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 3, 3, 3, 43, 3329, 251297]
  · decide
  · simp [certP2, certP3, certP43, certP3329, certP251297]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP262884910789815928808881 : Nat.Prime 262884910789815928808881 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 5, 7, 7, 359621, 62160327346753]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP359621, certP62160327346753]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row779 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (779*q^2) := by
  apply repeatCertificate 779 1 779 482254 720 779 1 [(2,4), (593,1), (9750977,1), (262884910789815928808881,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP593, certP9750977, certP262884910789815928808881]
  · decide +kernel
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP6377389 : Nat.Prime 6377389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 19, 83, 337]
  · decide
  · simp [certP2, certP3, certP19, certP83, certP337]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP60727 : Nat.Prime 60727 := by norm_num
private theorem certP2503 : Nat.Prime 2503 := by norm_num
private theorem certP32831 : Nat.Prime 32831 := by norm_num
private theorem certP10111949 : Nat.Prime 10111949 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 11, 32831]
  · decide
  · simp [certP2, certP7, certP11, certP32831]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2277918751231 : Nat.Prime 2277918751231 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5, 2503, 10111949]
  · decide
  · simp [certP2, certP3, certP5, certP2503, certP10111949]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53672494738329915557 : Nat.Prime 53672494738329915557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 97, 60727, 2277918751231]
  · decide
  · simp [certP2, certP97, certP60727, certP2277918751231]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row780 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (780*q^2) := by
  apply repeatCertificate 780 2 390 241127 192 8087040 9 [(17,1), (6377389,1), (53672494738329915557,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP6377389, certP53672494738329915557]
  · decide +kernel
private theorem certP5501 : Nat.Prime 5501 := by norm_num
private theorem certP349 : Nat.Prime 349 := by norm_num
private theorem certP2203 : Nat.Prime 2203 := by norm_num
private theorem certP1882137457 : Nat.Prime 1882137457 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 17, 349, 2203]
  · decide
  · simp [certP2, certP3, certP17, certP349, certP2203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7528549829 : Nat.Prime 7528549829 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1882137457]
  · decide
  · simp [certP2, certP1882137457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5119413883721 : Nat.Prime 5119413883721 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 17, 7528549829]
  · decide
  · simp [certP2, certP5, certP17, certP7528549829]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP419 : Nat.Prime 419 := by norm_num
private theorem certP11243 : Nat.Prime 11243 := by norm_num
private theorem certP20443 : Nat.Prime 20443 := by norm_num
private theorem certP1240385627271281 : Nat.Prime 1240385627271281 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 7, 23, 419, 11243, 20443]
  · decide
  · simp [certP2, certP5, certP7, certP23, certP419, certP11243, certP20443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2480771254542563 : Nat.Prime 2480771254542563 := by
  apply prime_of_lucas_residues _ 2 [2, 1240385627271281]
  · decide
  · simp [certP2, certP1240385627271281]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP49615425090851261 : Nat.Prime 49615425090851261 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 2480771254542563]
  · decide
  · simp [certP2, certP5, certP2480771254542563]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row781 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (781*q^2) := by
  apply repeatCertificate 781 1 781 482254 700 781 1 [(2,4), (5501,1), (5119413883721,1), (49615425090851261,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5501, certP5119413883721, certP49615425090851261]
  · decide +kernel
private theorem certP1319033 : Nat.Prime 1319033 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 13, 1153]
  · decide
  · simp [certP2, certP11, certP13, certP1153]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP72271 : Nat.Prime 72271 := by norm_num
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP390463 : Nat.Prime 390463 := by norm_num
private theorem certP9371113 : Nat.Prime 9371113 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 390463]
  · decide
  · simp [certP2, certP3, certP390463]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2736364997 : Nat.Prime 2736364997 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 73, 9371113]
  · decide
  · simp [certP2, certP73, certP9371113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11074550743098473 : Nat.Prime 11074550743098473 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 72271, 2736364997]
  · decide
  · simp [certP2, certP7, certP72271, certP2736364997]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2923681396177996873 : Nat.Prime 2923681396177996873 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 11, 11074550743098473]
  · decide
  · simp [certP2, certP3, certP11, certP11074550743098473]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP943799438863011526566877 : Nat.Prime 943799438863011526566877 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 3, 7, 7, 61, 2923681396177996873]
  · decide
  · simp [certP2, certP3, certP7, certP61, certP2923681396177996873]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row782 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (782*q^2) := by
  apply repeatCertificate 782 2 391 241127 352 391 1 [(2,4), (13,1), (1319033,1), (943799438863011526566877,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP1319033, certP943799438863011526566877]
  · decide +kernel
private theorem certP1669 : Nat.Prime 1669 := by norm_num
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP260941 : Nat.Prime 260941 := by norm_num
private theorem certP49578791 : Nat.Prime 49578791 := by
  apply prime_of_lucas_residues _ 19 [2, 5, 19, 260941]
  · decide
  · simp [certP2, certP5, certP19, certP260941]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33118632389 : Nat.Prime 33118632389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 167, 49578791]
  · decide
  · simp [certP2, certP167, certP49578791]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP5527 : Nat.Prime 5527 := by norm_num
private theorem certP8233 : Nat.Prime 8233 := by norm_num
private theorem certP10556879513 : Nat.Prime 10556879513 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 29, 5527, 8233]
  · decide
  · simp [certP2, certP29, certP5527, certP8233]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP63341277079 : Nat.Prime 63341277079 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 10556879513]
  · decide
  · simp [certP2, certP3, certP10556879513]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1547047351377497 : Nat.Prime 1547047351377497 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 43, 71, 63341277079]
  · decide
  · simp [certP2, certP43, certP71, certP63341277079]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row783 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (783*q^2) := by
  apply repeatCertificate 783 1 783 482254 504 5137263 4 [(2,4), (1669,1), (33118632389,1), (1547047351377497,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1669, certP33118632389, certP1547047351377497]
  · decide +kernel
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP60761 : Nat.Prime 60761 := by norm_num
private theorem certP439 : Nat.Prime 439 := by norm_num
private theorem certP617 : Nat.Prime 617 := by norm_num
private theorem certP1625179 : Nat.Prime 1625179 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 439, 617]
  · decide
  · simp [certP2, certP3, certP439, certP617]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP45505013 : Nat.Prime 45505013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 1625179]
  · decide
  · simp [certP2, certP7, certP1625179]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15653724473 : Nat.Prime 15653724473 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 43, 45505013]
  · decide
  · simp [certP2, certP43, certP45505013]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row784 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (784*q^2) := by
  apply repeatCertificate 784 2 392 241127 336 246727835648 7 [(5,1), (17,1), (29,1), (109,1), (1493,1), (60761,1), (15653724473,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP17, certP29, certP109, certP1493, certP60761, certP15653724473]
  · decide +kernel
private theorem certP3797 : Nat.Prime 3797 := by norm_num
private theorem certP3739 : Nat.Prime 3739 := by norm_num
private theorem certP1009531 : Nat.Prime 1009531 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 5, 3739]
  · decide
  · simp [certP2, certP3, certP5, certP3739]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6057187 : Nat.Prime 6057187 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 1009531]
  · decide
  · simp [certP2, certP3, certP1009531]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP727 : Nat.Prime 727 := by norm_num
private theorem certP3637 : Nat.Prime 3637 := by norm_num
private theorem certP37571 : Nat.Prime 37571 := by norm_num
private theorem certP21590024867 : Nat.Prime 21590024867 := by
  apply prime_of_lucas_residues _ 2 [2, 79, 3637, 37571]
  · decide
  · simp [certP2, certP79, certP3637, certP37571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1600986703987519 : Nat.Prime 1600986703987519 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 17, 727, 21590024867]
  · decide
  · simp [certP2, certP3, certP17, certP727, certP21590024867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2414593906984141485628204577 : Nat.Prime 2414593906984141485628204577 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 31, 251, 6057187, 1600986703987519]
  · decide
  · simp [certP2, certP31, certP251, certP6057187, certP1600986703987519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row785 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (785*q^2) := by
  apply repeatCertificate 785 1 785 482254 624 785 1 [(2,4), (109,1), (3797,1), (2414593906984141485628204577,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP109, certP3797, certP2414593906984141485628204577]
  · decide +kernel
private theorem certP195253 : Nat.Prime 195253 := by norm_num
private theorem certP1073651 : Nat.Prime 1073651 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 5, 109, 197]
  · decide
  · simp [certP2, certP5, certP109, certP197]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1997459 : Nat.Prime 1997459 := by
  apply prime_of_lucas_residues _ 2 [2, 23, 173, 251]
  · decide
  · simp [certP2, certP23, certP173, certP251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP5519 : Nat.Prime 5519 := by norm_num
private theorem certP172424599 : Nat.Prime 172424599 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 41, 127, 5519]
  · decide
  · simp [certP2, certP3, certP41, certP127, certP5519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6064810461345039105906835933 : Nat.Prime 6064810461345039105906835933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 195253, 1073651, 1997459, 172424599]
  · decide
  · simp [certP2, certP3, certP7, certP195253, certP1073651, certP1997459, certP172424599]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row786 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (786*q^2) := by
  apply repeatCertificate 786 2 393 241127 260 393 1 [(2,4), (17,1), (101,1), (6064810461345039105906835933,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP101, certP6064810461345039105906835933]
  · decide +kernel
private theorem certP4561 : Nat.Prime 4561 := by norm_num
private theorem certP314711 : Nat.Prime 314711 := by norm_num
private theorem certP431 : Nat.Prime 431 := by norm_num
private theorem certP53861 : Nat.Prime 53861 := by norm_num
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP29669 : Nat.Prime 29669 := by norm_num
private theorem certP7713941 : Nat.Prime 7713941 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 13, 29669]
  · decide
  · simp [certP2, certP5, certP13, certP29669]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7929931349 : Nat.Prime 7929931349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 257, 7713941]
  · decide
  · simp [certP2, certP257, certP7713941]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP368172295918877519 : Nat.Prime 368172295918877519 := by
  apply prime_of_lucas_residues _ 11 [2, 431, 53861, 7929931349]
  · decide
  · simp [certP2, certP431, certP53861, certP7929931349]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP141378161632848967297 : Nat.Prime 141378161632848967297 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 368172295918877519]
  · decide
  · simp [certP2, certP3, certP368172295918877519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2021220357521815638398003471762521 : Nat.Prime 2021220357521815638398003471762521 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 83, 4561, 314711, 141378161632848967297]
  · decide
  · simp [certP2, certP3, certP5, certP83, certP4561, certP314711, certP141378161632848967297]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row787 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (787*q^2) := by
  apply repeatCertificate 787 1 787 482254 786 787 1 [(2,4), (2021220357521815638398003471762521,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2021220357521815638398003471762521]
  · decide +kernel
private theorem certP435997 : Nat.Prime 435997 := by norm_num
private theorem certP697519 : Nat.Prime 697519 := by norm_num
private theorem certP39097334989 : Nat.Prime 39097334989 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 173, 697519]
  · decide
  · simp [certP2, certP3, certP173, certP697519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13789 : Nat.Prime 13789 := by norm_num
private theorem certP7501217 : Nat.Prime 7501217 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 17, 13789]
  · decide
  · simp [certP2, certP17, certP13789]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1211746594181 : Nat.Prime 1211746594181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 41, 197, 7501217]
  · decide
  · simp [certP2, certP5, certP41, certP197, certP7501217]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row788 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (788*q^2) := by
  apply repeatCertificate 788 2 394 241127 392 100864 9 [(61,1), (435997,1), (39097334989,1), (1211746594181,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP61, certP435997, certP39097334989, certP1211746594181]
  · decide +kernel
private theorem certP653 : Nat.Prime 653 := by norm_num
private theorem certP876121 : Nat.Prime 876121 := by norm_num
private theorem certP16427 : Nat.Prime 16427 := by norm_num
private theorem certP91662661 : Nat.Prime 91662661 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 31, 16427]
  · decide
  · simp [certP2, certP3, certP5, certP31, certP16427]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1871 : Nat.Prime 1871 := by norm_num
private theorem certP158447507 : Nat.Prime 158447507 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 23, 263, 1871]
  · decide
  · simp [certP2, certP7, certP23, certP263, certP1871]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12675800561 : Nat.Prime 12675800561 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 158447507]
  · decide
  · simp [certP2, certP5, certP158447507]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP25351601123 : Nat.Prime 25351601123 := by
  apply prime_of_lucas_residues _ 2 [2, 12675800561]
  · decide
  · simp [certP2, certP12675800561]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP912657640429 : Nat.Prime 912657640429 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 25351601123]
  · decide
  · simp [certP2, certP3, certP25351601123]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21903783370297 : Nat.Prime 21903783370297 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 912657640429]
  · decide
  · simp [certP2, certP3, certP912657640429]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row789 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (789*q^2) := by
  apply repeatCertificate 789 1 789 482254 524 789 1 [(2,4), (5,1), (109,1), (653,1), (876121,1), (91662661,1), (21903783370297,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP109, certP653, certP876121, certP91662661, certP21903783370297]
  · decide +kernel
private theorem certP176081 : Nat.Prime 176081 := by norm_num
private theorem certP3697 : Nat.Prime 3697 := by norm_num
private theorem certP1941901009 : Nat.Prime 1941901009 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 31, 353, 3697]
  · decide
  · simp [certP2, certP3, certP31, certP353, certP3697]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1559 : Nat.Prime 1559 := by norm_num
private theorem certP26723 : Nat.Prime 26723 := by norm_num
private theorem certP2137841 : Nat.Prime 2137841 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 26723]
  · decide
  · simp [certP2, certP5, certP26723]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP55583867 : Nat.Prime 55583867 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 2137841]
  · decide
  · simp [certP2, certP13, certP2137841]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1367419823744341 : Nat.Prime 1367419823744341 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 263, 1559, 55583867]
  · decide
  · simp [certP2, certP3, certP5, certP263, certP1559, certP55583867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row790 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (790*q^2) := by
  apply repeatCertificate 790 2 395 241127 312 395 1 [(2,4), (29,1), (176081,1), (1941901009,1), (1367419823744341,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP176081, certP1941901009, certP1367419823744341]
  · decide +kernel
private theorem certP3929 : Nat.Prime 3929 := by norm_num
private theorem certP211 : Nat.Prime 211 := by norm_num
private theorem certP161453 : Nat.Prime 161453 := by norm_num
private theorem certP68133167 : Nat.Prime 68133167 := by
  apply prime_of_lucas_residues _ 5 [2, 211, 161453]
  · decide
  · simp [certP2, certP211, certP161453]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP34513 : Nat.Prime 34513 := by norm_num
private theorem certP2277859 : Nat.Prime 2277859 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 11, 34513]
  · decide
  · simp [certP2, certP3, certP11, certP34513]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP939901 : Nat.Prime 939901 := by norm_num
private theorem certP434234263 : Nat.Prime 434234263 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 7, 11, 939901]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP939901]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3234824619351369878790673 : Nat.Prime 3234824619351369878790673 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 68133167, 2277859, 434234263]
  · decide
  · simp [certP2, certP3, certP68133167, certP2277859, certP434234263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row791 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (791*q^2) := by
  apply repeatCertificate 791 1 791 482254 672 1899191 5 [(2,4), (41,1), (3929,1), (3234824619351369878790673,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP3929, certP3234824619351369878790673]
  · decide +kernel
private theorem certP1997 : Nat.Prime 1997 := by norm_num
private theorem certP311 : Nat.Prime 311 := by norm_num
private theorem certP928185721 : Nat.Prime 928185721 := by
  apply prime_of_lucas_residues _ 52 [2, 2, 2, 3, 5, 7, 11, 17, 19, 311]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP11, certP17, certP19, certP311]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP263737 : Nat.Prime 263737 := by norm_num
private theorem certP7459 : Nat.Prime 7459 := by norm_num
private theorem certP23361589 : Nat.Prime 23361589 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 29, 7459]
  · decide
  · simp [certP2, certP3, certP29, certP7459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row792 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (792*q^2) := by
  apply repeatCertificate 792 2 396 241127 240 131383296 7 [(41,1), (1997,1), (928185721,1), (263737,1), (23361589,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP41, certP1997, certP928185721, certP263737, certP23361589]
  · decide +kernel
private theorem certP509 : Nat.Prime 509 := by norm_num
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP50319721 : Nat.Prime 50319721 := by
  apply prime_of_lucas_residues _ 43 [2, 2, 2, 3, 3, 5, 11, 97, 131]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP97, certP131]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP347 : Nat.Prime 347 := by norm_num
private theorem certP563 : Nat.Prime 563 := by norm_num
private theorem certP673 : Nat.Prime 673 := by norm_num
private theorem certP215381 : Nat.Prime 215381 := by norm_num
private theorem certP100798309 : Nat.Prime 100798309 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 13, 215381]
  · decide
  · simp [certP2, certP3, certP13, certP215381]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10886217373 : Nat.Prime 10886217373 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 100798309]
  · decide
  · simp [certP2, certP3, certP100798309]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5725190304460309877 : Nat.Prime 5725190304460309877 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 347, 563, 673, 10886217373]
  · decide
  · simp [certP2, certP347, certP563, certP673, certP10886217373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row793 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (793*q^2) := by
  apply repeatCertificate 793 1 793 482254 720 793 1 [(2,4), (41,1), (257,1), (509,1), (50319721,1), (5725190304460309877,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP257, certP509, certP50319721, certP5725190304460309877]
  · decide +kernel
private theorem certP21737 : Nat.Prime 21737 := by norm_num
private theorem certP3257 : Nat.Prime 3257 := by norm_num
private theorem certP23627 : Nat.Prime 23627 := by norm_num
private theorem certP10157814349 : Nat.Prime 10157814349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 3257, 23627]
  · decide
  · simp [certP2, certP3, certP11, certP3257, certP23627]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1471 : Nat.Prime 1471 := by norm_num
private theorem certP74149 : Nat.Prime 74149 := by norm_num
private theorem certP2521067 : Nat.Prime 2521067 := by
  apply prime_of_lucas_residues _ 2 [2, 17, 74149]
  · decide
  · simp [certP2, certP17, certP74149]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2699780397497 : Nat.Prime 2699780397497 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 13, 1471, 2521067]
  · decide
  · simp [certP2, certP7, certP13, certP1471, certP2521067]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP259178918159713 : Nat.Prime 259178918159713 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 2699780397497]
  · decide
  · simp [certP2, certP3, certP2699780397497]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row794 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (794*q^2) := by
  apply repeatCertificate 794 2 397 241127 396 397 1 [(2,4), (5,1), (73,1), (21737,1), (10157814349,1), (259178918159713,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP73, certP21737, certP10157814349, certP259178918159713]
  · decide +kernel
private theorem certP53281 : Nat.Prime 53281 := by norm_num
private theorem certP75445897 : Nat.Prime 75445897 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 59, 53281]
  · decide
  · simp [certP2, certP3, certP59, certP53281]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP35058703 : Nat.Prime 35058703 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 83, 89, 113]
  · decide
  · simp [certP2, certP3, certP7, certP83, certP89, certP113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3575987707 : Nat.Prime 3575987707 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 17, 35058703]
  · decide
  · simp [certP2, certP3, certP17, certP35058703]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1193 : Nat.Prime 1193 := by norm_num
private theorem certP62983 : Nat.Prime 62983 := by norm_num
private theorem certP42077682641 : Nat.Prime 42077682641 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 7, 1193, 62983]
  · decide
  · simp [certP2, certP5, certP7, certP1193, certP62983]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP370538728902823537556971608120961 : Nat.Prime 370538728902823537556971608120961 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 75445897, 3575987707, 42077682641]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP75445897, certP3575987707, certP42077682641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row795 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (795*q^2) := by
  apply repeatCertificate 795 1 795 482254 416 795 1 [(2,4), (370538728902823537556971608120961,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP370538728902823537556971608120961]
  · decide +kernel
private theorem certP1861 : Nat.Prime 1861 := by norm_num
private theorem certP3169 : Nat.Prime 3169 := by norm_num
private theorem certP16542181 : Nat.Prime 16542181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 29, 3169]
  · decide
  · simp [certP2, certP3, certP5, certP29, certP3169]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28351 : Nat.Prime 28351 := by norm_num
private theorem certP393956371 : Nat.Prime 393956371 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5, 31, 337, 419]
  · decide
  · simp [certP2, certP3, certP5, certP31, certP337, certP419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3939563711 : Nat.Prime 3939563711 := by
  apply prime_of_lucas_residues _ 13 [2, 5, 393956371]
  · decide
  · simp [certP2, certP5, certP393956371]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1065528045151151941 : Nat.Prime 1065528045151151941 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 53, 28351, 3939563711]
  · decide
  · simp [certP2, certP3, certP5, certP53, certP28351, certP3939563711]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row796 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (796*q^2) := by
  apply repeatCertificate 796 2 398 241127 396 815104 12 [(5,1), (1861,1), (16542181,1), (1065528045151151941,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP1861, certP16542181, certP1065528045151151941]
  · decide +kernel
private theorem certP9277 : Nat.Prime 9277 := by norm_num
private theorem certP167876593 : Nat.Prime 167876593 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 3, 13, 29, 9277]
  · decide
  · simp [certP2, certP3, certP13, certP29, certP9277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP179 : Nat.Prime 179 := by norm_num
private theorem certP281 : Nat.Prime 281 := by norm_num
private theorem certP23539933 : Nat.Prime 23539933 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 3, 3, 13, 179, 281]
  · decide
  · simp [certP2, certP3, certP13, certP179, certP281]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP426913 : Nat.Prime 426913 := by norm_num
private theorem certP58060169 : Nat.Prime 58060169 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 426913]
  · decide
  · simp [certP2, certP17, certP426913]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP696722029 : Nat.Prime 696722029 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 58060169]
  · decide
  · simp [certP2, certP3, certP58060169]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6834602762904941369269 : Nat.Prime 6834602762904941369269 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 7, 11, 11, 41, 23539933, 696722029]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP41, certP23539933, certP696722029]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row797 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (797*q^2) := by
  apply repeatCertificate 797 1 797 482254 796 797 1 [(2,4), (17,1), (109,1), (167876593,1), (6834602762904941369269,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP109, certP167876593, certP6834602762904941369269]
  · decide +kernel
private theorem certP16921 : Nat.Prime 16921 := by norm_num
private theorem certP1511 : Nat.Prime 1511 := by norm_num
private theorem certP1417319 : Nat.Prime 1417319 := by
  apply prime_of_lucas_residues _ 7 [2, 7, 67, 1511]
  · decide
  · simp [certP2, certP7, certP67, certP1511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2834639 : Nat.Prime 2834639 := by
  apply prime_of_lucas_residues _ 11 [2, 1417319]
  · decide
  · simp [certP2, certP1417319]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10885013761 : Nat.Prime 10885013761 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 2834639]
  · decide
  · simp [certP2, certP3, certP5, certP2834639]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2099 : Nat.Prime 2099 := by norm_num
private theorem certP18523 : Nat.Prime 18523 := by norm_num
private theorem certP678607627759 : Nat.Prime 678607627759 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 2099, 2909, 18523]
  · decide
  · simp [certP2, certP3, certP2099, certP2909, certP18523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29546613465905122366397 : Nat.Prime 29546613465905122366397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 10885013761, 678607627759]
  · decide
  · simp [certP2, certP10885013761, certP678607627759]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row798 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (798*q^2) := by
  apply repeatCertificate 798 2 399 241127 216 32319 5 [(2,4), (13,1), (17,1), (16921,1), (29546613465905122366397,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP17, certP16921, certP29546613465905122366397]
  · decide +kernel
private theorem certP30869 : Nat.Prime 30869 := by norm_num
private theorem certP523 : Nat.Prime 523 := by norm_num
private theorem certP3049 : Nat.Prime 3049 := by norm_num
private theorem certP5281 : Nat.Prime 5281 := by norm_num
private theorem certP33684900749 : Nat.Prime 33684900749 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 523, 3049, 5281]
  · decide
  · simp [certP2, certP523, certP3049, certP5281]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1069 : Nat.Prime 1069 := by norm_num
private theorem certP13159 : Nat.Prime 13159 := by norm_num
private theorem certP258737 : Nat.Prime 258737 := by norm_num
private theorem certP20181487 : Nat.Prime 20181487 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 13, 258737]
  · decide
  · simp [certP2, certP3, certP13, certP258737]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1897059779 : Nat.Prime 1897059779 := by
  apply prime_of_lucas_residues _ 2 [2, 47, 20181487]
  · decide
  · simp [certP2, certP47, certP20181487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP320230618757512909 : Nat.Prime 320230618757512909 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1069, 13159, 1897059779]
  · decide
  · simp [certP2, certP3, certP1069, certP13159, certP1897059779]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row799 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (799*q^2) := by
  apply repeatCertificate 799 1 799 482254 736 799 1 [(2,4), (5,1), (30869,1), (33684900749,1), (320230618757512909,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP30869, certP33684900749, certP320230618757512909]
  · decide +kernel
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP529327 : Nat.Prime 529327 := by norm_num
private theorem certP324022453 : Nat.Prime 324022453 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 29, 67, 1069]
  · decide
  · simp [certP2, certP3, certP13, certP29, certP67, certP1069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1539508164820679857 : Nat.Prime 1539508164820679857 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 11, 17, 529327, 324022453]
  · decide
  · simp [certP2, certP3, certP11, certP17, certP529327, certP324022453]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row800 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (800*q^2) := by
  apply repeatCertificate 800 2 400 241127 320 262144000000 6 [(13,1), (113,1), (157,1), (1539508164820679857,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP113, certP157, certP1539508164820679857]
  · decide +kernel
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP28669 : Nat.Prime 28669 := by norm_num
private theorem certP65173 : Nat.Prime 65173 := by norm_num
private theorem certP409 : Nat.Prime 409 := by norm_num
private theorem certP8389 : Nat.Prime 8389 := by norm_num
private theorem certP797 : Nat.Prime 797 := by norm_num
private theorem certP2221 : Nat.Prime 2221 := by norm_num
private theorem certP24781919 : Nat.Prime 24781919 := by
  apply prime_of_lucas_residues _ 7 [2, 7, 797, 2221]
  · decide
  · simp [certP2, certP7, certP797, certP2221]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4064234717 : Nat.Prime 4064234717 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 41, 24781919]
  · decide
  · simp [certP2, certP41, certP24781919]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15562396578734493373 : Nat.Prime 15562396578734493373 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 31, 409, 8389, 4064234717]
  · decide
  · simp [certP2, certP3, certP31, certP409, certP8389, certP4064234717]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row801 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (801*q^2) := by
  apply repeatCertificate 801 1 801 482254 528 64881 3 [(2,4), (277,1), (28669,1), (65173,1), (15562396578734493373,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP277, certP28669, certP65173, certP15562396578734493373]
  · decide +kernel
private theorem certP457 : Nat.Prime 457 := by norm_num
private theorem certP70121 : Nat.Prime 70121 := by norm_num
private theorem certP3365809 : Nat.Prime 3365809 := by
  apply prime_of_lucas_residues _ 21 [2, 2, 2, 2, 3, 70121]
  · decide
  · simp [certP2, certP3, certP70121]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP197404697851 : Nat.Prime 197404697851 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 5, 17, 23, 3365809]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP23, certP3365809]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13591 : Nat.Prime 13591 := by norm_num
private theorem certP690143 : Nat.Prime 690143 := by norm_num
private theorem certP1031770686431 : Nat.Prime 1031770686431 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 11, 13591, 690143]
  · decide
  · simp [certP2, certP5, certP11, certP13591, certP690143]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP651764417940577345791299201 : Nat.Prime 651764417940577345791299201 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 5, 5, 197404697851, 1031770686431]
  · decide
  · simp [certP2, certP5, certP197404697851, certP1031770686431]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row802 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (802*q^2) := by
  apply repeatCertificate 802 2 401 241127 400 401 1 [(2,4), (73,1), (457,1), (651764417940577345791299201,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP457, certP651764417940577345791299201]
  · decide +kernel
private theorem certP2281 : Nat.Prime 2281 := by norm_num
private theorem certP487 : Nat.Prime 487 := by norm_num
private theorem certP587 : Nat.Prime 587 := by norm_num
private theorem certP2286953 : Nat.Prime 2286953 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 487, 587]
  · decide
  · simp [certP2, certP487, certP587]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP177841 : Nat.Prime 177841 := by norm_num
private theorem certP3346967621 : Nat.Prime 3346967621 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 5, 941, 177841]
  · decide
  · simp [certP2, certP5, certP941, certP177841]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP993919 : Nat.Prime 993919 := by norm_num
private theorem certP2420113251481 : Nat.Prime 2420113251481 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 5, 103, 197, 993919]
  · decide
  · simp [certP2, certP3, certP5, certP103, certP197, certP993919]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row803 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (803*q^2) := by
  apply repeatCertificate 803 1 803 482254 720 803 1 [(2,4), (37,1), (2281,1), (2286953,1), (3346967621,1), (2420113251481,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP2281, certP2286953, certP3346967621, certP2420113251481]
  · decide +kernel
private theorem certP733 : Nat.Prime 733 := by norm_num
private theorem certP1367 : Nat.Prime 1367 := by norm_num
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP5671093 : Nat.Prime 5671093 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 181, 373]
  · decide
  · simp [certP2, certP3, certP7, certP181, certP373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP90737489 : Nat.Prime 90737489 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5671093]
  · decide
  · simp [certP2, certP5671093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP170207 : Nat.Prime 170207 := by norm_num
private theorem certP55147069 : Nat.Prime 55147069 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 3, 3, 170207]
  · decide
  · simp [certP2, certP3, certP170207]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP68492659699 : Nat.Prime 68492659699 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 23, 55147069]
  · decide
  · simp [certP2, certP3, certP23, certP55147069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2378796734685738974218361 : Nat.Prime 2378796734685738974218361 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 7, 1367, 90737489, 68492659699]
  · decide
  · simp [certP2, certP5, certP7, certP1367, certP90737489, certP68492659699]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row804 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (804*q^2) := by
  apply repeatCertificate 804 2 402 241127 264 8335872 9 [(5,1), (733,1), (2378796734685738974218361,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP733, certP2378796734685738974218361]
  · decide +kernel
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP821 : Nat.Prime 821 := by norm_num
private theorem certP8009 : Nat.Prime 8009 := by norm_num
private theorem certP49463 : Nat.Prime 49463 := by norm_num
private theorem certP7716229 : Nat.Prime 7716229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 49463]
  · decide
  · simp [certP2, certP3, certP13, certP49463]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1291 : Nat.Prime 1291 := by norm_num
private theorem certP7853 : Nat.Prime 7853 := by norm_num
private theorem certP334973 : Nat.Prime 334973 := by norm_num
private theorem certP10049191 : Nat.Prime 10049191 := by
  apply prime_of_lucas_residues _ 21 [2, 3, 5, 334973]
  · decide
  · simp [certP2, certP3, certP5, certP334973]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11818188962000789 : Nat.Prime 11818188962000789 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 29, 1291, 7853, 10049191]
  · decide
  · simp [certP2, certP29, certP1291, certP7853, certP10049191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP94545511696006313 : Nat.Prime 94545511696006313 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11818188962000789]
  · decide
  · simp [certP2, certP11818188962000789]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row805 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (805*q^2) := by
  apply repeatCertificate 805 1 805 482254 528 805 1 [(2,4), (137,1), (821,1), (8009,1), (7716229,1), (94545511696006313,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP137, certP821, certP8009, certP7716229, certP94545511696006313]
  · decide +kernel
private theorem certP2347 : Nat.Prime 2347 := by norm_num
private theorem certP3943 : Nat.Prime 3943 := by norm_num
private theorem certP7310834591 : Nat.Prime 7310834591 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 79, 2347, 3943]
  · decide
  · simp [certP2, certP5, certP79, certP2347, certP3943]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP350920060369 : Nat.Prime 350920060369 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 7310834591]
  · decide
  · simp [certP2, certP3, certP7310834591]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP331 : Nat.Prime 331 := by norm_num
private theorem certP42936659 : Nat.Prime 42936659 := by
  apply prime_of_lucas_residues _ 2 [2, 79, 331, 821]
  · decide
  · simp [certP2, certP79, certP331, certP821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP343493273 : Nat.Prime 343493273 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 42936659]
  · decide
  · simp [certP2, certP42936659]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1809179068891001 : Nat.Prime 1809179068891001 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 5, 23, 229, 343493273]
  · decide
  · simp [certP2, certP5, certP23, certP229, certP343493273]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP104119865404064050051337656517 : Nat.Prime 104119865404064050051337656517 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 41, 350920060369, 1809179068891001]
  · decide
  · simp [certP2, certP41, certP350920060369, certP1809179068891001]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row806 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (806*q^2) := by
  apply repeatCertificate 806 2 403 241127 360 403 1 [(2,4), (173,1), (104119865404064050051337656517,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP173, certP104119865404064050051337656517]
  · decide +kernel
private theorem certP306661 : Nat.Prime 306661 := by norm_num
private theorem certP24671 : Nat.Prime 24671 := by norm_num
private theorem certP4679 : Nat.Prime 4679 := by norm_num
private theorem certP30151477 : Nat.Prime 30151477 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 3, 179, 4679]
  · decide
  · simp [certP2, certP3, certP179, certP4679]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP501841183189 : Nat.Prime 501841183189 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 19, 73, 30151477]
  · decide
  · simp [certP2, certP3, certP19, certP73, certP30151477]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP50796008578336237783717 : Nat.Prime 50796008578336237783717 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 229, 1493, 24671, 501841183189]
  · decide
  · simp [certP2, certP3, certP229, certP1493, certP24671, certP501841183189]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row807 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (807*q^2) := by
  apply repeatCertificate 807 1 807 482254 536 807 1 [(2,4), (29,1), (37,1), (41,1), (306661,1), (50796008578336237783717,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP37, certP41, certP306661, certP50796008578336237783717]
  · decide +kernel
private theorem certP26261 : Nat.Prime 26261 := by norm_num
private theorem certP138027817 : Nat.Prime 138027817 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 73, 26261]
  · decide
  · simp [certP2, certP3, certP73, certP26261]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3089 : Nat.Prime 3089 := by norm_num
private theorem certP479 : Nat.Prime 479 := by norm_num
private theorem certP3583 : Nat.Prime 3583 := by norm_num
private theorem certP1723 : Nat.Prime 1723 := by norm_num
private theorem certP3835399 : Nat.Prime 3835399 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 53, 1723]
  · decide
  · simp [certP2, certP3, certP7, certP53, certP1723]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP46024789 : Nat.Prime 46024789 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3835399]
  · decide
  · simp [certP2, certP3, certP3835399]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP460247891 : Nat.Prime 460247891 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 46024789]
  · decide
  · simp [certP2, certP5, certP46024789]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12638458634623793 : Nat.Prime 12638458634623793 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 479, 3583, 460247891]
  · decide
  · simp [certP2, certP479, certP3583, certP460247891]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP624643179557646345233 : Nat.Prime 624643179557646345233 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 3089, 12638458634623793]
  · decide
  · simp [certP2, certP3089, certP12638458634623793]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row808 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (808*q^2) := by
  apply repeatCertificate 808 2 404 241127 400 1654784 7 [(138027817,1), (624643179557646345233,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP138027817, certP624643179557646345233]
  · decide +kernel
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP4657 : Nat.Prime 4657 := by norm_num
private theorem certP1123 : Nat.Prime 1123 := by norm_num
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP313 : Nat.Prime 313 := by norm_num
private theorem certP5074357 : Nat.Prime 5074357 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 7, 193, 313]
  · decide
  · simp [certP2, certP3, certP7, certP193, certP313]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7670914326578609 : Nat.Prime 7670914326578609 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 7, 17, 101, 1123, 5074357]
  · decide
  · simp [certP2, certP7, certP17, certP101, certP1123, certP5074357]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9588642908223261251 : Nat.Prime 9588642908223261251 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 5, 5, 5, 7670914326578609]
  · decide
  · simp [certP2, certP5, certP7670914326578609]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3189105922131790905992593 : Nat.Prime 3189105922131790905992593 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 13, 13, 41, 9588642908223261251]
  · decide
  · simp [certP2, certP3, certP13, certP41, certP9588642908223261251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row809 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (809*q^2) := by
  apply repeatCertificate 809 1 809 482254 808 809 1 [(2,4), (5,1), (113,1), (269,1), (4657,1), (3189105922131790905992593,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP113, certP269, certP4657, certP3189105922131790905992593]
  · decide +kernel
private theorem certP3449 : Nat.Prime 3449 := by norm_num
private theorem certP401 : Nat.Prime 401 := by norm_num
private theorem certP641 : Nat.Prime 641 := by norm_num
private theorem certP9253477 : Nat.Prime 9253477 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 401, 641]
  · decide
  · simp [certP2, certP3, certP401, certP641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP239329 : Nat.Prime 239329 := by norm_num
private theorem certP7782500423 : Nat.Prime 7782500423 := by
  apply prime_of_lucas_residues _ 5 [2, 71, 229, 239329]
  · decide
  · simp [certP2, certP71, certP229, certP239329]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2054580111673 : Nat.Prime 2054580111673 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 11, 7782500423]
  · decide
  · simp [certP2, certP3, certP11, certP7782500423]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row810 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (810*q^2) := by
  apply repeatCertificate 810 2 405 241127 216 215233605 4 [(2,4), (269,1), (3449,1), (9253477,1), (2054580111673,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP269, certP3449, certP9253477, certP2054580111673]
  · decide +kernel
private theorem certP6449 : Nat.Prime 6449 := by norm_num
private theorem certP239 : Nat.Prime 239 := by norm_num
private theorem certP493243 : Nat.Prime 493243 := by norm_num
private theorem certP3019 : Nat.Prime 3019 := by norm_num
private theorem certP79967 : Nat.Prime 79967 := by norm_num
private theorem certP1448522239 : Nat.Prime 1448522239 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3019, 79967]
  · decide
  · simp [certP2, certP3, certP3019, certP79967]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP37217 : Nat.Prime 37217 := by norm_num
private theorem certP43127431771 : Nat.Prime 43127431771 := by
  apply prime_of_lucas_residues _ 13 [2, 3, 5, 19, 19, 107, 37217]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP107, certP37217]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP258764590627 : Nat.Prime 258764590627 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 43127431771]
  · decide
  · simp [certP2, certP3, certP43127431771]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP353491384124284703607006813449 : Nat.Prime 353491384124284703607006813449 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 239, 493243, 1448522239, 258764590627]
  · decide
  · simp [certP2, certP239, certP493243, certP1448522239, certP258764590627]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row811 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (811*q^2) := by
  apply repeatCertificate 811 1 811 482254 810 811 1 [(2,4), (6449,1), (353491384124284703607006813449,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP6449, certP353491384124284703607006813449]
  · decide +kernel
private theorem certP220141 : Nat.Prime 220141 := by norm_num
private theorem certP271 : Nat.Prime 271 := by norm_num
private theorem certP15383 : Nat.Prime 15383 := by norm_num
private theorem certP60530874361 : Nat.Prime 60530874361 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 5, 11, 11, 271, 15383]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP271, certP15383]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP286693348729994077 : Nat.Prime 286693348729994077 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 97, 313, 60530874361]
  · decide
  · simp [certP2, certP3, certP13, certP97, certP313, certP60530874361]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP424119094444211887424639041 : Nat.Prime 424119094444211887424639041 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 2, 3, 5, 7, 220141, 286693348729994077]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP220141, certP286693348729994077]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row812 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (812*q^2) := by
  apply repeatCertificate 812 2 406 241127 336 249550336 9 [(424119094444211887424639041,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP424119094444211887424639041]
  · decide +kernel
private theorem certP5689 : Nat.Prime 5689 := by norm_num
private theorem certP4219 : Nat.Prime 4219 := by norm_num
private theorem certP3746473 : Nat.Prime 3746473 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 37, 4219]
  · decide
  · simp [certP2, certP3, certP37, certP4219]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4973249 : Nat.Prime 4973249 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 7, 17, 653]
  · decide
  · simp [certP2, certP7, certP17, certP653]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP199 : Nat.Prime 199 := by norm_num
private theorem certP382429 : Nat.Prime 382429 := by norm_num
private theorem certP761033711 : Nat.Prime 761033711 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 199, 382429]
  · decide
  · simp [certP2, certP5, certP199, certP382429]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1522067423 : Nat.Prime 1522067423 := by
  apply prime_of_lucas_residues _ 5 [2, 761033711]
  · decide
  · simp [certP2, certP761033711]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2222218437581 : Nat.Prime 2222218437581 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 5, 73, 1522067423]
  · decide
  · simp [certP2, certP5, certP73, certP1522067423]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row813 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (813*q^2) := by
  apply repeatCertificate 813 1 813 482254 540 65853 5 [(2,4), (37,1), (5689,1), (3746473,1), (4973249,1), (2222218437581,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP5689, certP3746473, certP4973249, certP2222218437581]
  · decide +kernel
private theorem certP433 : Nat.Prime 433 := by norm_num
private theorem certP13291 : Nat.Prime 13291 := by norm_num
private theorem certP886376791 : Nat.Prime 886376791 := by
  apply prime_of_lucas_residues _ 12 [2, 3, 3, 3, 5, 13, 19, 13291]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP19, certP13291]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2159213862877 : Nat.Prime 2159213862877 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 29, 886376791]
  · decide
  · simp [certP2, certP3, certP7, certP29, certP886376791]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28011641289705589784311 : Nat.Prime 28011641289705589784311 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5, 7, 19, 433, 2503, 2159213862877]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP19, certP433, certP2503, certP2159213862877]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP325383225221220130934556577 : Nat.Prime 325383225221220130934556577 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 11, 11, 28011641289705589784311]
  · decide
  · simp [certP2, certP3, certP11, certP28011641289705589784311]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row814 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (814*q^2) := by
  apply repeatCertificate 814 2 407 241127 360 407 1 [(2,4), (17,1), (3329,1), (325383225221220130934556577,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP3329, certP325383225221220130934556577]
  · decide +kernel
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP310117 : Nat.Prime 310117 := by norm_num
private theorem certP6947 : Nat.Prime 6947 := by norm_num
private theorem certP450727 : Nat.Prime 450727 := by norm_num
private theorem certP6262400939 : Nat.Prime 6262400939 := by
  apply prime_of_lucas_residues _ 2 [2, 6947, 450727]
  · decide
  · simp [certP2, certP6947, certP450727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3167 : Nat.Prime 3167 := by norm_num
private theorem certP5821 : Nat.Prime 5821 := by norm_num
private theorem certP13936940893 : Nat.Prime 13936940893 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 3, 7, 3167, 5821]
  · decide
  · simp [certP2, certP3, certP7, certP3167, certP5821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2731640415029 : Nat.Prime 2731640415029 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 7, 13936940893]
  · decide
  · simp [certP2, certP7, certP13936940893]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16080229850082681753497141 : Nat.Prime 16080229850082681753497141 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 47, 6262400939, 2731640415029]
  · decide
  · simp [certP2, certP5, certP47, certP6262400939, certP2731640415029]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row815 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (815*q^2) := by
  apply repeatCertificate 815 1 815 482254 648 815 1 [(2,4), (233,1), (310117,1), (16080229850082681753497141,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP233, certP310117, certP16080229850082681753497141]
  · decide +kernel
private theorem certP163 : Nat.Prime 163 := by norm_num
private theorem certP13933 : Nat.Prime 13933 := by norm_num
private theorem certP4932783589 : Nat.Prime 4932783589 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 163, 181, 13933]
  · decide
  · simp [certP2, certP3, certP163, certP181, certP13933]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP99397 : Nat.Prime 99397 := by norm_num
private theorem certP2267 : Nat.Prime 2267 := by norm_num
private theorem certP14011 : Nat.Prime 14011 := by norm_num
private theorem certP2096353843 : Nat.Prime 2096353843 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 11, 2267, 14011]
  · decide
  · simp [certP2, certP3, certP11, certP2267, certP14011]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22504098556728469 : Nat.Prime 22504098556728469 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 3, 99397, 2096353843]
  · decide
  · simp [certP2, certP3, certP99397, certP2096353843]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row816 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (816*q^2) := by
  apply repeatCertificate 816 2 408 241127 256 26738688 7 [(5,2), (4932783589,1), (22504098556728469,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP4932783589, certP22504098556728469]
  · decide +kernel
private theorem certP1201 : Nat.Prime 1201 := by norm_num
private theorem certP17909 : Nat.Prime 17909 := by norm_num
private theorem certP253613 : Nat.Prime 253613 := by norm_num
private theorem certP24346849 : Nat.Prime 24346849 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 253613]
  · decide
  · simp [certP2, certP3, certP253613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP34337 : Nat.Prime 34337 := by norm_num
private theorem certP2389 : Nat.Prime 2389 := by norm_num
private theorem certP33011203 : Nat.Prime 33011203 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 7, 47, 2389]
  · decide
  · simp [certP2, certP3, certP7, certP47, certP2389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3524862605044986701 : Nat.Prime 3524862605044986701 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 5, 5, 11, 11, 257, 34337, 33011203]
  · decide
  · simp [certP2, certP5, certP11, certP257, certP34337, certP33011203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row817 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (817*q^2) := by
  apply repeatCertificate 817 1 817 482254 756 817 1 [(2,4), (1201,1), (17909,1), (24346849,1), (3524862605044986701,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1201, certP17909, certP24346849, certP3524862605044986701]
  · decide +kernel
private theorem certP66047 : Nat.Prime 66047 := by norm_num
private theorem certP3593220989 : Nat.Prime 3593220989 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 29, 67, 66047]
  · decide
  · simp [certP2, certP7, certP29, certP67, certP66047]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP285079 : Nat.Prime 285079 := by norm_num
private theorem certP49369 : Nat.Prime 49369 := by norm_num
private theorem certP755171 : Nat.Prime 755171 := by norm_num
private theorem certP1510343 : Nat.Prime 1510343 := by
  apply prime_of_lucas_residues _ 5 [2, 755171]
  · decide
  · simp [certP2, certP755171]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3020687 : Nat.Prime 3020687 := by
  apply prime_of_lucas_residues _ 5 [2, 1510343]
  · decide
  · simp [certP2, certP1510343]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP116338739119 : Nat.Prime 116338739119 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 7, 7, 131, 3020687]
  · decide
  · simp [certP2, certP3, certP7, certP131, certP3020687]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6549435975783993367877 : Nat.Prime 6549435975783993367877 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 285079, 49369, 116338739119]
  · decide
  · simp [certP2, certP285079, certP49369, certP116338739119]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row818 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (818*q^2) := by
  apply repeatCertificate 818 2 409 241127 408 409 1 [(2,4), (3593220989,1), (6549435975783993367877,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP3593220989, certP6549435975783993367877]
  · decide +kernel
private theorem certP292753 : Nat.Prime 292753 := by norm_num
private theorem certP187361921 : Nat.Prime 187361921 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 5, 292753]
  · decide
  · simp [certP2, certP5, certP292753]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP208147 : Nat.Prime 208147 := by norm_num
private theorem certP107171 : Nat.Prime 107171 := by norm_num
private theorem certP43725769 : Nat.Prime 43725769 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 17, 107171]
  · decide
  · simp [certP2, certP3, certP17, certP107171]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP273041629201291 : Nat.Prime 273041629201291 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 208147, 43725769]
  · decide
  · simp [certP2, certP3, certP5, certP208147, certP43725769]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP69052228025006493901 : Nat.Prime 69052228025006493901 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 5, 281, 273041629201291]
  · decide
  · simp [certP2, certP3, certP5, certP281, certP273041629201291]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row819 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (819*q^2) := by
  apply repeatCertificate 819 1 819 482254 432 5373459 5 [(2,4), (5,1), (187361921,1), (69052228025006493901,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP187361921, certP69052228025006493901]
  · decide +kernel
private theorem certP261467 : Nat.Prime 261467 := by norm_num
private theorem certP15688021 : Nat.Prime 15688021 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 261467]
  · decide
  · simp [certP2, certP3, certP5, certP261467]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1013 : Nat.Prime 1013 := by norm_num
private theorem certP2213 : Nat.Prime 2213 := by norm_num
private theorem certP26141 : Nat.Prime 26141 := by norm_num
private theorem certP92957 : Nat.Prime 92957 := by norm_num
private theorem certP719066550748860997 : Nat.Prime 719066550748860997 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 1013, 2213, 26141, 92957]
  · decide
  · simp [certP2, certP3, certP11, certP1013, certP2213, certP26141, certP92957]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row820 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (820*q^2) := by
  apply repeatCertificate 820 2 410 241127 320 65600000 9 [(137,1), (15688021,1), (719066550748860997,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP137, certP15688021, certP719066550748860997]
  · decide +kernel
private theorem certP18181 : Nat.Prime 18181 := by norm_num
private theorem certP21191 : Nat.Prime 21191 := by norm_num
private theorem certP51875569 : Nat.Prime 51875569 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 3, 17, 21191]
  · decide
  · simp [certP2, certP3, certP17, certP21191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13531057 : Nat.Prime 13531057 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 7, 7, 11, 523]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1298981473 : Nat.Prime 1298981473 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 13531057]
  · decide
  · simp [certP2, certP3, certP13531057]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2609 : Nat.Prime 2609 := by norm_num
private theorem certP939600043 : Nat.Prime 939600043 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 193, 311, 2609]
  · decide
  · simp [certP2, certP3, certP193, certP311, certP2609]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP150336006881 : Nat.Prime 150336006881 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 939600043]
  · decide
  · simp [certP2, certP5, certP939600043]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row821 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (821*q^2) := by
  apply repeatCertificate 821 1 821 482254 820 821 1 [(2,4), (13,1), (18181,1), (51875569,1), (1298981473,1), (150336006881,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP18181, certP51875569, certP1298981473, certP150336006881]
  · decide +kernel
private theorem certP18329 : Nat.Prime 18329 := by norm_num
private theorem certP37704365953 : Nat.Prime 37704365953 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 11, 487, 18329]
  · decide
  · simp [certP2, certP3, certP11, certP487, certP18329]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2713 : Nat.Prime 2713 := by norm_num
private theorem certP18119 : Nat.Prime 18119 := by norm_num
private theorem certP69606095353 : Nat.Prime 69606095353 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 59, 2713, 18119]
  · decide
  · simp [certP2, certP3, certP59, certP2713, certP18119]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP392996014363039 : Nat.Prime 392996014363039 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 941, 69606095353]
  · decide
  · simp [certP2, certP3, certP941, certP69606095353]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP330493928238741277441 : Nat.Prime 330493928238741277441 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 73, 392996014363039]
  · decide
  · simp [certP2, certP3, certP5, certP73, certP392996014363039]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row822 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (822*q^2) := by
  apply repeatCertificate 822 2 411 241127 272 411 1 [(2,4), (37704365953,1), (330493928238741277441,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37704365953, certP330493928238741277441]
  · decide +kernel
private theorem certP5581 : Nat.Prime 5581 := by norm_num
private theorem certP769 : Nat.Prime 769 := by norm_num
private theorem certP7669 : Nat.Prime 7669 := by norm_num
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP2207 : Nat.Prime 2207 := by norm_num
private theorem certP15391619 : Nat.Prime 15391619 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 317, 2207]
  · decide
  · simp [certP2, certP11, certP317, certP2207]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP384001 : Nat.Prime 384001 := by norm_num
private theorem certP6912019 : Nat.Prime 6912019 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 384001]
  · decide
  · simp [certP2, certP3, certP384001]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27648077 : Nat.Prime 27648077 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 6912019]
  · decide
  · simp [certP2, certP6912019]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22229053909 : Nat.Prime 22229053909 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 67, 27648077]
  · decide
  · simp [certP2, certP3, certP67, certP27648077]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5601721585069 : Nat.Prime 5601721585069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 7, 22229053909]
  · decide
  · simp [certP2, certP3, certP7, certP22229053909]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP433221993656895988696693736893 : Nat.Prime 433221993656895988696693736893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 71, 769, 7669, 15391619, 5601721585069]
  · decide
  · simp [certP2, certP3, certP71, certP769, certP7669, certP15391619, certP5601721585069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row823 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (823*q^2) := by
  apply repeatCertificate 823 1 823 482254 822 823 1 [(2,4), (5581,1), (433221993656895988696693736893,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5581, certP433221993656895988696693736893]
  · decide +kernel
private theorem certP365333 : Nat.Prime 365333 := by norm_num
private theorem certP50833 : Nat.Prime 50833 := by norm_num
private theorem certP3863309 : Nat.Prime 3863309 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 19, 50833]
  · decide
  · simp [certP2, certP19, certP50833]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP929 : Nat.Prime 929 := by norm_num
private theorem certP138926377 : Nat.Prime 138926377 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 3, 31, 67, 929]
  · decide
  · simp [certP2, certP3, certP31, certP67, certP929]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12503373931 : Nat.Prime 12503373931 := by
  apply prime_of_lucas_residues _ 10 [2, 3, 3, 5, 138926377]
  · decide
  · simp [certP2, certP3, certP5, certP138926377]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP254218598765093 : Nat.Prime 254218598765093 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 17, 23, 12503373931]
  · decide
  · simp [certP2, certP13, certP17, certP23, certP12503373931]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row824 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (824*q^2) := by
  apply repeatCertificate 824 2 412 241127 408 6750208 8 [(5,1), (13,1), (365333,1), (3863309,1), (254218598765093,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP13, certP365333, certP3863309, certP254218598765093]
  · decide +kernel
private theorem certP541 : Nat.Prime 541 := by norm_num
private theorem certP775309 : Nat.Prime 775309 := by norm_num
private theorem certP184523543 : Nat.Prime 184523543 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 17, 775309]
  · decide
  · simp [certP2, certP7, certP17, certP775309]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP61999910449 : Nat.Prime 61999910449 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 3, 7, 184523543]
  · decide
  · simp [certP2, certP3, certP7, certP184523543]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14251 : Nat.Prime 14251 := by norm_num
private theorem certP38789169857 : Nat.Prime 38789169857 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 71, 599, 14251]
  · decide
  · simp [certP2, certP71, certP599, certP14251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row825 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (825*q^2) := by
  apply repeatCertificate 825 1 825 482254 400 8056640625 6 [(2,4), (29,1), (541,1), (61999910449,1), (38789169857,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP541, certP61999910449, certP38789169857]
  · decide +kernel
private theorem certP1217 : Nat.Prime 1217 := by norm_num
private theorem certP536441 : Nat.Prime 536441 := by norm_num
private theorem certP870953 : Nat.Prime 870953 := by norm_num
private theorem certP14369 : Nat.Prime 14369 := by norm_num
private theorem certP24254873 : Nat.Prime 24254873 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 211, 14369]
  · decide
  · simp [certP2, certP211, certP14369]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP499 : Nat.Prime 499 := by norm_num
private theorem certP3193601 : Nat.Prime 3193601 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 499]
  · decide
  · simp [certP2, certP5, certP499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1302989209 : Nat.Prime 1302989209 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 17, 3193601]
  · decide
  · simp [certP2, certP3, certP17, certP3193601]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row826 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (826*q^2) := by
  apply repeatCertificate 826 2 413 241127 348 413 1 [(2,4), (1217,1), (536441,1), (870953,1), (24254873,1), (1302989209,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1217, certP536441, certP870953, certP24254873, certP1302989209]
  · decide +kernel
private theorem certP877 : Nat.Prime 877 := by norm_num
private theorem certP2549 : Nat.Prime 2549 := by norm_num
private theorem certP24061 : Nat.Prime 24061 := by norm_num
private theorem certP312263659 : Nat.Prime 312263659 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 7, 103, 24061]
  · decide
  · simp [certP2, certP3, certP7, certP103, certP24061]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP293 : Nat.Prime 293 := by norm_num
private theorem certP1381 : Nat.Prime 1381 := by norm_num
private theorem certP1590913 : Nat.Prime 1590913 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 1381]
  · decide
  · simp [certP2, certP3, certP1381]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP41952375811 : Nat.Prime 41952375811 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 3, 5, 293, 1590913]
  · decide
  · simp [certP2, certP3, certP5, certP293, certP1590913]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP32278898650733386834337 : Nat.Prime 32278898650733386834337 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 7, 11, 312263659, 41952375811]
  · decide
  · simp [certP2, certP7, certP11, certP312263659, certP41952375811]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1162040351426401926036133 : Nat.Prime 1162040351426401926036133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 32278898650733386834337]
  · decide
  · simp [certP2, certP3, certP32278898650733386834337]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row827 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (827*q^2) := by
  apply repeatCertificate 827 1 827 482254 826 827 1 [(2,4), (13,1), (73,1), (877,1), (2549,1), (1162040351426401926036133,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP73, certP877, certP2549, certP1162040351426401926036133]
  · decide +kernel
private theorem certP1361 : Nat.Prime 1361 := by norm_num
private theorem certP1873 : Nat.Prime 1873 := by norm_num
private theorem certP279919 : Nat.Prime 279919 := by norm_num
private theorem certP2681624021 : Nat.Prime 2681624021 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 479, 279919]
  · decide
  · simp [certP2, certP5, certP479, certP279919]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4283 : Nat.Prime 4283 := by norm_num
private theorem certP67054649 : Nat.Prime 67054649 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 19, 103, 4283]
  · decide
  · simp [certP2, certP19, certP103, certP4283]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP115468105579 : Nat.Prime 115468105579 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 41, 67054649]
  · decide
  · simp [certP2, certP3, certP7, certP41, certP67054649]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1385617266949 : Nat.Prime 1385617266949 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 3, 115468105579]
  · decide
  · simp [certP2, certP3, certP115468105579]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row828 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (828*q^2) := by
  apply repeatCertificate 828 2 414 241127 264 8584704 9 [(1361,1), (1873,1), (2681624021,1), (1385617266949,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP1361, certP1873, certP2681624021, certP1385617266949]
  · decide +kernel
private theorem certP1097 : Nat.Prime 1097 := by norm_num
private theorem certP18653389 : Nat.Prime 18653389 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 13, 109, 1097]
  · decide
  · simp [certP2, certP3, certP13, certP109, certP1097]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8081 : Nat.Prime 8081 := by norm_num
private theorem certP2521273 : Nat.Prime 2521273 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 13, 8081]
  · decide
  · simp [certP2, certP3, certP13, certP8081]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10085093 : Nat.Prime 10085093 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2521273]
  · decide
  · simp [certP2, certP2521273]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP564765209 : Nat.Prime 564765209 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 10085093]
  · decide
  · simp [certP2, certP7, certP10085093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7457 : Nat.Prime 7457 := by norm_num
private theorem certP1423 : Nat.Prime 1423 := by norm_num
private theorem certP1542533 : Nat.Prime 1542533 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 271, 1423]
  · decide
  · simp [certP2, certP271, certP1423]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3085067 : Nat.Prime 3085067 := by
  apply prime_of_lucas_residues _ 2 [2, 1542533]
  · decide
  · simp [certP2, certP1542533]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18510403 : Nat.Prime 18510403 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3085067]
  · decide
  · simp [certP2, certP3, certP3085067]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29814928236937 : Nat.Prime 29814928236937 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 7457, 18510403]
  · decide
  · simp [certP2, certP3, certP7457, certP18510403]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row829 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (829*q^2) := by
  apply repeatCertificate 829 1 829 482254 828 829 1 [(2,4), (5,2), (317,1), (18653389,1), (564765209,1), (29814928236937,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP317, certP18653389, certP564765209, certP29814928236937]
  · decide +kernel
private theorem certP3517 : Nat.Prime 3517 := by norm_num
private theorem certP5381 : Nat.Prime 5381 := by norm_num
private theorem certP1695481 : Nat.Prime 1695481 := by
  apply prime_of_lucas_residues _ 22 [2, 2, 2, 3, 5, 71, 199]
  · decide
  · simp [certP2, certP3, certP5, certP71, certP199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8501 : Nat.Prime 8501 := by norm_num
private theorem certP30817 : Nat.Prime 30817 := by norm_num
private theorem certP1141164480853 : Nat.Prime 1141164480853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 11, 11, 8501, 30817]
  · decide
  · simp [certP2, certP3, certP11, certP8501, certP30817]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP67215740429897492678821 : Nat.Prime 67215740429897492678821 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 193, 1695481, 1141164480853]
  · decide
  · simp [certP2, certP3, certP5, certP193, certP1695481, certP1141164480853]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row830 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (830*q^2) := by
  apply repeatCertificate 830 2 415 241127 328 415 1 [(2,4), (13,1), (3517,1), (5381,1), (67215740429897492678821,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP3517, certP5381, certP67215740429897492678821]
  · decide +kernel
private theorem certP1109 : Nat.Prime 1109 := by norm_num
private theorem certP27967 : Nat.Prime 27967 := by norm_num
private theorem certP614938397 : Nat.Prime 614938397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 239, 27967]
  · decide
  · simp [certP2, certP23, certP239, certP27967]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP43645867665473 : Nat.Prime 43645867665473 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 1109, 614938397]
  · decide
  · simp [certP2, certP1109, certP614938397]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10837 : Nat.Prime 10837 := by norm_num
private theorem certP28513 : Nat.Prime 28513 := by norm_num
private theorem certP210768097 : Nat.Prime 210768097 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 7, 11, 28513]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP28513]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP54818252812537 : Nat.Prime 54818252812537 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 10837, 210768097]
  · decide
  · simp [certP2, certP3, certP10837, certP210768097]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row831 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (831*q^2) := by
  apply repeatCertificate 831 1 831 482254 552 67311 5 [(2,4), (41,1), (97,1), (43645867665473,1), (54818252812537,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP97, certP43645867665473, certP54818252812537]
  · decide +kernel
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP939767 : Nat.Prime 939767 := by norm_num
private theorem certP5638603 : Nat.Prime 5638603 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 939767]
  · decide
  · simp [certP2, certP3, certP939767]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53639015390461 : Nat.Prime 53639015390461 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 41, 1289, 5638603]
  · decide
  · simp [certP2, certP3, certP5, certP41, certP1289, certP5638603]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5685735631388867 : Nat.Prime 5685735631388867 := by
  apply prime_of_lucas_residues _ 2 [2, 53, 53639015390461]
  · decide
  · simp [certP2, certP53, certP53639015390461]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP282274031155931691083 : Nat.Prime 282274031155931691083 := by
  apply prime_of_lucas_residues _ 2 [2, 103, 241, 5685735631388867]
  · decide
  · simp [certP2, certP103, certP241, certP5685735631388867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20696331964352911590205561 : Nat.Prime 20696331964352911590205561 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 3, 5, 13, 47, 282274031155931691083]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP47, certP282274031155931691083]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row832 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (832*q^2) := by
  apply repeatCertificate 832 2 416 241127 384 6979321856 6 [(20696331964352911590205561,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP20696331964352911590205561]
  · decide +kernel
theorem range769_832 (s : ℕ) (lo : 769 ≤ s) (hi : s ≤ 832) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row769
  · exact row770
  · exact row771
  · exact row772
  · exact row773
  · exact row774
  · exact row775
  · exact row776
  · exact row777
  · exact row778
  · exact row779
  · exact row780
  · exact row781
  · exact row782
  · exact row783
  · exact row784
  · exact row785
  · exact row786
  · exact row787
  · exact row788
  · exact row789
  · exact row790
  · exact row791
  · exact row792
  · exact row793
  · exact row794
  · exact row795
  · exact row796
  · exact row797
  · exact row798
  · exact row799
  · exact row800
  · exact row801
  · exact row802
  · exact row803
  · exact row804
  · exact row805
  · exact row806
  · exact row807
  · exact row808
  · exact row809
  · exact row810
  · exact row811
  · exact row812
  · exact row813
  · exact row814
  · exact row815
  · exact row816
  · exact row817
  · exact row818
  · exact row819
  · exact row820
  · exact row821
  · exact row822
  · exact row823
  · exact row824
  · exact row825
  · exact row826
  · exact row827
  · exact row828
  · exact row829
  · exact row830
  · exact row831
  · exact row832
end TotientCounterexample.RepeatedRange_769_832
#print axioms TotientCounterexample.RepeatedRange_769_832.range769_832
