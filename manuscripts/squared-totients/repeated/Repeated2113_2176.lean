import Repeated
namespace TotientCounterexample.RepeatedRange_2113_2176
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
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP3733 : Nat.Prime 3733 := by norm_num
private theorem certP5581 : Nat.Prime 5581 := by norm_num
private theorem certP65777 : Nat.Prime 65777 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP438391 : Nat.Prime 438391 := by norm_num
private theorem certP26303461 : Nat.Prime 26303461 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 438391]
  · decide
  · simp [certP2, certP3, certP5, certP438391]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP41203 : Nat.Prime 41203 := by norm_num
private theorem certP139 : Nat.Prime 139 := by norm_num
private theorem certP1391113 : Nat.Prime 1391113 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 139, 139]
  · decide
  · simp [certP2, certP3, certP139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP40122620257301 : Nat.Prime 40122620257301 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 5, 7, 41203, 1391113]
  · decide
  · simp [certP2, certP5, certP7, certP41203, certP1391113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2113 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2113*q^2) := by
  apply repeatCertificate 2113 1 2113 482254 2112 2113 1 [(2,4), (73,1), (3733,1), (5581,1), (65777,1), (26303461,1), (40122620257301,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP3733, certP5581, certP65777, certP26303461, certP40122620257301]
  · decide +kernel
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP721991 : Nat.Prime 721991 := by norm_num
private theorem certP5775929 : Nat.Prime 5775929 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 721991]
  · decide
  · simp [certP2, certP721991]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2659 : Nat.Prime 2659 := by norm_num
private theorem certP63913 : Nat.Prime 63913 := by norm_num
private theorem certP40786720081 : Nat.Prime 40786720081 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 5, 2659, 63913]
  · decide
  · simp [certP2, certP3, certP5, certP2659, certP63913]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP11131 : Nat.Prime 11131 := by norm_num
private theorem certP3539659 : Nat.Prime 3539659 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 53, 11131]
  · decide
  · simp [certP2, certP3, certP53, certP11131]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9146167366009 : Nat.Prime 9146167366009 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 23, 31, 151, 3539659]
  · decide
  · simp [certP2, certP3, certP23, certP31, certP151, certP3539659]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP256092686248253 : Nat.Prime 256092686248253 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 9146167366009]
  · decide
  · simp [certP2, certP7, certP9146167366009]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2114 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2114*q^2) := by
  apply repeatCertificate 2114 2 1057 241127 900 1057 1 [(2,4), (13,1), (5775929,1), (40786720081,1), (256092686248253,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP5775929, certP40786720081, certP256092686248253]
  · decide +kernel
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP45737 : Nat.Prime 45737 := by norm_num
private theorem certP4482227 : Nat.Prime 4482227 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 7, 45737]
  · decide
  · simp [certP2, certP7, certP45737]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP104166955481 : Nat.Prime 104166955481 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 7, 83, 4482227]
  · decide
  · simp [certP2, certP5, certP7, certP83, certP4482227]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP2082061 : Nat.Prime 2082061 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 43, 269]
  · decide
  · simp [certP2, certP3, certP5, certP43, certP269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP71233 : Nat.Prime 71233 := by norm_num
private theorem certP1709593 : Nat.Prime 1709593 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 71233]
  · decide
  · simp [certP2, certP3, certP71233]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1754042419 : Nat.Prime 1754042419 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 19, 1709593]
  · decide
  · simp [certP2, certP3, certP19, certP1709593]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19370331651863244937 : Nat.Prime 19370331651863244937 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 13, 17, 2082061, 1754042419]
  · decide
  · simp [certP2, certP3, certP13, certP17, certP2082061, certP1754042419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2115 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2115*q^2) := by
  apply repeatCertificate 2115 1 2115 482254 1104 171315 3 [(2,4), (113,1), (104166955481,1), (19370331651863244937,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP104166955481, certP19370331651863244937]
  · decide +kernel
private theorem certP17681 : Nat.Prime 17681 := by norm_num
private theorem certP106861 : Nat.Prime 106861 := by norm_num
private theorem certP542713 : Nat.Prime 542713 := by norm_num
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP837503 : Nat.Prime 837503 := by norm_num
private theorem certP227800817 : Nat.Prime 227800817 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 17, 837503]
  · decide
  · simp [certP2, certP17, certP837503]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26424894773 : Nat.Prime 26424894773 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 29, 227800817]
  · decide
  · simp [certP2, certP29, certP227800817]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2116 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2116*q^2) := by
  apply repeatCertificate 2116 2 1058 241127 1012 606355001344 12 [(17681,1), (106861,1), (542713,1), (26424894773,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17681, certP106861, certP542713, certP26424894773]
  · decide +kernel
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP157999 : Nat.Prime 157999 := by norm_num
private theorem certP6319961 : Nat.Prime 6319961 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 157999]
  · decide
  · simp [certP2, certP5, certP157999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP631 : Nat.Prime 631 := by norm_num
private theorem certP33889 : Nat.Prime 33889 := by norm_num
private theorem certP1539645049 : Nat.Prime 1539645049 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 631, 33889]
  · decide
  · simp [certP2, certP3, certP631, certP33889]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP503 : Nat.Prime 503 := by norm_num
private theorem certP40181653 : Nat.Prime 40181653 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 7, 317, 503]
  · decide
  · simp [certP2, certP3, certP7, certP317, certP503]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31411605416221 : Nat.Prime 31411605416221 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 43, 101, 40181653]
  · decide
  · simp [certP2, certP3, certP5, certP43, certP101, certP40181653]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2117 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2117*q^2) := by
  apply repeatCertificate 2117 1 2117 482254 2016 2117 1 [(2,4), (17,1), (97,1), (181,1), (6319961,1), (1539645049,1), (31411605416221,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP97, certP181, certP6319961, certP1539645049, certP31411605416221]
  · decide +kernel
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP311 : Nat.Prime 311 := by norm_num
private theorem certP2131 : Nat.Prime 2131 := by norm_num
private theorem certP56299 : Nat.Prime 56299 := by norm_num
private theorem certP1688971 : Nat.Prime 1688971 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 56299]
  · decide
  · simp [certP2, certP3, certP5, certP56299]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP748633017809 : Nat.Prime 748633017809 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 13, 2131, 1688971]
  · decide
  · simp [certP2, certP13, certP2131, certP1688971]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP130457 : Nat.Prime 130457 := by norm_num
private theorem certP182378887 : Nat.Prime 182378887 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 233, 130457]
  · decide
  · simp [certP2, certP3, certP233, certP130457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3146035800751 : Nat.Prime 3146035800751 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 5, 5, 5, 23, 182378887]
  · decide
  · simp [certP2, certP3, certP5, certP23, certP182378887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP551923122498216641040372760972897 : Nat.Prime 551923122498216641040372760972897 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 47, 167, 311, 748633017809, 3146035800751]
  · decide
  · simp [certP2, certP3, certP47, certP167, certP311, certP748633017809, certP3146035800751]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2118 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2118*q^2) := by
  apply repeatCertificate 2118 2 1059 241127 704 1059 1 [(2,4), (551923122498216641040372760972897,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP551923122498216641040372760972897]
  · decide +kernel
private theorem certP3301 : Nat.Prime 3301 := by norm_num
private theorem certP2683 : Nat.Prime 2683 := by norm_num
private theorem certP5903 : Nat.Prime 5903 := by norm_num
private theorem certP1765513 : Nat.Prime 1765513 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 7, 31, 113]
  · decide
  · simp [certP2, certP3, certP7, certP31, certP113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP337427 : Nat.Prime 337427 := by norm_num
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP163 : Nat.Prime 163 := by norm_num
private theorem certP4131073 : Nat.Prime 4131073 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 11, 163]
  · decide
  · simp [certP2, certP3, certP11, certP163]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16524293 : Nat.Prime 16524293 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 4131073]
  · decide
  · simp [certP2, certP4131073]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10906033381 : Nat.Prime 10906033381 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 11, 16524293]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP16524293]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22079940753904123 : Nat.Prime 22079940753904123 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 337427, 10906033381]
  · decide
  · simp [certP2, certP3, certP337427, certP10906033381]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4939150576164863012689124217209 : Nat.Prime 4939150576164863012689124217209 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2683, 5903, 1765513, 22079940753904123]
  · decide
  · simp [certP2, certP2683, certP5903, certP1765513, certP22079940753904123]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2119 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2119*q^2) := by
  apply repeatCertificate 2119 1 2119 482254 1944 2119 1 [(2,4), (5,1), (3301,1), (4939150576164863012689124217209,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP3301, certP4939150576164863012689124217209]
  · decide +kernel
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP4464767 : Nat.Prime 4464767 := by
  apply prime_of_lucas_residues _ 5 [2, 59, 157, 241]
  · decide
  · simp [certP2, certP59, certP157, certP241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23931151121 : Nat.Prime 23931151121 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 67, 4464767]
  · decide
  · simp [certP2, certP5, certP67, certP4464767]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP132911 : Nat.Prime 132911 := by norm_num
private theorem certP457 : Nat.Prime 457 := by norm_num
private theorem certP9827329 : Nat.Prime 9827329 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 457]
  · decide
  · simp [certP2, certP3, certP7, certP457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2612320249439 : Nat.Prime 2612320249439 := by
  apply prime_of_lucas_residues _ 17 [2, 132911, 9827329]
  · decide
  · simp [certP2, certP132911, certP9827329]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP113620883885959731361 : Nat.Prime 113620883885959731361 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 3, 5, 31, 37, 79, 2612320249439]
  · decide
  · simp [certP2, certP3, certP5, certP31, certP37, certP79, certP2612320249439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2120 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2120*q^2) := by
  apply repeatCertificate 2120 2 1060 241127 832 4341760 7 [(23931151121,1), (113620883885959731361,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP23931151121, certP113620883885959731361]
  · decide +kernel
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP300069089 : Nat.Prime 300069089 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 11, 31, 107, 257]
  · decide
  · simp [certP2, certP11, certP31, certP107, certP257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP389 : Nat.Prime 389 := by norm_num
private theorem certP797 : Nat.Prime 797 := by norm_num
private theorem certP484891613 : Nat.Prime 484891613 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 23, 389, 797]
  · decide
  · simp [certP2, certP17, certP23, certP389, certP797]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12799 : Nat.Prime 12799 := by norm_num
private theorem certP759159887 : Nat.Prime 759159887 := by
  apply prime_of_lucas_residues _ 5 [2, 47, 631, 12799]
  · decide
  · simp [certP2, certP47, certP631, certP12799]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP51622872317 : Nat.Prime 51622872317 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 759159887]
  · decide
  · simp [certP2, certP17, certP759159887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2121 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2121*q^2) := by
  apply repeatCertificate 2121 1 2121 482254 1200 171801 5 [(2,4), (13,1), (29,1), (97,1), (300069089,1), (484891613,1), (51622872317,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP29, certP97, certP300069089, certP484891613, certP51622872317]
  · decide +kernel
private theorem certP1289 : Nat.Prime 1289 := by norm_num
private theorem certP4114489 : Nat.Prime 4114489 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 7, 19, 1289]
  · decide
  · simp [certP2, certP3, certP7, certP19, certP1289]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP34721 : Nat.Prime 34721 := by norm_num
private theorem certP10277417 : Nat.Prime 10277417 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 37, 34721]
  · decide
  · simp [certP2, certP37, certP34721]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1193 : Nat.Prime 1193 := by norm_num
private theorem certP511669 : Nat.Prime 511669 := by norm_num
private theorem certP14851 : Nat.Prime 14851 := by norm_num
private theorem certP1306889 : Nat.Prime 1306889 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 14851]
  · decide
  · simp [certP2, certP11, certP14851]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP108494359471801769 : Nat.Prime 108494359471801769 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 1193, 511669, 1306889]
  · decide
  · simp [certP2, certP17, certP1193, certP511669, certP1306889]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2122 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2122*q^2) := by
  apply repeatCertificate 2122 2 1061 241127 1060 1061 1 [(2,4), (233,1), (4114489,1), (10277417,1), (108494359471801769,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP233, certP4114489, certP10277417, certP108494359471801769]
  · decide +kernel
private theorem certP1409 : Nat.Prime 1409 := by norm_num
private theorem certP6661 : Nat.Prime 6661 := by norm_num
private theorem certP158581 : Nat.Prime 158581 := by norm_num
private theorem certP251 : Nat.Prime 251 := by norm_num
private theorem certP10847 : Nat.Prime 10847 := by norm_num
private theorem certP78704834077 : Nat.Prime 78704834077 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 11, 73, 251, 10847]
  · decide
  · simp [certP2, certP3, certP11, certP73, certP251, certP10847]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5037109380929 : Nat.Prime 5037109380929 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 78704834077]
  · decide
  · simp [certP2, certP78704834077]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22485656276467057 : Nat.Prime 22485656276467057 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 3, 3, 31, 5037109380929]
  · decide
  · simp [certP2, certP3, certP31, certP5037109380929]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1439082001693891649 : Nat.Prime 1439082001693891649 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 22485656276467057]
  · decide
  · simp [certP2, certP22485656276467057]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13202138283539761987927 : Nat.Prime 13202138283539761987927 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 11, 139, 1439082001693891649]
  · decide
  · simp [certP2, certP3, certP11, certP139, certP1439082001693891649]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8374433164568075983229806349 : Nat.Prime 8374433164568075983229806349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 158581, 13202138283539761987927]
  · decide
  · simp [certP2, certP158581, certP13202138283539761987927]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2123 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2123*q^2) := by
  apply repeatCertificate 2123 1 2123 482254 1920 2123 1 [(2,4), (1409,1), (6661,1), (8374433164568075983229806349,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1409, certP6661, certP8374433164568075983229806349]
  · decide +kernel
private theorem certP409 : Nat.Prime 409 := by norm_num
private theorem certP216901 : Nat.Prime 216901 := by norm_num
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP3049157 : Nat.Prime 3049157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 23, 23, 131]
  · decide
  · simp [certP2, certP11, certP23, certP131]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP113233 : Nat.Prime 113233 := by norm_num
private theorem certP1416244989017 : Nat.Prime 1416244989017 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 13, 13, 29, 29, 113233]
  · decide
  · simp [certP2, certP11, certP13, certP29, certP113233]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2124 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2124*q^2) := by
  apply repeatCertificate 2124 2 1062 241127 696 22021632 9 [(5,1), (13,1), (17,1), (409,1), (216901,1), (3049157,1), (1416244989017,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP13, certP17, certP409, certP216901, certP3049157, certP1416244989017]
  · decide +kernel
private theorem certP12457 : Nat.Prime 12457 := by norm_num
private theorem certP4231 : Nat.Prime 4231 := by norm_num
private theorem certP179 : Nat.Prime 179 := by norm_num
private theorem certP5641 : Nat.Prime 5641 := by norm_num
private theorem certP216217 : Nat.Prime 216217 := by norm_num
private theorem certP1151 : Nat.Prime 1151 := by norm_num
private theorem certP320585729 : Nat.Prime 320585729 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 17, 1151]
  · decide
  · simp [certP2, certP17, certP1151]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP279964615659171570509 : Nat.Prime 279964615659171570509 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 179, 5641, 216217, 320585729]
  · decide
  · simp [certP2, certP179, certP5641, certP216217, certP320585729]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9476242310831639318588633 : Nat.Prime 9476242310831639318588633 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 4231, 279964615659171570509]
  · decide
  · simp [certP2, certP4231, certP279964615659171570509]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2125 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2125*q^2) := by
  apply repeatCertificate 2125 1 2125 482254 1600 830078125 4 [(2,4), (12457,1), (9476242310831639318588633,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP12457, certP9476242310831639318588633]
  · decide +kernel
private theorem certP211 : Nat.Prime 211 := by norm_num
private theorem certP1279 : Nat.Prime 1279 := by norm_num
private theorem certP177379 : Nat.Prime 177379 := by norm_num
private theorem certP4966613 : Nat.Prime 4966613 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 177379]
  · decide
  · simp [certP2, certP7, certP177379]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP839 : Nat.Prime 839 := by norm_num
private theorem certP309391 : Nat.Prime 309391 := by norm_num
private theorem certP6806603 : Nat.Prime 6806603 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 309391]
  · decide
  · simp [certP2, certP11, certP309391]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1429386631 : Nat.Prime 1429386631 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 5, 7, 6806603]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP6806603]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16789575367727 : Nat.Prime 16789575367727 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 839, 1429386631]
  · decide
  · simp [certP2, certP7, certP839, certP1429386631]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3001943638289977151437 : Nat.Prime 3001943638289977151437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 4966613, 16789575367727]
  · decide
  · simp [certP2, certP3, certP4966613, certP16789575367727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3240526110886711375524607013 : Nat.Prime 3240526110886711375524607013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 211, 1279, 3001943638289977151437]
  · decide
  · simp [certP2, certP211, certP1279, certP3001943638289977151437]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2126 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2126*q^2) := by
  apply repeatCertificate 2126 2 1063 241127 1062 1063 1 [(2,4), (29,1), (73,1), (157,1), (3240526110886711375524607013,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP73, certP157, certP3240526110886711375524607013]
  · decide +kernel
private theorem certP7349 : Nat.Prime 7349 := by norm_num
private theorem certP433 : Nat.Prime 433 := by norm_num
private theorem certP22051 : Nat.Prime 22051 := by norm_num
private theorem certP2998937 : Nat.Prime 2998937 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 22051]
  · decide
  · simp [certP2, certP17, certP22051]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP143948977 : Nat.Prime 143948977 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 2998937]
  · decide
  · simp [certP2, certP3, certP2998937]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP373979442247 : Nat.Prime 373979442247 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 433, 143948977]
  · decide
  · simp [certP2, certP3, certP433, certP143948977]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP46061 : Nat.Prime 46061 := by norm_num
private theorem certP665212963 : Nat.Prime 665212963 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 29, 83, 46061]
  · decide
  · simp [certP2, certP3, certP29, certP83, certP46061]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP921985166719 : Nat.Prime 921985166719 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 7, 11, 665212963]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP665212963]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37395718362122641 : Nat.Prime 37395718362122641 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 5, 13, 13, 921985166719]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP921985166719]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP55940919581970086608762457309 : Nat.Prime 55940919581970086608762457309 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 373979442247, 37395718362122641]
  · decide
  · simp [certP2, certP373979442247, certP37395718362122641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2127 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2127*q^2) := by
  apply repeatCertificate 2127 1 2127 482254 1416 172287 5 [(2,4), (7349,1), (55940919581970086608762457309,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP7349, certP55940919581970086608762457309]
  · decide +kernel
private theorem certP239689 : Nat.Prime 239689 := by norm_num
private theorem certP57525361 : Nat.Prime 57525361 := by
  apply prime_of_lucas_residues _ 21 [2, 2, 2, 2, 3, 5, 239689]
  · decide
  · simp [certP2, certP3, certP5, certP239689]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1223 : Nat.Prime 1223 := by norm_num
private theorem certP6257 : Nat.Prime 6257 := by norm_num
private theorem certP424961 : Nat.Prime 424961 := by norm_num
private theorem certP5099533 : Nat.Prime 5099533 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 424961]
  · decide
  · simp [certP2, certP3, certP424961]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP69149667481 : Nat.Prime 69149667481 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 113, 5099533]
  · decide
  · simp [certP2, certP3, certP5, certP113, certP5099533]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3162228852400522779817 : Nat.Prime 3162228852400522779817 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 83, 1223, 6257, 69149667481]
  · decide
  · simp [certP2, certP3, certP83, certP1223, certP6257, certP69149667481]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2128 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2128*q^2) := by
  apply repeatCertificate 2128 2 1064 241127 864 69730304 7 [(57525361,1), (3162228852400522779817,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP57525361, certP3162228852400522779817]
  · decide +kernel
private theorem certP26881 : Nat.Prime 26881 := by norm_num
private theorem certP67579 : Nat.Prime 67579 := by norm_num
private theorem certP3514109 : Nat.Prime 3514109 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 67579]
  · decide
  · simp [certP2, certP13, certP67579]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP32029 : Nat.Prime 32029 := by norm_num
private theorem certP8931094477 : Nat.Prime 8931094477 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 19, 1223, 32029]
  · decide
  · simp [certP2, certP3, certP19, certP1223, certP32029]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP13829 : Nat.Prime 13829 := by norm_num
private theorem certP5642233 : Nat.Prime 5642233 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 2, 3, 17, 13829]
  · decide
  · simp [certP2, certP3, certP17, certP13829]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5159257855201 : Nat.Prime 5159257855201 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 3, 5, 5, 127, 5642233]
  · decide
  · simp [certP2, certP3, certP5, certP127, certP5642233]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2129 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2129*q^2) := by
  apply repeatCertificate 2129 1 2129 482254 2128 2129 1 [(2,4), (5,2), (26881,1), (3514109,1), (8931094477,1), (5159257855201,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP26881, certP3514109, certP8931094477, certP5159257855201]
  · decide +kernel
private theorem certP149057 : Nat.Prime 149057 := by norm_num
private theorem certP4789 : Nat.Prime 4789 := by norm_num
private theorem certP6369371 : Nat.Prime 6369371 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 7, 19, 4789]
  · decide
  · simp [certP2, certP5, certP7, certP19, certP4789]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP611459617 : Nat.Prime 611459617 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 6369371]
  · decide
  · simp [certP2, certP3, certP6369371]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6397 : Nat.Prime 6397 := by norm_num
private theorem certP185569 : Nat.Prime 185569 := by norm_num
private theorem certP111585979943 : Nat.Prime 111585979943 := by
  apply prime_of_lucas_residues _ 5 [2, 47, 6397, 185569]
  · decide
  · simp [certP2, certP47, certP6397, certP185569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP223171959887 : Nat.Prime 223171959887 := by
  apply prime_of_lucas_residues _ 5 [2, 111585979943]
  · decide
  · simp [certP2, certP111585979943]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4463439197741 : Nat.Prime 4463439197741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 223171959887]
  · decide
  · simp [certP2, certP5, certP223171959887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1553276840813869 : Nat.Prime 1553276840813869 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 29, 4463439197741]
  · decide
  · simp [certP2, certP3, certP29, certP4463439197741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2130 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2130*q^2) := by
  apply repeatCertificate 2130 2 1065 241127 560 3328125 6 [(2,4), (149057,1), (611459617,1), (1553276840813869,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP149057, certP611459617, certP1553276840813869]
  · decide +kernel
private theorem certP3469 : Nat.Prime 3469 := by norm_num
private theorem certP844957 : Nat.Prime 844957 := by norm_num
private theorem certP3379829 : Nat.Prime 3379829 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 844957]
  · decide
  · simp [certP2, certP844957]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP263 : Nat.Prime 263 := by norm_num
private theorem certP173561 : Nat.Prime 173561 := by norm_num
private theorem certP547758517 : Nat.Prime 547758517 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 263, 173561]
  · decide
  · simp [certP2, certP3, certP263, certP173561]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6287 : Nat.Prime 6287 := by norm_num
private theorem certP5633153 : Nat.Prime 5633153 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 7, 6287]
  · decide
  · simp [certP2, certP7, certP6287]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26363156041 : Nat.Prime 26363156041 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 5, 13, 5633153]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP5633153]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP141728326876417 : Nat.Prime 141728326876417 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 26363156041]
  · decide
  · simp [certP2, certP3, certP7, certP26363156041]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP109226010990036752583129431493454681 : Nat.Prime 109226010990036752583129431493454681 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 5, 3469, 3379829, 547758517, 141728326876417]
  · decide
  · simp [certP2, certP3, certP5, certP3469, certP3379829, certP547758517, certP141728326876417]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2131 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2131*q^2) := by
  apply repeatCertificate 2131 1 2131 482254 2130 2131 1 [(2,4), (109226010990036752583129431493454681,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP109226010990036752583129431493454681]
  · decide +kernel
private theorem certP10037 : Nat.Prime 10037 := by norm_num
private theorem certP35797 : Nat.Prime 35797 := by norm_num
private theorem certP2341 : Nat.Prime 2341 := by norm_num
private theorem certP5783 : Nat.Prime 5783 := by norm_num
private theorem certP39079 : Nat.Prime 39079 := by norm_num
private theorem certP24407336557 : Nat.Prime 24407336557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 5783, 39079]
  · decide
  · simp [certP2, certP3, certP5783, certP39079]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1371301797118489 : Nat.Prime 1371301797118489 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 2341, 24407336557]
  · decide
  · simp [certP2, certP3, certP2341, certP24407336557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1376907678865109383033 : Nat.Prime 1376907678865109383033 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 17, 23, 107, 1371301797118489]
  · decide
  · simp [certP2, certP3, certP17, certP23, certP107, certP1371301797118489]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2132 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2132*q^2) := by
  apply repeatCertificate 2132 2 1066 241127 960 272896 9 [(113,1), (10037,1), (35797,1), (1376907678865109383033,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP113, certP10037, certP35797, certP1376907678865109383033]
  · decide +kernel
private theorem certP857 : Nat.Prime 857 := by norm_num
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP2239 : Nat.Prime 2239 := by norm_num
private theorem certP773 : Nat.Prime 773 := by norm_num
private theorem certP392807 : Nat.Prime 392807 := by norm_num
private theorem certP5465516599 : Nat.Prime 5465516599 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 773, 392807]
  · decide
  · simp [certP2, certP3, certP773, certP392807]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2065965274423 : Nat.Prime 2065965274423 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 3, 7, 5465516599]
  · decide
  · simp [certP2, certP3, certP7, certP5465516599]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1961295209759633129 : Nat.Prime 1961295209759633129 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 53, 2239, 2065965274423]
  · decide
  · simp [certP2, certP53, certP2239, certP2065965274423]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP175637908624394665968209 : Nat.Prime 175637908624394665968209 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 29, 193, 1961295209759633129]
  · decide
  · simp [certP2, certP29, certP193, certP1961295209759633129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2133 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2133*q^2) := by
  apply repeatCertificate 2133 1 2133 482254 1404 1133563653 5 [(2,4), (409,1), (857,1), (175637908624394665968209,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP409, certP857, certP175637908624394665968209]
  · decide +kernel
private theorem certP2909 : Nat.Prime 2909 := by norm_num
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP223 : Nat.Prime 223 := by norm_num
private theorem certP1033 : Nat.Prime 1033 := by norm_num
private theorem certP1087 : Nat.Prime 1087 := by norm_num
private theorem certP281 : Nat.Prime 281 := by norm_num
private theorem certP26633 : Nat.Prime 26633 := by norm_num
private theorem certP89806477 : Nat.Prime 89806477 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 281, 26633]
  · decide
  · simp [certP2, certP3, certP281, certP26633]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP773617134265925868683 : Nat.Prime 773617134265925868683 := by
  apply prime_of_lucas_residues _ 2 [2, 103, 167, 223, 1033, 1087, 89806477]
  · decide
  · simp [certP2, certP103, certP167, certP223, certP1033, certP1087, certP89806477]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP896297156967951447662793269801281 : Nat.Prime 896297156967951447662793269801281 := by
  apply prime_of_lucas_residues _ 37 [2, 2, 2, 2, 2, 2, 3, 5, 7, 13, 47, 97, 2909, 773617134265925868683]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP13, certP47, certP97, certP2909, certP773617134265925868683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2134 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2134*q^2) := by
  apply repeatCertificate 2134 2 1067 241127 960 1067 1 [(2,4), (896297156967951447662793269801281,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP896297156967951447662793269801281]
  · decide +kernel
private theorem certP271 : Nat.Prime 271 := by norm_num
private theorem certP24239 : Nat.Prime 24239 := by norm_num
private theorem certP869443 : Nat.Prime 869443 := by norm_num
private theorem certP2193089366656129 : Nat.Prime 2193089366656129 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 2, 2, 3, 271, 24239, 869443]
  · decide
  · simp [certP2, certP3, certP271, certP24239, certP869443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2347 : Nat.Prime 2347 := by norm_num
private theorem certP74779 : Nat.Prime 74779 := by norm_num
private theorem certP26023093 : Nat.Prime 26023093 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 29, 74779]
  · decide
  · simp [certP2, certP3, certP29, certP74779]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP25505420815569601 : Nat.Prime 25505420815569601 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 29, 2347, 26023093]
  · decide
  · simp [certP2, certP3, certP5, certP29, certP2347, certP26023093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2135 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2135*q^2) := by
  apply repeatCertificate 2135 1 2135 482254 1440 1334375 5 [(2,4), (2193089366656129,1), (25505420815569601,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2193089366656129, certP25505420815569601]
  · decide +kernel
private theorem certP19793 : Nat.Prime 19793 := by norm_num
private theorem certP601 : Nat.Prime 601 := by norm_num
private theorem certP1610681 : Nat.Prime 1610681 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 67, 601]
  · decide
  · simp [certP2, certP5, certP67, certP601]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP34253 : Nat.Prime 34253 := by norm_num
private theorem certP6850601 : Nat.Prime 6850601 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 34253]
  · decide
  · simp [certP2, certP5, certP34253]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP72794486227 : Nat.Prime 72794486227 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 11, 23, 6850601]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP23, certP6850601]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37937574442063321 : Nat.Prime 37937574442063321 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 3, 5, 43, 101, 72794486227]
  · decide
  · simp [certP2, certP3, certP5, certP43, certP101, certP72794486227]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2136 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2136*q^2) := by
  apply repeatCertificate 2136 2 1068 241127 704 4374528 7 [(5,2), (73,1), (19793,1), (1610681,1), (37937574442063321,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP73, certP19793, certP1610681, certP37937574442063321]
  · decide +kernel
private theorem certP509 : Nat.Prime 509 := by norm_num
private theorem certP4229 : Nat.Prime 4229 := by norm_num
private theorem certP77492197 : Nat.Prime 77492197 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 3, 509, 4229]
  · decide
  · simp [certP2, certP3, certP509, certP4229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP1031 : Nat.Prime 1031 := by norm_num
private theorem certP3331 : Nat.Prime 3331 := by norm_num
private theorem certP11717 : Nat.Prime 11717 := by norm_num
private theorem certP1054531 : Nat.Prime 1054531 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 3, 5, 11717]
  · decide
  · simp [certP2, certP3, certP5, certP11717]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP905376646362229 : Nat.Prime 905376646362229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 47, 457, 3331, 1054531]
  · decide
  · simp [certP2, certP3, certP47, certP457, certP3331, certP1054531]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2800539058502591775614177 : Nat.Prime 2800539058502591775614177 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 29, 53, 61, 1031, 905376646362229]
  · decide
  · simp [certP2, certP29, certP53, certP61, certP1031, certP905376646362229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2137 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2137*q^2) := by
  apply repeatCertificate 2137 1 2137 482254 2136 2137 1 [(2,4), (509,1), (77492197,1), (2800539058502591775614177,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP509, certP77492197, certP2800539058502591775614177]
  · decide +kernel
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP14561 : Nat.Prime 14561 := by norm_num
private theorem certP3785861 : Nat.Prime 3785861 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 13, 14561]
  · decide
  · simp [certP2, certP5, certP13, certP14561]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29443 : Nat.Prime 29443 := by norm_num
private theorem certP40213 : Nat.Prime 40213 := by norm_num
private theorem certP535243 : Nat.Prime 535243 := by norm_num
private theorem certP225684000622408061389 : Nat.Prime 225684000622408061389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 59, 503, 29443, 40213, 535243]
  · decide
  · simp [certP2, certP3, certP59, certP503, certP29443, certP40213, certP535243]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2138 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2138*q^2) := by
  apply repeatCertificate 2138 2 1069 241127 1068 1069 1 [(2,4), (17,1), (149,1), (509,1), (3785861,1), (225684000622408061389,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP149, certP509, certP3785861, certP225684000622408061389]
  · decide +kernel
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP577 : Nat.Prime 577 := by norm_num
private theorem certP2089 : Nat.Prime 2089 := by norm_num
private theorem certP13397 : Nat.Prime 13397 := by norm_num
private theorem certP123289 : Nat.Prime 123289 := by norm_num
private theorem certP1479469 : Nat.Prime 1479469 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 123289]
  · decide
  · simp [certP2, certP3, certP123289]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5573 : Nat.Prime 5573 := by norm_num
private theorem certP3187757 : Nat.Prime 3187757 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 13, 5573]
  · decide
  · simp [certP2, certP11, certP13, certP5573]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP35129 : Nat.Prime 35129 := by norm_num
private theorem certP26417009 : Nat.Prime 26417009 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 47, 35129]
  · decide
  · simp [certP2, certP47, certP35129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2139 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2139*q^2) := by
  apply repeatCertificate 2139 1 2139 482254 1320 173259 5 [(2,4), (173,1), (577,1), (2089,1), (13397,1), (1479469,1), (3187757,1), (26417009,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP173, certP577, certP2089, certP13397, certP1479469, certP3187757, certP26417009]
  · decide +kernel
private theorem certP2381 : Nat.Prime 2381 := by norm_num
private theorem certP5157247 : Nat.Prime 5157247 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 19, 19, 2381]
  · decide
  · simp [certP2, certP3, certP19, certP2381]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14827 : Nat.Prime 14827 := by norm_num
private theorem certP24820399 : Nat.Prime 24820399 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 3, 31, 14827]
  · decide
  · simp [certP2, certP3, certP31, certP14827]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP55721 : Nat.Prime 55721 := by norm_num
private theorem certP257208137 : Nat.Prime 257208137 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 577, 55721]
  · decide
  · simp [certP2, certP577, certP55721]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2831456185190049839321447 : Nat.Prime 2831456185190049839321447 := by
  apply prime_of_lucas_residues _ 5 [2, 43, 5157247, 24820399, 257208137]
  · decide
  · simp [certP2, certP43, certP5157247, certP24820399, certP257208137]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2956040257338412032251590669 : Nat.Prime 2956040257338412032251590669 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 29, 2831456185190049839321447]
  · decide
  · simp [certP2, certP3, certP29, certP2831456185190049839321447]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2140 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2140*q^2) := by
  apply repeatCertificate 2140 2 1070 241127 848 273920 9 [(13,1), (1193,1), (2956040257338412032251590669,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP1193, certP2956040257338412032251590669]
  · decide +kernel
private theorem certP673 : Nat.Prime 673 := by norm_num
private theorem certP8527 : Nat.Prime 8527 := by norm_num
private theorem certP30736321877 : Nat.Prime 30736321877 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 103, 673, 8527]
  · decide
  · simp [certP2, certP13, certP103, certP673, certP8527]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP379087 : Nat.Prime 379087 := by norm_num
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP983 : Nat.Prime 983 := by norm_num
private theorem certP2372963 : Nat.Prime 2372963 := by
  apply prime_of_lucas_residues _ 2 [2, 17, 71, 983]
  · decide
  · simp [certP2, certP17, certP71, certP983]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14237779 : Nat.Prime 14237779 := by
  apply prime_of_lucas_residues _ 10 [2, 3, 2372963]
  · decide
  · simp [certP2, certP3, certP2372963]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP132126589121 : Nat.Prime 132126589121 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 2, 2, 5, 29, 14237779]
  · decide
  · simp [certP2, certP5, certP29, certP14237779]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP49601623808898435488101 : Nat.Prime 49601623808898435488101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 3301, 379087, 132126589121]
  · decide
  · simp [certP2, certP3, certP5, certP3301, certP379087, certP132126589121]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2141 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2141*q^2) := by
  apply repeatCertificate 2141 1 2141 482254 2140 2141 1 [(2,4), (73,1), (30736321877,1), (49601623808898435488101,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP30736321877, certP49601623808898435488101]
  · decide +kernel
private theorem certP787 : Nat.Prime 787 := by norm_num
private theorem certP1663 : Nat.Prime 1663 := by norm_num
private theorem certP1218815394061 : Nat.Prime 1218815394061 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 5, 11, 17, 83, 787, 1663]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP17, certP83, certP787, certP1663]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3191 : Nat.Prime 3191 := by norm_num
private theorem certP707563 : Nat.Prime 707563 := by norm_num
private theorem certP320648487022529 : Nat.Prime 320648487022529 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 7, 317, 3191, 707563]
  · decide
  · simp [certP2, certP7, certP317, certP3191, certP707563]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP57716727664055221 : Nat.Prime 57716727664055221 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 320648487022529]
  · decide
  · simp [certP2, certP3, certP5, certP320648487022529]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2142 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2142*q^2) := by
  apply repeatCertificate 2142 2 1071 241127 576 7026831 5 [(2,4), (1218815394061,1), (57716727664055221,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1218815394061, certP57716727664055221]
  · decide +kernel
private theorem certP461 : Nat.Prime 461 := by norm_num
private theorem certP6581 : Nat.Prime 6581 := by norm_num
private theorem certP9109 : Nat.Prime 9109 := by norm_num
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP69463 : Nat.Prime 69463 := by norm_num
private theorem certP1669 : Nat.Prime 1669 := by norm_num
private theorem certP11035429 : Nat.Prime 11035429 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 19, 29, 1669]
  · decide
  · simp [certP2, certP3, certP19, certP29, certP1669]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8108608260944407 : Nat.Prime 8108608260944407 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 41, 43, 69463, 11035429]
  · decide
  · simp [certP2, certP3, certP41, certP43, certP69463, certP11035429]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2776889910349646116035349 : Nat.Prime 2776889910349646116035349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 241, 9109, 8108608260944407]
  · decide
  · simp [certP2, certP3, certP13, certP241, certP9109, certP8108608260944407]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2832427708556639038356055981 : Nat.Prime 2832427708556639038356055981 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 3, 5, 17, 2776889910349646116035349]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP2776889910349646116035349]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2143 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2143*q^2) := by
  apply repeatCertificate 2143 1 2143 482254 2142 2143 1 [(2,4), (13,1), (461,1), (6581,1), (2832427708556639038356055981,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP461, certP6581, certP2832427708556639038356055981]
  · decide +kernel
private theorem certP1747 : Nat.Prime 1747 := by norm_num
private theorem certP871771 : Nat.Prime 871771 := by norm_num
private theorem certP55639 : Nat.Prime 55639 := by norm_num
private theorem certP659 : Nat.Prime 659 := by norm_num
private theorem certP1993 : Nat.Prime 1993 := by norm_num
private theorem certP625172213 : Nat.Prime 625172213 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 17, 659, 1993]
  · decide
  · simp [certP2, certP7, certP17, certP659, certP1993]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1250344427 : Nat.Prime 1250344427 := by
  apply prime_of_lucas_residues _ 2 [2, 625172213]
  · decide
  · simp [certP2, certP625172213]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP417407481443119 : Nat.Prime 417407481443119 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 55639, 1250344427]
  · decide
  · simp [certP2, certP3, certP55639, certP1250344427]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP826416356247944561033353901 : Nat.Prime 826416356247944561033353901 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 5, 13, 1747, 871771, 417407481443119]
  · decide
  · simp [certP2, certP5, certP13, certP1747, certP871771, certP417407481443119]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2144 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2144*q^2) := by
  apply repeatCertificate 2144 2 1072 241127 1056 4496293888 7 [(5,1), (826416356247944561033353901,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP826416356247944561033353901]
  · decide +kernel
private theorem certP349 : Nat.Prime 349 := by norm_num
private theorem certP1733 : Nat.Prime 1733 := by norm_num
private theorem certP13649 : Nat.Prime 13649 := by norm_num
private theorem certP64150301 : Nat.Prime 64150301 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 5, 47, 13649]
  · decide
  · simp [certP2, certP5, certP47, certP13649]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1217 : Nat.Prime 1217 := by norm_num
private theorem certP2243 : Nat.Prime 2243 := by norm_num
private theorem certP12697 : Nat.Prime 12697 := by norm_num
private theorem certP27866153183629 : Nat.Prime 27866153183629 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 67, 1217, 2243, 12697]
  · decide
  · simp [certP2, certP3, certP67, certP1217, certP2243, certP12697]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2145 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2145*q^2) := by
  apply repeatCertificate 2145 1 2145 482254 960 542953125 6 [(2,4), (53,1), (349,1), (1733,1), (64150301,1), (27866153183629,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP349, certP1733, certP64150301, certP27866153183629]
  · decide +kernel
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP9533 : Nat.Prime 9533 := by norm_num
private theorem certP1093 : Nat.Prime 1093 := by norm_num
private theorem certP13279951 : Nat.Prime 13279951 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 3, 3, 5, 5, 1093]
  · decide
  · simp [certP2, certP3, certP5, certP1093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2124792161 : Nat.Prime 2124792161 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 13279951]
  · decide
  · simp [certP2, certP5, certP13279951]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP52460899 : Nat.Prime 52460899 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 79, 97, 163]
  · decide
  · simp [certP2, certP3, certP7, certP79, certP97, certP163]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP562417 : Nat.Prime 562417 := by norm_num
private theorem certP8998673 : Nat.Prime 8998673 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 562417]
  · decide
  · simp [certP2, certP562417]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26436394621673513 : Nat.Prime 26436394621673513 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 52460899, 8998673]
  · decide
  · simp [certP2, certP7, certP52460899, certP8998673]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2146 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2146*q^2) := by
  apply repeatCertificate 2146 2 1073 241127 1008 1073 1 [(2,4), (17,1), (109,1), (9533,1), (2124792161,1), (26436394621673513,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP109, certP9533, certP2124792161, certP26436394621673513]
  · decide +kernel
private theorem certP732461 : Nat.Prime 732461 := by norm_num
private theorem certP68899 : Nat.Prime 68899 := by norm_num
private theorem certP1103 : Nat.Prime 1103 := by norm_num
private theorem certP303827 : Nat.Prime 303827 := by norm_num
private theorem certP1822963 : Nat.Prime 1822963 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 303827]
  · decide
  · simp [certP2, certP3, certP303827]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9013 : Nat.Prime 9013 := by norm_num
private theorem certP1009457 : Nat.Prime 1009457 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 9013]
  · decide
  · simp [certP2, certP7, certP9013]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP58886488354913 : Nat.Prime 58886488354913 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 1822963, 1009457]
  · decide
  · simp [certP2, certP1822963, certP1009457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26500333035431367913 : Nat.Prime 26500333035431367913 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 17, 1103, 58886488354913]
  · decide
  · simp [certP2, certP3, certP17, certP1103, certP58886488354913]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17596221135526428294233 : Nat.Prime 17596221135526428294233 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 83, 26500333035431367913]
  · decide
  · simp [certP2, certP83, certP26500333035431367913]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9698896320133083064354875737 : Nat.Prime 9698896320133083064354875737 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 68899, 17596221135526428294233]
  · decide
  · simp [certP2, certP68899, certP17596221135526428294233]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2147 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2147*q^2) := by
  apply repeatCertificate 2147 1 2147 482254 2016 2147 1 [(2,4), (13,1), (732461,1), (9698896320133083064354875737,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP732461, certP9698896320133083064354875737]
  · decide +kernel
private theorem certP26953 : Nat.Prime 26953 := by norm_num
private theorem certP2777 : Nat.Prime 2777 := by norm_num
private theorem certP9713947 : Nat.Prime 9713947 := by
  apply prime_of_lucas_residues _ 14 [2, 3, 11, 53, 2777]
  · decide
  · simp [certP2, certP3, certP11, certP53, certP2777]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP148040552281 : Nat.Prime 148040552281 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 127, 9713947]
  · decide
  · simp [certP2, certP3, certP5, certP127, certP9713947]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP670517 : Nat.Prime 670517 := by norm_num
private theorem certP27135822991 : Nat.Prime 27135822991 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 19, 71, 670517]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP71, certP670517]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9114380226217081 : Nat.Prime 9114380226217081 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 3, 3, 3, 5, 311, 27135822991]
  · decide
  · simp [certP2, certP3, certP5, certP311, certP27135822991]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2148 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2148*q^2) := by
  apply repeatCertificate 2148 2 1074 241127 712 274944 9 [(26953,1), (148040552281,1), (9114380226217081,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP26953, certP148040552281, certP9114380226217081]
  · decide +kernel
private theorem certP4733 : Nat.Prime 4733 := by norm_num
private theorem certP1039 : Nat.Prime 1039 := by norm_num
private theorem certP7309 : Nat.Prime 7309 := by norm_num
private theorem certP729028897 : Nat.Prime 729028897 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 1039, 7309]
  · decide
  · simp [certP2, certP3, certP1039, certP7309]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP5861 : Nat.Prime 5861 := by norm_num
private theorem certP264739 : Nat.Prime 264739 := by norm_num
private theorem certP13766429 : Nat.Prime 13766429 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 264739]
  · decide
  · simp [certP2, certP13, certP264739]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16459748235277 : Nat.Prime 16459748235277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 17, 5861, 13766429]
  · decide
  · simp [certP2, certP3, certP17, certP5861, certP13766429]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP41936903702257563343 : Nat.Prime 41936903702257563343 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 7, 73, 277, 16459748235277]
  · decide
  · simp [certP2, certP3, certP7, certP73, certP277, certP16459748235277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4025942755416726080929 : Nat.Prime 4025942755416726080929 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 2, 3, 41936903702257563343]
  · decide
  · simp [certP2, certP3, certP41936903702257563343]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2149 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2149*q^2) := by
  apply repeatCertificate 2149 1 2149 482254 1836 2149 1 [(2,4), (5,1), (4733,1), (729028897,1), (4025942755416726080929,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP4733, certP729028897, certP4025942755416726080929]
  · decide +kernel
private theorem certP1553 : Nat.Prime 1553 := by norm_num
private theorem certP3059659 : Nat.Prime 3059659 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 7, 7, 3469]
  · decide
  · simp [certP2, certP3, certP7, certP3469]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP863 : Nat.Prime 863 := by norm_num
private theorem certP2447 : Nat.Prime 2447 := by norm_num
private theorem certP168761 : Nat.Prime 168761 := by norm_num
private theorem certP163223367339419 : Nat.Prime 163223367339419 := by
  apply prime_of_lucas_residues _ 2 [2, 229, 863, 2447, 168761]
  · decide
  · simp [certP2, certP229, certP863, certP2447, certP168761]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP90007654621230430716256567477 : Nat.Prime 90007654621230430716256567477 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 19, 509, 1553, 3059659, 163223367339419]
  · decide
  · simp [certP2, certP3, certP19, certP509, certP1553, certP3059659, certP163223367339419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2150 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2150*q^2) := by
  apply repeatCertificate 2150 2 1075 241127 840 671875 3 [(2,4), (13,1), (90007654621230430716256567477,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP90007654621230430716256567477]
  · decide +kernel
private theorem certP17467 : Nat.Prime 17467 := by norm_num
private theorem certP60607 : Nat.Prime 60607 := by norm_num
private theorem certP9333479 : Nat.Prime 9333479 := by
  apply prime_of_lucas_residues _ 7 [2, 7, 11, 60607]
  · decide
  · simp [certP2, certP7, certP11, certP60607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2128033213 : Nat.Prime 2128033213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 19, 9333479]
  · decide
  · simp [certP2, certP3, certP19, certP9333479]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1933 : Nat.Prime 1933 := by norm_num
private theorem certP37428491 : Nat.Prime 37428491 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 11, 41, 43, 193]
  · decide
  · simp [certP2, certP5, certP11, certP41, certP43, certP193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28360915056377 : Nat.Prime 28360915056377 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 7, 1933, 37428491]
  · decide
  · simp [certP2, certP7, certP1933, certP37428491]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3778200161289992788542762992129 : Nat.Prime 3778200161289992788542762992129 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 17467, 2128033213, 28360915056377]
  · decide
  · simp [certP2, certP7, certP17467, certP2128033213, certP28360915056377]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2151 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2151*q^2) := by
  apply repeatCertificate 2151 1 2151 482254 1428 174231 3 [(2,4), (113,1), (3778200161289992788542762992129,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP3778200161289992788542762992129]
  · decide +kernel
private theorem certP1013 : Nat.Prime 1013 := by norm_num
private theorem certP15233 : Nat.Prime 15233 := by norm_num
private theorem certP769 : Nat.Prime 769 := by norm_num
private theorem certP35643151 : Nat.Prime 35643151 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 5, 5, 103, 769]
  · decide
  · simp [certP2, certP3, certP5, certP103, certP769]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1425726041 : Nat.Prime 1425726041 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 35643151]
  · decide
  · simp [certP2, certP5, certP35643151]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16369 : Nat.Prime 16369 := by norm_num
private theorem certP4812487 : Nat.Prime 4812487 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 7, 7, 16369]
  · decide
  · simp [certP2, certP3, certP7, certP16369]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2444743397 : Nat.Prime 2444743397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 127, 4812487]
  · decide
  · simp [certP2, certP127, certP4812487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6884397405953 : Nat.Prime 6884397405953 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 11, 2444743397]
  · decide
  · simp [certP2, certP11, certP2444743397]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2152 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2152*q^2) := by
  apply repeatCertificate 2152 2 1076 241127 1072 4407296 7 [(29,1), (1013,1), (15233,1), (1425726041,1), (6884397405953,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP29, certP1013, certP15233, certP1425726041, certP6884397405953]
  · decide +kernel
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP141121 : Nat.Prime 141121 := by norm_num
private theorem certP1453 : Nat.Prime 1453 := by norm_num
private theorem certP9857153 : Nat.Prime 9857153 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 53, 1453]
  · decide
  · simp [certP2, certP53, certP1453]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP743 : Nat.Prime 743 := by norm_num
private theorem certP7821607 : Nat.Prime 7821607 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 13, 149, 673]
  · decide
  · simp [certP2, certP3, certP13, certP149, certP673]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP99652023711227521 : Nat.Prime 99652023711227521 := by
  apply prime_of_lucas_residues _ 53 [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 13, 229, 743, 7821607]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP229, certP743, certP7821607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2153 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2153*q^2) := by
  apply repeatCertificate 2153 1 2153 482254 2152 2153 1 [(2,4), (13,1), (137,1), (461,1), (141121,1), (9857153,1), (99652023711227521,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP137, certP461, certP141121, certP9857153, certP99652023711227521]
  · decide +kernel
private theorem certP20873 : Nat.Prime 20873 := by norm_num
private theorem certP17033 : Nat.Prime 17033 := by norm_num
private theorem certP1018437137 : Nat.Prime 1018437137 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 37, 101, 17033]
  · decide
  · simp [certP2, certP37, certP101, certP17033]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP331 : Nat.Prime 331 := by norm_num
private theorem certP89269 : Nat.Prime 89269 := by norm_num
private theorem certP2142457 : Nat.Prime 2142457 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 89269]
  · decide
  · simp [certP2, certP3, certP89269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP151758799139 : Nat.Prime 151758799139 := by
  apply prime_of_lucas_residues _ 2 [2, 107, 331, 2142457]
  · decide
  · simp [certP2, certP107, certP331, certP2142457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1396787987275357 : Nat.Prime 1396787987275357 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 13, 59, 151758799139]
  · decide
  · simp [certP2, certP3, certP13, certP59, certP151758799139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2154 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2154*q^2) := by
  apply repeatCertificate 2154 2 1077 241127 716 1077 1 [(2,4), (5,1), (41,1), (97,1), (20873,1), (1018437137,1), (1396787987275357,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP41, certP97, certP20873, certP1018437137, certP1396787987275357]
  · decide +kernel
private theorem certP313 : Nat.Prime 313 := by norm_num
private theorem certP6037 : Nat.Prime 6037 := by norm_num
private theorem certP38177 : Nat.Prime 38177 := by norm_num
private theorem certP839441 : Nat.Prime 839441 := by norm_num
private theorem certP644690689 : Nat.Prime 644690689 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 2, 2, 2, 3, 839441]
  · decide
  · simp [certP2, certP3, certP839441]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP92345561340191657 : Nat.Prime 92345561340191657 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 7, 67, 38177, 644690689]
  · decide
  · simp [certP2, certP7, certP67, certP38177, certP644690689]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2155 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2155*q^2) := by
  apply repeatCertificate 2155 1 2155 482254 1720 1346875 5 [(2,4), (17,1), (157,1), (257,1), (313,1), (769,1), (6037,1), (92345561340191657,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP157, certP257, certP313, certP769, certP6037, certP92345561340191657]
  · decide +kernel
private theorem certP2897 : Nat.Prime 2897 := by norm_num
private theorem certP191 : Nat.Prime 191 := by norm_num
private theorem certP8929 : Nat.Prime 8929 := by norm_num
private theorem certP593 : Nat.Prime 593 := by norm_num
private theorem certP67043 : Nat.Prime 67043 := by norm_num
private theorem certP1340861 : Nat.Prime 1340861 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 67043]
  · decide
  · simp [certP2, certP5, certP67043]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4770783439 : Nat.Prime 4770783439 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 593, 1340861]
  · decide
  · simp [certP2, certP3, certP593, certP1340861]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16272560274849443 : Nat.Prime 16272560274849443 := by
  apply prime_of_lucas_residues _ 2 [2, 191, 8929, 4770783439]
  · decide
  · simp [certP2, certP191, certP8929, certP4770783439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3449782778268081917 : Nat.Prime 3449782778268081917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 53, 16272560274849443]
  · decide
  · simp [certP2, certP53, certP16272560274849443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5133276774062905892497 : Nat.Prime 5133276774062905892497 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 31, 3449782778268081917]
  · decide
  · simp [certP2, certP3, certP31, certP3449782778268081917]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2156 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2156*q^2) := by
  apply repeatCertificate 2156 2 1078 241127 840 662599168 9 [(1289,1), (2897,1), (5133276774062905892497,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP1289, certP2897, certP5133276774062905892497]
  · decide +kernel
private theorem certP13831 : Nat.Prime 13831 := by norm_num
private theorem certP2323609 : Nat.Prime 2323609 := by
  apply prime_of_lucas_residues _ 23 [2, 2, 2, 3, 7, 13831]
  · decide
  · simp [certP2, certP3, certP7, certP13831]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2753 : Nat.Prime 2753 := by norm_num
private theorem certP3559 : Nat.Prime 3559 := by norm_num
private theorem certP3797 : Nat.Prime 3797 := by norm_num
private theorem certP68921461707156479 : Nat.Prime 68921461707156479 := by
  apply prime_of_lucas_residues _ 7 [2, 7, 17, 29, 41, 67, 269, 3559, 3797]
  · decide
  · simp [certP2, certP7, certP17, certP29, certP41, certP67, certP269, certP3559, certP3797]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP71500019664791707277262211 : Nat.Prime 71500019664791707277262211 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 5, 53, 79, 2753, 68921461707156479]
  · decide
  · simp [certP2, certP3, certP5, certP53, certP79, certP2753, certP68921461707156479]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP664552356773147976619247875357997 : Nat.Prime 664552356773147976619247875357997 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2323609, 71500019664791707277262211]
  · decide
  · simp [certP2, certP2323609, certP71500019664791707277262211]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2157 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2157*q^2) := by
  apply repeatCertificate 2157 1 2157 482254 1436 2157 1 [(2,4), (53,1), (664552356773147976619247875357997,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP664552356773147976619247875357997]
  · decide +kernel
private theorem certP23869 : Nat.Prime 23869 := by norm_num
private theorem certP3023 : Nat.Prime 3023 := by norm_num
private theorem certP31348511 : Nat.Prime 31348511 := by
  apply prime_of_lucas_residues _ 31 [2, 5, 17, 61, 3023]
  · decide
  · simp [certP2, certP5, certP17, certP61, certP3023]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP376182133 : Nat.Prime 376182133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 31348511]
  · decide
  · simp [certP2, certP3, certP31348511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1069 : Nat.Prime 1069 := by norm_num
private theorem certP293 : Nat.Prime 293 := by norm_num
private theorem certP3323207 : Nat.Prime 3323207 := by
  apply prime_of_lucas_residues _ 5 [2, 53, 107, 293]
  · decide
  · simp [certP2, certP53, certP107, certP293]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3276682103 : Nat.Prime 3276682103 := by
  apply prime_of_lucas_residues _ 5 [2, 17, 29, 3323207]
  · decide
  · simp [certP2, certP17, certP29, certP3323207]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP98300463091 : Nat.Prime 98300463091 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 3276682103]
  · decide
  · simp [certP2, certP3, certP5, certP3276682103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1465280071697426377 : Nat.Prime 1465280071697426377 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 7, 83, 1069, 98300463091]
  · decide
  · simp [certP2, certP3, certP7, certP83, certP1069, certP98300463091]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2158 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2158*q^2) := by
  apply repeatCertificate 2158 2 1079 241127 984 1079 1 [(2,4), (73,1), (23869,1), (376182133,1), (1465280071697426377,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP23869, certP376182133, certP1465280071697426377]
  · decide +kernel
private theorem certP17989 : Nat.Prime 17989 := by norm_num
private theorem certP6269 : Nat.Prime 6269 := by norm_num
private theorem certP549853991 : Nat.Prime 549853991 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 7, 7, 179, 6269]
  · decide
  · simp [certP2, certP5, certP7, certP179, certP6269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP283 : Nat.Prime 283 := by norm_num
private theorem certP47681 : Nat.Prime 47681 := by norm_num
private theorem certP188912123 : Nat.Prime 188912123 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 283, 47681]
  · decide
  · simp [certP2, certP7, certP283, certP47681]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP238029274981 : Nat.Prime 238029274981 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 7, 188912123]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP188912123]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP261762693646278598343 : Nat.Prime 261762693646278598343 := by
  apply prime_of_lucas_residues _ 5 [2, 549853991, 238029274981]
  · decide
  · simp [certP2, certP549853991, certP238029274981]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP196579594725256886898019513 : Nat.Prime 196579594725256886898019513 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 13, 29, 83, 261762693646278598343]
  · decide
  · simp [certP2, certP3, certP13, certP29, certP83, certP261762693646278598343]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2159 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2159*q^2) := by
  apply repeatCertificate 2159 1 2159 482254 2016 2159 1 [(2,4), (5,1), (29,1), (181,1), (17989,1), (196579594725256886898019513,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP29, certP181, certP17989, certP196579594725256886898019513]
  · decide +kernel
private theorem certP11047 : Nat.Prime 11047 := by norm_num
private theorem certP1060513 : Nat.Prime 1060513 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 11047]
  · decide
  · simp [certP2, certP3, certP11047]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14653 : Nat.Prime 14653 := by norm_num
private theorem certP7267889 : Nat.Prime 7267889 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 31, 14653]
  · decide
  · simp [certP2, certP31, certP14653]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP755771 : Nat.Prime 755771 := by norm_num
private theorem certP10348016533 : Nat.Prime 10348016533 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 163, 755771]
  · decide
  · simp [certP2, certP3, certP7, certP163, certP755771]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2160 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2160*q^2) := by
  apply repeatCertificate 2160 2 1080 241127 576 464380231680 7 [(13,1), (17,1), (1060513,1), (7267889,1), (10348016533,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP17, certP1060513, certP7267889, certP10348016533]
  · decide +kernel
private theorem certP987941 : Nat.Prime 987941 := by norm_num
private theorem certP110580236131 : Nat.Prime 110580236131 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 7, 13, 41, 987941]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP13, certP41, certP987941]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP167795777268012973 : Nat.Prime 167795777268012973 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 71, 137, 110580236131]
  · decide
  · simp [certP2, certP3, certP13, certP71, certP137, certP110580236131]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9896641 : Nat.Prime 9896641 := by
  apply prime_of_lucas_residues _ 31 [2, 2, 2, 2, 2, 2, 3, 5, 13, 13, 61]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP61]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9349849 : Nat.Prime 9349849 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 31, 59, 71]
  · decide
  · simp [certP2, certP3, certP31, certP59, certP71]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2898453191 : Nat.Prime 2898453191 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 31, 9349849]
  · decide
  · simp [certP2, certP5, certP31, certP9349849]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5796906383 : Nat.Prime 5796906383 := by
  apply prime_of_lucas_residues _ 5 [2, 2898453191]
  · decide
  · simp [certP2, certP2898453191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP688438816597914037 : Nat.Prime 688438816597914037 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 9896641, 5796906383]
  · decide
  · simp [certP2, certP3, certP9896641, certP5796906383]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2161 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2161*q^2) := by
  apply repeatCertificate 2161 1 2161 482254 2160 2161 1 [(2,4), (167795777268012973,1), (688438816597914037,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP167795777268012973, certP688438816597914037]
  · decide +kernel
private theorem certP30677 : Nat.Prime 30677 := by norm_num
private theorem certP7914667 : Nat.Prime 7914667 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 43, 30677]
  · decide
  · simp [certP2, certP3, certP43, certP30677]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP47488003 : Nat.Prime 47488003 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7914667]
  · decide
  · simp [certP2, certP3, certP7914667]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP359 : Nat.Prime 359 := by norm_num
private theorem certP3919 : Nat.Prime 3919 := by norm_num
private theorem certP1387327 : Nat.Prime 1387327 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 59, 3919]
  · decide
  · simp [certP2, certP3, certP59, certP3919]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP38759277684047 : Nat.Prime 38759277684047 := by
  apply prime_of_lucas_residues _ 5 [2, 167, 233, 359, 1387327]
  · decide
  · simp [certP2, certP167, certP233, certP359, certP1387327]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14724805559502855905129 : Nat.Prime 14724805559502855905129 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 47488003, 38759277684047]
  · decide
  · simp [certP2, certP47488003, certP38759277684047]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2162 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2162*q^2) := by
  apply repeatCertificate 2162 2 1081 241127 1012 302508121 5 [(2,4), (37,1), (6661,1), (14724805559502855905129,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP6661, certP14724805559502855905129]
  · decide +kernel
private theorem certP8461 : Nat.Prime 8461 := by norm_num
private theorem certP599 : Nat.Prime 599 := by norm_num
private theorem certP28835861 : Nat.Prime 28835861 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 5, 29, 83, 599]
  · decide
  · simp [certP2, certP5, certP29, certP83, certP599]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP821 : Nat.Prime 821 := by norm_num
private theorem certP529747 : Nat.Prime 529747 := by norm_num
private theorem certP13596486503 : Nat.Prime 13596486503 := by
  apply prime_of_lucas_residues _ 5 [2, 41, 313, 529747]
  · decide
  · simp [certP2, certP41, certP313, certP529747]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11720851189911151 : Nat.Prime 11720851189911151 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 5, 7, 821, 13596486503]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP821, certP13596486503]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1218218389274605390337 : Nat.Prime 1218218389274605390337 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 29, 11720851189911151]
  · decide
  · simp [certP2, certP7, certP29, certP11720851189911151]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2163 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2163*q^2) := by
  apply repeatCertificate 2163 1 2163 482254 1224 175203 5 [(2,4), (8461,1), (28835861,1), (1218218389274605390337,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP8461, certP28835861, certP1218218389274605390337]
  · decide +kernel
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP9277 : Nat.Prime 9277 := by norm_num
private theorem certP4993 : Nat.Prime 4993 := by norm_num
private theorem certP176467 : Nat.Prime 176467 := by norm_num
private theorem certP1058803 : Nat.Prime 1058803 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 176467]
  · decide
  · simp [certP2, certP3, certP176467]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23293667 : Nat.Prime 23293667 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 1058803]
  · decide
  · simp [certP2, certP11, certP1058803]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1494755449962013 : Nat.Prime 1494755449962013 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 3, 7, 17, 4993, 23293667]
  · decide
  · simp [certP2, certP3, certP7, certP17, certP4993, certP23293667]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP79350587816683422119 : Nat.Prime 79350587816683422119 := by
  apply prime_of_lucas_residues _ 11 [2, 11, 19, 127, 1494755449962013]
  · decide
  · simp [certP2, certP11, certP19, certP127, certP1494755449962013]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26500874514313395851926669 : Nat.Prime 26500874514313395851926669 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 3, 9277, 79350587816683422119]
  · decide
  · simp [certP2, certP3, certP9277, certP79350587816683422119]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2164 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2164*q^2) := by
  apply repeatCertificate 2164 2 1082 241127 1080 276992 9 [(53,1), (89,1), (577,1), (26500874514313395851926669,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP53, certP89, certP577, certP26500874514313395851926669]
  · decide +kernel
private theorem certP12301 : Nat.Prime 12301 := by norm_num
private theorem certP1999 : Nat.Prime 1999 := by norm_num
private theorem certP307 : Nat.Prime 307 := by norm_num
private theorem certP258443 : Nat.Prime 258443 := by norm_num
private theorem certP976607 : Nat.Prime 976607 := by norm_num
private theorem certP169610947229473 : Nat.Prime 169610947229473 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 3, 7, 258443, 976607]
  · decide
  · simp [certP2, certP3, certP7, certP258443, certP976607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP49865618485465063 : Nat.Prime 49865618485465063 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 7, 169610947229473]
  · decide
  · simp [certP2, certP3, certP7, certP169610947229473]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14237132733785130137131 : Nat.Prime 14237132733785130137131 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 31, 307, 49865618485465063]
  · decide
  · simp [certP2, certP3, certP5, certP31, certP307, certP49865618485465063]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1281341946040661712341791 : Nat.Prime 1281341946040661712341791 := by
  apply prime_of_lucas_residues _ 17 [2, 3, 3, 5, 14237132733785130137131]
  · decide
  · simp [certP2, certP3, certP5, certP14237132733785130137131]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4764208743251625939126506788741 : Nat.Prime 4764208743251625939126506788741 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 31, 1999, 1281341946040661712341791]
  · decide
  · simp [certP2, certP3, certP5, certP31, certP1999, certP1281341946040661712341791]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2165 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2165*q^2) := by
  apply repeatCertificate 2165 1 2165 482254 1728 2165 1 [(2,4), (12301,1), (4764208743251625939126506788741,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP12301, certP4764208743251625939126506788741]
  · decide +kernel
private theorem certP126641 : Nat.Prime 126641 := by norm_num
private theorem certP19471 : Nat.Prime 19471 := by norm_num
private theorem certP3349013 : Nat.Prime 3349013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 43, 19471]
  · decide
  · simp [certP2, certP43, certP19471]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1367 : Nat.Prime 1367 := by norm_num
private theorem certP28485547 : Nat.Prime 28485547 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 23, 151, 1367]
  · decide
  · simp [certP2, certP3, certP23, certP151, certP1367]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP572390803290667 : Nat.Prime 572390803290667 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3349013, 28485547]
  · decide
  · simp [certP2, certP3, certP3349013, certP28485547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP85000034288664049501 : Nat.Prime 85000034288664049501 := by
  apply prime_of_lucas_residues _ 18 [2, 2, 3, 3, 3, 5, 5, 5, 11, 572390803290667]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP572390803290667]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2166 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2166*q^2) := by
  apply repeatCertificate 2166 2 1083 241127 684 11432149083 5 [(2,4), (5,1), (126641,1), (85000034288664049501,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP126641, certP85000034288664049501]
  · decide +kernel
private theorem certP61297 : Nat.Prime 61297 := by norm_num
private theorem certP334891 : Nat.Prime 334891 := by norm_num
private theorem certP574778781557 : Nat.Prime 574778781557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 61297, 334891]
  · decide
  · simp [certP2, certP7, certP61297, certP334891]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37201 : Nat.Prime 37201 := by norm_num
private theorem certP26921 : Nat.Prime 26921 := by norm_num
private theorem certP108677 : Nat.Prime 108677 := by norm_num
private theorem certP450556801619 : Nat.Prime 450556801619 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 11, 26921, 108677]
  · decide
  · simp [certP2, certP7, certP11, certP26921, certP108677]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP63759466247016105877 : Nat.Prime 63759466247016105877 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 317, 37201, 450556801619]
  · decide
  · simp [certP2, certP3, certP317, certP37201, certP450556801619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2167 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2167*q^2) := by
  apply repeatCertificate 2167 1 2167 482254 1960 2167 1 [(2,4), (17,1), (137,1), (574778781557,1), (63759466247016105877,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP137, certP574778781557, certP63759466247016105877]
  · decide +kernel
private theorem certP199 : Nat.Prime 199 := by norm_num
private theorem certP1303 : Nat.Prime 1303 := by norm_num
private theorem certP71565973 : Nat.Prime 71565973 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 23, 199, 1303]
  · decide
  · simp [certP2, certP3, certP23, certP199, certP1303]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6011541733 : Nat.Prime 6011541733 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 71565973]
  · decide
  · simp [certP2, certP3, certP7, certP71565973]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP719 : Nat.Prime 719 := by norm_num
private theorem certP3853 : Nat.Prime 3853 := by norm_num
private theorem certP4315361 : Nat.Prime 4315361 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 7, 3853]
  · decide
  · simp [certP2, certP5, certP7, certP3853]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP521261085913 : Nat.Prime 521261085913 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 7, 719, 4315361]
  · decide
  · simp [certP2, certP3, certP7, certP719, certP4315361]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31275665154781 : Nat.Prime 31275665154781 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 521261085913]
  · decide
  · simp [certP2, certP3, certP5, certP521261085913]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP465757205484998653 : Nat.Prime 465757205484998653 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 17, 73, 31275665154781]
  · decide
  · simp [certP2, certP3, certP17, certP73, certP31275665154781]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1863028821939994613 : Nat.Prime 1863028821939994613 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 465757205484998653]
  · decide
  · simp [certP2, certP465757205484998653]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2168 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2168*q^2) := by
  apply repeatCertificate 2168 2 1084 241127 1080 17760256 8 [(101,1), (6011541733,1), (1863028821939994613,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP101, certP6011541733, certP1863028821939994613]
  · decide +kernel
private theorem certP174443 : Nat.Prime 174443 := by norm_num
private theorem certP4535519 : Nat.Prime 4535519 := by
  apply prime_of_lucas_residues _ 7 [2, 13, 174443]
  · decide
  · simp [certP2, certP13, certP174443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP36284153 : Nat.Prime 36284153 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 4535519]
  · decide
  · simp [certP2, certP4535519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2203 : Nat.Prime 2203 := by norm_num
private theorem certP3775943 : Nat.Prime 3775943 := by
  apply prime_of_lucas_residues _ 5 [2, 857, 2203]
  · decide
  · simp [certP2, certP857, certP2203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1049 : Nat.Prime 1049 := by norm_num
private theorem certP3779 : Nat.Prime 3779 := by norm_num
private theorem certP2405617529641 : Nat.Prime 2405617529641 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 5, 13, 389, 1049, 3779]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP389, certP1049, certP3779]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP218003392121405435113 : Nat.Prime 218003392121405435113 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3775943, 2405617529641]
  · decide
  · simp [certP2, certP3, certP3775943, certP2405617529641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2169 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2169*q^2) := by
  apply repeatCertificate 2169 1 2169 482254 1440 14230809 5 [(2,4), (13,1), (53,1), (36284153,1), (218003392121405435113,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP53, certP36284153, certP218003392121405435113]
  · decide +kernel
private theorem certP1827869 : Nat.Prime 1827869 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 7, 97, 673]
  · decide
  · simp [certP2, certP7, certP97, certP673]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP95461 : Nat.Prime 95461 := by norm_num
private theorem certP90878873 : Nat.Prime 90878873 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 17, 95461]
  · decide
  · simp [certP2, certP7, certP17, certP95461]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP729791 : Nat.Prime 729791 := by norm_num
private theorem certP1459583 : Nat.Prime 1459583 := by
  apply prime_of_lucas_residues _ 5 [2, 729791]
  · decide
  · simp [certP2, certP729791]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP213099119 : Nat.Prime 213099119 := by
  apply prime_of_lucas_residues _ 7 [2, 73, 1459583]
  · decide
  · simp [certP2, certP73, certP1459583]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP304731740171 : Nat.Prime 304731740171 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 11, 13, 213099119]
  · decide
  · simp [certP2, certP5, certP11, certP13, certP213099119]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP42662443623941 : Nat.Prime 42662443623941 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 304731740171]
  · decide
  · simp [certP2, certP5, certP7, certP304731740171]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2170 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2170*q^2) := by
  apply repeatCertificate 2170 2 1085 241127 720 678125 5 [(2,4), (137,1), (1827869,1), (90878873,1), (42662443623941,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP137, certP1827869, certP90878873, certP42662443623941]
  · decide +kernel
private theorem certP5569 : Nat.Prime 5569 := by norm_num
private theorem certP5953 : Nat.Prime 5953 := by norm_num
private theorem certP643 : Nat.Prime 643 := by norm_num
private theorem certP8776950001 : Nat.Prime 8776950001 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 5, 5, 5, 5, 5, 7, 13, 643]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP13, certP643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5801 : Nat.Prime 5801 := by norm_num
private theorem certP27529 : Nat.Prime 27529 := by norm_num
private theorem certP6056381 : Nat.Prime 6056381 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 11, 27529]
  · decide
  · simp [certP2, certP5, certP11, certP27529]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP181691431 : Nat.Prime 181691431 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 6056381]
  · decide
  · simp [certP2, certP3, certP5, certP6056381]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP308861813110332241 : Nat.Prime 308861813110332241 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 3, 5, 11, 37, 5801, 181691431]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP37, certP5801, certP181691431]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2171 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2171*q^2) := by
  apply repeatCertificate 2171 1 2171 482254 1992 2171 1 [(2,4), (5569,1), (5953,1), (8776950001,1), (308861813110332241,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5569, certP5953, certP8776950001, certP308861813110332241]
  · decide +kernel
private theorem certP480101 : Nat.Prime 480101 := by norm_num
private theorem certP54101 : Nat.Prime 54101 := by norm_num
private theorem certP675180481 : Nat.Prime 675180481 := by
  apply prime_of_lucas_residues _ 28 [2, 2, 2, 2, 2, 2, 3, 5, 13, 54101]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP54101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5441 : Nat.Prime 5441 := by norm_num
private theorem certP781199 : Nat.Prime 781199 := by norm_num
private theorem certP39138638612873 : Nat.Prime 39138638612873 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 1151, 5441, 781199]
  · decide
  · simp [certP2, certP1151, certP5441, certP781199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2172 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2172*q^2) := by
  apply repeatCertificate 2172 2 1086 241127 720 22519296 9 [(37,1), (480101,1), (675180481,1), (39138638612873,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP37, certP480101, certP675180481, certP39138638612873]
  · decide +kernel
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP845893 : Nat.Prime 845893 := by norm_num
private theorem certP3332818421 : Nat.Prime 3332818421 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 197, 845893]
  · decide
  · simp [certP2, certP5, certP197, certP845893]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1231 : Nat.Prime 1231 := by norm_num
private theorem certP169843138081 : Nat.Prime 169843138081 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 2, 3, 5, 7, 11, 1231, 3733]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP11, certP1231, certP3733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7459 : Nat.Prime 7459 := by norm_num
private theorem certP1775243 : Nat.Prime 1775243 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 17, 7459]
  · decide
  · simp [certP2, certP7, certP17, certP7459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP181841158403101 : Nat.Prime 181841158403101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 5, 7, 71, 229, 1775243]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP71, certP229, certP1775243]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2173 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2173*q^2) := by
  apply repeatCertificate 2173 1 2173 482254 2080 2173 1 [(2,4), (3332818421,1), (169843138081,1), (181841158403101,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP3332818421, certP169843138081, certP181841158403101]
  · decide +kernel
private theorem certP39733 : Nat.Prime 39733 := by norm_num
private theorem certP2542913 : Nat.Prime 2542913 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 39733]
  · decide
  · simp [certP2, certP39733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP337 : Nat.Prime 337 := by norm_num
private theorem certP862366151 : Nat.Prime 862366151 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 5, 61, 337, 839]
  · decide
  · simp [certP2, certP5, certP61, certP337, certP839]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21767 : Nat.Prime 21767 := by norm_num
private theorem certP374953 : Nat.Prime 374953 := by norm_num
private theorem certP146908835119 : Nat.Prime 146908835119 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 21767, 374953]
  · decide
  · simp [certP2, certP3, certP21767, certP374953]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP587635340477 : Nat.Prime 587635340477 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 146908835119]
  · decide
  · simp [certP2, certP146908835119]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28206496342897 : Nat.Prime 28206496342897 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 587635340477]
  · decide
  · simp [certP2, certP3, certP587635340477]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP235542503715568258647504137094689 : Nat.Prime 235542503715568258647504137094689 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 2, 7, 17, 2542913, 862366151, 28206496342897]
  · decide
  · simp [certP2, certP7, certP17, certP2542913, certP862366151, certP28206496342897]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2174 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2174*q^2) := by
  apply repeatCertificate 2174 2 1087 241127 1086 1087 1 [(2,4), (5,1), (235542503715568258647504137094689,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP235542503715568258647504137094689]
  · decide +kernel
private theorem certP449 : Nat.Prime 449 := by norm_num
private theorem certP6317 : Nat.Prime 6317 := by norm_num
private theorem certP967 : Nat.Prime 967 := by norm_num
private theorem certP7741 : Nat.Prime 7741 := by norm_num
private theorem certP578842378417 : Nat.Prime 578842378417 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 3, 3, 3, 179, 967, 7741]
  · decide
  · simp [certP2, certP3, certP179, certP967, certP7741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP975928250011063 : Nat.Prime 975928250011063 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 281, 578842378417]
  · decide
  · simp [certP2, certP3, certP281, certP578842378417]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP216656071502455987 : Nat.Prime 216656071502455987 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 37, 975928250011063]
  · decide
  · simp [certP2, certP3, certP37, certP975928250011063]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP866624286009823949 : Nat.Prime 866624286009823949 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 216656071502455987]
  · decide
  · simp [certP2, certP216656071502455987]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2175 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2175*q^2) := by
  apply repeatCertificate 2175 1 2175 482254 1120 1359375 3 [(2,4), (449,1), (2089,1), (6257,1), (6317,1), (866624286009823949,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP449, certP2089, certP6257, certP6317, certP866624286009823949]
  · decide +kernel
private theorem certP3602353 : Nat.Prime 3602353 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 13, 23, 251]
  · decide
  · simp [certP2, certP3, certP13, certP23, certP251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2609 : Nat.Prime 2609 := by norm_num
private theorem certP442501 : Nat.Prime 442501 := by norm_num
private theorem certP4425011 : Nat.Prime 4425011 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 442501]
  · decide
  · simp [certP2, certP5, certP442501]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP400375526281321 : Nat.Prime 400375526281321 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 17, 17, 2609, 4425011]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP2609, certP4425011]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24022531576879261 : Nat.Prime 24022531576879261 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 400375526281321]
  · decide
  · simp [certP2, certP3, certP5, certP400375526281321]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2176 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2176*q^2) := by
  apply repeatCertificate 2176 2 1088 241127 1024 292057776128 6 [(5,2), (29,1), (3602353,1), (24022531576879261,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP29, certP3602353, certP24022531576879261]
  · decide +kernel
theorem range2113_2176 (s : ℕ) (lo : 2113 ≤ s) (hi : s ≤ 2176) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row2113
  · exact row2114
  · exact row2115
  · exact row2116
  · exact row2117
  · exact row2118
  · exact row2119
  · exact row2120
  · exact row2121
  · exact row2122
  · exact row2123
  · exact row2124
  · exact row2125
  · exact row2126
  · exact row2127
  · exact row2128
  · exact row2129
  · exact row2130
  · exact row2131
  · exact row2132
  · exact row2133
  · exact row2134
  · exact row2135
  · exact row2136
  · exact row2137
  · exact row2138
  · exact row2139
  · exact row2140
  · exact row2141
  · exact row2142
  · exact row2143
  · exact row2144
  · exact row2145
  · exact row2146
  · exact row2147
  · exact row2148
  · exact row2149
  · exact row2150
  · exact row2151
  · exact row2152
  · exact row2153
  · exact row2154
  · exact row2155
  · exact row2156
  · exact row2157
  · exact row2158
  · exact row2159
  · exact row2160
  · exact row2161
  · exact row2162
  · exact row2163
  · exact row2164
  · exact row2165
  · exact row2166
  · exact row2167
  · exact row2168
  · exact row2169
  · exact row2170
  · exact row2171
  · exact row2172
  · exact row2173
  · exact row2174
  · exact row2175
  · exact row2176
end TotientCounterexample.RepeatedRange_2113_2176
#print axioms TotientCounterexample.RepeatedRange_2113_2176.range2113_2176
