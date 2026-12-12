import Repeated
namespace TotientCounterexample.RepeatedRange_1857_1920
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
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP479 : Nat.Prime 479 := by norm_num
private theorem certP498844013 : Nat.Prime 498844013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 19, 71, 193, 479]
  · decide
  · simp [certP2, certP19, certP71, certP193, certP479]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8242898470813 : Nat.Prime 8242898470813 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 3, 3, 3, 17, 498844013]
  · decide
  · simp [certP2, certP3, certP17, certP498844013]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP480661 : Nat.Prime 480661 := by norm_num
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP439 : Nat.Prime 439 := by norm_num
private theorem certP5281 : Nat.Prime 5281 := by norm_num
private theorem certP1720222379 : Nat.Prime 1720222379 := by
  apply prime_of_lucas_residues _ 7 [2, 7, 53, 439, 5281]
  · decide
  · simp [certP2, certP7, certP53, certP439, certP5281]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1703298246359789141 : Nat.Prime 1703298246359789141 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 103, 480661, 1720222379]
  · decide
  · simp [certP2, certP5, certP103, certP480661, certP1720222379]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1857 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1857*q^2) := by
  apply repeatCertificate 1857 1 1857 482254 1236 150417 5 [(2,4), (17,1), (8242898470813,1), (1703298246359789141,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP8242898470813, certP1703298246359789141]
  · decide +kernel
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP1484201 : Nat.Prime 1484201 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 41, 181]
  · decide
  · simp [certP2, certP5, certP41, certP181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP199 : Nat.Prime 199 := by norm_num
private theorem certP2089 : Nat.Prime 2089 := by norm_num
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP487 : Nat.Prime 487 := by norm_num
private theorem certP5483 : Nat.Prime 5483 := by norm_num
private theorem certP176234587 : Nat.Prime 176234587 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 11, 487, 5483]
  · decide
  · simp [certP2, certP3, certP11, certP487, certP5483]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP1470977 : Nat.Prime 1470977 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 13, 17]
  · decide
  · simp [certP2, certP13, certP17]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP163627 : Nat.Prime 163627 := by norm_num
private theorem certP423208862096727070221880873 : Nat.Prime 423208862096727070221880873 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 199, 2089, 176234587, 1470977, 163627]
  · decide
  · simp [certP2, certP3, certP199, certP2089, certP176234587, certP1470977, certP163627]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1858 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1858*q^2) := by
  apply repeatCertificate 1858 2 929 241127 928 929 1 [(2,4), (1484201,1), (423208862096727070221880873,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1484201, certP423208862096727070221880873]
  · decide +kernel
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP461861 : Nat.Prime 461861 := by norm_num
private theorem certP42101 : Nat.Prime 42101 := by norm_num
private theorem certP8083393 : Nat.Prime 8083393 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 3, 42101]
  · decide
  · simp [certP2, certP3, certP42101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP180617 : Nat.Prime 180617 := by norm_num
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP6089 : Nat.Prime 6089 := by norm_num
private theorem certP24916189 : Nat.Prime 24916189 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 11, 31, 6089]
  · decide
  · simp [certP2, certP3, certP11, certP31, certP6089]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP54003447703357 : Nat.Prime 54003447703357 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 180617, 24916189]
  · decide
  · simp [certP2, certP3, certP180617, certP24916189]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1859 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1859*q^2) := by
  apply repeatCertificate 1859 1 1859 482254 1560 53094899 3 [(2,4), (37,1), (173,1), (461861,1), (8083393,1), (54003447703357,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP173, certP461861, certP8083393, certP54003447703357]
  · decide +kernel
private theorem certP347 : Nat.Prime 347 := by norm_num
private theorem certP182239 : Nat.Prime 182239 := by norm_num
private theorem certP617425733 : Nat.Prime 617425733 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 11, 11, 182239]
  · decide
  · simp [certP2, certP7, certP11, certP182239]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3427947669617 : Nat.Prime 3427947669617 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 347, 617425733]
  · decide
  · simp [certP2, certP347, certP617425733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP311 : Nat.Prime 311 := by norm_num
private theorem certP33113 : Nat.Prime 33113 := by norm_num
private theorem certP32583193 : Nat.Prime 32583193 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 41, 33113]
  · decide
  · simp [certP2, certP3, certP41, certP33113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP195499159 : Nat.Prime 195499159 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 32583193]
  · decide
  · simp [certP2, certP3, certP32583193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18240071534701 : Nat.Prime 18240071534701 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 311, 195499159]
  · decide
  · simp [certP2, certP3, certP5, certP311, certP195499159]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1860 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1860*q^2) := by
  apply repeatCertificate 1860 2 930 241127 480 60264000000 9 [(3427947669617,1), (18240071534701,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP3427947669617, certP18240071534701]
  · decide +kernel
private theorem certP577 : Nat.Prime 577 := by norm_num
private theorem certP2381 : Nat.Prime 2381 := by norm_num
private theorem certP751 : Nat.Prime 751 := by norm_num
private theorem certP7589 : Nat.Prime 7589 := by norm_num
private theorem certP1699937 : Nat.Prime 1699937 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 7, 7589]
  · decide
  · simp [certP2, certP7, certP7589]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23799119 : Nat.Prime 23799119 := by
  apply prime_of_lucas_residues _ 11 [2, 7, 1699937]
  · decide
  · simp [certP2, certP7, certP1699937]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP379 : Nat.Prime 379 := by norm_num
private theorem certP2971 : Nat.Prime 2971 := by norm_num
private theorem certP173405387 : Nat.Prime 173405387 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 11, 379, 2971]
  · decide
  · simp [certP2, certP7, certP11, certP379, certP2971]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP767839053637 : Nat.Prime 767839053637 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 41, 173405387]
  · decide
  · simp [certP2, certP3, certP41, certP173405387]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP191959763409251 : Nat.Prime 191959763409251 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 5, 5, 767839053637]
  · decide
  · simp [certP2, certP5, certP767839053637]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP96065855555433296334245333 : Nat.Prime 96065855555433296334245333 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 751, 23799119, 191959763409251]
  · decide
  · simp [certP2, certP7, certP751, certP23799119, certP191959763409251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1861 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1861*q^2) := by
  apply repeatCertificate 1861 1 1861 482254 1860 1861 1 [(2,4), (13,1), (37,1), (577,1), (2381,1), (96065855555433296334245333,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP37, certP577, certP2381, certP96065855555433296334245333]
  · decide +kernel
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP661 : Nat.Prime 661 := by norm_num
private theorem certP13313 : Nat.Prime 13313 := by norm_num
private theorem certP387195293 : Nat.Prime 387195293 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 661, 13313]
  · decide
  · simp [certP2, certP11, certP661, certP13313]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24108327723353 : Nat.Prime 24108327723353 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 43, 181, 387195293]
  · decide
  · simp [certP2, certP43, certP181, certP387195293]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP523 : Nat.Prime 523 := by norm_num
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP2742653 : Nat.Prime 2742653 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 83, 751]
  · decide
  · simp [certP2, certP11, certP83, certP751]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP54853061 : Nat.Prime 54853061 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 2742653]
  · decide
  · simp [certP2, certP5, certP2742653]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP55081249733761 : Nat.Prime 55081249733761 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 2, 2, 2, 3, 5, 523, 54853061]
  · decide
  · simp [certP2, certP3, certP5, certP523, certP54853061]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1862 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1862*q^2) := by
  apply repeatCertificate 1862 2 931 241127 756 2235331 3 [(2,4), (137,1), (24108327723353,1), (55081249733761,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP137, certP24108327723353, certP55081249733761]
  · decide +kernel
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP539839 : Nat.Prime 539839 := by norm_num
private theorem certP822714637 : Nat.Prime 822714637 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 127, 539839]
  · decide
  · simp [certP2, certP3, certP127, certP539839]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP683 : Nat.Prime 683 := by norm_num
private theorem certP3257 : Nat.Prime 3257 := by norm_num
private theorem certP173513419 : Nat.Prime 173513419 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 13, 683, 3257]
  · decide
  · simp [certP2, certP3, certP13, certP683, certP3257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8328644113 : Nat.Prime 8328644113 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 173513419]
  · decide
  · simp [certP2, certP3, certP173513419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP83286441131 : Nat.Prime 83286441131 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 8328644113]
  · decide
  · simp [certP2, certP5, certP8328644113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP924479496554101 : Nat.Prime 924479496554101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 37, 83286441131]
  · decide
  · simp [certP2, certP3, certP5, certP37, certP83286441131]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1863 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1863*q^2) := by
  apply repeatCertificate 1863 1 1863 482254 1188 990074583 4 [(2,4), (157,1), (277,1), (822714637,1), (924479496554101,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP157, certP277, certP822714637, certP924479496554101]
  · decide +kernel
private theorem certP569 : Nat.Prime 569 := by norm_num
private theorem certP2239 : Nat.Prime 2239 := by norm_num
private theorem certP1701641 : Nat.Prime 1701641 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 19, 2239]
  · decide
  · simp [certP2, certP5, certP19, certP2239]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29153 : Nat.Prime 29153 := by norm_num
private theorem certP67211 : Nat.Prime 67211 := by norm_num
private theorem certP19867 : Nat.Prime 19867 := by norm_num
private theorem certP12516211 : Nat.Prime 12516211 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 3, 5, 7, 19867]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP19867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP200259377 : Nat.Prime 200259377 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 12516211]
  · decide
  · simp [certP2, certP12516211]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7847773609719153821 : Nat.Prime 7847773609719153821 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 29153, 67211, 200259377]
  · decide
  · simp [certP2, certP5, certP29153, certP67211, certP200259377]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1864 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1864*q^2) := by
  apply repeatCertificate 1864 2 932 241127 928 3817472 7 [(5,2), (13,1), (569,1), (1701641,1), (7847773609719153821,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP13, certP569, certP1701641, certP7847773609719153821]
  · decide +kernel
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP7573 : Nat.Prime 7573 := by norm_num
private theorem certP520309 : Nat.Prime 520309 := by norm_num
private theorem certP46261 : Nat.Prime 46261 := by norm_num
private theorem certP456241 : Nat.Prime 456241 := by norm_num
private theorem certP402313 : Nat.Prime 402313 := by norm_num
private theorem certP19456478655899 : Nat.Prime 19456478655899 := by
  apply prime_of_lucas_residues _ 2 [2, 53, 456241, 402313]
  · decide
  · simp [certP2, certP53, certP456241, certP402313]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6228527020975761981881 : Nat.Prime 6228527020975761981881 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 173, 46261, 19456478655899]
  · decide
  · simp [certP2, certP5, certP173, certP46261, certP19456478655899]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1865 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1865*q^2) := by
  apply repeatCertificate 1865 1 1865 482254 1488 1865 1 [(2,4), (13,1), (101,1), (7573,1), (520309,1), (6228527020975761981881,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP101, certP7573, certP520309, certP6228527020975761981881]
  · decide +kernel
private theorem certP19157 : Nat.Prime 19157 := by norm_num
private theorem certP197441 : Nat.Prime 197441 := by norm_num
private theorem certP689261 : Nat.Prime 689261 := by norm_num
private theorem certP5077 : Nat.Prime 5077 := by norm_num
private theorem certP57390409 : Nat.Prime 57390409 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 3, 157, 5077]
  · decide
  · simp [certP2, certP3, certP157, certP5077]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP34919 : Nat.Prime 34919 := by norm_num
private theorem certP16830959 : Nat.Prime 16830959 := by
  apply prime_of_lucas_residues _ 13 [2, 241, 34919]
  · decide
  · simp [certP2, certP241, certP34919]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP87883191261097955090413 : Nat.Prime 87883191261097955090413 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 689261, 57390409, 16830959]
  · decide
  · simp [certP2, certP3, certP11, certP689261, certP57390409, certP16830959]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1866 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1866*q^2) := by
  apply repeatCertificate 1866 2 933 241127 620 933 1 [(2,4), (19157,1), (197441,1), (87883191261097955090413,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP19157, certP197441, certP87883191261097955090413]
  · decide +kernel
private theorem certP421 : Nat.Prime 421 := by norm_num
private theorem certP3037 : Nat.Prime 3037 := by norm_num
private theorem certP13697 : Nat.Prime 13697 := by norm_num
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP467 : Nat.Prime 467 := by norm_num
private theorem certP199911493 : Nat.Prime 199911493 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 11, 23, 47, 467]
  · decide
  · simp [certP2, certP3, certP11, certP23, certP47, certP467]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP163 : Nat.Prime 163 := by norm_num
private theorem certP121403 : Nat.Prime 121403 := by norm_num
private theorem certP20638511 : Nat.Prime 20638511 := by
  apply prime_of_lucas_residues _ 37 [2, 5, 17, 121403]
  · decide
  · simp [certP2, certP5, certP17, certP121403]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP35322811576501 : Nat.Prime 35322811576501 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 5, 5, 7, 163, 20638511]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP163, certP20638511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1412912463060041 : Nat.Prime 1412912463060041 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 35322811576501]
  · decide
  · simp [certP2, certP5, certP35322811576501]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1867 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1867*q^2) := by
  apply repeatCertificate 1867 1 1867 482254 1866 1867 1 [(2,4), (13,1), (421,1), (3037,1), (13697,1), (199911493,1), (1412912463060041,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP421, certP3037, certP13697, certP199911493, certP1412912463060041]
  · decide +kernel
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP457 : Nat.Prime 457 := by norm_num
private theorem certP3681593 : Nat.Prime 3681593 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 19, 53, 457]
  · decide
  · simp [certP2, certP19, certP53, certP457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5179 : Nat.Prime 5179 := by norm_num
private theorem certP1025443 : Nat.Prime 1025443 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 11, 5179]
  · decide
  · simp [certP2, certP3, certP11, certP5179]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP41017721 : Nat.Prime 41017721 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 1025443]
  · decide
  · simp [certP2, certP5, certP1025443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP143062583 : Nat.Prime 143062583 := by
  apply prime_of_lucas_residues _ 10 [2, 13, 17, 31, 53, 197]
  · decide
  · simp [certP2, certP13, certP17, certP31, certP53, certP197]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17879389373009 : Nat.Prime 17879389373009 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 73, 107, 143062583]
  · decide
  · simp [certP2, certP73, certP107, certP143062583]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1868 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1868*q^2) := by
  apply repeatCertificate 1868 2 934 241127 932 1912832 12 [(17,1), (109,1), (3681593,1), (41017721,1), (17879389373009,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP109, certP3681593, certP41017721, certP17879389373009]
  · decide +kernel
private theorem certP1901 : Nat.Prime 1901 := by norm_num
private theorem certP44953 : Nat.Prime 44953 := by norm_num
private theorem certP1025467837 : Nat.Prime 1025467837 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1901, 44953]
  · decide
  · simp [certP2, certP3, certP1901, certP44953]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21323 : Nat.Prime 21323 := by norm_num
private theorem certP78468641 : Nat.Prime 78468641 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 23, 21323]
  · decide
  · simp [certP2, certP5, certP23, certP21323]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2510996513 : Nat.Prime 2510996513 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 78468641]
  · decide
  · simp [certP2, certP78468641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2897 : Nat.Prime 2897 := by norm_num
private theorem certP24631 : Nat.Prime 24631 := by norm_num
private theorem certP1284408127 : Nat.Prime 1284408127 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 2897, 24631]
  · decide
  · simp [certP2, certP3, certP2897, certP24631]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12823530739969 : Nat.Prime 12823530739969 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 2, 2, 2, 2, 3, 13, 1284408127]
  · decide
  · simp [certP2, certP3, certP13, certP1284408127]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1869 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1869*q^2) := by
  apply repeatCertificate 1869 1 1869 482254 1056 151389 5 [(2,4), (5,1), (1025467837,1), (2510996513,1), (12823530739969,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP1025467837, certP2510996513, certP12823530739969]
  · decide +kernel
private theorem certP6277 : Nat.Prime 6277 := by norm_num
private theorem certP2113 : Nat.Prime 2113 := by norm_num
private theorem certP8179 : Nat.Prime 8179 := by norm_num
private theorem certP1728222701 : Nat.Prime 1728222701 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 2113, 8179]
  · decide
  · simp [certP2, certP5, certP2113, certP8179]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1511 : Nat.Prime 1511 := by norm_num
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP139 : Nat.Prime 139 := by norm_num
private theorem certP24889619 : Nat.Prime 24889619 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 71, 97, 139]
  · decide
  · simp [certP2, certP13, certP71, certP97, certP139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4081897517 : Nat.Prime 4081897517 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 41, 24889619]
  · decide
  · simp [certP2, certP41, certP24889619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24670988592749 : Nat.Prime 24670988592749 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1511, 4081897517]
  · decide
  · simp [certP2, certP1511, certP4081897517]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP789471634967969 : Nat.Prime 789471634967969 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 24670988592749]
  · decide
  · simp [certP2, certP24670988592749]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1870 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1870*q^2) := by
  apply repeatCertificate 1870 2 935 241127 640 2921875 6 [(2,4), (13,1), (6277,1), (1728222701,1), (789471634967969,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP6277, certP1728222701, certP789471634967969]
  · decide +kernel
private theorem certP3469 : Nat.Prime 3469 := by norm_num
private theorem certP3881 : Nat.Prime 3881 := by norm_num
private theorem certP1661069 : Nat.Prime 1661069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 107, 3881]
  · decide
  · simp [certP2, certP107, certP3881]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3322139 : Nat.Prime 3322139 := by
  apply prime_of_lucas_residues _ 2 [2, 1661069]
  · decide
  · simp [certP2, certP1661069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP205972619 : Nat.Prime 205972619 := by
  apply prime_of_lucas_residues _ 2 [2, 31, 3322139]
  · decide
  · simp [certP2, certP31, certP3322139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6591123809 : Nat.Prime 6591123809 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 205972619]
  · decide
  · simp [certP2, certP205972619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1033 : Nat.Prime 1033 := by norm_num
private theorem certP3989 : Nat.Prime 3989 := by norm_num
private theorem certP265003 : Nat.Prime 265003 := by norm_num
private theorem certP139303 : Nat.Prime 139303 := by norm_num
private theorem certP76666591257078328633 : Nat.Prime 76666591257078328633 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 7, 1033, 3989, 265003, 139303]
  · decide
  · simp [certP2, certP3, certP7, certP1033, certP3989, certP265003, certP139303]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1871 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1871*q^2) := by
  apply repeatCertificate 1871 1 1871 482254 1870 1871 1 [(2,4), (37,1), (3469,1), (6591123809,1), (76666591257078328633,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP3469, certP6591123809, certP76666591257078328633]
  · decide +kernel
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP6379 : Nat.Prime 6379 := by norm_num
private theorem certP11635297 : Nat.Prime 11635297 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 19, 6379]
  · decide
  · simp [certP2, certP3, certP19, certP6379]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10993 : Nat.Prime 10993 := by norm_num
private theorem certP271 : Nat.Prime 271 := by norm_num
private theorem certP490519 : Nat.Prime 490519 := by norm_num
private theorem certP9305145431 : Nat.Prime 9305145431 := by
  apply prime_of_lucas_residues _ 14 [2, 5, 7, 271, 490519]
  · decide
  · simp [certP2, certP5, certP7, certP271, certP490519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33960765956030357 : Nat.Prime 33960765956030357 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 83, 10993, 9305145431]
  · decide
  · simp [certP2, certP83, certP10993, certP9305145431]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1872 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1872*q^2) := by
  apply repeatCertificate 1872 2 936 241127 576 402462867456 7 [(29,1), (11635297,1), (33960765956030357,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP29, certP11635297, certP33960765956030357]
  · decide +kernel
private theorem certP601 : Nat.Prime 601 := by norm_num
private theorem certP1777 : Nat.Prime 1777 := by norm_num
private theorem certP263 : Nat.Prime 263 := by norm_num
private theorem certP2917 : Nat.Prime 2917 := by norm_num
private theorem certP619 : Nat.Prime 619 := by norm_num
private theorem certP5431 : Nat.Prime 5431 := by norm_num
private theorem certP24005021 : Nat.Prime 24005021 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 13, 17, 5431]
  · decide
  · simp [certP2, certP5, certP13, certP17, certP5431]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP39320224399 : Nat.Prime 39320224399 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 3, 7, 13, 24005021]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP24005021]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9122292060569 : Nat.Prime 9122292060569 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 29, 39320224399]
  · decide
  · simp [certP2, certP29, certP39320224399]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP84937643131373837863 : Nat.Prime 84937643131373837863 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 23, 109, 619, 9122292060569]
  · decide
  · simp [certP2, certP3, certP23, certP109, certP619, certP9122292060569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP60991348035139889858895056329 : Nat.Prime 60991348035139889858895056329 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 13, 263, 2917, 84937643131373837863]
  · decide
  · simp [certP2, certP3, certP13, certP263, certP2917, certP84937643131373837863]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1873 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1873*q^2) := by
  apply repeatCertificate 1873 1 1873 482254 1872 1873 1 [(2,4), (601,1), (1777,1), (60991348035139889858895056329,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP601, certP1777, certP60991348035139889858895056329]
  · decide +kernel
private theorem certP1181 : Nat.Prime 1181 := by norm_num
private theorem certP2221 : Nat.Prime 2221 := by norm_num
private theorem certP60527 : Nat.Prime 60527 := by norm_num
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP7489 : Nat.Prime 7489 := by norm_num
private theorem certP6574691116033 : Nat.Prime 6574691116033 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 13, 13, 19, 89, 7489]
  · decide
  · simp [certP2, certP3, certP13, certP19, certP89, certP7489]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP87110451457530323689901 : Nat.Prime 87110451457530323689901 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 11, 199, 60527, 6574691116033]
  · decide
  · simp [certP2, certP5, certP11, certP199, certP60527, certP6574691116033]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1874 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1874*q^2) := by
  apply repeatCertificate 1874 2 937 241127 936 937 1 [(2,4), (5,1), (569,1), (1181,1), (2221,1), (87110451457530323689901,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP569, certP1181, certP2221, certP87110451457530323689901]
  · decide +kernel
private theorem certP313 : Nat.Prime 313 := by norm_num
private theorem certP334031 : Nat.Prime 334031 := by norm_num
private theorem certP6680621 : Nat.Prime 6680621 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 334031]
  · decide
  · simp [certP2, certP5, certP334031]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP34483 : Nat.Prime 34483 := by norm_num
private theorem certP4027 : Nat.Prime 4027 := by norm_num
private theorem certP65454859 : Nat.Prime 65454859 := by
  apply prime_of_lucas_residues _ 17 [2, 3, 3, 3, 7, 43, 4027]
  · decide
  · simp [certP2, certP3, certP7, certP43, certP4027]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP631982372811161 : Nat.Prime 631982372811161 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 7, 34483, 65454859]
  · decide
  · simp [certP2, certP5, certP7, certP34483, certP65454859]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1875 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1875*q^2) := by
  apply repeatCertificate 1875 1 1875 482254 1000 457763671875 4 [(2,4), (37,1), (313,1), (6680621,1), (631982372811161,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP313, certP6680621, certP631982372811161]
  · decide +kernel
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP174121 : Nat.Prime 174121 := by norm_num
private theorem certP5092481 : Nat.Prime 5092481 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 2, 2, 2, 5, 73, 109]
  · decide
  · simp [certP2, certP5, certP73, certP109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1483 : Nat.Prime 1483 := by norm_num
private theorem certP3701 : Nat.Prime 3701 := by norm_num
private theorem certP26482270271843 : Nat.Prime 26482270271843 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 11, 17, 19, 97, 1483, 3701]
  · decide
  · simp [certP2, certP7, certP11, certP17, certP19, certP97, certP1483, certP3701]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP52964540543687 : Nat.Prime 52964540543687 := by
  apply prime_of_lucas_residues _ 5 [2, 26482270271843]
  · decide
  · simp [certP2, certP26482270271843]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP423716324349497 : Nat.Prime 423716324349497 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 52964540543687]
  · decide
  · simp [certP2, certP52964540543687]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP491432087948700222427404741277 : Nat.Prime 491432087948700222427404741277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 109, 174121, 5092481, 423716324349497]
  · decide
  · simp [certP2, certP3, certP109, certP174121, certP5092481, certP423716324349497]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1876 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1876*q^2) := by
  apply repeatCertificate 1876 2 938 241127 792 240128 9 [(61,1), (491432087948700222427404741277,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP61, certP491432087948700222427404741277]
  · decide +kernel
private theorem certP1481 : Nat.Prime 1481 := by norm_num
private theorem certP6133 : Nat.Prime 6133 := by norm_num
private theorem certP27617 : Nat.Prime 27617 := by norm_num
private theorem certP3976849 : Nat.Prime 3976849 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 3, 27617]
  · decide
  · simp [certP2, certP3, certP27617]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP209063 : Nat.Prime 209063 := by norm_num
private theorem certP456593593 : Nat.Prime 456593593 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 7, 13, 209063]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP209063]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP515663 : Nat.Prime 515663 := by norm_num
private theorem certP548665433 : Nat.Prime 548665433 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 19, 515663]
  · decide
  · simp [certP2, certP7, certP19, certP515663]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3983311043581 : Nat.Prime 3983311043581 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 11, 11, 548665433]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP548665433]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1877 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1877*q^2) := by
  apply repeatCertificate 1877 1 1877 482254 1876 1877 1 [(2,4), (1481,1), (6133,1), (3976849,1), (456593593,1), (3983311043581,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1481, certP6133, certP3976849, certP456593593, certP3983311043581]
  · decide +kernel
private theorem certP501077 : Nat.Prime 501077 := by norm_num
private theorem certP25053851 : Nat.Prime 25053851 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 5, 501077]
  · decide
  · simp [certP2, certP5, certP501077]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7065185983 : Nat.Prime 7065185983 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 47, 25053851]
  · decide
  · simp [certP2, certP3, certP47, certP25053851]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP84782231797 : Nat.Prime 84782231797 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 7065185983]
  · decide
  · simp [certP2, certP3, certP7065185983]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2659 : Nat.Prime 2659 := by norm_num
private theorem certP24337 : Nat.Prime 24337 := by norm_num
private theorem certP463919 : Nat.Prime 463919 := by norm_num
private theorem certP171841147505677549 : Nat.Prime 171841147505677549 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 3, 53, 2659, 24337, 463919]
  · decide
  · simp [certP2, certP3, certP53, certP2659, certP24337, certP463919]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1878 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1878*q^2) := by
  apply repeatCertificate 1878 2 939 241127 624 76059 5 [(2,4), (17,2), (84782231797,1), (171841147505677549,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP84782231797, certP171841147505677549]
  · decide +kernel
private theorem certP373 : Nat.Prime 373 := by norm_num
private theorem certP6247 : Nat.Prime 6247 := by norm_num
private theorem certP515641373281 : Nat.Prime 515641373281 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 11, 193, 6247]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP193, certP6247]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21193 : Nat.Prime 21193 := by norm_num
private theorem certP2352677317 : Nat.Prime 2352677317 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 29, 29, 21193]
  · decide
  · simp [certP2, certP3, certP11, certP29, certP21193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3576996476702899 : Nat.Prime 3576996476702899 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 43, 71, 83, 2352677317]
  · decide
  · simp [certP2, certP3, certP43, certP71, certP83, certP2352677317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP100155901347681173 : Nat.Prime 100155901347681173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 3576996476702899]
  · decide
  · simp [certP2, certP7, certP3576996476702899]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1879 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1879*q^2) := by
  apply repeatCertificate 1879 1 1879 482254 1878 1879 1 [(2,4), (5,2), (137,1), (373,1), (515641373281,1), (100155901347681173,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP137, certP373, certP515641373281, certP100155901347681173]
  · decide +kernel
private theorem certP16741 : Nat.Prime 16741 := by norm_num
private theorem certP37547 : Nat.Prime 37547 := by norm_num
private theorem certP4355453 : Nat.Prime 4355453 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 29, 37547]
  · decide
  · simp [certP2, certP29, certP37547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19681 : Nat.Prime 19681 := by norm_num
private theorem certP22987409 : Nat.Prime 22987409 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 73, 19681]
  · decide
  · simp [certP2, certP73, certP19681]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17377 : Nat.Prime 17377 := by norm_num
private theorem certP18089 : Nat.Prime 18089 := by norm_num
private theorem certP18859953181 : Nat.Prime 18859953181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 17377, 18089]
  · decide
  · simp [certP2, certP3, certP5, certP17377, certP18089]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1880 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1880*q^2) := by
  apply repeatCertificate 1880 2 940 241127 736 3850240 7 [(53,1), (16741,1), (4355453,1), (22987409,1), (18859953181,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP53, certP16741, certP4355453, certP22987409, certP18859953181]
  · decide +kernel
private theorem certP2543 : Nat.Prime 2543 := by norm_num
private theorem certP2685409 : Nat.Prime 2685409 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 11, 2543]
  · decide
  · simp [certP2, certP3, certP11, certP2543]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP48337363 : Nat.Prime 48337363 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 2685409]
  · decide
  · simp [certP2, certP3, certP2685409]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP773397809 : Nat.Prime 773397809 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 48337363]
  · decide
  · simp [certP2, certP48337363]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9280773709 : Nat.Prime 9280773709 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 773397809]
  · decide
  · simp [certP2, certP3, certP773397809]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP97829 : Nat.Prime 97829 := by norm_num
private theorem certP1369607 : Nat.Prime 1369607 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 97829]
  · decide
  · simp [certP2, certP7, certP97829]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP170389 : Nat.Prime 170389 := by norm_num
private theorem certP589886719 : Nat.Prime 589886719 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 577, 170389]
  · decide
  · simp [certP2, certP3, certP577, certP170389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP364549992343 : Nat.Prime 364549992343 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 103, 589886719]
  · decide
  · simp [certP2, certP3, certP103, certP589886719]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP233667823597846186069 : Nat.Prime 233667823597846186069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 13, 1369607, 364549992343]
  · decide
  · simp [certP2, certP3, certP13, certP1369607, certP364549992343]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1881 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1881*q^2) := by
  apply repeatCertificate 1881 1 1881 482254 1080 12341241 5 [(2,4), (9280773709,1), (233667823597846186069,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP9280773709, certP233667823597846186069]
  · decide +kernel
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP24943 : Nat.Prime 24943 := by norm_num
private theorem certP504989 : Nat.Prime 504989 := by norm_num
private theorem certP22521541841077 : Nat.Prime 22521541841077 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 149, 24943, 504989]
  · decide
  · simp [certP2, certP3, certP149, certP24943, certP504989]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1409 : Nat.Prime 1409 := by norm_num
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP49463 : Nat.Prime 49463 := by norm_num
private theorem certP163524679 : Nat.Prime 163524679 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 19, 29, 49463]
  · decide
  · simp [certP2, certP3, certP19, certP29, certP49463]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19510783550207 : Nat.Prime 19510783550207 := by
  apply prime_of_lucas_residues _ 5 [2, 13, 13, 353, 163524679]
  · decide
  · simp [certP2, certP13, certP353, certP163524679]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP329888328266899957 : Nat.Prime 329888328266899957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1409, 19510783550207]
  · decide
  · simp [certP2, certP3, certP1409, certP19510783550207]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1882 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1882*q^2) := by
  apply repeatCertificate 1882 2 941 241127 940 941 1 [(2,4), (89,1), (22521541841077,1), (329888328266899957,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP89, certP22521541841077, certP329888328266899957]
  · decide +kernel
private theorem certP3221 : Nat.Prime 3221 := by norm_num
private theorem certP941 : Nat.Prime 941 := by norm_num
private theorem certP30391 : Nat.Prime 30391 := by norm_num
private theorem certP124219688967461 : Nat.Prime 124219688967461 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 97, 941, 2239, 30391]
  · decide
  · simp [certP2, certP5, certP97, certP941, certP2239, certP30391]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP39631 : Nat.Prime 39631 := by norm_num
private theorem certP771031 : Nat.Prime 771031 := by norm_num
private theorem certP675423157 : Nat.Prime 675423157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 73, 771031]
  · decide
  · simp [certP2, certP3, certP73, certP771031]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP102145524635415673 : Nat.Prime 102145524635415673 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 53, 39631, 675423157]
  · decide
  · simp [certP2, certP3, certP53, certP39631, certP675423157]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1883 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1883*q^2) := by
  apply repeatCertificate 1883 1 1883 482254 1608 1883 1 [(2,4), (3221,1), (124219688967461,1), (102145524635415673,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP3221, certP124219688967461, certP102145524635415673]
  · decide +kernel
private theorem certP401 : Nat.Prime 401 := by norm_num
private theorem certP1709 : Nat.Prime 1709 := by norm_num
private theorem certP234587 : Nat.Prime 234587 := by norm_num
private theorem certP2955796201 : Nat.Prime 2955796201 := by
  apply prime_of_lucas_residues _ 23 [2, 2, 2, 3, 3, 5, 5, 7, 234587]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP234587]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP691 : Nat.Prime 691 := by norm_num
private theorem certP4703 : Nat.Prime 4703 := by norm_num
private theorem certP591458687 : Nat.Prime 591458687 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 13, 691, 4703]
  · decide
  · simp [certP2, certP7, certP13, certP691, certP4703]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4731669497 : Nat.Prime 4731669497 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 591458687]
  · decide
  · simp [certP2, certP591458687]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP95607275546667556611893 : Nat.Prime 95607275546667556611893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1709, 2955796201, 4731669497]
  · decide
  · simp [certP2, certP1709, certP2955796201, certP4731669497]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1884 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1884*q^2) := by
  apply repeatCertificate 1884 2 942 241127 624 19533312 9 [(5,2), (277,1), (401,1), (95607275546667556611893,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP277, certP401, certP95607275546667556611893]
  · decide +kernel
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP227 : Nat.Prime 227 := by norm_num
private theorem certP2341 : Nat.Prime 2341 := by norm_num
private theorem certP22075631 : Nat.Prime 22075631 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 23, 41, 2341]
  · decide
  · simp [certP2, certP5, certP23, certP41, certP2341]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP176605049 : Nat.Prime 176605049 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 22075631]
  · decide
  · simp [certP2, certP22075631]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18441099216581 : Nat.Prime 18441099216581 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 23, 227, 176605049]
  · decide
  · simp [certP2, certP5, certP23, certP227, certP176605049]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4637 : Nat.Prime 4637 := by norm_num
private theorem certP22093 : Nat.Prime 22093 := by norm_num
private theorem certP42286003 : Nat.Prime 42286003 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 11, 29, 22093]
  · decide
  · simp [certP2, certP3, certP11, certP29, certP22093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP74510474446181 : Nat.Prime 74510474446181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 19, 4637, 42286003]
  · decide
  · simp [certP2, certP5, certP19, certP4637, certP42286003]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4957032843955529569 : Nat.Prime 4957032843955529569 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 3, 3, 3, 7, 11, 74510474446181]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP74510474446181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1885 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1885*q^2) := by
  apply repeatCertificate 1885 1 1885 482254 1344 1885 1 [(2,4), (269,1), (18441099216581,1), (4957032843955529569,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP269, certP18441099216581, certP4957032843955529569]
  · decide +kernel
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP2235403 : Nat.Prime 2235403 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 13, 41, 233]
  · decide
  · simp [certP2, certP3, certP13, certP41, certP233]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP268248361 : Nat.Prime 268248361 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 2235403]
  · decide
  · simp [certP2, certP3, certP5, certP2235403]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP1455893 : Nat.Prime 1455893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 113, 3221]
  · decide
  · simp [certP2, certP113, certP3221]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP52237440841 : Nat.Prime 52237440841 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 5, 13, 23, 1455893]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP23, certP1455893]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3967 : Nat.Prime 3967 := by norm_num
private theorem certP22391 : Nat.Prime 22391 := by norm_num
private theorem certP683953246901 : Nat.Prime 683953246901 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 5, 7, 11, 3967, 22391]
  · decide
  · simp [certP2, certP5, certP7, certP11, certP3967, certP22391]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1886 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1886*q^2) := by
  apply repeatCertificate 1886 2 943 241127 880 943 1 [(2,4), (61,1), (268248361,1), (52237440841,1), (683953246901,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP268248361, certP52237440841, certP683953246901]
  · decide +kernel
private theorem certP7297 : Nat.Prime 7297 := by norm_num
private theorem certP27809 : Nat.Prime 27809 := by norm_num
private theorem certP2287 : Nat.Prime 2287 := by norm_num
private theorem certP2991397 : Nat.Prime 2991397 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 109, 2287]
  · decide
  · simp [certP2, certP3, certP109, certP2287]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12457 : Nat.Prime 12457 := by norm_num
private theorem certP3712187 : Nat.Prime 3712187 := by
  apply prime_of_lucas_residues _ 2 [2, 149, 12457]
  · decide
  · simp [certP2, certP149, certP12457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29697497 : Nat.Prime 29697497 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 3712187]
  · decide
  · simp [certP2, certP3712187]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP521 : Nat.Prime 521 := by norm_num
private theorem certP17749 : Nat.Prime 17749 := by norm_num
private theorem certP406878077 : Nat.Prime 406878077 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 521, 17749]
  · decide
  · simp [certP2, certP11, certP521, certP17749]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP338331293190051533 : Nat.Prime 338331293190051533 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 29697497, 406878077]
  · decide
  · simp [certP2, certP7, certP29697497, certP406878077]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1887 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1887*q^2) := by
  apply repeatCertificate 1887 1 1887 482254 1152 152847 5 [(2,4), (7297,1), (27809,1), (2991397,1), (338331293190051533,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP7297, certP27809, certP2991397, certP338331293190051533]
  · decide +kernel
private theorem certP11519 : Nat.Prime 11519 := by norm_num
private theorem certP599 : Nat.Prime 599 := by norm_num
private theorem certP1091 : Nat.Prime 1091 := by norm_num
private theorem certP20398579741 : Nat.Prime 20398579741 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 7, 11, 19, 71, 1091]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP11, certP19, certP71, certP1091]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2932499823566161 : Nat.Prime 2932499823566161 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 5, 599, 20398579741]
  · decide
  · simp [certP2, certP3, certP5, certP599, certP20398579741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5278499682419089801 : Nat.Prime 5278499682419089801 := by
  apply prime_of_lucas_residues _ 21 [2, 2, 2, 3, 3, 5, 5, 2932499823566161]
  · decide
  · simp [certP2, certP3, certP5, certP2932499823566161]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP66883341625964044959490901 : Nat.Prime 66883341625964044959490901 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 11, 11519, 5278499682419089801]
  · decide
  · simp [certP2, certP5, certP11, certP11519, certP5278499682419089801]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1888 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1888*q^2) := by
  apply repeatCertificate 1888 2 944 241127 928 3959422976 7 [(37,1), (66883341625964044959490901,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP37, certP66883341625964044959490901]
  · decide +kernel
private theorem certP5333 : Nat.Prime 5333 := by norm_num
private theorem certP10739 : Nat.Prime 10739 := by norm_num
private theorem certP323587549 : Nat.Prime 323587549 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 3, 31, 10739]
  · decide
  · simp [certP2, certP3, certP31, certP10739]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP69317 : Nat.Prime 69317 := by norm_num
private theorem certP15804277 : Nat.Prime 15804277 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 19, 69317]
  · decide
  · simp [certP2, certP3, certP19, certP69317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1517210593 : Nat.Prime 1517210593 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 15804277]
  · decide
  · simp [certP2, certP3, certP15804277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53437 : Nat.Prime 53437 := by norm_num
private theorem certP66533 : Nat.Prime 66533 := by norm_num
private theorem certP28442591369 : Nat.Prime 28442591369 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 53437, 66533]
  · decide
  · simp [certP2, certP53437, certP66533]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1889 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1889*q^2) := by
  apply repeatCertificate 1889 1 1889 482254 1888 1889 1 [(2,4), (5,1), (181,1), (5333,1), (323587549,1), (1517210593,1), (28442591369,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP181, certP5333, certP323587549, certP1517210593, certP28442591369]
  · decide +kernel
private theorem certP4297 : Nat.Prime 4297 := by norm_num
private theorem certP4909 : Nat.Prime 4909 := by norm_num
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP191 : Nat.Prime 191 := by norm_num
private theorem certP1571 : Nat.Prime 1571 := by norm_num
private theorem certP62412689 : Nat.Prime 62412689 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 13, 191, 1571]
  · decide
  · simp [certP2, certP13, certP191, certP1571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30313 : Nat.Prime 30313 := by norm_num
private theorem certP437416591 : Nat.Prime 437416591 := by
  apply prime_of_lucas_residues _ 12 [2, 3, 5, 13, 37, 30313]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP37, certP30313]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21949477908648651997 : Nat.Prime 21949477908648651997 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 67, 62412689, 437416591]
  · decide
  · simp [certP2, certP3, certP67, certP62412689, certP437416591]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1890 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1890*q^2) := by
  apply repeatCertificate 1890 2 945 241127 432 502211745 5 [(2,4), (4297,1), (4909,1), (21949477908648651997,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP4297, certP4909, certP21949477908648651997]
  · decide +kernel
private theorem certP1621 : Nat.Prime 1621 := by norm_num
private theorem certP429643 : Nat.Prime 429643 := by norm_num
private theorem certP431 : Nat.Prime 431 := by norm_num
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP72889 : Nat.Prime 72889 := by norm_num
private theorem certP1749337 : Nat.Prime 1749337 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 72889]
  · decide
  · simp [certP2, certP3, certP72889]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP206421767 : Nat.Prime 206421767 := by
  apply prime_of_lucas_residues _ 5 [2, 59, 1749337]
  · decide
  · simp [certP2, certP59, certP1749337]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3715591807 : Nat.Prime 3715591807 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 206421767]
  · decide
  · simp [certP2, certP3, certP206421767]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9608520412903 : Nat.Prime 9608520412903 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 431, 3715591807]
  · decide
  · simp [certP2, certP3, certP431, certP3715591807]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP741240844280009699121467 : Nat.Prime 741240844280009699121467 := by
  apply prime_of_lucas_residues _ 2 [2, 17, 5281, 429643, 9608520412903]
  · decide
  · simp [certP2, certP17, certP5281, certP429643, certP9608520412903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28404675298781454874602228885481 : Nat.Prime 28404675298781454874602228885481 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 5, 197, 1621, 741240844280009699121467]
  · decide
  · simp [certP2, certP3, certP5, certP197, certP1621, certP741240844280009699121467]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1891 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1891*q^2) := by
  apply repeatCertificate 1891 1 1891 482254 1800 1891 1 [(2,4), (13,1), (157,1), (28404675298781454874602228885481,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP157, certP28404675298781454874602228885481]
  · decide +kernel
private theorem certP4721 : Nat.Prime 4721 := by norm_num
private theorem certP37123 : Nat.Prime 37123 := by norm_num
private theorem certP62981 : Nat.Prime 62981 := by norm_num
private theorem certP2525087156041 : Nat.Prime 2525087156041 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 3, 5, 37123, 62981]
  · decide
  · simp [certP2, certP3, certP5, certP37123, certP62981]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2129 : Nat.Prime 2129 := by norm_num
private theorem certP243343 : Nat.Prime 243343 := by norm_num
private theorem certP218187196419557 : Nat.Prime 218187196419557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 13, 13, 89, 2129, 243343]
  · decide
  · simp [certP2, certP7, certP13, certP89, certP2129, certP243343]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1892 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1892*q^2) := by
  apply repeatCertificate 1892 2 946 241127 840 242176 9 [(13,1), (4721,1), (2525087156041,1), (218187196419557,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP4721, certP2525087156041, certP218187196419557]
  · decide +kernel
private theorem certP1553 : Nat.Prime 1553 := by norm_num
private theorem certP293 : Nat.Prime 293 := by norm_num
private theorem certP24821 : Nat.Prime 24821 := by norm_num
private theorem certP1489261 : Nat.Prime 1489261 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 24821]
  · decide
  · simp [certP2, certP3, certP5, certP24821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3768348592829 : Nat.Prime 3768348592829 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 127, 293, 1489261]
  · decide
  · simp [certP2, certP17, certP127, certP293, certP1489261]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP643 : Nat.Prime 643 := by norm_num
private theorem certP3004097 : Nat.Prime 3004097 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 73, 643]
  · decide
  · simp [certP2, certP73, certP643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6553 : Nat.Prime 6553 := by norm_num
private theorem certP37024451 : Nat.Prime 37024451 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 5, 113, 6553]
  · decide
  · simp [certP2, certP5, certP113, certP6553]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP44045116701595813 : Nat.Prime 44045116701595813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 11, 3004097, 37024451]
  · decide
  · simp [certP2, certP3, certP11, certP3004097, certP37024451]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1893 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1893*q^2) := by
  apply repeatCertificate 1893 1 1893 482254 1260 153333 5 [(2,4), (1553,1), (3768348592829,1), (44045116701595813,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1553, certP3768348592829, certP44045116701595813]
  · decide +kernel
private theorem certP505357 : Nat.Prime 505357 := by norm_num
private theorem certP77824979 : Nat.Prime 77824979 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 11, 505357]
  · decide
  · simp [certP2, certP7, certP11, certP505357]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP612169 : Nat.Prime 612169 := by norm_num
private theorem certP52081 : Nat.Prime 52081 := by norm_num
private theorem certP129577529 : Nat.Prime 129577529 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 311, 52081]
  · decide
  · simp [certP2, certP311, certP52081]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29984224920451579 : Nat.Prime 29984224920451579 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 7, 612169, 129577529]
  · decide
  · simp [certP2, certP3, certP7, certP612169, certP129577529]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1064085883693031887623479497 : Nat.Prime 1064085883693031887623479497 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 19, 77824979, 29984224920451579]
  · decide
  · simp [certP2, certP3, certP19, certP77824979, certP29984224920451579]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4677721544714568177992815868813 : Nat.Prime 4677721544714568177992815868813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 157, 1064085883693031887623479497]
  · decide
  · simp [certP2, certP7, certP157, certP1064085883693031887623479497]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1894 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1894*q^2) := by
  apply repeatCertificate 1894 2 947 241127 946 947 1 [(2,4), (5,1), (29,1), (4677721544714568177992815868813,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP29, certP4677721544714568177992815868813]
  · decide +kernel
private theorem certP102409 : Nat.Prime 102409 := by norm_num
private theorem certP2879 : Nat.Prime 2879 := by norm_num
private theorem certP54377 : Nat.Prime 54377 := by norm_num
private theorem certP2718851 : Nat.Prime 2718851 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 5, 54377]
  · decide
  · simp [certP2, certP5, certP54377]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4073 : Nat.Prime 4073 := by norm_num
private theorem certP1205609 : Nat.Prime 1205609 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 37, 4073]
  · decide
  · simp [certP2, certP37, certP4073]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP160854763999 : Nat.Prime 160854763999 := by
  apply prime_of_lucas_residues _ 13 [2, 3, 37, 601, 1205609]
  · decide
  · simp [certP2, certP3, certP37, certP601, certP1205609]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4595259868017866463055248673 : Nat.Prime 4595259868017866463055248673 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 7, 2879, 5431, 2718851, 160854763999]
  · decide
  · simp [certP2, certP3, certP7, certP2879, certP5431, certP2718851, certP160854763999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1895 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1895*q^2) := by
  apply repeatCertificate 1895 1 1895 482254 1512 1895 1 [(2,4), (73,1), (102409,1), (4595259868017866463055248673,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP102409, certP4595259868017866463055248673]
  · decide +kernel
private theorem certP761 : Nat.Prime 761 := by norm_num
private theorem certP211073 : Nat.Prime 211073 := by norm_num
private theorem certP5519 : Nat.Prime 5519 := by norm_num
private theorem certP21237113 : Nat.Prime 21237113 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 37, 5519]
  · decide
  · simp [certP2, certP13, certP37, certP5519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP677 : Nat.Prime 677 := by norm_num
private theorem certP41081 : Nat.Prime 41081 := by norm_num
private theorem certP990212644549 : Nat.Prime 990212644549 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 23, 43, 677, 41081]
  · decide
  · simp [certP2, certP3, certP23, certP43, certP677, certP41081]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1896 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1896*q^2) := by
  apply repeatCertificate 1896 2 948 241127 624 314523648 7 [(5,1), (761,1), (211073,1), (21237113,1), (990212644549,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP761, certP211073, certP21237113, certP990212644549]
  · decide +kernel
private theorem certP769 : Nat.Prime 769 := by norm_num
private theorem certP251 : Nat.Prime 251 := by norm_num
private theorem certP4134769 : Nat.Prime 4134769 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 11, 41, 191]
  · decide
  · simp [certP2, certP3, certP11, certP41, certP191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP90964919 : Nat.Prime 90964919 := by
  apply prime_of_lucas_residues _ 11 [2, 11, 4134769]
  · decide
  · simp [certP2, certP11, certP4134769]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2283219466901 : Nat.Prime 2283219466901 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 251, 90964919]
  · decide
  · simp [certP2, certP5, certP251, certP90964919]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33317 : Nat.Prime 33317 := by norm_num
private theorem certP18439 : Nat.Prime 18439 := by norm_num
private theorem certP6980219 : Nat.Prime 6980219 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 457, 1091]
  · decide
  · simp [certP2, certP7, certP457, certP1091]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP257416516283 : Nat.Prime 257416516283 := by
  apply prime_of_lucas_residues _ 2 [2, 18439, 6980219]
  · decide
  · simp [certP2, certP18439, certP6980219]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP102916152876008533 : Nat.Prime 102916152876008533 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 33317, 257416516283]
  · decide
  · simp [certP2, certP3, certP33317, certP257416516283]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1897 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1897*q^2) := by
  apply repeatCertificate 1897 1 1897 482254 1620 1897 1 [(2,4), (233,1), (769,1), (2283219466901,1), (102916152876008533,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP233, certP769, certP2283219466901, certP102916152876008533]
  · decide +kernel
private theorem certP613 : Nat.Prime 613 := by norm_num
private theorem certP1567 : Nat.Prime 1567 := by norm_num
private theorem certP3769 : Nat.Prime 3769 := by norm_num
private theorem certP1097 : Nat.Prime 1097 := by norm_num
private theorem certP4217 : Nat.Prime 4217 := by norm_num
private theorem certP8573 : Nat.Prime 8573 := by norm_num
private theorem certP40293101 : Nat.Prime 40293101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 47, 8573]
  · decide
  · simp [certP2, certP5, certP47, certP8573]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2236774315055389 : Nat.Prime 2236774315055389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1097, 4217, 40293101]
  · decide
  · simp [certP2, certP3, certP1097, certP4217, certP40293101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP107365167122658673 : Nat.Prime 107365167122658673 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 2236774315055389]
  · decide
  · simp [certP2, certP3, certP2236774315055389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP91310565085238295919796977 : Nat.Prime 91310565085238295919796977 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 1567, 3769, 107365167122658673]
  · decide
  · simp [certP2, certP3, certP1567, certP3769, certP107365167122658673]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1898 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1898*q^2) := by
  apply repeatCertificate 1898 2 949 241127 864 949 1 [(2,4), (29,1), (353,1), (613,1), (91310565085238295919796977,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP353, certP613, certP91310565085238295919796977]
  · decide +kernel
private theorem certP431213 : Nat.Prime 431213 := by norm_num
private theorem certP565603 : Nat.Prime 565603 := by norm_num
private theorem certP107464571 : Nat.Prime 107464571 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 19, 565603]
  · decide
  · simp [certP2, certP5, certP19, certP565603]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP184409203837 : Nat.Prime 184409203837 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 13, 107464571]
  · decide
  · simp [certP2, certP3, certP11, certP13, certP107464571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP419 : Nat.Prime 419 := by norm_num
private theorem certP1997 : Nat.Prime 1997 := by norm_num
private theorem certP17159 : Nat.Prime 17159 := by norm_num
private theorem certP342665231 : Nat.Prime 342665231 := by
  apply prime_of_lucas_residues _ 17 [2, 5, 1997, 17159]
  · decide
  · simp [certP2, certP5, certP1997, certP17159]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP40201484900921 : Nat.Prime 40201484900921 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 7, 419, 342665231]
  · decide
  · simp [certP2, certP5, certP7, certP419, certP342665231]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1899 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1899*q^2) := by
  apply repeatCertificate 1899 1 1899 482254 1260 12459339 5 [(2,4), (431213,1), (184409203837,1), (40201484900921,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP431213, certP184409203837, certP40201484900921]
  · decide +kernel
private theorem certP77081 : Nat.Prime 77081 := by norm_num
private theorem certP123259 : Nat.Prime 123259 := by norm_num
private theorem certP103537561 : Nat.Prime 103537561 := by
  apply prime_of_lucas_residues _ 29 [2, 2, 2, 3, 5, 7, 123259]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP123259]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP911 : Nat.Prime 911 := by norm_num
private theorem certP198761 : Nat.Prime 198761 := by norm_num
private theorem certP130262672357401 : Nat.Prime 130262672357401 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 5, 5, 11, 109, 911, 198761]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP109, certP911, certP198761]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1900 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1900*q^2) := by
  apply repeatCertificate 1900 2 950 241127 720 152000000 9 [(41,1), (77081,1), (103537561,1), (130262672357401,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP41, certP77081, certP103537561, certP130262672357401]
  · decide +kernel
private theorem certP9341 : Nat.Prime 9341 := by norm_num
private theorem certP348269 : Nat.Prime 348269 := by norm_num
private theorem certP259690003 : Nat.Prime 259690003 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 11, 13, 293, 1033]
  · decide
  · simp [certP2, certP3, certP11, certP13, certP293, certP1033]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP81023280937 : Nat.Prime 81023280937 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 13, 259690003]
  · decide
  · simp [certP2, certP3, certP13, certP259690003]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP25357 : Nat.Prime 25357 := by norm_num
private theorem certP6034967 : Nat.Prime 6034967 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 17, 25357]
  · decide
  · simp [certP2, certP7, certP17, certP25357]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33795815201 : Nat.Prime 33795815201 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 5, 7, 6034967]
  · decide
  · simp [certP2, certP5, certP7, certP6034967]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2703665216081 : Nat.Prime 2703665216081 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 33795815201]
  · decide
  · simp [certP2, certP5, certP33795815201]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1901 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1901*q^2) := by
  apply repeatCertificate 1901 1 1901 482254 1900 1901 1 [(2,4), (97,1), (9341,1), (348269,1), (81023280937,1), (2703665216081,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP97, certP9341, certP348269, certP81023280937, certP2703665216081]
  · decide +kernel
private theorem certP1523 : Nat.Prime 1523 := by norm_num
private theorem certP162035017 : Nat.Prime 162035017 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 11, 13, 31, 1523]
  · decide
  · simp [certP2, certP3, certP11, certP13, certP31, certP1523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3079 : Nat.Prime 3079 := by norm_num
private theorem certP125621 : Nat.Prime 125621 := by norm_num
private theorem certP499 : Nat.Prime 499 := by norm_num
private theorem certP52811167 : Nat.Prime 52811167 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 31, 499, 569]
  · decide
  · simp [certP2, certP3, certP31, certP499, certP569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP316867003 : Nat.Prime 316867003 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 52811167]
  · decide
  · simp [certP2, certP3, certP52811167]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2326189866382079079461 : Nat.Prime 2326189866382079079461 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 13, 73, 3079, 125621, 316867003]
  · decide
  · simp [certP2, certP5, certP13, certP73, certP3079, certP125621, certP316867003]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP130266632517396428449817 : Nat.Prime 130266632517396428449817 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 2326189866382079079461]
  · decide
  · simp [certP2, certP7, certP2326189866382079079461]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1902 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1902*q^2) := by
  apply repeatCertificate 1902 2 951 241127 632 951 1 [(2,4), (17,1), (162035017,1), (130266632517396428449817,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP162035017, certP130266632517396428449817]
  · decide +kernel
private theorem certP151537 : Nat.Prime 151537 := by norm_num
private theorem certP54319 : Nat.Prime 54319 := by norm_num
private theorem certP977 : Nat.Prime 977 := by norm_num
private theorem certP31543 : Nat.Prime 31543 := by norm_num
private theorem certP26399 : Nat.Prime 26399 := by norm_num
private theorem certP223 : Nat.Prime 223 := by norm_num
private theorem certP5927 : Nat.Prime 5927 := by norm_num
private theorem certP1576583 : Nat.Prime 1576583 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 19, 5927]
  · decide
  · simp [certP2, certP7, certP19, certP5927]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP703156019 : Nat.Prime 703156019 := by
  apply prime_of_lucas_residues _ 2 [2, 223, 1576583]
  · decide
  · simp [certP2, certP223, certP1576583]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP111375694473487 : Nat.Prime 111375694473487 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 26399, 703156019]
  · decide
  · simp [certP2, certP3, certP26399, certP703156019]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27458573516554598646857 : Nat.Prime 27458573516554598646857 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 977, 31543, 111375694473487]
  · decide
  · simp [certP2, certP977, certP31543, certP111375694473487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP334100985085443350633292085793 : Nat.Prime 334100985085443350633292085793 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 7, 54319, 27458573516554598646857]
  · decide
  · simp [certP2, certP7, certP54319, certP27458573516554598646857]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1903 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1903*q^2) := by
  apply repeatCertificate 1903 1 1903 482254 1720 1903 1 [(2,4), (151537,1), (334100985085443350633292085793,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP151537, certP334100985085443350633292085793]
  · decide +kernel
private theorem certP326707 : Nat.Prime 326707 := by norm_num
private theorem certP280314607 : Nat.Prime 280314607 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 11, 13, 326707]
  · decide
  · simp [certP2, certP3, certP11, certP13, certP326707]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP201826517041 : Nat.Prime 201826517041 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 3, 5, 280314607]
  · decide
  · simp [certP2, certP3, certP5, certP280314607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP567449 : Nat.Prime 567449 := by norm_num
private theorem certP96799 : Nat.Prime 96799 := by norm_num
private theorem certP10075033519 : Nat.Prime 10075033519 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 11, 19, 83, 96799]
  · decide
  · simp [certP2, certP3, certP11, certP19, certP83, certP96799]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP114341353906460621 : Nat.Prime 114341353906460621 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 567449, 10075033519]
  · decide
  · simp [certP2, certP5, certP567449, certP10075033519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1904 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1904*q^2) := by
  apply repeatCertificate 1904 2 952 241127 768 62390272 7 [(5,1), (201826517041,1), (114341353906460621,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP201826517041, certP114341353906460621]
  · decide +kernel
private theorem certP541 : Nat.Prime 541 := by norm_num
private theorem certP19543 : Nat.Prime 19543 := by norm_num
private theorem certP315267677 : Nat.Prime 315267677 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 37, 109, 19543]
  · decide
  · simp [certP2, certP37, certP109, certP19543]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1891606063 : Nat.Prime 1891606063 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 315267677]
  · decide
  · simp [certP2, certP3, certP315267677]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP575048243153 : Nat.Prime 575048243153 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 19, 1891606063]
  · decide
  · simp [certP2, certP19, certP1891606063]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP389 : Nat.Prime 389 := by norm_num
private theorem certP607 : Nat.Prime 607 := by norm_num
private theorem certP4597 : Nat.Prime 4597 := by norm_num
private theorem certP21218521861189 : Nat.Prime 21218521861189 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 3, 3, 181, 389, 607, 4597]
  · decide
  · simp [certP2, certP3, certP181, certP389, certP607, certP4597]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1905 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1905*q^2) := by
  apply repeatCertificate 1905 1 1905 482254 1008 154305 5 [(2,4), (149,1), (157,1), (541,1), (575048243153,1), (21218521861189,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP149, certP157, certP541, certP575048243153, certP21218521861189]
  · decide +kernel
private theorem certP6101 : Nat.Prime 6101 := by norm_num
private theorem certP11119 : Nat.Prime 11119 := by norm_num
private theorem certP1607 : Nat.Prime 1607 := by norm_num
private theorem certP1172717893 : Nat.Prime 1172717893 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 3, 29, 233, 1607]
  · decide
  · simp [certP2, certP3, certP29, certP233, certP1607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13404165516991 : Nat.Prime 13404165516991 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5, 127, 1172717893]
  · decide
  · simp [certP2, certP3, certP5, certP127, certP1172717893]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53321770426590199 : Nat.Prime 53321770426590199 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 3, 13, 17, 13404165516991]
  · decide
  · simp [certP2, certP3, certP13, certP17, certP13404165516991]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30036727983339916885864823 : Nat.Prime 30036727983339916885864823 := by
  apply prime_of_lucas_residues _ 5 [2, 73, 347, 11119, 53321770426590199]
  · decide
  · simp [certP2, certP73, certP347, certP11119, certP53321770426590199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP733016309705427331682645140493 : Nat.Prime 733016309705427331682645140493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 6101, 30036727983339916885864823]
  · decide
  · simp [certP2, certP6101, certP30036727983339916885864823]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1906 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1906*q^2) := by
  apply repeatCertificate 1906 2 953 241127 952 953 1 [(2,4), (13,1), (73,1), (733016309705427331682645140493,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP73, certP733016309705427331682645140493]
  · decide +kernel
private theorem certP2003 : Nat.Prime 2003 := by norm_num
private theorem certP4446661 : Nat.Prime 4446661 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 37, 2003]
  · decide
  · simp [certP2, certP3, certP5, certP37, certP2003]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP71146577 : Nat.Prime 71146577 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 4446661]
  · decide
  · simp [certP2, certP4446661]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6927542202491 : Nat.Prime 6927542202491 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 7, 13, 107, 71146577]
  · decide
  · simp [certP2, certP5, certP7, certP13, certP107, certP71146577]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8353 : Nat.Prime 8353 := by norm_num
private theorem certP803651 : Nat.Prime 803651 := by norm_num
private theorem certP1096549 : Nat.Prime 1096549 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 23, 29, 137]
  · decide
  · simp [certP2, certP3, certP23, certP29, certP137]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP809712230407613171 : Nat.Prime 809712230407613171 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 11, 8353, 803651, 1096549]
  · decide
  · simp [certP2, certP5, certP11, certP8353, certP803651, certP1096549]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP63157553971793827339 : Nat.Prime 63157553971793827339 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 13, 809712230407613171]
  · decide
  · simp [certP2, certP3, certP13, certP809712230407613171]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP252630215887175309357 : Nat.Prime 252630215887175309357 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 63157553971793827339]
  · decide
  · simp [certP2, certP63157553971793827339]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP70004259287312770485745042440331481 : Nat.Prime 70004259287312770485745042440331481 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 6927542202491, 252630215887175309357]
  · decide
  · simp [certP2, certP5, certP6927542202491, certP252630215887175309357]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1907 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1907*q^2) := by
  apply repeatCertificate 1907 1 1907 482254 1906 1907 1 [(2,4), (70004259287312770485745042440331481,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP70004259287312770485745042440331481]
  · decide +kernel
private theorem certP631819 : Nat.Prime 631819 := by norm_num
private theorem certP2527277 : Nat.Prime 2527277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 631819]
  · decide
  · simp [certP2, certP631819]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3491 : Nat.Prime 3491 := by norm_num
private theorem certP37535233 : Nat.Prime 37535233 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 3491]
  · decide
  · simp [certP2, certP3, certP7, certP3491]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP509 : Nat.Prime 509 := by norm_num
private theorem certP757 : Nat.Prime 757 := by norm_num
private theorem certP5880976833929 : Nat.Prime 5880976833929 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 479, 509, 569, 757]
  · decide
  · simp [certP2, certP7, certP479, certP509, certP569, certP757]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1908 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1908*q^2) := by
  apply repeatCertificate 1908 2 954 241127 624 19782144 9 [(17,1), (29,1), (2527277,1), (37535233,1), (5880976833929,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP29, certP2527277, certP37535233, certP5880976833929]
  · decide +kernel
private theorem certP349 : Nat.Prime 349 := by norm_num
private theorem certP6928111 : Nat.Prime 6928111 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5, 7, 7, 1571]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP1571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP212776145033 : Nat.Prime 212776145033 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 11, 349, 6928111]
  · decide
  · simp [certP2, certP11, certP349, certP6928111]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP162560974805213 : Nat.Prime 162560974805213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 191, 212776145033]
  · decide
  · simp [certP2, certP191, certP212776145033]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP4603 : Nat.Prime 4603 := by norm_num
private theorem certP34337625109 : Nat.Prime 34337625109 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 3, 193, 3221, 4603]
  · decide
  · simp [certP2, certP3, certP193, certP3221, certP4603]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP503664285098813 : Nat.Prime 503664285098813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 19, 193, 34337625109]
  · decide
  · simp [certP2, certP19, certP193, certP34337625109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5570526993192871781 : Nat.Prime 5570526993192871781 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 79, 503664285098813]
  · decide
  · simp [certP2, certP5, certP7, certP79, certP503664285098813]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1909 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1909*q^2) := by
  apply repeatCertificate 1909 1 1909 482254 1804 1909 1 [(2,4), (5,1), (13,1), (162560974805213,1), (5570526993192871781,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP162560974805213, certP5570526993192871781]
  · decide +kernel
private theorem certP931921 : Nat.Prime 931921 := by norm_num
private theorem certP1213 : Nat.Prime 1213 := by norm_num
private theorem certP6273637 : Nat.Prime 6273637 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 431, 1213]
  · decide
  · simp [certP2, certP3, certP431, certP1213]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP25094549 : Nat.Prime 25094549 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 6273637]
  · decide
  · simp [certP2, certP6273637]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP280633646383549 : Nat.Prime 280633646383549 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 931921, 25094549]
  · decide
  · simp [certP2, certP3, certP931921, certP25094549]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5953 : Nat.Prime 5953 := by norm_num
private theorem certP915533 : Nat.Prime 915533 := by norm_num
private theorem certP2671127311804901 : Nat.Prime 2671127311804901 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 13, 13, 29, 5953, 915533]
  · decide
  · simp [certP2, certP5, certP13, certP29, certP5953, certP915533]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1910 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1910*q^2) := by
  apply repeatCertificate 1910 2 955 241127 760 596875 5 [(2,4), (280633646383549,1), (2671127311804901,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP280633646383549, certP2671127311804901]
  · decide +kernel
private theorem certP7937 : Nat.Prime 7937 := by norm_num
private theorem certP217687 : Nat.Prime 217687 := by norm_num
private theorem certP414667612561 : Nat.Prime 414667612561 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 5, 7937, 217687]
  · decide
  · simp [certP2, certP3, certP5, certP7937, certP217687]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP247609 : Nat.Prime 247609 := by norm_num
private theorem certP5087 : Nat.Prime 5087 := by norm_num
private theorem certP40991047 : Nat.Prime 40991047 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 17, 79, 5087]
  · decide
  · simp [certP2, certP3, certP17, certP79, certP5087]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2557737543468997 : Nat.Prime 2557737543468997 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 3, 3, 7, 247609, 40991047]
  · decide
  · simp [certP2, certP3, certP7, certP247609, certP40991047]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1911 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1911*q^2) := by
  apply repeatCertificate 1911 1 1911 482254 1008 371653191 5 [(2,4), (61,1), (414667612561,1), (2557737543468997,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP414667612561, certP2557737543468997]
  · decide +kernel
private theorem certP17657 : Nat.Prime 17657 := by norm_num
private theorem certP2671 : Nat.Prime 2671 := by norm_num
private theorem certP56293997 : Nat.Prime 56293997 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 479, 2671]
  · decide
  · simp [certP2, certP11, certP479, certP2671]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP450351977 : Nat.Prime 450351977 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 56293997]
  · decide
  · simp [certP2, certP56293997]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP631 : Nat.Prime 631 := by norm_num
private theorem certP5792581 : Nat.Prime 5792581 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 5, 17, 631]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP631]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27908655259 : Nat.Prime 27908655259 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 11, 73, 5792581]
  · decide
  · simp [certP2, certP3, certP11, certP73, certP5792581]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP502355794663 : Nat.Prime 502355794663 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 27908655259]
  · decide
  · simp [certP2, certP3, certP27908655259]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP78367503967429 : Nat.Prime 78367503967429 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 13, 502355794663]
  · decide
  · simp [certP2, certP3, certP13, certP502355794663]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1912 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1912*q^2) := by
  apply repeatCertificate 1912 2 956 241127 952 15663104 8 [(1097,1), (17657,1), (450351977,1), (78367503967429,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP1097, certP17657, certP450351977, certP78367503967429]
  · decide +kernel
private theorem certP593 : Nat.Prime 593 := by norm_num
private theorem certP39901 : Nat.Prime 39901 := by norm_num
private theorem certP2394061 : Nat.Prime 2394061 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 39901]
  · decide
  · simp [certP2, certP3, certP5, certP39901]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP14969 : Nat.Prime 14969 := by norm_num
private theorem certP129990797 : Nat.Prime 129990797 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 167, 14969]
  · decide
  · simp [certP2, certP13, certP167, certP14969]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP80594294141 : Nat.Prime 80594294141 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 31, 129990797]
  · decide
  · simp [certP2, certP5, certP31, certP129990797]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP307 : Nat.Prime 307 := by norm_num
private theorem certP659 : Nat.Prime 659 := by norm_num
private theorem certP781306909937 : Nat.Prime 781306909937 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 29, 29, 41, 307, 659]
  · decide
  · simp [certP2, certP7, certP29, certP41, certP307, certP659]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1913 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1913*q^2) := by
  apply repeatCertificate 1913 1 1913 482254 1912 1913 1 [(2,4), (13,1), (61,1), (593,1), (2394061,1), (80594294141,1), (781306909937,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP61, certP593, certP2394061, certP80594294141, certP781306909937]
  · decide +kernel
private theorem certP587033 : Nat.Prime 587033 := by norm_num
private theorem certP101477 : Nat.Prime 101477 := by norm_num
private theorem certP690652463 : Nat.Prime 690652463 := by
  apply prime_of_lucas_residues _ 5 [2, 41, 83, 101477]
  · decide
  · simp [certP2, certP41, certP83, certP101477]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP239 : Nat.Prime 239 := by norm_num
private theorem certP2819 : Nat.Prime 2819 := by norm_num
private theorem certP3046656803 : Nat.Prime 3046656803 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 17, 19, 239, 2819]
  · decide
  · simp [certP2, certP7, certP17, certP19, certP239, certP2819]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33440105069729 : Nat.Prime 33440105069729 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 7, 7, 7, 3046656803]
  · decide
  · simp [certP2, certP7, certP3046656803]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10254397972647881543081989 : Nat.Prime 10254397972647881543081989 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 37, 690652463, 33440105069729]
  · decide
  · simp [certP2, certP3, certP37, certP690652463, certP33440105069729]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1914 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1914*q^2) := by
  apply repeatCertificate 1914 2 957 241127 560 957 1 [(2,4), (53,1), (587033,1), (10254397972647881543081989,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP587033, certP10254397972647881543081989]
  · decide +kernel
private theorem certP743 : Nat.Prime 743 := by norm_num
private theorem certP671651 : Nat.Prime 671651 := by norm_num
private theorem certP77849724109 : Nat.Prime 77849724109 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 743, 671651]
  · decide
  · simp [certP2, certP3, certP13, certP743, certP671651]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1231 : Nat.Prime 1231 := by norm_num
private theorem certP1627 : Nat.Prime 1627 := by norm_num
private theorem certP243479 : Nat.Prime 243479 := by norm_num
private theorem certP2389 : Nat.Prime 2389 := by norm_num
private theorem certP1705747 : Nat.Prime 1705747 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 17, 2389]
  · decide
  · simp [certP2, certP3, certP7, certP17, certP2389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15870846883842034737481 : Nat.Prime 15870846883842034737481 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 3, 3, 5, 53, 1231, 1627, 243479, 1705747]
  · decide
  · simp [certP2, certP3, certP5, certP53, certP1231, certP1627, certP243479, certP1705747]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1915 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1915*q^2) := by
  apply repeatCertificate 1915 1 1915 482254 1528 1915 1 [(2,4), (29,1), (77849724109,1), (15870846883842034737481,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP77849724109, certP15870846883842034737481]
  · decide +kernel
private theorem certP5730337 : Nat.Prime 5730337 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 3, 101, 197]
  · decide
  · simp [certP2, certP3, certP101, certP197]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21601 : Nat.Prime 21601 := by norm_num
private theorem certP314591 : Nat.Prime 314591 := by norm_num
private theorem certP11946454175779 : Nat.Prime 11946454175779 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 293, 21601, 314591]
  · decide
  · simp [certP2, certP3, certP293, certP21601, certP314591]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP119464541757791 : Nat.Prime 119464541757791 := by
  apply prime_of_lucas_residues _ 17 [2, 5, 11946454175779]
  · decide
  · simp [certP2, certP5, certP11946454175779]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP238929083515583 : Nat.Prime 238929083515583 := by
  apply prime_of_lucas_residues _ 5 [2, 119464541757791]
  · decide
  · simp [certP2, certP119464541757791]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17595693426421594453 : Nat.Prime 17595693426421594453 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 17, 19, 19, 238929083515583]
  · decide
  · simp [certP2, certP3, certP17, certP19, certP238929083515583]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1916 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1916*q^2) := by
  apply repeatCertificate 1916 2 958 241127 956 1961984 12 [(5,2), (13,3), (5730337,1), (17595693426421594453,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP13, certP5730337, certP17595693426421594453]
  · decide +kernel
private theorem certP1322693 : Nat.Prime 1322693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 97, 487]
  · decide
  · simp [certP2, certP7, certP97, certP487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6037 : Nat.Prime 6037 := by norm_num
private theorem certP11832521 : Nat.Prime 11832521 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 7, 7, 6037]
  · decide
  · simp [certP2, certP5, certP7, certP6037]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP946601681 : Nat.Prime 946601681 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 11832521]
  · decide
  · simp [certP2, certP5, certP11832521]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17957 : Nat.Prime 17957 := by norm_num
private theorem certP43457 : Nat.Prime 43457 := by norm_num
private theorem certP2537722098949 : Nat.Prime 2537722098949 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 271, 17957, 43457]
  · decide
  · simp [certP2, certP3, certP271, certP17957, certP43457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP144132720286558303996141 : Nat.Prime 144132720286558303996141 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 946601681, 2537722098949]
  · decide
  · simp [certP2, certP3, certP5, certP946601681, certP2537722098949]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1917 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1917*q^2) := by
  apply repeatCertificate 1917 1 1917 482254 1260 12577437 4 [(2,4), (17,1), (1322693,1), (144132720286558303996141,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP1322693, certP144132720286558303996141]
  · decide +kernel
private theorem certP39313 : Nat.Prime 39313 := by norm_num
private theorem certP1669 : Nat.Prime 1669 := by norm_num
private theorem certP22549 : Nat.Prime 22549 := by norm_num
private theorem certP10372541 : Nat.Prime 10372541 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 23, 22549]
  · decide
  · simp [certP2, certP5, certP23, certP22549]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP55829 : Nat.Prime 55829 := by norm_num
private theorem certP197076371 : Nat.Prime 197076371 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 353, 55829]
  · decide
  · simp [certP2, certP5, certP353, certP55829]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8785587871009831191265537 : Nat.Prime 8785587871009831191265537 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 479, 1669, 10372541, 197076371]
  · decide
  · simp [certP2, certP3, certP7, certP479, certP1669, certP10372541, certP197076371]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1918 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1918*q^2) := by
  apply repeatCertificate 1918 2 959 241127 816 959 1 [(2,4), (29,1), (53,1), (39313,1), (8785587871009831191265537,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP53, certP39313, certP8785587871009831191265537]
  · decide +kernel
private theorem certP33637 : Nat.Prime 33637 := by norm_num
private theorem certP3767 : Nat.Prime 3767 := by norm_num
private theorem certP141089219 : Nat.Prime 141089219 := by
  apply prime_of_lucas_residues _ 2 [2, 61, 307, 3767]
  · decide
  · simp [certP2, certP61, certP307, certP3767]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3359 : Nat.Prime 3359 := by norm_num
private theorem certP8340403 : Nat.Prime 8340403 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 349, 569]
  · decide
  · simp [certP2, certP3, certP7, certP349, certP569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP57823813829329 : Nat.Prime 57823813829329 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 43, 3359, 8340403]
  · decide
  · simp [certP2, certP3, certP43, certP3359, certP8340403]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP112987732222508867 : Nat.Prime 112987732222508867 := by
  apply prime_of_lucas_residues _ 2 [2, 977, 57823813829329]
  · decide
  · simp [certP2, certP977, certP57823813829329]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP347470054614348807559489921289449 : Nat.Prime 347470054614348807559489921289449 := by
  apply prime_of_lucas_residues _ 23 [2, 2, 2, 3, 3, 3, 3, 33637, 141089219, 112987732222508867]
  · decide
  · simp [certP2, certP3, certP33637, certP141089219, certP112987732222508867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1919 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1919*q^2) := by
  apply repeatCertificate 1919 1 1919 482254 1800 1919 1 [(2,4), (13,2), (347470054614348807559489921289449,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP347470054614348807559489921289449]
  · decide +kernel
private theorem certP3793 : Nat.Prime 3793 := by norm_num
private theorem certP24029 : Nat.Prime 24029 := by norm_num
private theorem certP87509 : Nat.Prime 87509 := by norm_num
private theorem certP14867 : Nat.Prime 14867 := by norm_num
private theorem certP258113 : Nat.Prime 258113 := by norm_num
private theorem certP2210322799297 : Nat.Prime 2210322799297 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 2, 3, 3, 14867, 258113]
  · decide
  · simp [certP2, certP3, certP14867, certP258113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1920 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1920*q^2) := by
  apply repeatCertificate 1920 2 960 241127 512 257698037760 6 [(3793,1), (24029,1), (87509,1), (2210322799297,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP3793, certP24029, certP87509, certP2210322799297]
  · decide +kernel
theorem range1857_1920 (s : ℕ) (lo : 1857 ≤ s) (hi : s ≤ 1920) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row1857
  · exact row1858
  · exact row1859
  · exact row1860
  · exact row1861
  · exact row1862
  · exact row1863
  · exact row1864
  · exact row1865
  · exact row1866
  · exact row1867
  · exact row1868
  · exact row1869
  · exact row1870
  · exact row1871
  · exact row1872
  · exact row1873
  · exact row1874
  · exact row1875
  · exact row1876
  · exact row1877
  · exact row1878
  · exact row1879
  · exact row1880
  · exact row1881
  · exact row1882
  · exact row1883
  · exact row1884
  · exact row1885
  · exact row1886
  · exact row1887
  · exact row1888
  · exact row1889
  · exact row1890
  · exact row1891
  · exact row1892
  · exact row1893
  · exact row1894
  · exact row1895
  · exact row1896
  · exact row1897
  · exact row1898
  · exact row1899
  · exact row1900
  · exact row1901
  · exact row1902
  · exact row1903
  · exact row1904
  · exact row1905
  · exact row1906
  · exact row1907
  · exact row1908
  · exact row1909
  · exact row1910
  · exact row1911
  · exact row1912
  · exact row1913
  · exact row1914
  · exact row1915
  · exact row1916
  · exact row1917
  · exact row1918
  · exact row1919
  · exact row1920
end TotientCounterexample.RepeatedRange_1857_1920
#print axioms TotientCounterexample.RepeatedRange_1857_1920.range1857_1920
