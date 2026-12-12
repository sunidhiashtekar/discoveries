import Repeated
namespace TotientCounterexample.RepeatedRange_1345_1408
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
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP617 : Nat.Prime 617 := by norm_num
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP4273 : Nat.Prime 4273 := by norm_num
private theorem certP229409 : Nat.Prime 229409 := by norm_num
private theorem certP1948766138117 : Nat.Prime 1948766138117 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 71, 4273, 229409]
  · decide
  · simp [certP2, certP7, certP71, certP4273, certP229409]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP16141 : Nat.Prime 16141 := by norm_num
private theorem certP1721 : Nat.Prime 1721 := by norm_num
private theorem certP3469 : Nat.Prime 3469 := by norm_num
private theorem certP71641789 : Nat.Prime 71641789 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1721, 3469]
  · decide
  · simp [certP2, certP3, certP1721, certP3469]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP138903178363829881 : Nat.Prime 138903178363829881 := by
  apply prime_of_lucas_residues _ 38 [2, 2, 2, 3, 5, 7, 11, 13, 16141, 71641789]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP11, certP13, certP16141, certP71641789]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP668062452245531727070318179622037 : Nat.Prime 668062452245531727070318179622037 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 617, 1948766138117, 138903178363829881]
  · decide
  · simp [certP2, certP617, certP1948766138117, certP138903178363829881]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1345 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1345*q^2) := by
  apply repeatCertificate 1345 1 1345 482254 1072 1345 1 [(2,4), (13,1), (668062452245531727070318179622037,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP668062452245531727070318179622037]
  · decide +kernel
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP139 : Nat.Prime 139 := by norm_num
private theorem certP1571 : Nat.Prime 1571 := by norm_num
private theorem certP21400163 : Nat.Prime 21400163 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 7, 139, 1571]
  · decide
  · simp [certP2, certP7, certP139, certP1571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP513603913 : Nat.Prime 513603913 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 21400163]
  · decide
  · simp [certP2, certP3, certP21400163]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26707403477 : Nat.Prime 26707403477 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 513603913]
  · decide
  · simp [certP2, certP13, certP513603913]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP3313 : Nat.Prime 3313 := by norm_num
private theorem certP7785551 : Nat.Prime 7785551 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 5, 47, 3313]
  · decide
  · simp [certP2, certP5, certP47, certP3313]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP2213 : Nat.Prime 2213 := by norm_num
private theorem certP14359816199 : Nat.Prime 14359816199 := by
  apply prime_of_lucas_residues _ 7 [2, 7, 13, 101, 353, 2213]
  · decide
  · simp [certP2, certP7, certP13, certP101, certP353, certP2213]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP447196325471762597 : Nat.Prime 447196325471762597 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7785551, 14359816199]
  · decide
  · simp [certP2, certP7785551, certP14359816199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1346 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1346*q^2) := by
  apply repeatCertificate 1346 2 673 241127 672 673 1 [(2,4), (41,1), (353,1), (26707403477,1), (447196325471762597,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP353, certP26707403477, certP447196325471762597]
  · decide +kernel
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP432569 : Nat.Prime 432569 := by norm_num
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP179 : Nat.Prime 179 := by norm_num
private theorem certP11329 : Nat.Prime 11329 := by norm_num
private theorem certP1973 : Nat.Prime 1973 := by norm_num
private theorem certP13259 : Nat.Prime 13259 := by norm_num
private theorem certP261600071 : Nat.Prime 261600071 := by
  apply prime_of_lucas_residues _ 13 [2, 5, 1973, 13259]
  · decide
  · simp [certP2, certP5, certP1973, certP13259]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP51108274298091388302149 : Nat.Prime 51108274298091388302149 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 7, 7, 23, 43, 71, 179, 11329, 261600071]
  · decide
  · simp [certP2, certP7, certP23, certP43, certP71, certP179, certP11329, certP261600071]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1347 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1347*q^2) := by
  apply repeatCertificate 1347 1 1347 482254 896 1347 1 [(2,4), (17,1), (61,1), (233,1), (432569,1), (51108274298091388302149,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP61, certP233, certP432569, certP51108274298091388302149]
  · decide +kernel
private theorem certP43889 : Nat.Prime 43889 := by norm_num
private theorem certP123517 : Nat.Prime 123517 := by norm_num
private theorem certP585733 : Nat.Prime 585733 := by norm_num
private theorem certP30458117 : Nat.Prime 30458117 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 585733]
  · decide
  · simp [certP2, certP13, certP585733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2707 : Nat.Prime 2707 := by norm_num
private theorem certP104047 : Nat.Prime 104047 := by norm_num
private theorem certP281655229001 : Nat.Prime 281655229001 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 5, 5, 2707, 104047]
  · decide
  · simp [certP2, certP5, certP2707, certP104047]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1348 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1348*q^2) := by
  apply repeatCertificate 1348 2 674 241127 672 172544 9 [(233,1), (43889,1), (123517,1), (30458117,1), (281655229001,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP233, certP43889, certP123517, certP30458117, certP281655229001]
  · decide +kernel
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP1193 : Nat.Prime 1193 := by norm_num
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP1049 : Nat.Prime 1049 := by norm_num
private theorem certP5879 : Nat.Prime 5879 := by norm_num
private theorem certP4329283843 : Nat.Prime 4329283843 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 13, 1049, 5879]
  · decide
  · simp [certP2, certP3, certP13, certP1049, certP5879]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP4973 : Nat.Prime 4973 := by norm_num
private theorem certP781457221 : Nat.Prime 781457221 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 5, 97, 4973]
  · decide
  · simp [certP2, certP3, certP5, certP97, certP4973]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP280124830008117169088401 : Nat.Prime 280124830008117169088401 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 3, 3, 5, 5, 23, 4329283843, 781457221]
  · decide
  · simp [certP2, certP3, certP5, certP23, certP4329283843, certP781457221]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3361497960097406029060813 : Nat.Prime 3361497960097406029060813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 280124830008117169088401]
  · decide
  · simp [certP2, certP3, certP280124830008117169088401]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP223593398313839059429009037509 : Nat.Prime 223593398313839059429009037509 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 23, 241, 3361497960097406029060813]
  · decide
  · simp [certP2, certP3, certP23, certP241, certP3361497960097406029060813]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1349 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1349*q^2) := by
  apply repeatCertificate 1349 1 1349 482254 1260 1349 1 [(2,4), (53,1), (1193,1), (223593398313839059429009037509,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP1193, certP223593398313839059429009037509]
  · decide +kernel
private theorem certP421 : Nat.Prime 421 := by norm_num
private theorem certP1117 : Nat.Prime 1117 := by norm_num
private theorem certP50461 : Nat.Prime 50461 := by norm_num
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP5281 : Nat.Prime 5281 := by norm_num
private theorem certP880361 : Nat.Prime 880361 := by norm_num
private theorem certP557902372921 : Nat.Prime 557902372921 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 5, 5281, 880361]
  · decide
  · simp [certP2, certP3, certP5, certP5281, certP880361]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP743125960730773 : Nat.Prime 743125960730773 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 37, 557902372921]
  · decide
  · simp [certP2, certP3, certP37, certP557902372921]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1350 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1350*q^2) := by
  apply repeatCertificate 1350 2 675 241127 360 2767921875 4 [(2,4), (421,1), (1117,1), (50461,1), (743125960730773,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP421, certP1117, certP50461, certP743125960730773]
  · decide +kernel
private theorem certP557 : Nat.Prime 557 := by norm_num
private theorem certP12041 : Nat.Prime 12041 := by norm_num
private theorem certP6577 : Nat.Prime 6577 := by norm_num
private theorem certP218540557 : Nat.Prime 218540557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 13, 71, 6577]
  · decide
  · simp [certP2, certP3, certP13, certP71, certP6577]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP47204760313 : Nat.Prime 47204760313 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 218540557]
  · decide
  · simp [certP2, certP3, certP218540557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP188819041253 : Nat.Prime 188819041253 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 47204760313]
  · decide
  · simp [certP2, certP47204760313]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP419 : Nat.Prime 419 := by norm_num
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP1219831 : Nat.Prime 1219831 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 73, 557]
  · decide
  · simp [certP2, certP3, certP5, certP73, certP557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP80508847 : Nat.Prime 80508847 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 11, 1219831]
  · decide
  · simp [certP2, certP3, certP11, certP1219831]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP87706337921801 : Nat.Prime 87706337921801 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 13, 419, 80508847]
  · decide
  · simp [certP2, certP5, certP13, certP419, certP80508847]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1351 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1351*q^2) := by
  apply repeatCertificate 1351 1 1351 482254 1152 1351 1 [(2,4), (97,1), (557,1), (12041,1), (188819041253,1), (87706337921801,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP97, certP557, certP12041, certP188819041253, certP87706337921801]
  · decide +kernel
private theorem certP1777 : Nat.Prime 1777 := by norm_num
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP7699 : Nat.Prime 7699 := by norm_num
private theorem certP8887 : Nat.Prime 8887 := by norm_num
private theorem certP37307 : Nat.Prime 37307 := by norm_num
private theorem certP6342191 : Nat.Prime 6342191 := by
  apply prime_of_lucas_residues _ 14 [2, 5, 17, 37307]
  · decide
  · simp [certP2, certP5, certP17, certP37307]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP50737529 : Nat.Prime 50737529 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 6342191]
  · decide
  · simp [certP2, certP6342191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11645871215509108084393 : Nat.Prime 11645871215509108084393 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 3, 31, 167, 7699, 8887, 50737529]
  · decide
  · simp [certP2, certP3, certP31, certP167, certP7699, certP8887, certP50737529]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1352 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1352*q^2) := by
  apply repeatCertificate 1352 2 676 241127 624 79082438656 7 [(1777,1), (11645871215509108084393,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP1777, certP11645871215509108084393]
  · decide +kernel
private theorem certP2153 : Nat.Prime 2153 := by norm_num
private theorem certP72101 : Nat.Prime 72101 := by norm_num
private theorem certP60161 : Nat.Prime 60161 := by norm_num
private theorem certP5775457 : Nat.Prime 5775457 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 60161]
  · decide
  · simp [certP2, certP3, certP60161]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1549 : Nat.Prime 1549 := by norm_num
private theorem certP200171 : Nat.Prime 200171 := by norm_num
private theorem certP16453 : Nat.Prime 16453 := by norm_num
private theorem certP81442351 : Nat.Prime 81442351 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 5, 5, 11, 16453]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP16453]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4545434287492295221 : Nat.Prime 4545434287492295221 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 3, 5, 1549, 200171, 81442351]
  · decide
  · simp [certP2, certP3, certP5, certP1549, certP200171, certP81442351]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1353 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1353*q^2) := by
  apply repeatCertificate 1353 1 1353 482254 800 1353 1 [(2,4), (2153,1), (72101,1), (5775457,1), (4545434287492295221,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2153, certP72101, certP5775457, certP4545434287492295221]
  · decide +kernel
private theorem certP5849 : Nat.Prime 5849 := by norm_num
private theorem certP5451269 : Nat.Prime 5451269 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 233, 5849]
  · decide
  · simp [certP2, certP233, certP5849]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP383 : Nat.Prime 383 := by norm_num
private theorem certP5387 : Nat.Prime 5387 := by norm_num
private theorem certP24263478961 : Nat.Prime 24263478961 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 5, 7, 7, 383, 5387]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP383, certP5387]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1061 : Nat.Prime 1061 := by norm_num
private theorem certP1109 : Nat.Prime 1109 := by norm_num
private theorem certP234989 : Nat.Prime 234989 := by norm_num
private theorem certP267651585561449 : Nat.Prime 267651585561449 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 11, 1061, 1109, 234989]
  · decide
  · simp [certP2, certP11, certP1061, certP1109, certP234989]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1354 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1354*q^2) := by
  apply repeatCertificate 1354 2 677 241127 676 677 1 [(2,4), (5,1), (5451269,1), (24263478961,1), (267651585561449,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP5451269, certP24263478961, certP267651585561449]
  · decide +kernel
private theorem certP337 : Nat.Prime 337 := by norm_num
private theorem certP10303 : Nat.Prime 10303 := by norm_num
private theorem certP67789 : Nat.Prime 67789 := by norm_num
private theorem certP61461845897 : Nat.Prime 61461845897 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 10303, 67789]
  · decide
  · simp [certP2, certP11, certP10303, certP67789]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2212626452293 : Nat.Prime 2212626452293 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 61461845897]
  · decide
  · simp [certP2, certP3, certP61461845897]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP251221 : Nat.Prime 251221 := by norm_num
private theorem certP101995727 : Nat.Prime 101995727 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 29, 251221]
  · decide
  · simp [certP2, certP7, certP29, certP251221]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP61809410563 : Nat.Prime 61809410563 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 101, 101995727]
  · decide
  · simp [certP2, certP3, certP101, certP101995727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19197755683225549 : Nat.Prime 19197755683225549 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 11, 13, 181, 61809410563]
  · decide
  · simp [certP2, certP3, certP11, certP13, certP181, certP61809410563]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1355 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1355*q^2) := by
  apply repeatCertificate 1355 1 1355 482254 1080 846875 5 [(2,4), (337,1), (2212626452293,1), (19197755683225549,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP337, certP2212626452293, certP19197755683225549]
  · decide +kernel
private theorem certP5189 : Nat.Prime 5189 := by norm_num
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP1103 : Nat.Prime 1103 := by norm_num
private theorem certP76702621 : Nat.Prime 76702621 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 19, 61, 1103]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP61, certP1103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP953 : Nat.Prime 953 := by norm_num
private theorem certP216851 : Nat.Prime 216851 := by norm_num
private theorem certP104717 : Nat.Prime 104717 := by norm_num
private theorem certP201056641 : Nat.Prime 201056641 := by
  apply prime_of_lucas_residues _ 26 [2, 2, 2, 2, 2, 2, 2, 3, 5, 104717]
  · decide
  · simp [certP2, certP3, certP5, certP104717]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP498601979707067077 : Nat.Prime 498601979707067077 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 953, 216851, 201056641]
  · decide
  · simp [certP2, certP3, certP953, certP216851, certP201056641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1356 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1356*q^2) := by
  apply repeatCertificate 1356 2 678 241127 448 173568 9 [(29,1), (5189,1), (76702621,1), (498601979707067077,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP29, certP5189, certP76702621, certP498601979707067077]
  · decide +kernel
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP979361 : Nat.Prime 979361 := by norm_num
private theorem certP1789 : Nat.Prime 1789 := by norm_num
private theorem certP63443 : Nat.Prime 63443 := by norm_num
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP311 : Nat.Prime 311 := by norm_num
private theorem certP479 : Nat.Prime 479 := by norm_num
private theorem certP2156773183 : Nat.Prime 2156773183 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 19, 127, 311, 479]
  · decide
  · simp [certP2, certP3, certP19, certP127, certP311, certP479]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP897410170604131760707 : Nat.Prime 897410170604131760707 := by
  apply prime_of_lucas_residues _ 12 [2, 3, 13, 47, 1789, 63443, 2156773183]
  · decide
  · simp [certP2, certP3, certP13, certP47, certP1789, certP63443, certP2156773183]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP56109673506852734206444469 : Nat.Prime 56109673506852734206444469 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 7, 11, 29, 897410170604131760707]
  · decide
  · simp [certP2, certP7, certP11, certP29, certP897410170604131760707]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1357 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1357*q^2) := by
  apply repeatCertificate 1357 1 1357 482254 1276 1357 1 [(2,4), (269,1), (979361,1), (56109673506852734206444469,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP269, certP979361, certP56109673506852734206444469]
  · decide +kernel
private theorem certP3209 : Nat.Prime 3209 := by norm_num
private theorem certP300589 : Nat.Prime 300589 := by norm_num
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP487 : Nat.Prime 487 := by norm_num
private theorem certP14699 : Nat.Prime 14699 := by norm_num
private theorem certP13572351049 : Nat.Prime 13572351049 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 79, 487, 14699]
  · decide
  · simp [certP2, certP3, certP79, certP487, certP14699]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9491 : Nat.Prime 9491 := by norm_num
private theorem certP249043841 : Nat.Prime 249043841 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 2, 2, 2, 5, 41, 9491]
  · decide
  · simp [certP2, certP5, certP41, certP9491]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26896734829 : Nat.Prime 26896734829 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 249043841]
  · decide
  · simp [certP2, certP3, certP249043841]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1358 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1358*q^2) := by
  apply repeatCertificate 1358 2 679 241127 576 679 1 [(2,4), (13,1), (29,1), (3209,1), (300589,1), (13572351049,1), (26896734829,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP29, certP3209, certP300589, certP13572351049, certP26896734829]
  · decide +kernel
private theorem certP1381 : Nat.Prime 1381 := by norm_num
private theorem certP307 : Nat.Prime 307 := by norm_num
private theorem certP797 : Nat.Prime 797 := by norm_num
private theorem certP61659109 : Nat.Prime 61659109 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 3, 7, 307, 797]
  · decide
  · simp [certP2, certP3, certP7, certP307, certP797]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP36785331156529 : Nat.Prime 36785331156529 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 3, 3, 1381, 61659109]
  · decide
  · simp [certP2, certP3, certP1381, certP61659109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP147141324626117 : Nat.Prime 147141324626117 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 36785331156529]
  · decide
  · simp [certP2, certP36785331156529]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1159201 : Nat.Prime 1159201 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 3, 5, 5, 7, 23]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP23]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12936683161 : Nat.Prime 12936683161 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 5, 31, 1159201]
  · decide
  · simp [certP2, certP3, certP5, certP31, certP1159201]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27787995429829 : Nat.Prime 27787995429829 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 179, 12936683161]
  · decide
  · simp [certP2, certP3, certP179, certP12936683161]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP333455945157949 : Nat.Prime 333455945157949 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 27787995429829]
  · decide
  · simp [certP2, certP3, certP27787995429829]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1359 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1359*q^2) := by
  apply repeatCertificate 1359 1 1359 482254 900 8916399 5 [(2,4), (17,1), (147141324626117,1), (333455945157949,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP147141324626117, certP333455945157949]
  · decide +kernel
private theorem certP18353 : Nat.Prime 18353 := by norm_num
private theorem certP10501 : Nat.Prime 10501 := by norm_num
private theorem certP171251 : Nat.Prime 171251 := by norm_num
private theorem certP661776884369 : Nat.Prime 661776884369 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 23, 10501, 171251]
  · decide
  · simp [certP2, certP23, certP10501, certP171251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19441 : Nat.Prime 19441 := by norm_num
private theorem certP4782487 : Nat.Prime 4782487 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 41, 19441]
  · decide
  · simp [certP2, certP3, certP41, certP19441]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4352063171 : Nat.Prime 4352063171 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 7, 13, 4782487]
  · decide
  · simp [certP2, certP5, certP7, certP13, certP4782487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2228256343553 : Nat.Prime 2228256343553 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 4352063171]
  · decide
  · simp [certP2, certP4352063171]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1360 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1360*q^2) := by
  apply repeatCertificate 1360 2 680 241127 512 44564480 7 [(18353,1), (661776884369,1), (2228256343553,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP18353, certP661776884369, certP2228256343553]
  · decide +kernel
private theorem certP7817 : Nat.Prime 7817 := by norm_num
private theorem certP1594669 : Nat.Prime 1594669 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 17, 7817]
  · decide
  · simp [certP2, certP3, certP17, certP7817]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2777 : Nat.Prime 2777 := by norm_num
private theorem certP6798097 : Nat.Prime 6798097 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 3, 17, 2777]
  · decide
  · simp [certP2, certP3, certP17, certP2777]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19841 : Nat.Prime 19841 := by norm_num
private theorem certP127776041 : Nat.Prime 127776041 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 7, 23, 19841]
  · decide
  · simp [certP2, certP5, certP7, certP23, certP19841]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP347 : Nat.Prime 347 := by norm_num
private theorem certP1913 : Nat.Prime 1913 := by norm_num
private theorem certP363562646591 : Nat.Prime 363562646591 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 11, 13, 347, 383, 1913]
  · decide
  · simp [certP2, certP5, certP11, certP13, certP347, certP383, certP1913]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13088255277277 : Nat.Prime 13088255277277 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 363562646591]
  · decide
  · simp [certP2, certP3, certP363562646591]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1361 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1361*q^2) := by
  apply repeatCertificate 1361 1 1361 482254 1360 1361 1 [(2,4), (1594669,1), (6798097,1), (127776041,1), (13088255277277,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1594669, certP6798097, certP127776041, certP13088255277277]
  · decide +kernel
private theorem certP5591 : Nat.Prime 5591 := by norm_num
private theorem certP707111 : Nat.Prime 707111 := by norm_num
private theorem certP118794649 : Nat.Prime 118794649 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 3, 7, 707111]
  · decide
  · simp [certP2, certP3, certP7, certP707111]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP272809 : Nat.Prime 272809 := by norm_num
private theorem certP499063 : Nat.Prime 499063 := by norm_num
private theorem certP269494021 : Nat.Prime 269494021 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 3, 3, 5, 499063]
  · decide
  · simp [certP2, certP3, certP5, certP499063]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP94233365199779461392610611724993 : Nat.Prime 94233365199779461392610611724993 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 3, 19, 23, 23, 5591, 118794649, 272809, 269494021]
  · decide
  · simp [certP2, certP3, certP19, certP23, certP5591, certP118794649, certP272809, certP269494021]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1362 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1362*q^2) := by
  apply repeatCertificate 1362 2 681 241127 452 681 1 [(2,4), (94233365199779461392610611724993,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP94233365199779461392610611724993]
  · decide +kernel
private theorem certP2347 : Nat.Prime 2347 := by norm_num
private theorem certP3821 : Nat.Prime 3821 := by norm_num
private theorem certP2543 : Nat.Prime 2543 := by norm_num
private theorem certP93493 : Nat.Prime 93493 := by norm_num
private theorem certP374083 : Nat.Prime 374083 := by norm_num
private theorem certP288389 : Nat.Prime 288389 := by norm_num
private theorem certP19610453 : Nat.Prime 19610453 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 288389]
  · decide
  · simp [certP2, certP17, certP288389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP436206175378171239253 : Nat.Prime 436206175378171239253 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 53, 93493, 374083, 19610453]
  · decide
  · simp [certP2, certP3, certP53, certP93493, certP374083, certP19610453]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53245070591361094148178193 : Nat.Prime 53245070591361094148178193 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 3, 2543, 436206175378171239253]
  · decide
  · simp [certP2, certP3, certP2543, certP436206175378171239253]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15279864843851182992551145302022113 : Nat.Prime 15279864843851182992551145302022113 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2347, 3821, 53245070591361094148178193]
  · decide
  · simp [certP2, certP2347, certP3821, certP53245070591361094148178193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1363 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1363*q^2) := by
  apply repeatCertificate 1363 1 1363 482254 1288 1363 1 [(2,4), (15279864843851182992551145302022113,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP15279864843851182992551145302022113]
  · decide +kernel
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP48187 : Nat.Prime 48187 := by norm_num
private theorem certP191 : Nat.Prime 191 := by norm_num
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP5903 : Nat.Prime 5903 := by norm_num
private theorem certP176353 : Nat.Prime 176353 := by norm_num
private theorem certP139495575707 : Nat.Prime 139495575707 := by
  apply prime_of_lucas_residues _ 2 [2, 67, 5903, 176353]
  · decide
  · simp [certP2, certP67, certP5903, certP176353]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP468075730337930017 : Nat.Prime 468075730337930017 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 3, 61, 191, 139495575707]
  · decide
  · simp [certP2, certP3, certP61, certP191, certP139495575707]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP105377731897532791182724289 : Nat.Prime 105377731897532791182724289 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 73, 48187, 468075730337930017]
  · decide
  · simp [certP2, certP73, certP48187, certP468075730337930017]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1364 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1364*q^2) := by
  apply repeatCertificate 1364 2 682 241127 600 174592 9 [(17,1), (29,1), (173,1), (105377731897532791182724289,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP29, certP173, certP105377731897532791182724289]
  · decide +kernel
private theorem certP4933 : Nat.Prime 4933 := by norm_num
private theorem certP282577 : Nat.Prime 282577 := by norm_num
private theorem certP23736469 : Nat.Prime 23736469 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 7, 282577]
  · decide
  · simp [certP2, certP3, certP7, certP282577]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1409 : Nat.Prime 1409 := by norm_num
private theorem certP25801 : Nat.Prime 25801 := by norm_num
private theorem certP228461 : Nat.Prime 228461 := by norm_num
private theorem certP99664582388989 : Nat.Prime 99664582388989 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1409, 25801, 228461]
  · decide
  · simp [certP2, certP3, certP1409, certP25801, certP228461]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP972726324116532641 : Nat.Prime 972726324116532641 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 61, 99664582388989]
  · decide
  · simp [certP2, certP5, certP61, certP99664582388989]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1365 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1365*q^2) := by
  apply repeatCertificate 1365 1 1365 482254 576 110565 5 [(2,4), (233,1), (4933,1), (23736469,1), (972726324116532641,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP233, certP4933, certP23736469, certP972726324116532641]
  · decide +kernel
private theorem certP541 : Nat.Prime 541 := by norm_num
private theorem certP18637 : Nat.Prime 18637 := by norm_num
private theorem certP9132131 : Nat.Prime 9132131 := by
  apply prime_of_lucas_residues _ 10 [2, 5, 7, 7, 18637]
  · decide
  · simp [certP2, certP5, certP7, certP18637]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP109585573 : Nat.Prime 109585573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 9132131]
  · decide
  · simp [certP2, certP3, certP9132131]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP463649 : Nat.Prime 463649 := by norm_num
private theorem certP180413 : Nat.Prime 180413 := by norm_num
private theorem certP29226907 : Nat.Prime 29226907 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 3, 180413]
  · decide
  · simp [certP2, certP3, certP180413]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8884979729 : Nat.Prime 8884979729 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 19, 29226907]
  · decide
  · simp [certP2, certP19, certP29226907]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP193312218533931224047 : Nat.Prime 193312218533931224047 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 11, 79, 463649, 8884979729]
  · decide
  · simp [certP2, certP3, certP11, certP79, certP463649, certP8884979729]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP338947683775073170076509982897 : Nat.Prime 338947683775073170076509982897 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 109585573, 193312218533931224047]
  · decide
  · simp [certP2, certP109585573, certP193312218533931224047]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1366 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1366*q^2) := by
  apply repeatCertificate 1366 2 683 241127 682 683 1 [(2,4), (541,1), (338947683775073170076509982897,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP541, certP338947683775073170076509982897]
  · decide +kernel
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP262391 : Nat.Prime 262391 := by norm_num
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP821 : Nat.Prime 821 := by norm_num
private theorem certP1321 : Nat.Prime 1321 := by norm_num
private theorem certP827 : Nat.Prime 827 := by norm_num
private theorem certP167099 : Nat.Prime 167099 := by norm_num
private theorem certP552763493 : Nat.Prime 552763493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 827, 167099]
  · decide
  · simp [certP2, certP827, certP167099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10263867937810012403459 : Nat.Prime 10263867937810012403459 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 31, 103, 383, 821, 1321, 552763493]
  · decide
  · simp [certP2, certP7, certP31, certP103, certP383, certP821, certP1321, certP552763493]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP236996898342151812880928921273 : Nat.Prime 236996898342151812880928921273 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 262391, 10263867937810012403459]
  · decide
  · simp [certP2, certP11, certP262391, certP10263867937810012403459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1367 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1367*q^2) := by
  apply repeatCertificate 1367 1 1367 482254 1366 1367 1 [(2,4), (13,1), (53,1), (113,1), (236996898342151812880928921273,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP53, certP113, certP236996898342151812880928921273]
  · decide +kernel
private theorem certP251 : Nat.Prime 251 := by norm_num
private theorem certP2129 : Nat.Prime 2129 := by norm_num
private theorem certP2137517 : Nat.Prime 2137517 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 251, 2129]
  · decide
  · simp [certP2, certP251, certP2129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP81225647 : Nat.Prime 81225647 := by
  apply prime_of_lucas_residues _ 5 [2, 19, 2137517]
  · decide
  · simp [certP2, certP19, certP2137517]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2423 : Nat.Prime 2423 := by norm_num
private theorem certP49199 : Nat.Prime 49199 := by norm_num
private theorem certP30109789 : Nat.Prime 30109789 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 3, 17, 49199]
  · decide
  · simp [certP2, certP3, certP17, certP49199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP340996431623479 : Nat.Prime 340996431623479 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 19, 41, 2423, 30109789]
  · decide
  · simp [certP2, certP3, certP19, certP41, certP2423, certP30109789]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53844242842751417170534873 : Nat.Prime 53844242842751417170534873 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 3, 3, 81225647, 340996431623479]
  · decide
  · simp [certP2, certP3, certP81225647, certP340996431623479]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1368 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1368*q^2) := by
  apply repeatCertificate 1368 2 684 241127 432 18381717504 7 [(53844242842751417170534873,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP53844242842751417170534873]
  · decide +kernel
private theorem certP401 : Nat.Prime 401 := by norm_num
private theorem certP483377 : Nat.Prime 483377 := by norm_num
private theorem certP12049 : Nat.Prime 12049 := by norm_num
private theorem certP39367 : Nat.Prime 39367 := by norm_num
private theorem certP267647 : Nat.Prime 267647 := by norm_num
private theorem certP1523445598812013 : Nat.Prime 1523445598812013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 12049, 39367, 267647]
  · decide
  · simp [certP2, certP3, certP12049, certP39367, certP267647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1369 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1369*q^2) := by
  apply repeatCertificate 1369 1 1369 482254 1332 2565726409 3 [(2,4), (5,1), (61,1), (101,1), (401,1), (483377,1), (1523445598812013,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP61, certP101, certP401, certP483377, certP1523445598812013]
  · decide +kernel
private theorem certP26717 : Nat.Prime 26717 := by norm_num
private theorem certP33409 : Nat.Prime 33409 := by norm_num
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP683 : Nat.Prime 683 := by norm_num
private theorem certP5349257 : Nat.Prime 5349257 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 89, 683]
  · decide
  · simp [certP2, certP11, certP89, certP683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP367 : Nat.Prime 367 := by norm_num
private theorem certP8578993 : Nat.Prime 8578993 := by
  apply prime_of_lucas_residues _ 29 [2, 2, 2, 2, 3, 367, 487]
  · decide
  · simp [certP2, certP3, certP367, certP487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP283 : Nat.Prime 283 := by norm_num
private theorem certP1277 : Nat.Prime 1277 := by norm_num
private theorem certP2168347 : Nat.Prime 2168347 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 283, 1277]
  · decide
  · simp [certP2, certP3, certP283, certP1277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP111613402407427 : Nat.Prime 111613402407427 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 8578993, 2168347]
  · decide
  · simp [certP2, certP3, certP8578993, certP2168347]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4776390192973965853913 : Nat.Prime 4776390192973965853913 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5349257, 111613402407427]
  · decide
  · simp [certP2, certP5349257, certP111613402407427]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1370 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1370*q^2) := by
  apply repeatCertificate 1370 2 685 241127 544 685 1 [(2,4), (29,1), (26717,1), (33409,1), (4776390192973965853913,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP26717, certP33409, certP4776390192973965853913]
  · decide +kernel
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP6301 : Nat.Prime 6301 := by norm_num
private theorem certP1481 : Nat.Prime 1481 := by norm_num
private theorem certP7867 : Nat.Prime 7867 := by norm_num
private theorem certP118288213 : Nat.Prime 118288213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 179, 7867]
  · decide
  · simp [certP2, certP3, certP7, certP179, certP7867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP399557 : Nat.Prime 399557 := by norm_num
private theorem certP1651768639 : Nat.Prime 1651768639 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 13, 53, 399557]
  · decide
  · simp [certP2, certP3, certP13, certP53, certP399557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1736188982662739222803 : Nat.Prime 1736188982662739222803 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 1481, 118288213, 1651768639]
  · decide
  · simp [certP2, certP3, certP1481, certP118288213, certP1651768639]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12252493993328870224027507361 : Nat.Prime 12252493993328870224027507361 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 7, 6301, 1736188982662739222803]
  · decide
  · simp [certP2, certP5, certP7, certP6301, certP1736188982662739222803]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1371 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1371*q^2) := by
  apply repeatCertificate 1371 1 1371 482254 912 111051 5 [(2,4), (53,1), (109,1), (12252493993328870224027507361,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP109, certP12252493993328870224027507361]
  · decide +kernel
private theorem certP7673 : Nat.Prime 7673 := by norm_num
private theorem certP477149 : Nat.Prime 477149 := by norm_num
private theorem certP211 : Nat.Prime 211 := by norm_num
private theorem certP1706569 : Nat.Prime 1706569 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 211, 337]
  · decide
  · simp [certP2, certP3, certP211, certP337]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP186149 : Nat.Prime 186149 := by norm_num
private theorem certP30528437 : Nat.Prime 30528437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 41, 186149]
  · decide
  · simp [certP2, certP41, certP186149]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1372 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1372*q^2) := by
  apply repeatCertificate 1372 2 686 241127 588 8099130339328 12 [(7673,1), (477149,1), (1706569,1), (30528437,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP7673, certP477149, certP1706569, certP30528437]
  · decide +kernel
private theorem certP3671 : Nat.Prime 3671 := by norm_num
private theorem certP4091 : Nat.Prime 4091 := by norm_num
private theorem certP839 : Nat.Prime 839 := by norm_num
private theorem certP2302217 : Nat.Prime 2302217 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 7, 7, 839]
  · decide
  · simp [certP2, certP7, certP839]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP493877 : Nat.Prime 493877 := by norm_num
private theorem certP587713631 : Nat.Prime 587713631 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 7, 17, 493877]
  · decide
  · simp [certP2, certP5, certP7, certP17, certP493877]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP451076088928811 : Nat.Prime 451076088928811 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 23, 47, 71, 587713631]
  · decide
  · simp [certP2, certP5, certP23, certP47, certP71, certP587713631]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1444490544630290642892653608152341 : Nat.Prime 1444490544630290642892653608152341 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 11, 421, 3671, 4091, 2302217, 451076088928811]
  · decide
  · simp [certP2, certP5, certP11, certP421, certP3671, certP4091, certP2302217, certP451076088928811]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1373 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1373*q^2) := by
  apply repeatCertificate 1373 1 1373 482254 1372 1373 1 [(2,4), (13,1), (1444490544630290642892653608152341,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP1444490544630290642892653608152341]
  · decide +kernel
private theorem certP1201 : Nat.Prime 1201 := by norm_num
private theorem certP65777 : Nat.Prime 65777 := by norm_num
private theorem certP421499017 : Nat.Prime 421499017 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 89, 65777]
  · decide
  · simp [certP2, certP3, certP89, certP65777]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP32033925293 : Nat.Prime 32033925293 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 19, 421499017]
  · decide
  · simp [certP2, certP19, certP421499017]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP641 : Nat.Prime 641 := by norm_num
private theorem certP12503 : Nat.Prime 12503 := by norm_num
private theorem certP10659182591 : Nat.Prime 10659182591 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 7, 19, 641, 12503]
  · decide
  · simp [certP2, certP5, certP7, certP19, certP641, certP12503]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4221036306037 : Nat.Prime 4221036306037 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 11, 10659182591]
  · decide
  · simp [certP2, certP3, certP11, certP10659182591]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP118189016569037 : Nat.Prime 118189016569037 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 4221036306037]
  · decide
  · simp [certP2, certP7, certP4221036306037]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1374 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1374*q^2) := by
  apply repeatCertificate 1374 2 687 241127 456 55647 5 [(2,4), (5,1), (53,1), (1201,1), (32033925293,1), (118189016569037,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP53, certP1201, certP32033925293, certP118189016569037]
  · decide +kernel
private theorem certP30666197 : Nat.Prime 30666197 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 41, 89, 191]
  · decide
  · simp [certP2, certP11, certP41, certP89, certP191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP28643 : Nat.Prime 28643 := by norm_num
private theorem certP159827481713 : Nat.Prime 159827481713 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 23, 59, 257, 28643]
  · decide
  · simp [certP2, certP23, certP59, certP257, certP28643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5753789341669 : Nat.Prime 5753789341669 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 159827481713]
  · decide
  · simp [certP2, certP3, certP159827481713]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1375 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1375*q^2) := by
  apply repeatCertificate 1375 1 1375 482254 1000 8392333984375 6 [(2,4), (17,1), (401,1), (30666197,1), (5753789341669,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP401, certP30666197, certP5753789341669]
  · decide +kernel
private theorem certP223463 : Nat.Prime 223463 := by norm_num
private theorem certP2681557 : Nat.Prime 2681557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 223463]
  · decide
  · simp [certP2, certP3, certP223463]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10726229 : Nat.Prime 10726229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2681557]
  · decide
  · simp [certP2, certP2681557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23087 : Nat.Prime 23087 := by norm_num
private theorem certP1131909437 : Nat.Prime 1131909437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 17, 103, 23087]
  · decide
  · simp [certP2, certP7, certP17, certP103, certP23087]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP861977 : Nat.Prime 861977 := by norm_num
private theorem certP56787044761 : Nat.Prime 56787044761 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 3, 3, 5, 61, 861977]
  · decide
  · simp [certP2, certP3, certP5, certP61, certP861977]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1376 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1376*q^2) := by
  apply repeatCertificate 1376 2 688 241127 672 2885681152 7 [(10726229,1), (1131909437,1), (56787044761,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP10726229, certP1131909437, certP56787044761]
  · decide +kernel
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP2557 : Nat.Prime 2557 := by norm_num
private theorem certP6484553 : Nat.Prime 6484553 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 317, 2557]
  · decide
  · simp [certP2, certP317, certP2557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP77814637 : Nat.Prime 77814637 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 6484553]
  · decide
  · simp [certP2, certP3, certP6484553]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15641 : Nat.Prime 15641 := by norm_num
private theorem certP1438973 : Nat.Prime 1438973 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 15641]
  · decide
  · simp [certP2, certP23, certP15641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP1498379 : Nat.Prime 1498379 := by
  apply prime_of_lucas_residues _ 6 [2, 7, 19, 43, 131]
  · decide
  · simp [certP2, certP7, certP19, certP43, certP131]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4156503347 : Nat.Prime 4156503347 := by
  apply prime_of_lucas_residues _ 2 [2, 19, 73, 1498379]
  · decide
  · simp [certP2, certP19, certP73, certP1498379]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7057742683207 : Nat.Prime 7057742683207 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 283, 4156503347]
  · decide
  · simp [certP2, certP3, certP283, certP4156503347]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP121870813944989116933 : Nat.Prime 121870813944989116933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1438973, 7057742683207]
  · decide
  · simp [certP2, certP3, certP1438973, certP7057742683207]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1377 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1377*q^2) := by
  apply repeatCertificate 1377 1 1377 482254 864 731794257 4 [(2,4), (77814637,1), (121870813944989116933,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP77814637, certP121870813944989116933]
  · decide +kernel
private theorem certP410717 : Nat.Prime 410717 := by norm_num
private theorem certP312241 : Nat.Prime 312241 := by norm_num
private theorem certP1217 : Nat.Prime 1217 := by norm_num
private theorem certP23929 : Nat.Prime 23929 := by norm_num
private theorem certP58243187 : Nat.Prime 58243187 := by
  apply prime_of_lucas_residues _ 2 [2, 1217, 23929]
  · decide
  · simp [certP2, certP1217, certP23929]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7804587059 : Nat.Prime 7804587059 := by
  apply prime_of_lucas_residues _ 2 [2, 67, 58243187]
  · decide
  · simp [certP2, certP67, certP58243187]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP121845603394460951 : Nat.Prime 121845603394460951 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 5, 312241, 7804587059]
  · decide
  · simp [certP2, certP5, certP312241, certP7804587059]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3167985688255984727 : Nat.Prime 3167985688255984727 := by
  apply prime_of_lucas_residues _ 5 [2, 13, 121845603394460951]
  · decide
  · simp [certP2, certP13, certP121845603394460951]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5204582311693733116477037 : Nat.Prime 5204582311693733116477037 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 410717, 3167985688255984727]
  · decide
  · simp [certP2, certP410717, certP3167985688255984727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1378 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1378*q^2) := by
  apply repeatCertificate 1378 2 689 241127 624 19678529 5 [(2,4), (1061,1), (5204582311693733116477037,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1061, certP5204582311693733116477037]
  · decide +kernel
private theorem certP1613057 : Nat.Prime 1613057 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 6301]
  · decide
  · simp [certP2, certP6301]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2393 : Nat.Prime 2393 := by norm_num
private theorem certP27596077 : Nat.Prime 27596077 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 31, 31, 2393]
  · decide
  · simp [certP2, certP3, certP31, certP2393]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP461 : Nat.Prime 461 := by norm_num
private theorem certP1303 : Nat.Prime 1303 := by norm_num
private theorem certP1523 : Nat.Prime 1523 := by norm_num
private theorem certP72959 : Nat.Prime 72959 := by norm_num
private theorem certP533966614467449 : Nat.Prime 533966614467449 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 461, 1303, 1523, 72959]
  · decide
  · simp [certP2, certP461, certP1303, certP1523, certP72959]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1379 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1379*q^2) := by
  apply repeatCertificate 1379 1 1379 482254 1176 3310979 5 [(2,4), (5,1), (41,1), (1613057,1), (27596077,1), (533966614467449,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP41, certP1613057, certP27596077, certP533966614467449]
  · decide +kernel
private theorem certP151237 : Nat.Prime 151237 := by norm_num
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP199 : Nat.Prime 199 := by norm_num
private theorem certP398568743 : Nat.Prime 398568743 := by
  apply prime_of_lucas_residues _ 5 [2, 11, 13, 47, 149, 199]
  · decide
  · simp [certP2, certP11, certP13, certP47, certP149, certP199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP797137487 : Nat.Prime 797137487 := by
  apply prime_of_lucas_residues _ 5 [2, 398568743]
  · decide
  · simp [certP2, certP398568743]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53719 : Nat.Prime 53719 := by norm_num
private theorem certP48677 : Nat.Prime 48677 := by norm_num
private theorem certP78369971 : Nat.Prime 78369971 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 7, 23, 48677]
  · decide
  · simp [certP2, certP5, certP7, certP23, certP48677]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2416258168263532331685361 : Nat.Prime 2416258168263532331685361 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 3, 3, 5, 797137487, 53719, 78369971]
  · decide
  · simp [certP2, certP3, certP5, certP797137487, certP53719, certP78369971]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1380 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1380*q^2) := by
  apply repeatCertificate 1380 2 690 241127 352 176640 9 [(13,1), (151237,1), (2416258168263532331685361,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP151237, certP2416258168263532331685361]
  · decide +kernel
private theorem certP929 : Nat.Prime 929 := by norm_num
private theorem certP152897 : Nat.Prime 152897 := by norm_num
private theorem certP263 : Nat.Prime 263 := by norm_num
private theorem certP110459 : Nat.Prime 110459 := by norm_num
private theorem certP1325509 : Nat.Prime 1325509 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 110459]
  · decide
  · simp [certP2, certP3, certP110459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19522096553 : Nat.Prime 19522096553 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 263, 1325509]
  · decide
  · simp [certP2, certP7, certP263, certP1325509]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1177775815792724989 : Nat.Prime 1177775815792724989 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 19, 103, 367, 19522096553]
  · decide
  · simp [certP2, certP3, certP7, certP19, certP103, certP367, certP19522096553]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP135315869518861545736598737 : Nat.Prime 135315869518861545736598737 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 19, 263, 479, 1177775815792724989]
  · decide
  · simp [certP2, certP3, certP19, certP263, certP479, certP1177775815792724989]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1381 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1381*q^2) := by
  apply repeatCertificate 1381 1 1381 482254 1380 1381 1 [(2,4), (929,1), (152897,1), (135315869518861545736598737,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP929, certP152897, certP135315869518861545736598737]
  · decide +kernel
private theorem certP6833 : Nat.Prime 6833 := by norm_num
private theorem certP35832253 : Nat.Prime 35832253 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 19, 23, 6833]
  · decide
  · simp [certP2, certP3, certP19, certP23, certP6833]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10427 : Nat.Prime 10427 := by norm_num
private theorem certP430676809 : Nat.Prime 430676809 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 1721, 10427]
  · decide
  · simp [certP2, certP3, certP1721, certP10427]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP351773 : Nat.Prime 351773 := by norm_num
private theorem certP213174439 : Nat.Prime 213174439 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 101, 351773]
  · decide
  · simp [certP2, certP3, certP101, certP351773]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2446816210843 : Nat.Prime 2446816210843 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 1913, 213174439]
  · decide
  · simp [certP2, certP3, certP1913, certP213174439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5361668245291461630653857 : Nat.Prime 5361668245291461630653857 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 53, 430676809, 2446816210843]
  · decide
  · simp [certP2, certP3, certP53, certP430676809, certP2446816210843]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1382 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1382*q^2) := by
  apply repeatCertificate 1382 2 691 241127 690 691 1 [(2,4), (35832253,1), (5361668245291461630653857,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP35832253, certP5361668245291461630653857]
  · decide +kernel
private theorem certP653 : Nat.Prime 653 := by norm_num
private theorem certP677 : Nat.Prime 677 := by norm_num
private theorem certP183761 : Nat.Prime 183761 := by norm_num
private theorem certP29077 : Nat.Prime 29077 := by norm_num
private theorem certP242296431149 : Nat.Prime 242296431149 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 31, 59, 67, 29077]
  · decide
  · simp [certP2, certP17, certP31, certP59, certP67, certP29077]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP601 : Nat.Prime 601 := by norm_num
private theorem certP329317 : Nat.Prime 329317 := by norm_num
private theorem certP301629343909 : Nat.Prime 301629343909 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 127, 601, 329317]
  · decide
  · simp [certP2, certP3, certP127, certP601, certP329317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1383 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1383*q^2) := by
  apply repeatCertificate 1383 1 1383 482254 920 1383 1 [(2,4), (653,1), (677,1), (183761,1), (242296431149,1), (301629343909,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP653, certP677, certP183761, certP242296431149, certP301629343909]
  · decide +kernel
private theorem certP5843 : Nat.Prime 5843 := by norm_num
private theorem certP8413921 : Nat.Prime 8413921 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 3, 5, 5843]
  · decide
  · simp [certP2, certP3, certP5, certP5843]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP134622737 : Nat.Prime 134622737 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 8413921]
  · decide
  · simp [certP2, certP8413921]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP521 : Nat.Prime 521 := by norm_num
private theorem certP11261 : Nat.Prime 11261 := by norm_num
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP4373 : Nat.Prime 4373 := by norm_num
private theorem certP1451837 : Nat.Prime 1451837 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 83, 4373]
  · decide
  · simp [certP2, certP83, certP4373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP760762589 : Nat.Prime 760762589 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 131, 1451837]
  · decide
  · simp [certP2, certP131, certP1451837]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP214242223448342833 : Nat.Prime 214242223448342833 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 521, 11261, 760762589]
  · decide
  · simp [certP2, certP3, certP521, certP11261, certP760762589]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1384 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1384*q^2) := by
  apply repeatCertificate 1384 2 692 241127 688 2834432 7 [(5,1), (5189,1), (134622737,1), (214242223448342833,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP5189, certP134622737, certP214242223448342833]
  · decide +kernel
private theorem certP11597 : Nat.Prime 11597 := by norm_num
private theorem certP55579 : Nat.Prime 55579 := by norm_num
private theorem certP7225271 : Nat.Prime 7225271 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 13, 55579]
  · decide
  · simp [certP2, certP5, certP13, certP55579]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP467 : Nat.Prime 467 := by norm_num
private theorem certP879713 : Nat.Prime 879713 := by norm_num
private theorem certP708674799975001 : Nat.Prime 708674799975001 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 5, 5, 5, 5, 5, 23, 467, 879713]
  · decide
  · simp [certP2, certP3, certP5, certP23, certP467, certP879713]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33425758913945465339369089 : Nat.Prime 33425758913945465339369089 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 2, 3, 17, 7225271, 708674799975001]
  · decide
  · simp [certP2, certP3, certP17, certP7225271, certP708674799975001]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9768490858350644150824715793351601 : Nat.Prime 9768490858350644150824715793351601 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 3, 5, 5, 7, 11597, 33425758913945465339369089]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP11597, certP33425758913945465339369089]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1385 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1385*q^2) := by
  apply repeatCertificate 1385 1 1385 482254 1104 1385 1 [(2,4), (9768490858350644150824715793351601,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP9768490858350644150824715793351601]
  · decide +kernel
private theorem certP1433 : Nat.Prime 1433 := by norm_num
private theorem certP1031761 : Nat.Prime 1031761 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 3, 3, 5, 1433]
  · decide
  · simp [certP2, certP3, certP5, certP1433]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1657 : Nat.Prime 1657 := by norm_num
private theorem certP249647 : Nat.Prime 249647 := by norm_num
private theorem certP2239 : Nat.Prime 2239 := by norm_num
private theorem certP2920977011 : Nat.Prime 2920977011 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 7, 2239, 18637]
  · decide
  · simp [certP2, certP5, certP7, certP2239, certP18637]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4833224744049995477 : Nat.Prime 4833224744049995477 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1657, 249647, 2920977011]
  · decide
  · simp [certP2, certP1657, certP249647, certP2920977011]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11968158708349841720027992801 : Nat.Prime 11968158708349841720027992801 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 2, 2, 3, 5, 5, 1031761, 4833224744049995477]
  · decide
  · simp [certP2, certP3, certP5, certP1031761, certP4833224744049995477]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1386 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1386*q^2) := by
  apply repeatCertificate 1386 2 693 241127 360 4546773 5 [(2,4), (11968158708349841720027992801,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP11968158708349841720027992801]
  · decide +kernel
private theorem certP768457 : Nat.Prime 768457 := by norm_num
private theorem certP3803 : Nat.Prime 3803 := by norm_num
private theorem certP349819 : Nat.Prime 349819 := by norm_num
private theorem certP88154389 : Nat.Prime 88154389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 7, 349819]
  · decide
  · simp [certP2, certP3, certP7, certP349819]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1249 : Nat.Prime 1249 := by norm_num
private theorem certP14281 : Nat.Prime 14281 := by norm_num
private theorem certP46802422959101 : Nat.Prime 46802422959101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 19, 1249, 1381, 14281]
  · decide
  · simp [certP2, certP5, certP19, certP1249, certP1381, certP14281]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8251677999358241288579 : Nat.Prime 8251677999358241288579 := by
  apply prime_of_lucas_residues _ 2 [2, 88154389, 46802422959101]
  · decide
  · simp [certP2, certP88154389, certP46802422959101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP502098102904950265927454993 : Nat.Prime 502098102904950265927454993 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 3803, 8251677999358241288579]
  · decide
  · simp [certP2, certP3803, certP8251677999358241288579]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1387 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1387*q^2) := by
  apply repeatCertificate 1387 1 1387 482254 1296 1387 1 [(2,4), (41,1), (768457,1), (502098102904950265927454993,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP768457, certP502098102904950265927454993]
  · decide +kernel
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP331 : Nat.Prime 331 := by norm_num
private theorem certP9391 : Nat.Prime 9391 := by norm_num
private theorem certP98154733 : Nat.Prime 98154733 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 13, 67, 9391]
  · decide
  · simp [certP2, certP3, certP13, certP67, certP9391]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8244997573 : Nat.Prime 8244997573 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 7, 98154733]
  · decide
  · simp [certP2, certP3, certP7, certP98154733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP98247391079869 : Nat.Prime 98247391079869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 331, 8244997573]
  · decide
  · simp [certP2, certP3, certP331, certP8244997573]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP239 : Nat.Prime 239 := by norm_num
private theorem certP840289 : Nat.Prime 840289 := by norm_num
private theorem certP401658143 : Nat.Prime 401658143 := by
  apply prime_of_lucas_residues _ 5 [2, 239, 840289]
  · decide
  · simp [certP2, certP239, certP840289]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP113135852455097 : Nat.Prime 113135852455097 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 137, 257, 401658143]
  · decide
  · simp [certP2, certP137, certP257, certP401658143]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1388 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1388*q^2) := by
  apply repeatCertificate 1388 2 694 241127 692 1421312 12 [(137,1), (98247391079869,1), (113135852455097,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP137, certP98247391079869, certP113135852455097]
  · decide +kernel
private theorem certP139709 : Nat.Prime 139709 := by norm_num
private theorem certP128532281 : Nat.Prime 128532281 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 23, 139709]
  · decide
  · simp [certP2, certP5, certP23, certP139709]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP757 : Nat.Prime 757 := by norm_num
private theorem certP35267 : Nat.Prime 35267 := by norm_num
private theorem certP8649866557 : Nat.Prime 8649866557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 757, 35267]
  · decide
  · simp [certP2, certP3, certP757, certP35267]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1753 : Nat.Prime 1753 := by norm_num
private theorem certP2633 : Nat.Prime 2633 := by norm_num
private theorem certP4877 : Nat.Prime 4877 := by norm_num
private theorem certP90042080693 : Nat.Prime 90042080693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1753, 2633, 4877]
  · decide
  · simp [certP2, certP1753, certP2633, certP4877]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1389 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1389*q^2) := by
  apply repeatCertificate 1389 1 1389 482254 924 112509 5 [(2,4), (5,1), (149,1), (128532281,1), (8649866557,1), (90042080693,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP149, certP128532281, certP8649866557, certP90042080693]
  · decide +kernel
private theorem certP119869 : Nat.Prime 119869 := by norm_num
private theorem certP2637119 : Nat.Prime 2637119 := by
  apply prime_of_lucas_residues _ 7 [2, 11, 119869]
  · decide
  · simp [certP2, certP11, certP119869]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4797974308601 : Nat.Prime 4797974308601 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 11, 827, 2637119]
  · decide
  · simp [certP2, certP5, certP11, certP827, certP2637119]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1511 : Nat.Prime 1511 := by norm_num
private theorem certP1499977 : Nat.Prime 1499977 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 83, 251]
  · decide
  · simp [certP2, certP3, certP83, certP251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP176784289267 : Nat.Prime 176784289267 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 13, 1511, 1499977]
  · decide
  · simp [certP2, certP3, certP13, certP1511, certP1499977]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1060705735603 : Nat.Prime 1060705735603 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 176784289267]
  · decide
  · simp [certP2, certP3, certP176784289267]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP48792463837739 : Nat.Prime 48792463837739 := by
  apply prime_of_lucas_residues _ 2 [2, 23, 1060705735603]
  · decide
  · simp [certP2, certP23, certP1060705735603]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12100531031759273 : Nat.Prime 12100531031759273 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 31, 48792463837739]
  · decide
  · simp [certP2, certP31, certP48792463837739]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1390 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1390*q^2) := by
  apply repeatCertificate 1390 2 695 241127 552 695 1 [(2,4), (37,1), (61,1), (4797974308601,1), (12100531031759273,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP61, certP4797974308601, certP12100531031759273]
  · decide +kernel
private theorem certP81817 : Nat.Prime 81817 := by norm_num
private theorem certP8999 : Nat.Prime 8999 := by norm_num
private theorem certP8711033 : Nat.Prime 8711033 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 11, 8999]
  · decide
  · simp [certP2, certP11, certP8999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2351978911 : Nat.Prime 2351978911 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 5, 8711033]
  · decide
  · simp [certP2, certP3, certP5, certP8711033]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37631662577 : Nat.Prime 37631662577 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2351978911]
  · decide
  · simp [certP2, certP2351978911]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5087 : Nat.Prime 5087 := by norm_num
private theorem certP155381 : Nat.Prime 155381 := by norm_num
private theorem certP1712056536403 : Nat.Prime 1712056536403 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 19, 19, 5087, 155381]
  · decide
  · simp [certP2, certP3, certP19, certP5087, certP155381]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP55643500155750285826083352673813 : Nat.Prime 55643500155750285826083352673813 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 13, 29, 81817, 37631662577, 1712056536403]
  · decide
  · simp [certP2, certP7, certP13, certP29, certP81817, certP37631662577, certP1712056536403]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1391 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1391*q^2) := by
  apply repeatCertificate 1391 1 1391 482254 1272 1391 1 [(2,4), (269,1), (55643500155750285826083352673813,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP269, certP55643500155750285826083352673813]
  · decide +kernel
private theorem certP313 : Nat.Prime 313 := by norm_num
private theorem certP2713 : Nat.Prime 2713 := by norm_num
private theorem certP18817369 : Nat.Prime 18817369 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 17, 17, 2713]
  · decide
  · simp [certP2, certP3, certP17, certP2713]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3719 : Nat.Prime 3719 := by norm_num
private theorem certP6689 : Nat.Prime 6689 := by norm_num
private theorem certP435453901 : Nat.Prime 435453901 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 5, 7, 31, 6689]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP31, certP6689]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP36353482241920913 : Nat.Prime 36353482241920913 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 23, 61, 3719, 435453901]
  · decide
  · simp [certP2, certP23, certP61, certP3719, certP435453901]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1392 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1392*q^2) := by
  apply repeatCertificate 1392 2 696 241127 448 45613056 7 [(113,1), (313,1), (18817369,1), (36353482241920913,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP113, certP313, certP18817369, certP36353482241920913]
  · decide +kernel
private theorem certP23669 : Nat.Prime 23669 := by norm_num
private theorem certP547 : Nat.Prime 547 := by norm_num
private theorem certP134155033 : Nat.Prime 134155033 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 11, 547, 929]
  · decide
  · simp [certP2, certP3, certP11, certP547, certP929]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP204979 : Nat.Prime 204979 := by norm_num
private theorem certP2459749 : Nat.Prime 2459749 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 204979]
  · decide
  · simp [certP2, certP3, certP204979]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8543 : Nat.Prime 8543 := by norm_num
private theorem certP5740897 : Nat.Prime 5740897 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 7, 8543]
  · decide
  · simp [certP2, certP3, certP7, certP8543]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1751024541201773 : Nat.Prime 1751024541201773 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 31, 2459749, 5740897]
  · decide
  · simp [certP2, certP31, certP2459749, certP5740897]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37990228445913667009 : Nat.Prime 37990228445913667009 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 2, 3, 113, 1751024541201773]
  · decide
  · simp [certP2, certP3, certP113, certP1751024541201773]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1393 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1393*q^2) := by
  apply repeatCertificate 1393 1 1393 482254 1188 1393 1 [(2,4), (101,1), (23669,1), (134155033,1), (37990228445913667009,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP101, certP23669, certP134155033, certP37990228445913667009]
  · decide +kernel
private theorem certP227 : Nat.Prime 227 := by norm_num
private theorem certP53028109 : Nat.Prime 53028109 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 7, 103, 227]
  · decide
  · simp [certP2, certP3, certP7, certP103, certP227]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13903 : Nat.Prime 13903 := by norm_num
private theorem certP7591039 : Nat.Prime 7591039 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 7, 13, 13903]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP13903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2251 : Nat.Prime 2251 := by norm_num
private theorem certP409 : Nat.Prime 409 := by norm_num
private theorem certP2459 : Nat.Prime 2459 := by norm_num
private theorem certP96550177 : Nat.Prime 96550177 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 409, 2459]
  · decide
  · simp [certP2, certP3, certP409, certP2459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6520033452811 : Nat.Prime 6520033452811 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 2251, 96550177]
  · decide
  · simp [certP2, certP3, certP5, certP2251, certP96550177]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP86317236418458123336977 : Nat.Prime 86317236418458123336977 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 109, 7591039, 6520033452811]
  · decide
  · simp [certP2, certP109, certP7591039, certP6520033452811]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1394 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1394*q^2) := by
  apply repeatCertificate 1394 2 697 241127 640 697 1 [(2,4), (37,1), (53028109,1), (86317236418458123336977,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP53028109, certP86317236418458123336977]
  · decide +kernel
private theorem certP2957 : Nat.Prime 2957 := by norm_num
private theorem certP3137 : Nat.Prime 3137 := by norm_num
private theorem certP848201 : Nat.Prime 848201 := by norm_num
private theorem certP16964021 : Nat.Prime 16964021 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 848201]
  · decide
  · simp [certP2, certP5, certP848201]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP213557 : Nat.Prime 213557 := by norm_num
private theorem certP142996912973 : Nat.Prime 142996912973 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 43, 229, 213557]
  · decide
  · simp [certP2, certP17, certP43, certP229, certP213557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1395 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1395*q^2) := by
  apply repeatCertificate 1395 1 1395 482254 720 5720371875 5 [(2,4), (37,1), (2957,1), (3137,1), (16964021,1), (142996912973,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP2957, certP3137, certP16964021, certP142996912973]
  · decide +kernel
private theorem certP5791 : Nat.Prime 5791 := by norm_num
private theorem certP9883 : Nat.Prime 9883 := by norm_num
private theorem certP2976087557 : Nat.Prime 2976087557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 5791, 9883]
  · decide
  · simp [certP2, certP13, certP5791, certP9883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP863 : Nat.Prime 863 := by norm_num
private theorem certP6793 : Nat.Prime 6793 := by norm_num
private theorem certP316567 : Nat.Prime 316567 := by norm_num
private theorem certP3165671 : Nat.Prime 3165671 := by
  apply prime_of_lucas_residues _ 13 [2, 5, 316567]
  · decide
  · simp [certP2, certP5, certP316567]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13213509513056969 : Nat.Prime 13213509513056969 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 89, 863, 6793, 3165671]
  · decide
  · simp [certP2, certP89, certP863, certP6793, certP3165671]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1396 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1396*q^2) := by
  apply repeatCertificate 1396 2 698 241127 696 178688 9 [(5,1), (13,1), (4877,1), (2976087557,1), (13213509513056969,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP13, certP4877, certP2976087557, certP13213509513056969]
  · decide +kernel
private theorem certP1607 : Nat.Prime 1607 := by norm_num
private theorem certP4001 : Nat.Prime 4001 := by norm_num
private theorem certP12799 : Nat.Prime 12799 := by norm_num
private theorem certP283421057 : Nat.Prime 283421057 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 173, 12799]
  · decide
  · simp [certP2, certP173, certP12799]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33413 : Nat.Prime 33413 := by norm_num
private theorem certP11895029 : Nat.Prime 11895029 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 89, 33413]
  · decide
  · simp [certP2, certP89, certP33413]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP76373468535679943063 : Nat.Prime 76373468535679943063 := by
  apply prime_of_lucas_residues _ 5 [2, 47, 241, 283421057, 11895029]
  · decide
  · simp [certP2, certP47, certP241, certP283421057, certP11895029]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP356012256235683445966163024725001 : Nat.Prime 356012256235683445966163024725001 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 5, 5, 5, 29, 1607, 4001, 76373468535679943063]
  · decide
  · simp [certP2, certP5, certP29, certP1607, certP4001, certP76373468535679943063]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1397 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1397*q^2) := by
  apply repeatCertificate 1397 1 1397 482254 1260 1397 1 [(2,4), (41,1), (356012256235683445966163024725001,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP356012256235683445966163024725001]
  · decide +kernel
private theorem certP214129 : Nat.Prime 214129 := by norm_num
private theorem certP365231 : Nat.Prime 365231 := by norm_num
private theorem certP5630871513529 : Nat.Prime 5630871513529 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 3, 214129, 365231]
  · decide
  · simp [certP2, certP3, certP214129, certP365231]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3779 : Nat.Prime 3779 := by norm_num
private theorem certP501577 : Nat.Prime 501577 := by norm_num
private theorem certP24023 : Nat.Prime 24023 := by norm_num
private theorem certP1441381 : Nat.Prime 1441381 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 24023]
  · decide
  · simp [certP2, certP3, certP5, certP24023]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP136603964253301151 : Nat.Prime 136603964253301151 := by
  apply prime_of_lucas_residues _ 19 [2, 5, 5, 3779, 501577, 1441381]
  · decide
  · simp [certP2, certP5, certP3779, certP501577, certP1441381]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1092831714026409209 : Nat.Prime 1092831714026409209 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 136603964253301151]
  · decide
  · simp [certP2, certP136603964253301151]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1398 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1398*q^2) := by
  apply repeatCertificate 1398 2 699 241127 464 699 1 [(2,4), (17,1), (5630871513529,1), (1092831714026409209,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP5630871513529, certP1092831714026409209]
  · decide +kernel
private theorem certP32441 : Nat.Prime 32441 := by norm_num
private theorem certP17509 : Nat.Prime 17509 := by norm_num
private theorem certP1470757 : Nat.Prime 1470757 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 7, 17509]
  · decide
  · simp [certP2, certP3, certP7, certP17509]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP600068857 : Nat.Prime 600068857 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 17, 1470757]
  · decide
  · simp [certP2, certP3, certP17, certP1470757]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1861 : Nat.Prime 1861 := by norm_num
private theorem certP17183 : Nat.Prime 17183 := by norm_num
private theorem certP1790743529 : Nat.Prime 1790743529 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 1861, 17183]
  · decide
  · simp [certP2, certP7, certP1861, certP17183]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13688443535677 : Nat.Prime 13688443535677 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 7, 13, 1790743529]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP1790743529]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP311440242915406782418699326217241 : Nat.Prime 311440242915406782418699326217241 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 61, 479, 32441, 600068857, 13688443535677]
  · decide
  · simp [certP2, certP5, certP61, certP479, certP32441, certP600068857, certP13688443535677]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1399 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1399*q^2) := by
  apply repeatCertificate 1399 1 1399 482254 1398 1399 1 [(2,4), (5,1), (13,1), (311440242915406782418699326217241,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP311440242915406782418699326217241]
  · decide +kernel
private theorem certP80369 : Nat.Prime 80369 := by norm_num
private theorem certP433 : Nat.Prime 433 := by norm_num
private theorem certP2447 : Nat.Prime 2447 := by norm_num
private theorem certP114847 : Nat.Prime 114847 := by norm_num
private theorem certP15217807477351 : Nat.Prime 15217807477351 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 5, 5, 19, 19, 2447, 114847]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP2447, certP114847]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP869789004175473757 : Nat.Prime 869789004175473757 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 11, 433, 15217807477351]
  · decide
  · simp [certP2, certP3, certP11, certP433, certP15217807477351]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1400 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1400*q^2) := by
  apply repeatCertificate 1400 2 700 241127 480 1792000000 7 [(97,1), (101,1), (80369,1), (869789004175473757,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP97, certP101, certP80369, certP869789004175473757]
  · decide +kernel
private theorem certP281 : Nat.Prime 281 := by norm_num
private theorem certP36781 : Nat.Prime 36781 := by norm_num
private theorem certP275269 : Nat.Prime 275269 := by norm_num
private theorem certP3303229 : Nat.Prime 3303229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 275269]
  · decide
  · simp [certP2, certP3, certP275269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13212917 : Nat.Prime 13212917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3303229]
  · decide
  · simp [certP2, certP3303229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP240599 : Nat.Prime 240599 := by norm_num
private theorem certP625861 : Nat.Prime 625861 := by norm_num
private theorem certP26879478229 : Nat.Prime 26879478229 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 1193, 625861]
  · decide
  · simp [certP2, certP3, certP1193, certP625861]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP45787603123527730681 : Nat.Prime 45787603123527730681 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 59, 240599, 26879478229]
  · decide
  · simp [certP2, certP3, certP5, certP59, certP240599, certP26879478229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1401 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1401*q^2) := by
  apply repeatCertificate 1401 1 1401 482254 932 1401 1 [(2,4), (281,1), (36781,1), (13212917,1), (45787603123527730681,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP281, certP36781, certP13212917, certP45787603123527730681]
  · decide +kernel
private theorem certP1601 : Nat.Prime 1601 := by norm_num
private theorem certP3449 : Nat.Prime 3449 := by norm_num
private theorem certP16565547001 : Nat.Prime 16565547001 := by
  apply prime_of_lucas_residues _ 35 [2, 2, 2, 3, 5, 5, 5, 1601, 3449]
  · decide
  · simp [certP2, certP3, certP5, certP1601, certP3449]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1889 : Nat.Prime 1889 := by norm_num
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP4404133 : Nat.Prime 4404133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 3, 23, 197]
  · decide
  · simp [certP2, certP3, certP23, certP197]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15569 : Nat.Prime 15569 := by norm_num
private theorem certP1538092649 : Nat.Prime 1538092649 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 53, 233, 15569]
  · decide
  · simp [certP2, certP53, certP233, certP15569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP51184076461068403253 : Nat.Prime 51184076461068403253 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1889, 4404133, 1538092649]
  · decide
  · simp [certP2, certP1889, certP4404133, certP1538092649]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP307104458766410419519 : Nat.Prime 307104458766410419519 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 51184076461068403253]
  · decide
  · simp [certP2, certP3, certP51184076461068403253]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12284178350656416780761 : Nat.Prime 12284178350656416780761 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 307104458766410419519]
  · decide
  · simp [certP2, certP5, certP307104458766410419519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1402 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1402*q^2) := by
  apply repeatCertificate 1402 2 701 241127 700 701 1 [(2,4), (16565547001,1), (12284178350656416780761,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP16565547001, certP12284178350656416780761]
  · decide +kernel
private theorem certP53681 : Nat.Prime 53681 := by norm_num
private theorem certP68232721 : Nat.Prime 68232721 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 5, 23, 47, 263]
  · decide
  · simp [certP2, certP3, certP5, certP23, certP47, certP263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9951701 : Nat.Prime 9951701 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 5, 11, 83, 109]
  · decide
  · simp [certP2, certP5, certP11, certP83, certP109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8080781213 : Nat.Prime 8080781213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 29, 9951701]
  · decide
  · simp [certP2, certP7, certP29, certP9951701]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP691721 : Nat.Prime 691721 := by norm_num
private theorem certP711089189 : Nat.Prime 711089189 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 257, 691721]
  · decide
  · simp [certP2, certP257, certP691721]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP571715707957 : Nat.Prime 571715707957 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 67, 711089189]
  · decide
  · simp [certP2, certP3, certP67, certP711089189]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1403 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1403*q^2) := by
  apply repeatCertificate 1403 1 1403 482254 1320 1403 1 [(2,4), (53681,1), (68232721,1), (8080781213,1), (571715707957,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53681, certP68232721, certP8080781213, certP571715707957]
  · decide +kernel
private theorem certP138893 : Nat.Prime 138893 := by norm_num
private theorem certP293 : Nat.Prime 293 := by norm_num
private theorem certP482243 : Nat.Prime 482243 := by norm_num
private theorem certP80473 : Nat.Prime 80473 := by norm_num
private theorem certP16899331 : Nat.Prime 16899331 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 7, 80473]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP80473]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP97795008953197 : Nat.Prime 97795008953197 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 482243, 16899331]
  · decide
  · simp [certP2, certP3, certP482243, certP16899331]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16504668071013151297 : Nat.Prime 16504668071013151297 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 3, 3, 293, 97795008953197]
  · decide
  · simp [certP2, certP3, certP293, certP97795008953197]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1404 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1404*q^2) := by
  apply repeatCertificate 1404 2 702 241127 432 95506324992 9 [(5,1), (138893,1), (16504668071013151297,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP138893, certP16504668071013151297]
  · decide +kernel
private theorem certP1097 : Nat.Prime 1097 := by norm_num
private theorem certP131941 : Nat.Prime 131941 := by norm_num
private theorem certP1583293 : Nat.Prime 1583293 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 131941]
  · decide
  · simp [certP2, certP3, certP131941]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1773288161 : Nat.Prime 1773288161 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 5, 7, 1583293]
  · decide
  · simp [certP2, certP5, certP7, certP1583293]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP349 : Nat.Prime 349 := by norm_num
private theorem certP4021 : Nat.Prime 4021 := by norm_num
private theorem certP14033291 : Nat.Prime 14033291 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 349, 4021]
  · decide
  · simp [certP2, certP5, certP349, certP4021]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28066583 : Nat.Prime 28066583 := by
  apply prime_of_lucas_residues _ 5 [2, 14033291]
  · decide
  · simp [certP2, certP14033291]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP237274892683 : Nat.Prime 237274892683 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 1409, 28066583]
  · decide
  · simp [certP2, certP3, certP1409, certP28066583]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5538841963592981283376933 : Nat.Prime 5538841963592981283376933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1097, 1773288161, 237274892683]
  · decide
  · simp [certP2, certP3, certP1097, certP1773288161, certP237274892683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1405 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1405*q^2) := by
  apply repeatCertificate 1405 1 1405 482254 1120 878125 5 [(2,4), (101,2), (293,1), (5538841963592981283376933,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP101, certP293, certP5538841963592981283376933]
  · decide +kernel
private theorem certP941 : Nat.Prime 941 := by norm_num
private theorem certP58061 : Nat.Prime 58061 := by norm_num
private theorem certP494679721 : Nat.Prime 494679721 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 3, 5, 71, 58061]
  · decide
  · simp [certP2, certP3, certP5, certP71, certP58061]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1141423 : Nat.Prime 1141423 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 281, 677]
  · decide
  · simp [certP2, certP3, certP281, certP677]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP154873 : Nat.Prime 154873 := by norm_num
private theorem certP3407207 : Nat.Prime 3407207 := by
  apply prime_of_lucas_residues _ 5 [2, 11, 154873]
  · decide
  · simp [certP2, certP11, certP154873]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1356068387 : Nat.Prime 1356068387 := by
  apply prime_of_lucas_residues _ 2 [2, 199, 3407207]
  · decide
  · simp [certP2, certP199, certP3407207]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6216156148322719217 : Nat.Prime 6216156148322719217 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 251, 1141423, 1356068387]
  · decide
  · simp [certP2, certP251, certP1141423, certP1356068387]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1406 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1406*q^2) := by
  apply repeatCertificate 1406 2 703 241127 648 703 1 [(2,4), (61,1), (941,1), (494679721,1), (6216156148322719217,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP941, certP494679721, certP6216156148322719217]
  · decide +kernel
private theorem certP114193 : Nat.Prime 114193 := by norm_num
private theorem certP1867 : Nat.Prime 1867 := by norm_num
private theorem certP2237 : Nat.Prime 2237 := by norm_num
private theorem certP31830756193 : Nat.Prime 31830756193 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 3, 3, 43, 383, 2237]
  · decide
  · simp [certP2, certP3, certP43, certP383, certP2237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP381969074317 : Nat.Prime 381969074317 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 31830756193]
  · decide
  · simp [certP2, certP3, certP31830756193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP46891561755098913607 : Nat.Prime 46891561755098913607 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 13, 281, 1867, 381969074317]
  · decide
  · simp [certP2, certP3, certP13, certP281, certP1867, certP381969074317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP460411363911084397098234481 : Nat.Prime 460411363911084397098234481 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 3, 5, 13, 1049, 46891561755098913607]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP1049, certP46891561755098913607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1407 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1407*q^2) := by
  apply repeatCertificate 1407 1 1407 482254 792 113967 5 [(2,4), (114193,1), (460411363911084397098234481,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP114193, certP460411363911084397098234481]
  · decide +kernel
private theorem certP106937 : Nat.Prime 106937 := by norm_num
private theorem certP15612803 : Nat.Prime 15612803 := by
  apply prime_of_lucas_residues _ 2 [2, 73, 106937]
  · decide
  · simp [certP2, certP73, certP106937]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP432721 : Nat.Prime 432721 := by norm_num
private theorem certP31155913 : Nat.Prime 31155913 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 432721]
  · decide
  · simp [certP2, certP3, certP432721]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP972862263908279 : Nat.Prime 972862263908279 := by
  apply prime_of_lucas_residues _ 17 [2, 15612803, 31155913]
  · decide
  · simp [certP2, certP15612803, certP31155913]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP387899641865509002881 : Nat.Prime 387899641865509002881 := by
  apply prime_of_lucas_residues _ 12 [2, 2, 2, 2, 2, 2, 2, 5, 7, 89, 972862263908279]
  · decide
  · simp [certP2, certP5, certP7, certP89, certP972862263908279]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1408 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1408*q^2) := by
  apply repeatCertificate 1408 2 704 241127 640 755914244096 6 [(61,1), (109,1), (387899641865509002881,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP61, certP109, certP387899641865509002881]
  · decide +kernel
theorem range1345_1408 (s : ℕ) (lo : 1345 ≤ s) (hi : s ≤ 1408) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row1345
  · exact row1346
  · exact row1347
  · exact row1348
  · exact row1349
  · exact row1350
  · exact row1351
  · exact row1352
  · exact row1353
  · exact row1354
  · exact row1355
  · exact row1356
  · exact row1357
  · exact row1358
  · exact row1359
  · exact row1360
  · exact row1361
  · exact row1362
  · exact row1363
  · exact row1364
  · exact row1365
  · exact row1366
  · exact row1367
  · exact row1368
  · exact row1369
  · exact row1370
  · exact row1371
  · exact row1372
  · exact row1373
  · exact row1374
  · exact row1375
  · exact row1376
  · exact row1377
  · exact row1378
  · exact row1379
  · exact row1380
  · exact row1381
  · exact row1382
  · exact row1383
  · exact row1384
  · exact row1385
  · exact row1386
  · exact row1387
  · exact row1388
  · exact row1389
  · exact row1390
  · exact row1391
  · exact row1392
  · exact row1393
  · exact row1394
  · exact row1395
  · exact row1396
  · exact row1397
  · exact row1398
  · exact row1399
  · exact row1400
  · exact row1401
  · exact row1402
  · exact row1403
  · exact row1404
  · exact row1405
  · exact row1406
  · exact row1407
  · exact row1408
end TotientCounterexample.RepeatedRange_1345_1408
#print axioms TotientCounterexample.RepeatedRange_1345_1408.range1345_1408
