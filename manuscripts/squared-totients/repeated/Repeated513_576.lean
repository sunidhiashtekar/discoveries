import Repeated
namespace TotientCounterexample.RepeatedRange_513_576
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
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP1913 : Nat.Prime 1913 := by norm_num
private theorem certP1069 : Nat.Prime 1069 := by norm_num
private theorem certP173741 : Nat.Prime 173741 := by norm_num
private theorem certP371458259 : Nat.Prime 371458259 := by
  apply prime_of_lucas_residues _ 2 [2, 1069, 173741]
  · decide
  · simp [certP2, certP1069, certP173741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2971666073 : Nat.Prime 2971666073 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 371458259]
  · decide
  · simp [certP2, certP371458259]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP49921 : Nat.Prime 49921 := by norm_num
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP9323 : Nat.Prime 9323 := by norm_num
private theorem certP3318989 : Nat.Prime 3318989 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 89, 9323]
  · decide
  · simp [certP2, certP89, certP9323]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row513 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (513*q^2) := by
  apply repeatCertificate 513 1 513 482254 324 272629233 5 [(2,4), (197,1), (1913,1), (2971666073,1), (49921,1), (3318989,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP197, certP1913, certP2971666073, certP49921, certP3318989]
  · decide +kernel
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP42989 : Nat.Prime 42989 := by norm_num
private theorem certP763484641 : Nat.Prime 763484641 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 2, 3, 5, 37, 42989]
  · decide
  · simp [certP2, certP3, certP5, certP37, certP42989]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP989959 : Nat.Prime 989959 := by norm_num
private theorem certP1152312277 : Nat.Prime 1152312277 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 97, 989959]
  · decide
  · simp [certP2, certP3, certP97, certP989959]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP1471912261 : Nat.Prime 1471912261 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 5, 7, 13, 13, 89, 233]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP13, certP89, certP233]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row514 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (514*q^2) := by
  apply repeatCertificate 514 2 257 241127 256 257 1 [(2,4), (5,2), (113,1), (763484641,1), (1152312277,1), (1471912261,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP113, certP763484641, certP1152312277, certP1471912261]
  · decide +kernel
private theorem certP1481 : Nat.Prime 1481 := by norm_num
private theorem certP1741 : Nat.Prime 1741 := by norm_num
private theorem certP92189 : Nat.Prime 92189 := by norm_num
private theorem certP449269 : Nat.Prime 449269 := by norm_num
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP139609 : Nat.Prime 139609 := by norm_num
private theorem certP64220141 : Nat.Prime 64220141 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 23, 139609]
  · decide
  · simp [certP2, certP5, certP23, certP139609]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4086327571831 : Nat.Prime 4086327571831 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5, 7, 101, 64220141]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP101, certP64220141]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1716257580169021 : Nat.Prime 1716257580169021 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 7, 4086327571831]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP4086327571831]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row515 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (515*q^2) := by
  apply repeatCertificate 515 1 515 482254 408 515 1 [(2,4), (1481,1), (1741,1), (92189,1), (449269,1), (1716257580169021,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1481, certP1741, certP92189, certP449269, certP1716257580169021]
  · decide +kernel
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP1193 : Nat.Prime 1193 := by norm_num
private theorem certP3674441 : Nat.Prime 3674441 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 7, 11, 1193]
  · decide
  · simp [certP2, certP5, certP7, certP11, certP1193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP1409 : Nat.Prime 1409 := by norm_num
private theorem certP2851817 : Nat.Prime 2851817 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 23, 1409]
  · decide
  · simp [certP2, certP11, certP23, certP1409]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP14969 : Nat.Prime 14969 := by norm_num
private theorem certP3081877597 : Nat.Prime 3081877597 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 7, 19, 43, 14969]
  · decide
  · simp [certP2, certP3, certP7, certP19, certP43, certP14969]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP398526190654495754657 : Nat.Prime 398526190654495754657 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 13, 109, 2851817, 3081877597]
  · decide
  · simp [certP2, certP13, certP109, certP2851817, certP3081877597]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row516 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (516*q^2) := by
  apply repeatCertificate 516 2 258 241127 168 5349888 9 [(3674441,1), (398526190654495754657,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP3674441, certP398526190654495754657]
  · decide +kernel
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP1552669 : Nat.Prime 1552669 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 37, 269]
  · decide
  · simp [certP2, certP3, certP13, certP37, certP269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP224863 : Nat.Prime 224863 := by norm_num
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP1613 : Nat.Prime 1613 := by norm_num
private theorem certP4106699 : Nat.Prime 4106699 := by
  apply prime_of_lucas_residues _ 2 [2, 19, 67, 1613]
  · decide
  · simp [certP2, certP19, certP67, certP1613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8213399 : Nat.Prime 8213399 := by
  apply prime_of_lucas_residues _ 29 [2, 4106699]
  · decide
  · simp [certP2, certP4106699]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30980612492041 : Nat.Prime 30980612492041 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 3, 5, 17, 43, 43, 8213399]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP43, certP8213399]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1616203284297093168857 : Nat.Prime 1616203284297093168857 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 29, 224863, 30980612492041]
  · decide
  · simp [certP2, certP29, certP224863, certP30980612492041]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP109901823332202335482277 : Nat.Prime 109901823332202335482277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 1616203284297093168857]
  · decide
  · simp [certP2, certP17, certP1616203284297093168857]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row517 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (517*q^2) := by
  apply repeatCertificate 517 1 517 482254 460 517 1 [(2,4), (29,1), (53,1), (1552669,1), (109901823332202335482277,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP53, certP1552669, certP109901823332202335482277]
  · decide +kernel
private theorem certP997 : Nat.Prime 997 := by norm_num
private theorem certP739327 : Nat.Prime 739327 := by norm_num
private theorem certP57667507 : Nat.Prime 57667507 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 13, 739327]
  · decide
  · simp [certP2, certP3, certP13, certP739327]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1609846125413 : Nat.Prime 1609846125413 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 997, 57667507]
  · decide
  · simp [certP2, certP7, certP997, certP57667507]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP1619 : Nat.Prime 1619 := by norm_num
private theorem certP70289 : Nat.Prime 70289 := by norm_num
private theorem certP8321076128289013 : Nat.Prime 8321076128289013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 41, 59, 229, 1619, 70289]
  · decide
  · simp [certP2, certP3, certP11, certP41, certP59, certP229, certP1619, certP70289]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP99852913539468157 : Nat.Prime 99852913539468157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 8321076128289013]
  · decide
  · simp [certP2, certP3, certP8321076128289013]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row518 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (518*q^2) := by
  apply repeatCertificate 518 2 259 241127 216 259 1 [(2,4), (17,1), (1609846125413,1), (99852913539468157,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP1609846125413, certP99852913539468157]
  · decide +kernel
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP223 : Nat.Prime 223 := by norm_num
private theorem certP7533833 : Nat.Prime 7533833 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 41, 103, 223]
  · decide
  · simp [certP2, certP41, certP103, certP223]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP144407 : Nat.Prime 144407 := by norm_num
private theorem certP32924797 : Nat.Prime 32924797 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 19, 144407]
  · decide
  · simp [certP2, certP3, certP19, certP144407]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3709 : Nat.Prime 3709 := by norm_num
private theorem certP12809 : Nat.Prime 12809 := by norm_num
private theorem certP7981441609 : Nat.Prime 7981441609 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 7, 3709, 12809]
  · decide
  · simp [certP2, certP3, certP7, certP3709, certP12809]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP36379410853823 : Nat.Prime 36379410853823 := by
  apply prime_of_lucas_residues _ 7 [2, 43, 53, 7981441609]
  · decide
  · simp [certP2, certP43, certP53, certP7981441609]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5529670449781097 : Nat.Prime 5529670449781097 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 19, 36379410853823]
  · decide
  · simp [certP2, certP19, certP36379410853823]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row519 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (519*q^2) := by
  apply repeatCertificate 519 1 519 482254 344 519 1 [(2,4), (5,1), (17,1), (7533833,1), (32924797,1), (5529670449781097,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP17, certP7533833, certP32924797, certP5529670449781097]
  · decide +kernel
private theorem certP227 : Nat.Prime 227 := by norm_num
private theorem certP60887 : Nat.Prime 60887 := by norm_num
private theorem certP165856189 : Nat.Prime 165856189 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 227, 60887]
  · decide
  · simp [certP2, certP3, certP227, certP60887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP48673 : Nat.Prime 48673 := by norm_num
private theorem certP1946921 : Nat.Prime 1946921 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 48673]
  · decide
  · simp [certP2, certP5, certP48673]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP491 : Nat.Prime 491 := by norm_num
private theorem certP18311 : Nat.Prime 18311 := by norm_num
private theorem certP4423424893 : Nat.Prime 4423424893 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 41, 491, 18311]
  · decide
  · simp [certP2, certP3, certP41, certP491, certP18311]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP275585882115342497 : Nat.Prime 275585882115342497 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 1946921, 4423424893]
  · decide
  · simp [certP2, certP1946921, certP4423424893]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row520 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (520*q^2) := by
  apply repeatCertificate 520 2 260 241127 192 1064960 7 [(197,1), (165856189,1), (275585882115342497,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP197, certP165856189, certP275585882115342497]
  · decide +kernel
private theorem certP10433 : Nat.Prime 10433 := by norm_num
private theorem certP77003 : Nat.Prime 77003 := by norm_num
private theorem certP55291 : Nat.Prime 55291 := by norm_num
private theorem certP5971429 : Nat.Prime 5971429 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 3, 55291]
  · decide
  · simp [certP2, certP3, certP55291]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP967371499 : Nat.Prime 967371499 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 3, 5971429]
  · decide
  · simp [certP2, certP3, certP5971429]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1163 : Nat.Prime 1163 := by norm_num
private theorem certP2887 : Nat.Prime 2887 := by norm_num
private theorem certP20145487 : Nat.Prime 20145487 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 1163, 2887]
  · decide
  · simp [certP2, certP3, certP1163, certP2887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1168438247 : Nat.Prime 1168438247 := by
  apply prime_of_lucas_residues _ 5 [2, 29, 20145487]
  · decide
  · simp [certP2, certP29, certP20145487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP479059681271 : Nat.Prime 479059681271 := by
  apply prime_of_lucas_residues _ 13 [2, 5, 41, 1168438247]
  · decide
  · simp [certP2, certP5, certP41, certP1168438247]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP387197996292733005594626111929841 : Nat.Prime 387197996292733005594626111929841 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 5, 13, 10433, 77003, 967371499, 479059681271]
  · decide
  · simp [certP2, certP5, certP13, certP10433, certP77003, certP967371499, certP479059681271]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row521 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (521*q^2) := by
  apply repeatCertificate 521 1 521 482254 520 521 1 [(2,4), (387197996292733005594626111929841,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP387197996292733005594626111929841]
  · decide +kernel
private theorem certP456557 : Nat.Prime 456557 := by norm_num
private theorem certP1314884161 : Nat.Prime 1314884161 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 3, 3, 5, 456557]
  · decide
  · simp [certP2, certP3, certP5, certP456557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP761 : Nat.Prime 761 := by norm_num
private theorem certP3023 : Nat.Prime 3023 := by norm_num
private theorem certP2339 : Nat.Prime 2339 := by norm_num
private theorem certP19937 : Nat.Prime 19937 := by norm_num
private theorem certP466326431 : Nat.Prime 466326431 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 2339, 19937]
  · decide
  · simp [certP2, certP5, certP2339, certP19937]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP932652863 : Nat.Prime 932652863 := by
  apply prime_of_lucas_residues _ 5 [2, 466326431]
  · decide
  · simp [certP2, certP466326431]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1416076668131458741 : Nat.Prime 1416076668131458741 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 11, 761, 3023, 932652863]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP761, certP3023, certP932652863]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row522 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (522*q^2) := by
  apply repeatCertificate 522 2 261 241127 168 21141 3 [(2,4), (13,1), (1314884161,1), (1416076668131458741,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP1314884161, certP1416076668131458741]
  · decide +kernel
private theorem certP859 : Nat.Prime 859 := by norm_num
private theorem certP1877 : Nat.Prime 1877 := by norm_num
private theorem certP19348117 : Nat.Prime 19348117 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 859, 1877]
  · decide
  · simp [certP2, certP3, certP859, certP1877]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP569 : Nat.Prime 569 := by norm_num
private theorem certP2834759 : Nat.Prime 2834759 := by
  apply prime_of_lucas_residues _ 7 [2, 47, 53, 569]
  · decide
  · simp [certP2, certP47, certP53, certP569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP425213851 : Nat.Prime 425213851 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 5, 2834759]
  · decide
  · simp [certP2, certP3, certP5, certP2834759]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17858981743 : Nat.Prime 17858981743 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 425213851]
  · decide
  · simp [certP2, certP3, certP7, certP425213851]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1831 : Nat.Prime 1831 := by norm_num
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP643 : Nat.Prime 643 := by norm_num
private theorem certP24080351 : Nat.Prime 24080351 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 5, 7, 107, 643]
  · decide
  · simp [certP2, certP5, certP7, certP107, certP643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP88182245363 : Nat.Prime 88182245363 := by
  apply prime_of_lucas_residues _ 2 [2, 1831, 24080351]
  · decide
  · simp [certP2, certP1831, certP24080351]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12598760879956507261673 : Nat.Prime 12598760879956507261673 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17858981743, 88182245363]
  · decide
  · simp [certP2, certP17858981743, certP88182245363]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row523 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (523*q^2) := by
  apply repeatCertificate 523 1 523 482254 522 523 1 [(2,4), (1613,1), (19348117,1), (12598760879956507261673,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1613, certP19348117, certP12598760879956507261673]
  · decide +kernel
private theorem certP67943 : Nat.Prime 67943 := by norm_num
private theorem certP134219 : Nat.Prime 134219 := by norm_num
private theorem certP1031 : Nat.Prime 1031 := by norm_num
private theorem certP64866397 : Nat.Prime 64866397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 7, 107, 1031]
  · decide
  · simp [certP2, certP3, certP7, certP107, certP1031]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP143879893 : Nat.Prime 143879893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 43, 89, 241]
  · decide
  · simp [certP2, certP3, certP13, certP43, certP89, certP241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP851096098687768972214653571 : Nat.Prime 851096098687768972214653571 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 67943, 134219, 64866397, 143879893]
  · decide
  · simp [certP2, certP5, certP67943, certP134219, certP64866397, certP143879893]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30639459552759682999727528557 : Nat.Prime 30639459552759682999727528557 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 3, 3, 851096098687768972214653571]
  · decide
  · simp [certP2, certP3, certP851096098687768972214653571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row524 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (524*q^2) := by
  apply repeatCertificate 524 2 262 241127 260 536576 12 [(30639459552759682999727528557,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP30639459552759682999727528557]
  · decide +kernel
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP1693 : Nat.Prime 1693 := by norm_num
private theorem certP1306997 : Nat.Prime 1306997 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 193, 1693]
  · decide
  · simp [certP2, certP193, certP1693]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP290233 : Nat.Prime 290233 := by norm_num
private theorem certP4643729 : Nat.Prime 4643729 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 290233]
  · decide
  · simp [certP2, certP290233]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2647 : Nat.Prime 2647 := by norm_num
private theorem certP2220643 : Nat.Prime 2220643 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 17, 41, 59]
  · decide
  · simp [certP2, certP3, certP17, certP41, certP59]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13323859 : Nat.Prime 13323859 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 2220643]
  · decide
  · simp [certP2, certP3, certP2220643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP141073019093 : Nat.Prime 141073019093 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2647, 13323859]
  · decide
  · simp [certP2, certP2647, certP13323859]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13543009832929 : Nat.Prime 13543009832929 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 141073019093]
  · decide
  · simp [certP2, certP3, certP141073019093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row525 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (525*q^2) := by
  apply repeatCertificate 525 1 525 482254 240 26578125 5 [(2,4), (13,1), (1306997,1), (4643729,1), (13543009832929,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP1306997, certP4643729, certP13543009832929]
  · decide +kernel
private theorem certP206369 : Nat.Prime 206369 := by norm_num
private theorem certP1224593647 : Nat.Prime 1224593647 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 23, 43, 206369]
  · decide
  · simp [certP2, certP3, certP23, certP43, certP206369]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6653 : Nat.Prime 6653 := by norm_num
private theorem certP9293 : Nat.Prime 9293 := by norm_num
private theorem certP2129 : Nat.Prime 2129 := by norm_num
private theorem certP243259 : Nat.Prime 243259 := by norm_num
private theorem certP4143187289 : Nat.Prime 4143187289 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2129, 243259]
  · decide
  · simp [certP2, certP2129, certP243259]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP512316120876664163 : Nat.Prime 512316120876664163 := by
  apply prime_of_lucas_residues _ 2 [2, 6653, 9293, 4143187289]
  · decide
  · simp [certP2, certP6653, certP9293, certP4143187289]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP97871134433474532711730103917 : Nat.Prime 97871134433474532711730103917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 1224593647, 512316120876664163]
  · decide
  · simp [certP2, certP3, certP13, certP1224593647, certP512316120876664163]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row526 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (526*q^2) := by
  apply repeatCertificate 526 2 263 241127 262 263 1 [(2,4), (41,1), (97871134433474532711730103917,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP97871134433474532711730103917]
  · decide +kernel
private theorem certP577 : Nat.Prime 577 := by norm_num
private theorem certP42649 : Nat.Prime 42649 := by norm_num
private theorem certP120749 : Nat.Prime 120749 := by norm_num
private theorem certP10142917 : Nat.Prime 10142917 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 7, 120749]
  · decide
  · simp [certP2, certP3, certP7, certP120749]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP283 : Nat.Prime 283 := by norm_num
private theorem certP33191 : Nat.Prime 33191 := by norm_num
private theorem certP14423 : Nat.Prime 14423 := by norm_num
private theorem certP4846129 : Nat.Prime 4846129 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 7, 14423]
  · decide
  · simp [certP2, certP3, certP7, certP14423]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12563505245547013 : Nat.Prime 12563505245547013 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 23, 283, 33191, 4846129]
  · decide
  · simp [certP2, certP3, certP23, certP283, certP33191, certP4846129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row527 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (527*q^2) := by
  apply repeatCertificate 527 1 527 482254 480 527 1 [(2,4), (97,1), (577,1), (42649,1), (10142917,1), (12563505245547013,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP97, certP577, certP42649, certP10142917, certP12563505245547013]
  · decide +kernel
private theorem certP78857 : Nat.Prime 78857 := by norm_num
private theorem certP83557 : Nat.Prime 83557 := by norm_num
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP1321 : Nat.Prime 1321 := by norm_num
private theorem certP4058113 : Nat.Prime 4058113 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 1321]
  · decide
  · simp [certP2, certP3, certP1321]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP187119590431 : Nat.Prime 187119590431 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 29, 53, 4058113]
  · decide
  · simp [certP2, certP3, certP5, certP29, certP53, certP4058113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP71073259794225869 : Nat.Prime 71073259794225869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 269, 353, 187119590431]
  · decide
  · simp [certP2, certP269, certP353, certP187119590431]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row528 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (528*q^2) := by
  apply repeatCertificate 528 2 264 241127 160 17301504 7 [(78857,1), (83557,1), (71073259794225869,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP78857, certP83557, certP71073259794225869]
  · decide +kernel
private theorem certP311 : Nat.Prime 311 := by norm_num
private theorem certP1200061 : Nat.Prime 1200061 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 59, 113]
  · decide
  · simp [certP2, certP3, certP5, certP59, certP113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP746437943 : Nat.Prime 746437943 := by
  apply prime_of_lucas_residues _ 5 [2, 311, 1200061]
  · decide
  · simp [certP2, certP311, certP1200061]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP179145106321 : Nat.Prime 179145106321 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 3, 5, 746437943]
  · decide
  · simp [certP2, certP3, certP5, certP746437943]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP70849 : Nat.Prime 70849 := by norm_num
private theorem certP855709 : Nat.Prime 855709 := by norm_num
private theorem certP2910054093169 : Nat.Prime 2910054093169 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 70849, 855709]
  · decide
  · simp [certP2, certP3, certP70849, certP855709]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row529 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (529*q^2) := by
  apply repeatCertificate 529 1 529 482254 506 148035889 3 [(2,4), (5,1), (17,1), (29,1), (179145106321,1), (2910054093169,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP17, certP29, certP179145106321, certP2910054093169]
  · decide +kernel
private theorem certP6781 : Nat.Prime 6781 := by norm_num
private theorem certP180097 : Nat.Prime 180097 := by norm_num
private theorem certP9949 : Nat.Prime 9949 := by norm_num
private theorem certP117716569 : Nat.Prime 117716569 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 17, 29, 9949]
  · decide
  · simp [certP2, certP3, certP17, certP29, certP9949]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP510709 : Nat.Prime 510709 := by norm_num
private theorem certP272477 : Nat.Prime 272477 := by norm_num
private theorem certP278312912387 : Nat.Prime 278312912387 := by
  apply prime_of_lucas_residues _ 2 [2, 510709, 272477]
  · decide
  · simp [certP2, certP510709, certP272477]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18925278042317 : Nat.Prime 18925278042317 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 278312912387]
  · decide
  · simp [certP2, certP17, certP278312912387]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row530 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (530*q^2) := by
  apply repeatCertificate 530 2 265 241127 208 265 1 [(2,4), (6781,1), (180097,1), (117716569,1), (18925278042317,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP6781, certP180097, certP117716569, certP18925278042317]
  · decide +kernel
private theorem certP6733 : Nat.Prime 6733 := by norm_num
private theorem certP9239 : Nat.Prime 9239 := by norm_num
private theorem certP26183327 : Nat.Prime 26183327 := by
  apply prime_of_lucas_residues _ 5 [2, 13, 109, 9239]
  · decide
  · simp [certP2, certP13, certP109, certP9239]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP209466617 : Nat.Prime 209466617 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 26183327]
  · decide
  · simp [certP2, certP26183327]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1832413965517 : Nat.Prime 1832413965517 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 3, 3, 3, 209466617]
  · decide
  · simp [certP2, certP3, certP209466617]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP389 : Nat.Prime 389 := by norm_num
private theorem certP1579 : Nat.Prime 1579 := by norm_num
private theorem certP4517 : Nat.Prime 4517 := by norm_num
private theorem certP9555314034589 : Nat.Prime 9555314034589 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 41, 389, 1579, 4517]
  · decide
  · simp [certP2, certP3, certP7, certP41, certP389, certP1579, certP4517]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row531 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (531*q^2) := by
  apply repeatCertificate 531 1 531 482254 348 43011 3 [(2,4), (13,1), (6733,1), (1832413965517,1), (9555314034589,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP6733, certP1832413965517, certP9555314034589]
  · decide +kernel
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP5258557 : Nat.Prime 5258557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 43, 43, 79]
  · decide
  · simp [certP2, certP3, certP43, certP79]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4721 : Nat.Prime 4721 := by norm_num
private theorem certP8589569 : Nat.Prime 8589569 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 13, 29, 89]
  · decide
  · simp [certP2, certP13, certP29, certP89]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17179139 : Nat.Prime 17179139 := by
  apply prime_of_lucas_residues _ 2 [2, 8589569]
  · decide
  · simp [certP2, certP8589569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP439 : Nat.Prime 439 := by norm_num
private theorem certP1669 : Nat.Prime 1669 := by norm_num
private theorem certP3467 : Nat.Prime 3467 := by norm_num
private theorem certP35563355759 : Nat.Prime 35563355759 := by
  apply prime_of_lucas_residues _ 7 [2, 7, 439, 1669, 3467]
  · decide
  · simp [certP2, certP7, certP439, certP1669, certP3467]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP34611416572249927154653 : Nat.Prime 34611416572249927154653 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 4721, 17179139, 35563355759]
  · decide
  · simp [certP2, certP3, certP4721, certP17179139, certP35563355759]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row532 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (532*q^2) := by
  apply repeatCertificate 532 2 266 241127 216 68096 9 [(5258557,1), (34611416572249927154653,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5258557, certP34611416572249927154653]
  · decide +kernel
private theorem certP337 : Nat.Prime 337 := by norm_num
private theorem certP2693 : Nat.Prime 2693 := by norm_num
private theorem certP28813 : Nat.Prime 28813 := by norm_num
private theorem certP541 : Nat.Prime 541 := by norm_num
private theorem certP249763 : Nat.Prime 249763 := by norm_num
private theorem certP2497631 : Nat.Prime 2497631 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 249763]
  · decide
  · simp [certP2, certP5, certP249763]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4271 : Nat.Prime 4271 := by norm_num
private theorem certP390924631 : Nat.Prime 390924631 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 3, 5, 113, 4271]
  · decide
  · simp [certP2, certP3, certP5, certP113, certP4271]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11756165430868514823857 : Nat.Prime 11756165430868514823857 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 13, 107, 541, 2497631, 390924631]
  · decide
  · simp [certP2, certP13, certP107, certP541, certP2497631, certP390924631]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row533 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (533*q^2) := by
  apply repeatCertificate 533 1 533 482254 480 533 1 [(2,4), (337,1), (2693,1), (28813,1), (11756165430868514823857,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP337, certP2693, certP28813, certP11756165430868514823857]
  · decide +kernel
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP853 : Nat.Prime 853 := by norm_num
private theorem certP199 : Nat.Prime 199 := by norm_num
private theorem certP368021 : Nat.Prime 368021 := by norm_num
private theorem certP6173 : Nat.Prime 6173 := by norm_num
private theorem certP76493 : Nat.Prime 76493 := by norm_num
private theorem certP83530357 : Nat.Prime 83530357 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 13, 76493]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP76493]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1031265787523 : Nat.Prime 1031265787523 := by
  apply prime_of_lucas_residues _ 2 [2, 6173, 83530357]
  · decide
  · simp [certP2, certP6173, certP83530357]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2062531575047 : Nat.Prime 2062531575047 := by
  apply prime_of_lucas_residues _ 5 [2, 1031265787523]
  · decide
  · simp [certP2, certP1031265787523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53625820951223 : Nat.Prime 53625820951223 := by
  apply prime_of_lucas_residues _ 5 [2, 13, 2062531575047]
  · decide
  · simp [certP2, certP13, certP2062531575047]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP659794837330560606682057 : Nat.Prime 659794837330560606682057 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 7, 199, 368021, 53625820951223]
  · decide
  · simp [certP2, certP3, certP7, certP199, certP368021, certP53625820951223]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row534 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (534*q^2) := by
  apply repeatCertificate 534 2 267 241127 176 267 1 [(2,4), (5,2), (157,1), (853,1), (659794837330560606682057,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP157, certP853, certP659794837330560606682057]
  · decide +kernel
private theorem certP557 : Nat.Prime 557 := by norm_num
private theorem certP3779 : Nat.Prime 3779 := by norm_num
private theorem certP11745133 : Nat.Prime 11745133 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 7, 37, 3779]
  · decide
  · simp [certP2, certP3, certP7, certP37, certP3779]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP140941597 : Nat.Prime 140941597 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11745133]
  · decide
  · simp [certP2, certP3, certP11745133]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2512143024929 : Nat.Prime 2512143024929 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 557, 140941597]
  · decide
  · simp [certP2, certP557, certP140941597]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP263 : Nat.Prime 263 := by norm_num
private theorem certP239 : Nat.Prime 239 := by norm_num
private theorem certP4051 : Nat.Prime 4051 := by norm_num
private theorem certP330684952951 : Nat.Prime 330684952951 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 3, 5, 5, 11, 23, 239, 4051]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP23, certP239, certP4051]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6738036601329577 : Nat.Prime 6738036601329577 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 283, 330684952951]
  · decide
  · simp [certP2, certP3, certP283, certP330684952951]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP85060974055184580049 : Nat.Prime 85060974055184580049 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 2, 3, 263, 6738036601329577]
  · decide
  · simp [certP2, certP3, certP263, certP6738036601329577]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row535 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (535*q^2) := by
  apply repeatCertificate 535 1 535 482254 424 535 1 [(2,4), (2512143024929,1), (85060974055184580049,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2512143024929, certP85060974055184580049]
  · decide +kernel
private theorem certP2017 : Nat.Prime 2017 := by norm_num
private theorem certP646837 : Nat.Prime 646837 := by norm_num
private theorem certP554986147 : Nat.Prime 554986147 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 11, 13, 646837]
  · decide
  · simp [certP2, certP3, certP11, certP13, certP646837]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13432884701989 : Nat.Prime 13432884701989 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 2017, 554986147]
  · decide
  · simp [certP2, certP3, certP2017, certP554986147]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP1873 : Nat.Prime 1873 := by norm_num
private theorem certP793511 : Nat.Prime 793511 := by norm_num
private theorem certP61524643679789 : Nat.Prime 61524643679789 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 79, 131, 1873, 793511]
  · decide
  · simp [certP2, certP79, certP131, certP1873, certP793511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row536 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (536*q^2) := by
  apply repeatCertificate 536 2 268 241127 264 4390912 8 [(5,1), (13432884701989,1), (61524643679789,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP13432884701989, certP61524643679789]
  · decide +kernel
private theorem certP969253 : Nat.Prime 969253 := by norm_num
private theorem certP32467 : Nat.Prime 32467 := by norm_num
private theorem certP5844061 : Nat.Prime 5844061 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 3, 5, 32467]
  · decide
  · simp [certP2, certP3, certP5, certP32467]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP461 : Nat.Prime 461 := by norm_num
private theorem certP9089077 : Nat.Prime 9089077 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 31, 53, 461]
  · decide
  · simp [certP2, certP3, certP31, certP53, certP461]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1109 : Nat.Prime 1109 := by norm_num
private theorem certP24439 : Nat.Prime 24439 := by norm_num
private theorem certP1842993869 : Nat.Prime 1842993869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 1109, 24439]
  · decide
  · simp [certP2, certP17, certP1109, certP24439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row537 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (537*q^2) := by
  apply repeatCertificate 537 1 537 482254 356 537 1 [(2,4), (1409,1), (969253,1), (5844061,1), (9089077,1), (1842993869,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1409, certP969253, certP5844061, certP9089077, certP1842993869]
  · decide +kernel
private theorem certP3061 : Nat.Prime 3061 := by norm_num
private theorem certP8221 : Nat.Prime 8221 := by norm_num
private theorem certP8609 : Nat.Prime 8609 := by norm_num
private theorem certP49019 : Nat.Prime 49019 := by norm_num
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP269783 : Nat.Prime 269783 := by norm_num
private theorem certP39388319 : Nat.Prime 39388319 := by
  apply prime_of_lucas_residues _ 11 [2, 73, 269783]
  · decide
  · simp [certP2, certP73, certP269783]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3623725349 : Nat.Prime 3623725349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 39388319]
  · decide
  · simp [certP2, certP23, certP39388319]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13426627646447287049621 : Nat.Prime 13426627646447287049621 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 439, 8609, 49019, 3623725349]
  · decide
  · simp [certP2, certP5, certP439, certP8609, certP49019, certP3623725349]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row538 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (538*q^2) := by
  apply repeatCertificate 538 2 269 241127 268 269 1 [(2,4), (13,1), (3061,1), (8221,1), (13426627646447287049621,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP3061, certP8221, certP13426627646447287049621]
  · decide +kernel
private theorem certP137777 : Nat.Prime 137777 := by norm_num
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP2859341 : Nat.Prime 2859341 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 5, 11, 41, 317]
  · decide
  · simp [certP2, certP5, certP11, certP41, certP317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP42546753895357 : Nat.Prime 42546753895357 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 137777, 2859341]
  · decide
  · simp [certP2, certP3, certP137777, certP2859341]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3917 : Nat.Prime 3917 := by norm_num
private theorem certP26113 : Nat.Prime 26113 := by norm_num
private theorem certP3394691 : Nat.Prime 3394691 := by
  apply prime_of_lucas_residues _ 10 [2, 5, 13, 26113]
  · decide
  · simp [certP2, certP5, certP13, certP26113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP157968415206361 : Nat.Prime 157968415206361 := by
  apply prime_of_lucas_residues _ 37 [2, 2, 2, 3, 3, 3, 5, 11, 3917, 3394691]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP3917, certP3394691]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row539 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (539*q^2) := by
  apply repeatCertificate 539 1 539 482254 420 1294139 3 [(2,4), (13,1), (42546753895357,1), (157968415206361,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP42546753895357, certP157968415206361]
  · decide +kernel
private theorem certP11437 : Nat.Prime 11437 := by norm_num
private theorem certP1249 : Nat.Prime 1249 := by norm_num
private theorem certP1291 : Nat.Prime 1291 := by norm_num
private theorem certP6449837 : Nat.Prime 6449837 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1249, 1291]
  · decide
  · simp [certP2, certP1249, certP1291]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10061 : Nat.Prime 10061 := by norm_num
private theorem certP127703 : Nat.Prime 127703 := by norm_num
private theorem certP239151233742089 : Nat.Prime 239151233742089 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 53, 439, 10061, 127703]
  · decide
  · simp [certP2, certP53, certP439, certP10061, certP127703]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row540 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (540*q^2) := by
  apply repeatCertificate 540 2 270 241127 144 453496320 9 [(11437,1), (6449837,1), (239151233742089,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP11437, certP6449837, certP239151233742089]
  · decide +kernel
private theorem certP2521 : Nat.Prime 2521 := by norm_num
private theorem certP6037 : Nat.Prime 6037 := by norm_num
private theorem certP41389 : Nat.Prime 41389 := by norm_num
private theorem certP8623 : Nat.Prime 8623 := by norm_num
private theorem certP12011 : Nat.Prime 12011 := by norm_num
private theorem certP2485700473 : Nat.Prime 2485700473 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 8623, 12011]
  · decide
  · simp [certP2, certP3, certP8623, certP12011]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1709 : Nat.Prime 1709 := by norm_num
private theorem certP1726091 : Nat.Prime 1726091 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 101, 1709]
  · decide
  · simp [certP2, certP5, certP101, certP1709]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP614488397 : Nat.Prime 614488397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 89, 1726091]
  · decide
  · simp [certP2, certP89, certP1726091]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22121582293 : Nat.Prime 22121582293 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 614488397]
  · decide
  · simp [certP2, certP3, certP614488397]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row541 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (541*q^2) := by
  apply repeatCertificate 541 1 541 482254 540 541 1 [(2,4), (13,1), (2521,1), (6037,1), (41389,1), (2485700473,1), (22121582293,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP2521, certP6037, certP41389, certP2485700473, certP22121582293]
  · decide +kernel
private theorem certP1237 : Nat.Prime 1237 := by norm_num
private theorem certP2271133 : Nat.Prime 2271133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 17, 1237]
  · decide
  · simp [certP2, certP3, certP17, certP1237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1399 : Nat.Prime 1399 := by norm_num
private theorem certP3917201 : Nat.Prime 3917201 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 5, 5, 7, 1399]
  · decide
  · simp [certP2, certP5, certP7, certP1399]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP224911 : Nat.Prime 224911 := by norm_num
private theorem certP148441261 : Nat.Prime 148441261 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 5, 11, 224911]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP224911]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP2351 : Nat.Prime 2351 := by norm_num
private theorem certP856558639 : Nat.Prime 856558639 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 3, 13, 173, 2351]
  · decide
  · simp [certP2, certP3, certP13, certP173, certP2351]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3426234557 : Nat.Prime 3426234557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 856558639]
  · decide
  · simp [certP2, certP856558639]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row542 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (542*q^2) := by
  apply repeatCertificate 542 2 271 241127 270 271 1 [(2,4), (2271133,1), (3917201,1), (148441261,1), (3426234557,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2271133, certP3917201, certP148441261, certP3426234557]
  · decide +kernel
private theorem certP167261 : Nat.Prime 167261 := by norm_num
private theorem certP347 : Nat.Prime 347 := by norm_num
private theorem certP6221 : Nat.Prime 6221 := by norm_num
private theorem certP8233 : Nat.Prime 8233 := by norm_num
private theorem certP209123 : Nat.Prime 209123 := by norm_num
private theorem certP1951 : Nat.Prime 1951 := by norm_num
private theorem certP2832853 : Nat.Prime 2832853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 11, 1951]
  · decide
  · simp [certP2, certP3, certP11, certP1951]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10318099386958628204204021 : Nat.Prime 10318099386958628204204021 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 7, 347, 6221, 8233, 209123, 2832853]
  · decide
  · simp [certP2, certP5, certP7, certP347, certP6221, certP8233, certP209123, certP2832853]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row543 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (543*q^2) := by
  apply repeatCertificate 543 1 543 482254 360 43983 5 [(2,4), (167261,1), (10318099386958628204204021,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP167261, certP10318099386958628204204021]
  · decide +kernel
private theorem certP4129 : Nat.Prime 4129 := by norm_num
private theorem certP293 : Nat.Prime 293 := by norm_num
private theorem certP2285401 : Nat.Prime 2285401 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 5, 13, 293]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP293]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP677 : Nat.Prime 677 := by norm_num
private theorem certP911 : Nat.Prime 911 := by norm_num
private theorem certP1279 : Nat.Prime 1279 := by norm_num
private theorem certP121177577 : Nat.Prime 121177577 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 911, 1279]
  · decide
  · simp [certP2, certP13, certP911, certP1279]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6891126448837 : Nat.Prime 6891126448837 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 3, 7, 677, 121177577]
  · decide
  · simp [certP2, certP3, certP7, certP677, certP121177577]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row544 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (544*q^2) := by
  apply repeatCertificate 544 2 272 241127 256 285212672 6 [(5,1), (193,1), (4129,1), (2285401,1), (6891126448837,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP193, certP4129, certP2285401, certP6891126448837]
  · decide +kernel
private theorem certP3833 : Nat.Prime 3833 := by norm_num
private theorem certP25633 : Nat.Prime 25633 := by norm_num
private theorem certP126851 : Nat.Prime 126851 := by norm_num
private theorem certP28922029 : Nat.Prime 28922029 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 19, 126851]
  · decide
  · simp [certP2, certP3, certP19, certP126851]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP347064349 : Nat.Prime 347064349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 28922029]
  · decide
  · simp [certP2, certP3, certP28922029]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1388257397 : Nat.Prime 1388257397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 347064349]
  · decide
  · simp [certP2, certP347064349]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP36979 : Nat.Prime 36979 := by norm_num
private theorem certP521359 : Nat.Prime 521359 := by norm_num
private theorem certP115676006767 : Nat.Prime 115676006767 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 36979, 521359]
  · decide
  · simp [certP2, certP3, certP36979, certP521359]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP462704027069 : Nat.Prime 462704027069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 115676006767]
  · decide
  · simp [certP2, certP115676006767]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11104896649657 : Nat.Prime 11104896649657 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 462704027069]
  · decide
  · simp [certP2, certP3, certP462704027069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2343301147354640859950009 : Nat.Prime 2343301147354640859950009 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 19, 1388257397, 11104896649657]
  · decide
  · simp [certP2, certP19, certP1388257397, certP11104896649657]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row545 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (545*q^2) := by
  apply repeatCertificate 545 1 545 482254 432 545 1 [(2,4), (3833,1), (25633,1), (2343301147354640859950009,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP3833, certP25633, certP2343301147354640859950009]
  · decide +kernel
private theorem certP3877 : Nat.Prime 3877 := by norm_num
private theorem certP66870497 : Nat.Prime 66870497 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 7, 7, 11, 3877]
  · decide
  · simp [certP2, certP7, certP11, certP3877]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2237 : Nat.Prime 2237 := by norm_num
private theorem certP46309 : Nat.Prime 46309 := by norm_num
private theorem certP2408069 : Nat.Prime 2408069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 46309]
  · decide
  · simp [certP2, certP13, certP46309]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21547401413 : Nat.Prime 21547401413 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2237, 2408069]
  · decide
  · simp [certP2, certP2237, certP2408069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP87913397765041 : Nat.Prime 87913397765041 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 5, 17, 21547401413]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP21547401413]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row546 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (546*q^2) := by
  apply repeatCertificate 546 2 273 241127 144 22113 5 [(2,4), (5,1), (41,1), (73,1), (269,1), (66870497,1), (87913397765041,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP41, certP73, certP269, certP66870497, certP87913397765041]
  · decide +kernel
private theorem certP5009 : Nat.Prime 5009 := by norm_num
private theorem certP11113 : Nat.Prime 11113 := by norm_num
private theorem certP5333 : Nat.Prime 5333 := by norm_num
private theorem certP1898549 : Nat.Prime 1898549 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 89, 5333]
  · decide
  · simp [certP2, certP89, certP5333]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5879 : Nat.Prime 5879 := by norm_num
private theorem certP25903 : Nat.Prime 25903 := by norm_num
private theorem certP139 : Nat.Prime 139 := by norm_num
private theorem certP743 : Nat.Prime 743 := by norm_num
private theorem certP143348477 : Nat.Prime 143348477 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 139, 347, 743]
  · decide
  · simp [certP2, certP139, certP347, certP743]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4453246921246983997 : Nat.Prime 4453246921246983997 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 17, 5879, 25903, 143348477]
  · decide
  · simp [certP2, certP3, certP17, certP5879, certP25903, certP143348477]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row547 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (547*q^2) := by
  apply repeatCertificate 547 1 547 482254 546 547 1 [(2,4), (5009,1), (11113,1), (1898549,1), (4453246921246983997,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5009, certP11113, certP1898549, certP4453246921246983997]
  · decide +kernel
private theorem certP313 : Nat.Prime 313 := by norm_num
private theorem certP3797 : Nat.Prime 3797 := by norm_num
private theorem certP1587449 : Nat.Prime 1587449 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 31, 37, 173]
  · decide
  · simp [certP2, certP31, certP37, certP173]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2939 : Nat.Prime 2939 := by norm_num
private theorem certP59557 : Nat.Prime 59557 := by norm_num
private theorem certP1786711 : Nat.Prime 1786711 := by
  apply prime_of_lucas_residues _ 15 [2, 3, 5, 59557]
  · decide
  · simp [certP2, certP3, certP5, certP59557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1774886546603 : Nat.Prime 1774886546603 := by
  apply prime_of_lucas_residues _ 5 [2, 13, 13, 2939, 1786711]
  · decide
  · simp [certP2, certP13, certP2939, certP1786711]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP213964129874986213627181 : Nat.Prime 213964129874986213627181 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 5, 3797, 1587449, 1774886546603]
  · decide
  · simp [certP2, certP5, certP3797, certP1587449, certP1774886546603]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row548 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (548*q^2) := by
  apply repeatCertificate 548 2 274 241127 272 70144 9 [(13,1), (313,1), (337,1), (213964129874986213627181,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP313, certP337, certP213964129874986213627181]
  · decide +kernel
private theorem certP51099121 : Nat.Prime 51099121 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 3, 3, 5, 41, 577]
  · decide
  · simp [certP2, certP3, certP5, certP41, certP577]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4639 : Nat.Prime 4639 := by norm_num
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP22981873 : Nat.Prime 22981873 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 47, 61, 167]
  · decide
  · simp [certP2, certP3, certP47, certP61, certP167]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP471229057103741 : Nat.Prime 471229057103741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 13, 17, 4639, 22981873]
  · decide
  · simp [certP2, certP5, certP13, certP17, certP4639, certP22981873]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row549 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (549*q^2) := by
  apply repeatCertificate 549 1 549 482254 360 3601989 5 [(2,4), (73,1), (109,1), (113,1), (51099121,1), (471229057103741,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP109, certP113, certP51099121, certP471229057103741]
  · decide +kernel
private theorem certP449 : Nat.Prime 449 := by norm_num
private theorem certP1223 : Nat.Prime 1223 := by norm_num
private theorem certP1999 : Nat.Prime 1999 := by norm_num
private theorem certP12907 : Nat.Prime 12907 := by norm_num
private theorem certP874697302405081 : Nat.Prime 874697302405081 := by
  apply prime_of_lucas_residues _ 73 [2, 2, 2, 3, 3, 5, 7, 11, 1223, 1999, 12907]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP11, certP1223, certP1999, certP12907]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row550 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (550*q^2) := by
  apply repeatCertificate 550 2 275 241127 200 107421875 5 [(2,4), (41,1), (269,1), (449,1), (1669,1), (874697302405081,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP269, certP449, certP1669, certP874697302405081]
  · decide +kernel
private theorem certP26029 : Nat.Prime 26029 := by norm_num
private theorem certP131617 : Nat.Prime 131617 := by norm_num
private theorem certP953 : Nat.Prime 953 := by norm_num
private theorem certP6299 : Nat.Prime 6299 := by norm_num
private theorem certP719 : Nat.Prime 719 := by norm_num
private theorem certP751 : Nat.Prime 751 := by norm_num
private theorem certP33478079 : Nat.Prime 33478079 := by
  apply prime_of_lucas_residues _ 13 [2, 31, 719, 751]
  · decide
  · simp [certP2, certP31, certP719, certP751]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP401736949 : Nat.Prime 401736949 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 33478079]
  · decide
  · simp [certP2, certP3, certP33478079]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP475741715849189 : Nat.Prime 475741715849189 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 47, 6299, 401736949]
  · decide
  · simp [certP2, certP47, certP6299, certP401736949]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18078185202269183 : Nat.Prime 18078185202269183 := by
  apply prime_of_lucas_residues _ 5 [2, 19, 475741715849189]
  · decide
  · simp [certP2, certP19, certP475741715849189]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1343823818825477449123 : Nat.Prime 1343823818825477449123 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 13, 953, 18078185202269183]
  · decide
  · simp [certP2, certP3, certP13, certP953, certP18078185202269183]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21501181101207639185969 : Nat.Prime 21501181101207639185969 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 1343823818825477449123]
  · decide
  · simp [certP2, certP1343823818825477449123]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row551 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (551*q^2) := by
  apply repeatCertificate 551 1 551 482254 504 551 1 [(2,4), (5,1), (26029,1), (131617,1), (21501181101207639185969,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP26029, certP131617, certP21501181101207639185969]
  · decide +kernel
private theorem certP6701 : Nat.Prime 6701 := by norm_num
private theorem certP5870077 : Nat.Prime 5870077 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 73, 6701]
  · decide
  · simp [certP2, certP3, certP73, certP6701]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP211322773 : Nat.Prime 211322773 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5870077]
  · decide
  · simp [certP2, certP3, certP5870077]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5351 : Nat.Prime 5351 := by norm_num
private theorem certP11959 : Nat.Prime 11959 := by norm_num
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP54539 : Nat.Prime 54539 := by norm_num
private theorem certP72427793 : Nat.Prime 72427793 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 83, 54539]
  · decide
  · simp [certP2, certP83, certP54539]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3448323518007361129 : Nat.Prime 3448323518007361129 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 31, 5351, 11959, 72427793]
  · decide
  · simp [certP2, certP3, certP31, certP5351, certP11959, certP72427793]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row552 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (552*q^2) := by
  apply repeatCertificate 552 2 276 241127 176 1130496 7 [(13,1), (211322773,1), (3448323518007361129,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP211322773, certP3448323518007361129]
  · decide +kernel
private theorem certP223304173 : Nat.Prime 223304173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 7, 13, 131, 223]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP131, certP223]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2210881 : Nat.Prime 2210881 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 2, 3, 5, 7, 7, 47]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP47]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22108811 : Nat.Prime 22108811 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 2210881]
  · decide
  · simp [certP2, certP5, certP2210881]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1901357747 : Nat.Prime 1901357747 := by
  apply prime_of_lucas_residues _ 2 [2, 43, 22108811]
  · decide
  · simp [certP2, certP43, certP22108811]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1117998355237 : Nat.Prime 1117998355237 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 3, 7, 7, 1901357747]
  · decide
  · simp [certP2, certP3, certP7, certP1901357747]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP521 : Nat.Prime 521 := by norm_num
private theorem certP15739 : Nat.Prime 15739 := by norm_num
private theorem certP1183164341473 : Nat.Prime 1183164341473 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 3, 3, 167, 521, 15739]
  · decide
  · simp [certP2, certP3, certP167, certP521, certP15739]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row553 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (553*q^2) := by
  apply repeatCertificate 553 1 553 482254 468 553 1 [(2,4), (223304173,1), (1117998355237,1), (1183164341473,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP223304173, certP1117998355237, certP1183164341473]
  · decide +kernel
private theorem certP3121 : Nat.Prime 3121 := by norm_num
private theorem certP21773 : Nat.Prime 21773 := by norm_num
private theorem certP1306381 : Nat.Prime 1306381 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 21773]
  · decide
  · simp [certP2, certP3, certP5, certP21773]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP659 : Nat.Prime 659 := by norm_num
private theorem certP53527 : Nat.Prime 53527 := by norm_num
private theorem certP2569297 : Nat.Prime 2569297 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 53527]
  · decide
  · simp [certP2, certP3, certP53527]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2609 : Nat.Prime 2609 := by norm_num
private theorem certP37700051 : Nat.Prime 37700051 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 5, 17, 17, 2609]
  · decide
  · simp [certP2, certP5, certP17, certP2609]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18639081768112038917 : Nat.Prime 18639081768112038917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 73, 659, 2569297, 37700051]
  · decide
  · simp [certP2, certP73, certP659, certP2569297, certP37700051]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row554 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (554*q^2) := by
  apply repeatCertificate 554 2 277 241127 276 277 1 [(2,4), (5,1), (13,1), (3121,1), (1306381,1), (18639081768112038917,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP3121, certP1306381, certP18639081768112038917]
  · decide +kernel
private theorem certP8689 : Nat.Prime 8689 := by norm_num
private theorem certP6317 : Nat.Prime 6317 := by norm_num
private theorem certP181873 : Nat.Prime 181873 := by norm_num
private theorem certP703121745493 : Nat.Prime 703121745493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 17, 6317, 181873]
  · decide
  · simp [certP2, certP3, certP17, certP6317, certP181873]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33119 : Nat.Prime 33119 := by norm_num
private theorem certP2789 : Nat.Prime 2789 := by norm_num
private theorem certP2008081 : Nat.Prime 2008081 := by
  apply prime_of_lucas_residues _ 21 [2, 2, 2, 2, 3, 3, 5, 2789]
  · decide
  · simp [certP2, certP3, certP5, certP2789]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP174776807831293 : Nat.Prime 174776807831293 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 73, 33119, 2008081]
  · decide
  · simp [certP2, certP3, certP73, certP33119, certP2008081]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row555 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (555*q^2) := by
  apply repeatCertificate 555 1 555 482254 288 44955 5 [(2,4), (8689,1), (703121745493,1), (174776807831293,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP8689, certP703121745493, certP174776807831293]
  · decide +kernel
private theorem certP66161 : Nat.Prime 66161 := by norm_num
private theorem certP251 : Nat.Prime 251 := by norm_num
private theorem certP3019 : Nat.Prime 3019 := by norm_num
private theorem certP509137 : Nat.Prime 509137 := by norm_num
private theorem certP28933 : Nat.Prime 28933 := by norm_num
private theorem certP12151861 : Nat.Prime 12151861 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 3, 5, 7, 28933]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP28933]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP487581957061153961033 : Nat.Prime 487581957061153961033 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 251, 3019, 509137, 12151861]
  · decide
  · simp [certP2, certP13, certP251, certP3019, certP509137, certP12151861]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row556 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (556*q^2) := by
  apply repeatCertificate 556 2 278 241127 276 569344 12 [(5,1), (241,1), (66161,1), (487581957061153961033,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP241, certP66161, certP487581957061153961033]
  · decide +kernel
private theorem certP55109 : Nat.Prime 55109 := by norm_num
private theorem certP496499 : Nat.Prime 496499 := by norm_num
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP12161 : Nat.Prime 12161 := by norm_num
private theorem certP4402283 : Nat.Prime 4402283 := by
  apply prime_of_lucas_residues _ 2 [2, 181, 12161]
  · decide
  · simp [certP2, certP181, certP12161]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14779 : Nat.Prime 14779 := by norm_num
private theorem certP4315469 : Nat.Prime 4315469 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 73, 14779]
  · decide
  · simp [certP2, certP73, certP14779]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP594786748358780917 : Nat.Prime 594786748358780917 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 2609, 4402283, 4315469]
  · decide
  · simp [certP2, certP3, certP2609, certP4402283, certP4315469]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2994470338759581066043696156649 : Nat.Prime 2994470338759581066043696156649 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 23, 55109, 496499, 594786748358780917]
  · decide
  · simp [certP2, certP23, certP55109, certP496499, certP594786748358780917]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row557 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (557*q^2) := by
  apply repeatCertificate 557 1 557 482254 556 557 1 [(2,4), (13,2), (2994470338759581066043696156649,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP2994470338759581066043696156649]
  · decide +kernel
private theorem certP2657 : Nat.Prime 2657 := by norm_num
private theorem certP367 : Nat.Prime 367 := by norm_num
private theorem certP401 : Nat.Prime 401 := by norm_num
private theorem certP9210450227009 : Nat.Prime 9210450227009 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 17, 23, 41, 61, 367, 401]
  · decide
  · simp [certP2, certP17, certP23, certP41, certP61, certP367, certP401]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5078512885188874031587 : Nat.Prime 5078512885188874031587 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 3, 3, 3, 3, 7, 61, 2657, 9210450227009]
  · decide
  · simp [certP2, certP3, certP7, certP61, certP2657, certP9210450227009]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP391248632674950855393462481 : Nat.Prime 391248632674950855393462481 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 3, 5, 107, 5078512885188874031587]
  · decide
  · simp [certP2, certP3, certP5, certP107, certP5078512885188874031587]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row558 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (558*q^2) := by
  apply repeatCertificate 558 2 279 241127 180 1830519 5 [(2,4), (391248632674950855393462481,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP391248632674950855393462481]
  · decide +kernel
private theorem certP1697 : Nat.Prime 1697 := by norm_num
private theorem certP17258491 : Nat.Prime 17258491 := by
  apply prime_of_lucas_residues _ 10 [2, 3, 3, 5, 113, 1697]
  · decide
  · simp [certP2, certP3, certP5, certP113, certP1697]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11977945025713 : Nat.Prime 11977945025713 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 2, 2, 3, 19, 761, 17258491]
  · decide
  · simp [certP2, certP3, certP19, certP761, certP17258491]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1019 : Nat.Prime 1019 := by norm_num
private theorem certP34039 : Nat.Prime 34039 := by norm_num
private theorem certP1633873 : Nat.Prime 1633873 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 34039]
  · decide
  · simp [certP2, certP3, certP34039]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP998949952201 : Nat.Prime 998949952201 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 5, 1019, 1633873]
  · decide
  · simp [certP2, certP3, certP5, certP1019, certP1633873]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP117596388373101721 : Nat.Prime 117596388373101721 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 3, 5, 109, 998949952201]
  · decide
  · simp [certP2, certP3, certP5, certP109, certP998949952201]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row559 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (559*q^2) := by
  apply repeatCertificate 559 1 559 482254 504 559 1 [(2,4), (5,1), (53,1), (11977945025713,1), (117596388373101721,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP53, certP11977945025713, certP117596388373101721]
  · decide +kernel
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP4663 : Nat.Prime 4663 := by norm_num
private theorem certP4267391081 : Nat.Prime 4267391081 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 137, 167, 4663]
  · decide
  · simp [certP2, certP5, certP137, certP167, certP4663]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9127 : Nat.Prime 9127 := by norm_num
private theorem certP38839 : Nat.Prime 38839 := by norm_num
private theorem certP24813848711 : Nat.Prime 24813848711 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 7, 9127, 38839]
  · decide
  · simp [certP2, certP5, certP7, certP9127, certP38839]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1687341712349 : Nat.Prime 1687341712349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 24813848711]
  · decide
  · simp [certP2, certP17, certP24813848711]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row560 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (560*q^2) := by
  apply repeatCertificate 560 2 280 241127 192 18350080 7 [(17,1), (29,1), (193,1), (4267391081,1), (1687341712349,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP29, certP193, certP4267391081, certP1687341712349]
  · decide +kernel
private theorem certP709 : Nat.Prime 709 := by norm_num
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP1658561 : Nat.Prime 1658561 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 2, 2, 5, 71, 73]
  · decide
  · simp [certP2, certP5, certP71, certP73]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP116099 : Nat.Prime 116099 := by norm_num
private theorem certP44117621 : Nat.Prime 44117621 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 19, 116099]
  · decide
  · simp [certP2, certP5, certP19, certP116099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP88235243 : Nat.Prime 88235243 := by
  apply prime_of_lucas_residues _ 2 [2, 44117621]
  · decide
  · simp [certP2, certP44117621]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2117645833 : Nat.Prime 2117645833 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 88235243]
  · decide
  · simp [certP2, certP3, certP88235243]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP599 : Nat.Prime 599 := by norm_num
private theorem certP573667093 : Nat.Prime 573667093 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 37, 599, 719]
  · decide
  · simp [certP2, certP3, certP37, certP599, certP719]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP408450970217 : Nat.Prime 408450970217 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 89, 573667093]
  · decide
  · simp [certP2, certP89, certP573667093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row561 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (561*q^2) := by
  apply repeatCertificate 561 1 561 482254 320 561 1 [(2,4), (109,1), (709,1), (1658561,1), (2117645833,1), (408450970217,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP109, certP709, certP1658561, certP2117645833, certP408450970217]
  · decide +kernel
private theorem certP12721 : Nat.Prime 12721 := by norm_num
private theorem certP65929 : Nat.Prime 65929 := by norm_num
private theorem certP5538037 : Nat.Prime 5538037 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 7, 65929]
  · decide
  · simp [certP2, certP3, certP7, certP65929]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP55380371 : Nat.Prime 55380371 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 5538037]
  · decide
  · simp [certP2, certP5, certP5538037]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1107607421 : Nat.Prime 1107607421 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 55380371]
  · decide
  · simp [certP2, certP5, certP55380371]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2447 : Nat.Prime 2447 := by norm_num
private theorem certP7193 : Nat.Prime 7193 := by norm_num
private theorem certP11239 : Nat.Prime 11239 := by norm_num
private theorem certP281007233453 : Nat.Prime 281007233453 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 11, 79, 7193, 11239]
  · decide
  · simp [certP2, certP11, certP79, certP7193, certP11239]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP371317338140125141 : Nat.Prime 371317338140125141 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 3, 3, 5, 2447, 281007233453]
  · decide
  · simp [certP2, certP3, certP5, certP2447, certP281007233453]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row562 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (562*q^2) := by
  apply repeatCertificate 562 2 281 241127 280 281 1 [(2,4), (12721,1), (1107607421,1), (371317338140125141,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP12721, certP1107607421, certP371317338140125141]
  · decide +kernel
private theorem certP158573 : Nat.Prime 158573 := by norm_num
private theorem certP217117 : Nat.Prime 217117 := by norm_num
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP11131 : Nat.Prime 11131 := by norm_num
private theorem certP407791 : Nat.Prime 407791 := by norm_num
private theorem certP54469459453 : Nat.Prime 54469459453 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11131, 407791]
  · decide
  · simp [certP2, certP3, certP11131, certP407791]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP147939051874349 : Nat.Prime 147939051874349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 97, 54469459453]
  · decide
  · simp [certP2, certP7, certP97, certP54469459453]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP135784379372352486161 : Nat.Prime 135784379372352486161 := by
  apply prime_of_lucas_residues _ 12 [2, 2, 2, 2, 5, 7, 11, 149, 147939051874349]
  · decide
  · simp [certP2, certP5, certP7, certP11, certP149, certP147939051874349]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row563 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (563*q^2) := by
  apply repeatCertificate 563 1 563 482254 562 563 1 [(2,4), (113,1), (158573,1), (217117,1), (135784379372352486161,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP158573, certP217117, certP135784379372352486161]
  · decide +kernel
private theorem certP2281 : Nat.Prime 2281 := by norm_num
private theorem certP999149 : Nat.Prime 999149 := by norm_num
private theorem certP3485031713 : Nat.Prime 3485031713 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 109, 999149]
  · decide
  · simp [certP2, certP109, certP999149]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2423 : Nat.Prime 2423 := by norm_num
private theorem certP593 : Nat.Prime 593 := by norm_num
private theorem certP1395923 : Nat.Prime 1395923 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 107, 593]
  · decide
  · simp [certP2, certP11, certP107, certP593]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP81175714297 : Nat.Prime 81175714297 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 2423, 1395923]
  · decide
  · simp [certP2, certP3, certP2423, certP1395923]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row564 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (564*q^2) := by
  apply repeatCertificate 564 2 282 241127 184 72192 9 [(5,1), (149,1), (353,1), (2281,1), (3485031713,1), (81175714297,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP149, certP353, certP2281, certP3485031713, certP81175714297]
  · decide +kernel
private theorem certP5153 : Nat.Prime 5153 := by norm_num
private theorem certP23078593 : Nat.Prime 23078593 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 3, 3, 103, 389]
  · decide
  · simp [certP2, certP3, certP103, certP389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10662309967 : Nat.Prime 10662309967 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 7, 11, 23078593]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP23078593]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP170596959473 : Nat.Prime 170596959473 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 10662309967]
  · decide
  · simp [certP2, certP10662309967]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP61667 : Nat.Prime 61667 := by norm_num
private theorem certP691 : Nat.Prime 691 := by norm_num
private theorem certP13489851257 : Nat.Prime 13489851257 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 7, 23, 23, 659, 691]
  · decide
  · simp [certP2, certP7, certP23, certP659, certP691]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23292602409031733 : Nat.Prime 23292602409031733 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 61667, 13489851257]
  · decide
  · simp [certP2, certP7, certP61667, certP13489851257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row565 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (565*q^2) := by
  apply repeatCertificate 565 1 565 482254 448 565 1 [(2,4), (13,1), (5153,1), (170596959473,1), (23292602409031733,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP5153, certP170596959473, certP23292602409031733]
  · decide +kernel
private theorem certP49597 : Nat.Prime 49597 := by norm_num
private theorem certP32039663 : Nat.Prime 32039663 := by
  apply prime_of_lucas_residues _ 5 [2, 17, 19, 49597]
  · decide
  · simp [certP2, certP17, certP19, certP49597]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8073995077 : Nat.Prime 8073995077 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 7, 32039663]
  · decide
  · simp [certP2, certP3, certP7, certP32039663]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP438377 : Nat.Prime 438377 := by norm_num
private theorem certP464993 : Nat.Prime 464993 := by norm_num
private theorem certP1966920391 : Nat.Prime 1966920391 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 5, 47, 464993]
  · decide
  · simp [certP2, certP3, certP5, certP47, certP464993]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12578541807659997317 : Nat.Prime 12578541807659997317 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 521, 438377, 1966920391]
  · decide
  · simp [certP2, certP7, certP521, certP438377, certP1966920391]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row566 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (566*q^2) := by
  apply repeatCertificate 566 2 283 241127 282 283 1 [(2,4), (53,1), (8073995077,1), (12578541807659997317,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP8073995077, certP12578541807659997317]
  · decide +kernel
private theorem certP397 : Nat.Prime 397 := by norm_num
private theorem certP1091 : Nat.Prime 1091 := by norm_num
private theorem certP163 : Nat.Prime 163 := by norm_num
private theorem certP1022011 : Nat.Prime 1022011 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 11, 19, 163]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP19, certP163]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP331 : Nat.Prime 331 := by norm_num
private theorem certP21095293 : Nat.Prime 21095293 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 47, 113, 331]
  · decide
  · simp [certP2, certP3, certP47, certP113, certP331]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2698324135543128884756161 : Nat.Prime 2698324135543128884756161 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 2, 3, 5, 7, 43, 397, 1091, 1022011, 21095293]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP43, certP397, certP1091, certP1022011, certP21095293]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row567 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (567*q^2) := by
  apply repeatCertificate 567 1 567 482254 324 24407490807 5 [(2,4), (2698324135543128884756161,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2698324135543128884756161]
  · decide +kernel
private theorem certP8069 : Nat.Prime 8069 := by norm_num
private theorem certP821 : Nat.Prime 821 := by norm_num
private theorem certP2216701 : Nat.Prime 2216701 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 5, 5, 821]
  · decide
  · simp [certP2, certP3, certP5, certP821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1187 : Nat.Prime 1187 := by norm_num
private theorem certP123269 : Nat.Prime 123269 := by norm_num
private theorem certP23411248481 : Nat.Prime 23411248481 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 1187, 123269]
  · decide
  · simp [certP2, certP5, certP1187, certP123269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP140467490887 : Nat.Prime 140467490887 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 23411248481]
  · decide
  · simp [certP2, certP3, certP23411248481]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP180922128262457 : Nat.Prime 180922128262457 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 23, 140467490887]
  · decide
  · simp [certP2, certP7, certP23, certP140467490887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row568 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (568*q^2) := by
  apply repeatCertificate 568 2 284 241127 280 4653056 8 [(1613,1), (8069,1), (2216701,1), (180922128262457,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP1613, certP8069, certP2216701, certP180922128262457]
  · decide +kernel
private theorem certP773 : Nat.Prime 773 := by norm_num
private theorem certP601 : Nat.Prime 601 := by norm_num
private theorem certP10973 : Nat.Prime 10973 := by norm_num
private theorem certP1966207 : Nat.Prime 1966207 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 11, 31, 31, 31]
  · decide
  · simp [certP2, certP3, certP11, certP31]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11797243 : Nat.Prime 11797243 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 1966207]
  · decide
  · simp [certP2, certP3, certP1966207]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP617 : Nat.Prime 617 := by norm_num
private theorem certP26556330319 : Nat.Prime 26556330319 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 617, 859, 1193]
  · decide
  · simp [certP2, certP3, certP7, certP617, certP859, certP1193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP229128017992333 : Nat.Prime 229128017992333 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 719, 26556330319]
  · decide
  · simp [certP2, certP3, certP719, certP26556330319]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP142609534308466701733645579097 : Nat.Prime 142609534308466701733645579097 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 601, 10973, 11797243, 229128017992333]
  · decide
  · simp [certP2, certP601, certP10973, certP11797243, certP229128017992333]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row569 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (569*q^2) := by
  apply repeatCertificate 569 1 569 482254 568 569 1 [(2,4), (5,1), (773,1), (142609534308466701733645579097,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP773, certP142609534308466701733645579097]
  · decide +kernel
private theorem certP7229 : Nat.Prime 7229 := by norm_num
private theorem certP338231 : Nat.Prime 338231 := by norm_num
private theorem certP2029387 : Nat.Prime 2029387 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 338231]
  · decide
  · simp [certP2, certP3, certP338231]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1367 : Nat.Prime 1367 := by norm_num
private theorem certP241907 : Nat.Prime 241907 := by norm_num
private theorem certP200298997 : Nat.Prime 200298997 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 23, 241907]
  · decide
  · simp [certP2, certP3, certP23, certP241907]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP41618926792649 : Nat.Prime 41618926792649 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 19, 1367, 200298997]
  · decide
  · simp [certP2, certP19, certP1367, certP200298997]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27109215251360920652455318801 : Nat.Prime 27109215251360920652455318801 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 5, 5, 37, 7229, 2029387, 41618926792649]
  · decide
  · simp [certP2, certP3, certP5, certP37, certP7229, certP2029387, certP41618926792649]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row570 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (570*q^2) := by
  apply repeatCertificate 570 2 285 241127 144 23085 5 [(2,4), (27109215251360920652455318801,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP27109215251360920652455318801]
  · decide +kernel
private theorem certP613 : Nat.Prime 613 := by norm_num
private theorem certP3739 : Nat.Prime 3739 := by norm_num
private theorem certP2707037 : Nat.Prime 2707037 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 181, 3739]
  · decide
  · simp [certP2, certP181, certP3739]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1487 : Nat.Prime 1487 := by norm_num
private theorem certP4519 : Nat.Prime 4519 := by norm_num
private theorem certP685733 : Nat.Prime 685733 := by norm_num
private theorem certP65743965643 : Nat.Prime 65743965643 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 19, 29, 29, 685733]
  · decide
  · simp [certP2, certP3, certP19, certP29, certP685733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5522290129518077237501 : Nat.Prime 5522290129518077237501 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 5, 5, 5, 5, 1487, 4519, 65743965643]
  · decide
  · simp [certP2, certP5, certP1487, certP4519, certP65743965643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row571 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (571*q^2) := by
  apply repeatCertificate 571 1 571 482254 570 571 1 [(2,4), (61,1), (613,1), (2707037,1), (5522290129518077237501,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP613, certP2707037, certP5522290129518077237501]
  · decide +kernel
private theorem certP297509 : Nat.Prime 297509 := by norm_num
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP1319 : Nat.Prime 1319 := by norm_num
private theorem certP4507 : Nat.Prime 4507 := by norm_num
private theorem certP549319 : Nat.Prime 549319 := by norm_num
private theorem certP12085019 : Nat.Prime 12085019 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 549319]
  · decide
  · simp [certP2, certP11, certP549319]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP65262614179355765633 : Nat.Prime 65262614179355765633 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 47, 151, 1319, 4507, 12085019]
  · decide
  · simp [certP2, certP47, certP151, certP1319, certP4507, certP12085019]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row572 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (572*q^2) := by
  apply repeatCertificate 572 2 286 241127 240 73216 9 [(73,1), (181,1), (297509,1), (65262614179355765633,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP73, certP181, certP297509, certP65262614179355765633]
  · decide +kernel
private theorem certP4481 : Nat.Prime 4481 := by norm_num
private theorem certP342343 : Nat.Prime 342343 := by norm_num
private theorem certP827 : Nat.Prime 827 := by norm_num
private theorem certP4363 : Nat.Prime 4363 := by norm_num
private theorem certP22441 : Nat.Prime 22441 := by norm_num
private theorem certP587460499 : Nat.Prime 587460499 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 4363, 22441]
  · decide
  · simp [certP2, certP3, certP4363, certP22441]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP172955420431589 : Nat.Prime 172955420431589 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 89, 827, 587460499]
  · decide
  · simp [certP2, certP89, certP827, certP587460499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP114150577484848741 : Nat.Prime 114150577484848741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 11, 172955420431589]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP172955420431589]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP38712874973151269981187074321 : Nat.Prime 38712874973151269981187074321 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 7, 29, 61, 342343, 114150577484848741]
  · decide
  · simp [certP2, certP5, certP7, certP29, certP61, certP342343, certP114150577484848741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row573 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (573*q^2) := by
  apply repeatCertificate 573 1 573 482254 380 573 1 [(2,4), (4481,1), (38712874973151269981187074321,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP4481, certP38712874973151269981187074321]
  · decide +kernel
private theorem certP1097 : Nat.Prime 1097 := by norm_num
private theorem certP470597 : Nat.Prime 470597 := by norm_num
private theorem certP56471641 : Nat.Prime 56471641 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 5, 470597]
  · decide
  · simp [certP2, certP3, certP5, certP470597]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2791 : Nat.Prime 2791 := by norm_num
private theorem certP18461 : Nat.Prime 18461 := by norm_num
private theorem certP346797417089 : Nat.Prime 346797417089 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 2, 2, 2, 17, 89, 97, 18461]
  · decide
  · simp [certP2, certP17, certP89, certP97, certP18461]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP135507622753355861 : Nat.Prime 135507622753355861 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 2791, 346797417089]
  · decide
  · simp [certP2, certP5, certP7, certP2791, certP346797417089]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row574 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (574*q^2) := by
  apply repeatCertificate 574 2 287 241127 240 287 1 [(2,4), (17,1), (29,1), (1097,1), (56471641,1), (135507622753355861,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP29, certP1097, certP56471641, certP135507622753355861]
  · decide +kernel
private theorem certP15913 : Nat.Prime 15913 := by norm_num
private theorem certP43951 : Nat.Prime 43951 := by norm_num
private theorem certP172050496699 : Nat.Prime 172050496699 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 41, 15913, 43951]
  · decide
  · simp [certP2, certP3, certP41, certP15913, certP43951]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53335653976691 : Nat.Prime 53335653976691 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 31, 172050496699]
  · decide
  · simp [certP2, certP5, certP31, certP172050496699]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP81070194044570321 : Nat.Prime 81070194044570321 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 19, 53335653976691]
  · decide
  · simp [certP2, certP5, certP19, certP53335653976691]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP76368122789985242383 : Nat.Prime 76368122789985242383 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 157, 81070194044570321]
  · decide
  · simp [certP2, certP3, certP157, certP81070194044570321]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2415676460092813187059057 : Nat.Prime 2415676460092813187059057 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 659, 76368122789985242383]
  · decide
  · simp [certP2, certP3, certP659, certP76368122789985242383]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row575 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (575*q^2) := by
  apply repeatCertificate 575 1 575 482254 440 359375 3 [(2,4), (101,1), (1693,1), (2415676460092813187059057,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP101, certP1693, certP2415676460092813187059057]
  · decide +kernel
private theorem certP433 : Nat.Prime 433 := by norm_num
private theorem certP7603 : Nat.Prime 7603 := by norm_num
private theorem certP6451 : Nat.Prime 6451 := by norm_num
private theorem certP24181 : Nat.Prime 24181 := by norm_num
private theorem certP3431815883 : Nat.Prime 3431815883 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 6451, 24181]
  · decide
  · simp [certP2, certP11, certP6451, certP24181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP452999696557 : Nat.Prime 452999696557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 3431815883]
  · decide
  · simp [certP2, certP3, certP11, certP3431815883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1212343155908850593 : Nat.Prime 1212343155908850593 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 11, 7603, 452999696557]
  · decide
  · simp [certP2, certP11, certP7603, certP452999696557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row576 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (576*q^2) := by
  apply repeatCertificate 576 2 288 241127 192 1565515579392 7 [(17,1), (433,1), (1212343155908850593,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP433, certP1212343155908850593]
  · decide +kernel
theorem range513_576 (s : ℕ) (lo : 513 ≤ s) (hi : s ≤ 576) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row513
  · exact row514
  · exact row515
  · exact row516
  · exact row517
  · exact row518
  · exact row519
  · exact row520
  · exact row521
  · exact row522
  · exact row523
  · exact row524
  · exact row525
  · exact row526
  · exact row527
  · exact row528
  · exact row529
  · exact row530
  · exact row531
  · exact row532
  · exact row533
  · exact row534
  · exact row535
  · exact row536
  · exact row537
  · exact row538
  · exact row539
  · exact row540
  · exact row541
  · exact row542
  · exact row543
  · exact row544
  · exact row545
  · exact row546
  · exact row547
  · exact row548
  · exact row549
  · exact row550
  · exact row551
  · exact row552
  · exact row553
  · exact row554
  · exact row555
  · exact row556
  · exact row557
  · exact row558
  · exact row559
  · exact row560
  · exact row561
  · exact row562
  · exact row563
  · exact row564
  · exact row565
  · exact row566
  · exact row567
  · exact row568
  · exact row569
  · exact row570
  · exact row571
  · exact row572
  · exact row573
  · exact row574
  · exact row575
  · exact row576
end TotientCounterexample.RepeatedRange_513_576
#print axioms TotientCounterexample.RepeatedRange_513_576.range513_576
