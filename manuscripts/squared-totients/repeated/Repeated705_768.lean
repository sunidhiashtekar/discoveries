import Repeated
namespace TotientCounterexample.RepeatedRange_705_768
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
private theorem certP397697 : Nat.Prime 397697 := by norm_num
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP271 : Nat.Prime 271 := by norm_num
private theorem certP7793 : Nat.Prime 7793 := by norm_num
private theorem certP194295077 : Nat.Prime 194295077 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 271, 7793]
  · decide
  · simp [certP2, certP23, certP271, certP7793]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP237203 : Nat.Prime 237203 := by norm_num
private theorem certP636652853 : Nat.Prime 636652853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 61, 237203]
  · decide
  · simp [certP2, certP11, certP61, certP237203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP1459 : Nat.Prime 1459 := by norm_num
private theorem certP3931 : Nat.Prime 3931 := by norm_num
private theorem certP4634145833 : Nat.Prime 4634145833 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 101, 1459, 3931]
  · decide
  · simp [certP2, certP101, certP1459, certP3931]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row705 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (705*q^2) := by
  apply repeatCertificate 705 1 705 482254 368 705 1 [(2,4), (397697,1), (194295077,1), (636652853,1), (4634145833,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP397697, certP194295077, certP636652853, certP4634145833]
  · decide +kernel
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP36713 : Nat.Prime 36713 := by norm_num
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP479 : Nat.Prime 479 := by norm_num
private theorem certP1785713 : Nat.Prime 1785713 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 233, 479]
  · decide
  · simp [certP2, certP233, certP479]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3571427 : Nat.Prime 3571427 := by
  apply prime_of_lucas_residues _ 2 [2, 1785713]
  · decide
  · simp [certP2, certP1785713]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP71428541 : Nat.Prime 71428541 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 3571427]
  · decide
  · simp [certP2, certP5, certP3571427]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP5351 : Nat.Prime 5351 := by norm_num
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP46771 : Nat.Prime 46771 := by norm_num
private theorem certP2712719 : Nat.Prime 2712719 := by
  apply prime_of_lucas_residues _ 7 [2, 29, 46771]
  · decide
  · simp [certP2, certP29, certP46771]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15851209230949 : Nat.Prime 15851209230949 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 13, 5351, 2712719]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP5351, certP2712719]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1331501575399717 : Nat.Prime 1331501575399717 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 15851209230949]
  · decide
  · simp [certP2, certP3, certP7, certP15851209230949]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row706 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (706*q^2) := by
  apply repeatCertificate 706 2 353 241127 352 353 1 [(2,4), (37,1), (101,1), (36713,1), (71428541,1), (1331501575399717,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP101, certP36713, certP71428541, certP1331501575399717]
  · decide +kernel
private theorem certP3373 : Nat.Prime 3373 := by norm_num
private theorem certP24710599 : Nat.Prime 24710599 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 11, 37, 3373]
  · decide
  · simp [certP2, certP3, certP11, certP37, certP3373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP98842397 : Nat.Prime 98842397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 24710599]
  · decide
  · simp [certP2, certP24710599]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP251 : Nat.Prime 251 := by norm_num
private theorem certP710459 : Nat.Prime 710459 := by norm_num
private theorem certP183377 : Nat.Prime 183377 := by norm_num
private theorem certP1467017 : Nat.Prime 1467017 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 183377]
  · decide
  · simp [certP2, certP183377]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP6803 : Nat.Prime 6803 := by norm_num
private theorem certP4938979 : Nat.Prime 4938979 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 11, 11, 6803]
  · decide
  · simp [certP2, certP3, certP11, certP6803]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP404996279 : Nat.Prime 404996279 := by
  apply prime_of_lucas_residues _ 7 [2, 41, 4938979]
  · decide
  · simp [certP2, certP41, certP4938979]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8052162181026832189337813 : Nat.Prime 8052162181026832189337813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 19, 251, 710459, 1467017, 404996279]
  · decide
  · simp [certP2, certP19, certP251, certP710459, certP1467017, certP404996279]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row707 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (707*q^2) := by
  apply repeatCertificate 707 1 707 482254 600 707 1 [(2,4), (98842397,1), (8052162181026832189337813,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP98842397, certP8052162181026832189337813]
  · decide +kernel
private theorem certP1051 : Nat.Prime 1051 := by norm_num
private theorem certP4987 : Nat.Prime 4987 := by norm_num
private theorem certP20965349 : Nat.Prime 20965349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1051, 4987]
  · decide
  · simp [certP2, certP1051, certP4987]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP4451 : Nat.Prime 4451 := by norm_num
private theorem certP231611 : Nat.Prime 231611 := by norm_num
private theorem certP1389667 : Nat.Prime 1389667 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 231611]
  · decide
  · simp [certP2, certP3, certP231611]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP441307 : Nat.Prime 441307 := by norm_num
private theorem certP319506269 : Nat.Prime 319506269 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 181, 441307]
  · decide
  · simp [certP2, certP181, certP441307]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15984263459607229 : Nat.Prime 15984263459607229 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 3, 1389667, 319506269]
  · decide
  · simp [certP2, certP3, certP1389667, certP319506269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20205451691074144463237 : Nat.Prime 20205451691074144463237 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 71, 4451, 15984263459607229]
  · decide
  · simp [certP2, certP71, certP4451, certP15984263459607229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row708 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (708*q^2) := by
  apply repeatCertificate 708 2 354 241127 232 90624 9 [(20965349,1), (20205451691074144463237,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP20965349, certP20205451691074144463237]
  · decide +kernel
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP10789 : Nat.Prime 10789 := by norm_num
private theorem certP126041 : Nat.Prime 126041 := by norm_num
private theorem certP428539 : Nat.Prime 428539 := by norm_num
private theorem certP5142469 : Nat.Prime 5142469 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 428539]
  · decide
  · simp [certP2, certP3, certP428539]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP61709629 : Nat.Prime 61709629 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5142469]
  · decide
  · simp [certP2, certP3, certP5142469]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP211 : Nat.Prime 211 := by norm_num
private theorem certP809 : Nat.Prime 809 := by norm_num
private theorem certP1423 : Nat.Prime 1423 := by norm_num
private theorem certP9433 : Nat.Prime 9433 := by norm_num
private theorem certP18330558545129 : Nat.Prime 18330558545129 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 211, 809, 1423, 9433]
  · decide
  · simp [certP2, certP211, certP809, certP1423, certP9433]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row709 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (709*q^2) := by
  apply repeatCertificate 709 1 709 482254 708 709 1 [(2,4), (5,1), (173,1), (10789,1), (126041,1), (61709629,1), (18330558545129,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP173, certP10789, certP126041, certP61709629, certP18330558545129]
  · decide +kernel
private theorem certP293 : Nat.Prime 293 := by norm_num
private theorem certP239 : Nat.Prime 239 := by norm_num
private theorem certP1117 : Nat.Prime 1117 := by norm_num
private theorem certP33923 : Nat.Prime 33923 := by norm_num
private theorem certP36224743397 : Nat.Prime 36224743397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 239, 1117, 33923]
  · decide
  · simp [certP2, certP239, certP1117, certP33923]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP289797947177 : Nat.Prime 289797947177 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 36224743397]
  · decide
  · simp [certP2, certP36224743397]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1097 : Nat.Prime 1097 := by norm_num
private theorem certP25537 : Nat.Prime 25537 := by norm_num
private theorem certP19385749589 : Nat.Prime 19385749589 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 173, 1097, 25537]
  · decide
  · simp [certP2, certP173, certP1097, certP25537]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2558918945749 : Nat.Prime 2558918945749 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 19385749589]
  · decide
  · simp [certP2, certP3, certP11, certP19385749589]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row710 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (710*q^2) := by
  apply repeatCertificate 710 2 355 241127 280 1109375 6 [(2,4), (13,1), (293,1), (289797947177,1), (2558918945749,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP293, certP289797947177, certP2558918945749]
  · decide +kernel
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP35227 : Nat.Prime 35227 := by norm_num
private theorem certP41567861 : Nat.Prime 41567861 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 59, 35227]
  · decide
  · simp [certP2, certP5, certP59, certP35227]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP21991 : Nat.Prime 21991 := by norm_num
private theorem certP50271427 : Nat.Prime 50271427 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 127, 21991]
  · decide
  · simp [certP2, certP3, certP127, certP21991]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP82811 : Nat.Prime 82811 := by norm_num
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP367 : Nat.Prime 367 := by norm_num
private theorem certP88849967 : Nat.Prime 88849967 := by
  apply prime_of_lucas_residues _ 5 [2, 19, 23, 277, 367]
  · decide
  · simp [certP2, certP19, certP23, certP277, certP367]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1479539296497371148797 : Nat.Prime 1479539296497371148797 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 50271427, 82811, 88849967]
  · decide
  · simp [certP2, certP50271427, certP82811, certP88849967]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row711 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (711*q^2) := by
  apply repeatCertificate 711 1 711 482254 468 4664871 5 [(2,4), (41567861,1), (1479539296497371148797,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41567861, certP1479539296497371148797]
  · decide +kernel
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP15017 : Nat.Prime 15017 := by norm_num
private theorem certP43067 : Nat.Prime 43067 := by norm_num
private theorem certP3677921801 : Nat.Prime 3677921801 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 7, 61, 43067]
  · decide
  · simp [certP2, certP5, certP7, certP61, certP43067]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP5827 : Nat.Prime 5827 := by norm_num
private theorem certP6269 : Nat.Prime 6269 := by norm_num
private theorem certP1904061729413 : Nat.Prime 1904061729413 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 83, 157, 5827, 6269]
  · decide
  · simp [certP2, certP83, certP157, certP5827, certP6269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row712 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (712*q^2) := by
  apply repeatCertificate 712 2 356 241127 352 1458176 7 [(17,1), (29,1), (15017,1), (3677921801,1), (1904061729413,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP29, certP15017, certP3677921801, certP1904061729413]
  · decide +kernel
private theorem certP331333 : Nat.Prime 331333 := by norm_num
private theorem certP3389 : Nat.Prime 3389 := by norm_num
private theorem certP33809 : Nat.Prime 33809 := by norm_num
private theorem certP21839 : Nat.Prime 21839 := by norm_num
private theorem certP66617 : Nat.Prime 66617 := by norm_num
private theorem certP164963 : Nat.Prime 164963 := by norm_num
private theorem certP479992399988939 : Nat.Prime 479992399988939 := by
  apply prime_of_lucas_residues _ 2 [2, 21839, 66617, 164963]
  · decide
  · simp [certP2, certP21839, certP66617, certP164963]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19138923176850555655907173 : Nat.Prime 19138923176850555655907173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 29, 3389, 33809, 479992399988939]
  · decide
  · simp [certP2, certP3, certP29, certP3389, certP33809, certP479992399988939]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row713 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (713*q^2) := by
  apply repeatCertificate 713 1 713 482254 660 713 1 [(2,4), (13,2), (331333,1), (19138923176850555655907173,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP331333, certP19138923176850555655907173]
  · decide +kernel
private theorem certP1231 : Nat.Prime 1231 := by norm_num
private theorem certP8753 : Nat.Prime 8753 := by norm_num
private theorem certP13049 : Nat.Prime 13049 := by norm_num
private theorem certP2249635699313 : Nat.Prime 2249635699313 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 1231, 8753, 13049]
  · decide
  · simp [certP2, certP1231, certP8753, certP13049]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP1193 : Nat.Prime 1193 := by norm_num
private theorem certP4507 : Nat.Prime 4507 := by norm_num
private theorem certP941422087889 : Nat.Prime 941422087889 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 31, 353, 1193, 4507]
  · decide
  · simp [certP2, certP31, certP353, certP1193, certP4507]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22594130109337 : Nat.Prime 22594130109337 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 941422087889]
  · decide
  · simp [certP2, certP3, certP941422087889]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row714 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (714*q^2) := by
  apply repeatCertificate 714 2 357 241127 192 28917 5 [(2,4), (5,1), (277,1), (2249635699313,1), (22594130109337,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP277, certP2249635699313, certP22594130109337]
  · decide +kernel
private theorem certP34841 : Nat.Prime 34841 := by norm_num
private theorem certP1453 : Nat.Prime 1453 := by norm_num
private theorem certP96079 : Nat.Prime 96079 := by norm_num
private theorem certP174224278177 : Nat.Prime 174224278177 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 13, 1453, 96079]
  · decide
  · simp [certP2, certP3, certP13, certP1453, certP96079]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP571 : Nat.Prime 571 := by norm_num
private theorem certP797 : Nat.Prime 797 := by norm_num
private theorem certP2749 : Nat.Prime 2749 := by norm_num
private theorem certP15012409957 : Nat.Prime 15012409957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 571, 797, 2749]
  · decide
  · simp [certP2, certP3, certP571, certP797, certP2749]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22878912774469 : Nat.Prime 22878912774469 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 127, 15012409957]
  · decide
  · simp [certP2, certP3, certP127, certP15012409957]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row715 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (715*q^2) := by
  apply repeatCertificate 715 1 715 482254 480 2234375 6 [(2,4), (34841,1), (174224278177,1), (22878912774469,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP34841, certP174224278177, certP22878912774469]
  · decide +kernel
private theorem certP82073 : Nat.Prime 82073 := by norm_num
private theorem certP199 : Nat.Prime 199 := by norm_num
private theorem certP7937 : Nat.Prime 7937 := by norm_num
private theorem certP6463162597 : Nat.Prime 6463162597 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 31, 199, 7937]
  · decide
  · simp [certP2, certP3, certP11, certP31, certP199, certP7937]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP859 : Nat.Prime 859 := by norm_num
private theorem certP29231 : Nat.Prime 29231 := by norm_num
private theorem certP3566183 : Nat.Prime 3566183 := by
  apply prime_of_lucas_residues _ 5 [2, 61, 29231]
  · decide
  · simp [certP2, certP61, certP29231]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP91900535911 : Nat.Prime 91900535911 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 5, 859, 3566183]
  · decide
  · simp [certP2, certP3, certP5, certP859, certP3566183]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8087247160169 : Nat.Prime 8087247160169 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 91900535911]
  · decide
  · simp [certP2, certP11, certP91900535911]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row716 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (716*q^2) := by
  apply repeatCertificate 716 2 358 241127 356 733184 12 [(5,2), (82073,1), (6463162597,1), (8087247160169,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP82073, certP6463162597, certP8087247160169]
  · decide +kernel
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP104089 : Nat.Prime 104089 := by norm_num
private theorem certP617 : Nat.Prime 617 := by norm_num
private theorem certP587 : Nat.Prime 587 := by norm_num
private theorem certP3571 : Nat.Prime 3571 := by norm_num
private theorem certP1087 : Nat.Prime 1087 := by norm_num
private theorem certP1249 : Nat.Prime 1249 := by norm_num
private theorem certP21722609 : Nat.Prime 21722609 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 1087, 1249]
  · decide
  · simp [certP2, certP1087, certP1249]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1092826400779033 : Nat.Prime 1092826400779033 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 587, 3571, 21722609]
  · decide
  · simp [certP2, certP3, certP587, certP3571, certP21722609]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP616232392891383858885121 : Nat.Prime 616232392891383858885121 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 17, 617, 1092826400779033]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP17, certP617, certP1092826400779033]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row717 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (717*q^2) := by
  apply repeatCertificate 717 1 717 482254 476 717 1 [(2,4), (61,1), (109,1), (104089,1), (616232392891383858885121,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP109, certP104089, certP616232392891383858885121]
  · decide +kernel
private theorem certP937 : Nat.Prime 937 := by norm_num
private theorem certP37717 : Nat.Prime 37717 := by norm_num
private theorem certP682303 : Nat.Prime 682303 := by norm_num
private theorem certP8187637 : Nat.Prime 8187637 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 682303]
  · decide
  · simp [certP2, certP3, certP682303]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1069 : Nat.Prime 1069 := by norm_num
private theorem certP2203 : Nat.Prime 2203 := by norm_num
private theorem certP35759 : Nat.Prime 35759 := by norm_num
private theorem certP7073866406293 : Nat.Prime 7073866406293 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 7, 1069, 2203, 35759]
  · decide
  · simp [certP2, certP3, certP7, certP1069, certP2203, certP35759]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP48243768890918261 : Nat.Prime 48243768890918261 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 11, 31, 7073866406293]
  · decide
  · simp [certP2, certP5, certP11, certP31, certP7073866406293]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row718 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (718*q^2) := by
  apply repeatCertificate 718 2 359 241127 358 359 1 [(2,4), (937,1), (37717,1), (8187637,1), (48243768890918261,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP937, certP37717, certP8187637, certP48243768890918261]
  · decide +kernel
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP12637 : Nat.Prime 12637 := by norm_num
private theorem certP26916811 : Nat.Prime 26916811 := by
  apply prime_of_lucas_residues _ 14 [2, 3, 5, 71, 12637]
  · decide
  · simp [certP2, certP3, certP5, certP71, certP12637]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3553019053 : Nat.Prime 3553019053 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 26916811]
  · decide
  · simp [certP2, certP3, certP11, certP26916811]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP190823 : Nat.Prime 190823 := by norm_num
private theorem certP36011 : Nat.Prime 36011 := by norm_num
private theorem certP311 : Nat.Prime 311 := by norm_num
private theorem certP2267 : Nat.Prime 2267 := by norm_num
private theorem certP12752709257 : Nat.Prime 12752709257 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 17, 19, 311, 2267]
  · decide
  · simp [certP2, certP7, certP17, certP19, certP311, certP2267]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP701065097602963436969 : Nat.Prime 701065097602963436969 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 190823, 36011, 12752709257]
  · decide
  · simp [certP2, certP190823, certP36011, certP12752709257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row719 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (719*q^2) := by
  apply repeatCertificate 719 1 719 482254 718 719 1 [(2,4), (5,1), (113,1), (3553019053,1), (701065097602963436969,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP113, certP3553019053, certP701065097602963436969]
  · decide +kernel
private theorem certP7069 : Nat.Prime 7069 := by norm_num
private theorem certP701 : Nat.Prime 701 := by norm_num
private theorem certP427283 : Nat.Prime 427283 := by norm_num
private theorem certP1395506279 : Nat.Prime 1395506279 := by
  apply prime_of_lucas_residues _ 13 [2, 23, 71, 427283]
  · decide
  · simp [certP2, certP23, certP71, certP427283]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3912999606317 : Nat.Prime 3912999606317 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 701, 1395506279]
  · decide
  · simp [certP2, certP701, certP1395506279]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP82814723668092989 : Nat.Prime 82814723668092989 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 13, 37, 3912999606317]
  · decide
  · simp [certP2, certP11, certP13, certP37, certP3912999606317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2495373253566977944549 : Nat.Prime 2495373253566977944549 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 3, 3, 3, 3, 31, 82814723668092989]
  · decide
  · simp [certP2, certP3, certP31, certP82814723668092989]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row720 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (720*q^2) := by
  apply repeatCertificate 720 2 360 241127 192 1911029760 7 [(7069,1), (2495373253566977944549,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP7069, certP2495373253566977944549]
  · decide +kernel
private theorem certP1637 : Nat.Prime 1637 := by norm_num
private theorem certP4806233 : Nat.Prime 4806233 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 367, 1637]
  · decide
  · simp [certP2, certP367, certP1637]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP810583 : Nat.Prime 810583 := by norm_num
private theorem certP53498479 : Nat.Prime 53498479 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 11, 810583]
  · decide
  · simp [certP2, certP3, certP11, certP810583]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP641981749 : Nat.Prime 641981749 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 53498479]
  · decide
  · simp [certP2, certP3, certP53498479]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP20507 : Nat.Prime 20507 := by norm_num
private theorem certP4909 : Nat.Prime 4909 := by norm_num
private theorem certP7481317 : Nat.Prime 7481317 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 127, 4909]
  · decide
  · simp [certP2, certP3, certP127, certP4909]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP279158813114138021 : Nat.Prime 279158813114138021 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 41, 317, 20507, 7481317]
  · decide
  · simp [certP2, certP5, certP7, certP41, certP317, certP20507, certP7481317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row721 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (721*q^2) := by
  apply repeatCertificate 721 1 721 482254 612 721 1 [(2,4), (4806233,1), (641981749,1), (279158813114138021,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP4806233, certP641981749, certP279158813114138021]
  · decide +kernel
private theorem certP2957 : Nat.Prime 2957 := by norm_num
private theorem certP1439 : Nat.Prime 1439 := by norm_num
private theorem certP4034957 : Nat.Prime 4034957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 701, 1439]
  · decide
  · simp [certP2, certP701, certP1439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2927 : Nat.Prime 2927 := by norm_num
private theorem certP227 : Nat.Prime 227 := by norm_num
private theorem certP24877 : Nat.Prime 24877 := by norm_num
private theorem certP11294159 : Nat.Prime 11294159 := by
  apply prime_of_lucas_residues _ 7 [2, 227, 24877]
  · decide
  · simp [certP2, certP227, certP24877]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1897418713 : Nat.Prime 1897418713 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 7, 11294159]
  · decide
  · simp [certP2, certP3, certP7, certP11294159]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11107489145903 : Nat.Prime 11107489145903 := by
  apply prime_of_lucas_residues _ 5 [2, 2927, 1897418713]
  · decide
  · simp [certP2, certP2927, certP1897418713]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5831211710655915067996469 : Nat.Prime 5831211710655915067996469 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 2957, 4034957, 11107489145903]
  · decide
  · simp [certP2, certP11, certP2957, certP4034957, certP11107489145903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row722 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (722*q^2) := by
  apply repeatCertificate 722 2 361 241127 342 47045881 3 [(2,4), (17,1), (5831211710655915067996469,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP5831211710655915067996469]
  · decide +kernel
private theorem certP703733 : Nat.Prime 703733 := by norm_num
private theorem certP69767 : Nat.Prime 69767 := by norm_num
private theorem certP3906953 : Nat.Prime 3906953 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 69767]
  · decide
  · simp [certP2, certP7, certP69767]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP719 : Nat.Prime 719 := by norm_num
private theorem certP283 : Nat.Prime 283 := by norm_num
private theorem certP1109 : Nat.Prime 1109 := by norm_num
private theorem certP35778559 : Nat.Prime 35778559 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 19, 283, 1109]
  · decide
  · simp [certP2, certP3, certP19, certP283, certP1109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP205798271369 : Nat.Prime 205798271369 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 719, 35778559]
  · decide
  · simp [certP2, certP719, certP35778559]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP455072921442005221288861 : Nat.Prime 455072921442005221288861 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 3906953, 9433, 205798271369]
  · decide
  · simp [certP2, certP3, certP5, certP3906953, certP9433, certP205798271369]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row723 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (723*q^2) := by
  apply repeatCertificate 723 1 723 482254 480 58563 5 [(2,4), (17,1), (703733,1), (455072921442005221288861,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP703733, certP455072921442005221288861]
  · decide +kernel
private theorem certP14081 : Nat.Prime 14081 := by norm_num
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP6967 : Nat.Prime 6967 := by norm_num
private theorem certP1072919 : Nat.Prime 1072919 := by
  apply prime_of_lucas_residues _ 7 [2, 7, 11, 6967]
  · decide
  · simp [certP2, certP7, certP11, certP6967]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11651900341 : Nat.Prime 11651900341 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 181, 1072919]
  · decide
  · simp [certP2, certP3, certP5, certP181, certP1072919]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP419249 : Nat.Prime 419249 := by norm_num
private theorem certP53663873 : Nat.Prime 53663873 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 419249]
  · decide
  · simp [certP2, certP419249]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP515817147277 : Nat.Prime 515817147277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 89, 53663873]
  · decide
  · simp [certP2, certP3, certP89, certP53663873]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP63708649939055549327444201 : Nat.Prime 63708649939055549327444201 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 53, 11651900341, 515817147277]
  · decide
  · simp [certP2, certP5, certP53, certP11651900341, certP515817147277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row724 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (724*q^2) := by
  apply repeatCertificate 724 2 362 241127 360 92672 9 [(14081,1), (63708649939055549327444201,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP14081, certP63708649939055549327444201]
  · decide +kernel
private theorem certP137321 : Nat.Prime 137321 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP499 : Nat.Prime 499 := by norm_num
private theorem certP907 : Nat.Prime 907 := by norm_num
private theorem certP61552649 : Nat.Prime 61552649 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 499, 907]
  · decide
  · simp [certP2, certP17, certP499, certP907]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2435022794441 : Nat.Prime 2435022794441 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 23, 43, 61552649]
  · decide
  · simp [certP2, certP5, certP23, certP43, certP61552649]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19559 : Nat.Prime 19559 := by norm_num
private theorem certP337 : Nat.Prime 337 := by norm_num
private theorem certP1024481 : Nat.Prime 1024481 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 2, 5, 19, 337]
  · decide
  · simp [certP2, certP5, certP19, certP337]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3206051820641 : Nat.Prime 3206051820641 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 2, 5, 19559, 1024481]
  · decide
  · simp [certP2, certP5, certP19559, certP1024481]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row725 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (725*q^2) := by
  apply repeatCertificate 725 1 725 482254 560 453125 3 [(2,4), (137321,1), (2435022794441,1), (3206051820641,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP137321, certP2435022794441, certP3206051820641]
  · decide +kernel
private theorem certP373 : Nat.Prime 373 := by norm_num
private theorem certP115363 : Nat.Prime 115363 := by norm_num
private theorem certP32993819 : Nat.Prime 32993819 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 13, 115363]
  · decide
  · simp [certP2, certP11, certP13, certP115363]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP65987639 : Nat.Prime 65987639 := by
  apply prime_of_lucas_residues _ 7 [2, 32993819]
  · decide
  · simp [certP2, certP32993819]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP131975279 : Nat.Prime 131975279 := by
  apply prime_of_lucas_residues _ 7 [2, 65987639]
  · decide
  · simp [certP2, certP65987639]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1019 : Nat.Prime 1019 := by norm_num
private theorem certP3301561 : Nat.Prime 3301561 := by
  apply prime_of_lucas_residues _ 22 [2, 2, 2, 3, 3, 3, 3, 5, 1019]
  · decide
  · simp [certP2, certP3, certP5, certP1019]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP59428099 : Nat.Prime 59428099 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3301561]
  · decide
  · simp [certP2, certP3, certP3301561]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1205914984909 : Nat.Prime 1205914984909 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 19, 89, 59428099]
  · decide
  · simp [certP2, certP3, certP19, certP89, certP59428099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP43289062910751729574193 : Nat.Prime 43289062910751729574193 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 17, 131975279, 1205914984909]
  · decide
  · simp [certP2, certP17, certP131975279, certP1205914984909]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row726 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (726*q^2) := by
  apply repeatCertificate 726 2 363 241127 220 5314683 3 [(2,4), (29,1), (373,1), (43289062910751729574193,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP373, certP43289062910751729574193]
  · decide +kernel
private theorem certP593 : Nat.Prime 593 := by norm_num
private theorem certP1223 : Nat.Prime 1223 := by norm_num
private theorem certP5879 : Nat.Prime 5879 := by norm_num
private theorem certP3391 : Nat.Prime 3391 := by norm_num
private theorem certP1220761 : Nat.Prime 1220761 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 5, 3391]
  · decide
  · simp [certP2, certP3, certP5, certP3391]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP182503 : Nat.Prime 182503 := by norm_num
private theorem certP7665127 : Nat.Prime 7665127 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 7, 182503]
  · decide
  · simp [certP2, certP3, certP7, certP182503]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP229953811 : Nat.Prime 229953811 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 7665127]
  · decide
  · simp [certP2, certP3, certP5, certP7665127]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1559086838581 : Nat.Prime 1559086838581 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 5, 113, 229953811]
  · decide
  · simp [certP2, certP3, certP5, certP113, certP229953811]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2480846689174838961770446147337 : Nat.Prime 2480846689174838961770446147337 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 31, 43, 1223, 5879, 1220761, 1559086838581]
  · decide
  · simp [certP2, certP17, certP31, certP43, certP1223, certP5879, certP1220761, certP1559086838581]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row727 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (727*q^2) := by
  apply repeatCertificate 727 1 727 482254 726 727 1 [(2,4), (593,1), (2480846689174838961770446147337,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP593, certP2480846689174838961770446147337]
  · decide +kernel
private theorem certP99877 : Nat.Prime 99877 := by norm_num
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP4259 : Nat.Prime 4259 := by norm_num
private theorem certP105469877 : Nat.Prime 105469877 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 41, 151, 4259]
  · decide
  · simp [certP2, certP41, certP151, certP4259]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3169 : Nat.Prime 3169 := by norm_num
private theorem certP1279 : Nat.Prime 1279 := by norm_num
private theorem certP29443 : Nat.Prime 29443 := by norm_num
private theorem certP20485732769 : Nat.Prime 20485732769 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 17, 1279, 29443]
  · decide
  · simp [certP2, certP17, certP1279, certP29443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3635480080117817 : Nat.Prime 3635480080117817 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 3169, 20485732769]
  · decide
  · simp [certP2, certP7, certP3169, certP20485732769]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row728 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (728*q^2) := by
  apply repeatCertificate 728 2 364 241127 288 1490944 7 [(99877,1), (105469877,1), (3635480080117817,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP99877, certP105469877, certP3635480080117817]
  · decide +kernel
private theorem certP953 : Nat.Prime 953 := by norm_num
private theorem certP42101 : Nat.Prime 42101 := by norm_num
private theorem certP48353 : Nat.Prime 48353 := by norm_num
private theorem certP11155133807 : Nat.Prime 11155133807 := by
  apply prime_of_lucas_residues _ 5 [2, 31, 61, 61, 48353]
  · decide
  · simp [certP2, certP31, certP61, certP48353]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP200792408527 : Nat.Prime 200792408527 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 11155133807]
  · decide
  · simp [certP2, certP3, certP11155133807]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP658599099968561 : Nat.Prime 658599099968561 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 41, 200792408527]
  · decide
  · simp [certP2, certP5, certP41, certP200792408527]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row729 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (729*q^2) := by
  apply repeatCertificate 729 1 729 482254 486 2541865828329 5 [(2,4), (5,1), (953,1), (42101,1), (658599099968561,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP953, certP42101, certP658599099968561]
  · decide +kernel
private theorem certP10613 : Nat.Prime 10613 := by norm_num
private theorem certP191 : Nat.Prime 191 := by norm_num
private theorem certP41281 : Nat.Prime 41281 := by norm_num
private theorem certP283848157 : Nat.Prime 283848157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 191, 41281]
  · decide
  · simp [certP2, certP3, certP191, certP41281]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1543 : Nat.Prime 1543 := by norm_num
private theorem certP15913 : Nat.Prime 15913 := by norm_num
private theorem certP8849 : Nat.Prime 8849 := by norm_num
private theorem certP40882381 : Nat.Prime 40882381 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 7, 11, 8849]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP11, certP8849]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2602245315413 : Nat.Prime 2602245315413 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 15913, 40882381]
  · decide
  · simp [certP2, certP15913, certP40882381]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP192732697040748433 : Nat.Prime 192732697040748433 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 1543, 2602245315413]
  · decide
  · simp [certP2, certP3, certP1543, certP2602245315413]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row730 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (730*q^2) := by
  apply repeatCertificate 730 2 365 241127 288 365 1 [(2,4), (17,1), (10613,1), (283848157,1), (192732697040748433,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP10613, certP283848157, certP192732697040748433]
  · decide +kernel
private theorem certP379 : Nat.Prime 379 := by norm_num
private theorem certP1520549 : Nat.Prime 1520549 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 59, 379]
  · decide
  · simp [certP2, certP17, certP59, certP379]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11719 : Nat.Prime 11719 := by norm_num
private theorem certP155185810561 : Nat.Prime 155185810561 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 11, 11, 19, 11719]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP19, certP11719]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1933 : Nat.Prime 1933 := by norm_num
private theorem certP12149 : Nat.Prime 12149 := by norm_num
private theorem certP425123 : Nat.Prime 425123 := by norm_num
private theorem certP119803149109093 : Nat.Prime 119803149109093 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1933, 12149, 425123]
  · decide
  · simp [certP2, certP3, certP1933, certP12149, certP425123]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row731 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (731*q^2) := by
  apply repeatCertificate 731 1 731 482254 672 731 1 [(2,4), (41,1), (1520549,1), (155185810561,1), (119803149109093,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP1520549, certP155185810561, certP119803149109093]
  · decide +kernel
private theorem certP38593 : Nat.Prime 38593 := by norm_num
private theorem certP400093 : Nat.Prime 400093 := by norm_num
private theorem certP179 : Nat.Prime 179 := by norm_num
private theorem certP1931 : Nat.Prime 1931 := by norm_num
private theorem certP1382597 : Nat.Prime 1382597 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 179, 1931]
  · decide
  · simp [certP2, certP179, certP1931]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP1471 : Nat.Prime 1471 := by norm_num
private theorem certP1029800029 : Nat.Prime 1029800029 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 3, 227, 257, 1471]
  · decide
  · simp [certP2, certP3, certP227, certP257, certP1471]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4119200117 : Nat.Prime 4119200117 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1029800029]
  · decide
  · simp [certP2, certP1029800029]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22780774896655397 : Nat.Prime 22780774896655397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1382597, 4119200117]
  · decide
  · simp [certP2, certP1382597, certP4119200117]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row732 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (732*q^2) := by
  apply repeatCertificate 732 2 366 241127 240 7589376 9 [(17,1), (38593,1), (400093,1), (22780774896655397,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP38593, certP400093, certP22780774896655397]
  · decide +kernel
private theorem certP15161 : Nat.Prime 15161 := by norm_num
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP17401 : Nat.Prime 17401 := by norm_num
private theorem certP13433573 : Nat.Prime 13433573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 193, 17401]
  · decide
  · simp [certP2, certP193, certP17401]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26867147 : Nat.Prime 26867147 := by
  apply prime_of_lucas_residues _ 2 [2, 13433573]
  · decide
  · simp [certP2, certP13433573]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11405318838677 : Nat.Prime 11405318838677 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 15161, 26867147]
  · decide
  · simp [certP2, certP7, certP15161, certP26867147]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP263 : Nat.Prime 263 := by norm_num
private theorem certP331 : Nat.Prime 331 := by norm_num
private theorem certP69203 : Nat.Prime 69203 := by norm_num
private theorem certP47699 : Nat.Prime 47699 := by norm_num
private theorem certP1812563 : Nat.Prime 1812563 := by
  apply prime_of_lucas_residues _ 2 [2, 19, 47699]
  · decide
  · simp [certP2, certP19, certP47699]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP126715737438915269 : Nat.Prime 126715737438915269 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 109, 331, 69203, 1812563]
  · decide
  · simp [certP2, certP7, certP109, certP331, certP69203, certP1812563]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP133304955785738862989 : Nat.Prime 133304955785738862989 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 263, 126715737438915269]
  · decide
  · simp [certP2, certP263, certP126715737438915269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row733 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (733*q^2) := by
  apply repeatCertificate 733 1 733 482254 732 733 1 [(2,4), (11405318838677,1), (133304955785738862989,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP11405318838677, certP133304955785738862989]
  · decide +kernel
private theorem certP129641 : Nat.Prime 129641 := by norm_num
private theorem certP4168649 : Nat.Prime 4168649 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 127, 373]
  · decide
  · simp [certP2, certP11, certP127, certP373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2099 : Nat.Prime 2099 := by norm_num
private theorem certP378869 : Nat.Prime 378869 := by norm_num
private theorem certP27278569 : Nat.Prime 27278569 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 378869]
  · decide
  · simp [certP2, certP3, certP378869]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP194585310271866373 : Nat.Prime 194585310271866373 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 173, 1637, 2099, 27278569]
  · decide
  · simp [certP2, certP3, certP173, certP1637, certP2099, certP27278569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row734 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (734*q^2) := by
  apply repeatCertificate 734 2 367 241127 366 367 1 [(2,4), (5,1), (29,1), (129641,1), (4168649,1), (194585310271866373,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP29, certP129641, certP4168649, certP194585310271866373]
  · decide +kernel
private theorem certP2357 : Nat.Prime 2357 := by norm_num
private theorem certP3061 : Nat.Prime 3061 := by norm_num
private theorem certP2213 : Nat.Prime 2213 := by norm_num
private theorem certP175493 : Nat.Prime 175493 := by norm_num
private theorem certP1553464037 : Nat.Prime 1553464037 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2213, 175493]
  · decide
  · simp [certP2, certP2213, certP175493]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP9049 : Nat.Prime 9049 := by norm_num
private theorem certP5646577 : Nat.Prime 5646577 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 13, 9049]
  · decide
  · simp [certP2, certP3, certP13, certP9049]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP95336806069 : Nat.Prime 95336806069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 7, 67, 5646577]
  · decide
  · simp [certP2, certP3, certP7, certP67, certP5646577]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row735 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (735*q^2) := by
  apply repeatCertificate 735 1 735 482254 336 142943535 5 [(2,4), (2357,1), (3061,1), (1553464037,1), (95336806069,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2357, certP3061, certP1553464037, certP95336806069]
  · decide +kernel
private theorem certP361637 : Nat.Prime 361637 := by norm_num
private theorem certP3853 : Nat.Prime 3853 := by norm_num
private theorem certP14887 : Nat.Prime 14887 := by norm_num
private theorem certP4871 : Nat.Prime 4871 := by norm_num
private theorem certP79494721 : Nat.Prime 79494721 := by
  apply prime_of_lucas_residues _ 21 [2, 2, 2, 2, 2, 2, 3, 5, 17, 4871]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP4871]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP149871055224695536909 : Nat.Prime 149871055224695536909 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 11, 83, 3853, 14887, 79494721]
  · decide
  · simp [certP2, certP3, certP11, certP83, certP3853, certP14887, certP79494721]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row736 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (736*q^2) := by
  apply repeatCertificate 736 2 368 241127 352 1543503872 7 [(361637,1), (149871055224695536909,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP361637, certP149871055224695536909]
  · decide +kernel
private theorem certP22777 : Nat.Prime 22777 := by norm_num
private theorem certP9587 : Nat.Prime 9587 := by norm_num
private theorem certP250361 : Nat.Prime 250361 := by norm_num
private theorem certP857 : Nat.Prime 857 := by norm_num
private theorem certP3701 : Nat.Prime 3701 := by norm_num
private theorem certP145900823 : Nat.Prime 145900823 := by
  apply prime_of_lucas_residues _ 5 [2, 23, 857, 3701]
  · decide
  · simp [certP2, certP23, certP857, certP3701]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1315003534095709 : Nat.Prime 1315003534095709 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 3, 250361, 145900823]
  · decide
  · simp [certP2, certP3, certP250361, certP145900823]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2420532265224107939137 : Nat.Prime 2420532265224107939137 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 3, 9587, 1315003534095709]
  · decide
  · simp [certP2, certP3, certP9587, certP1315003534095709]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row737 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (737*q^2) := by
  apply repeatCertificate 737 1 737 482254 660 10790417 5 [(2,4), (37,2), (22777,1), (2420532265224107939137,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP22777, certP2420532265224107939137]
  · decide +kernel
private theorem certP9293 : Nat.Prime 9293 := by norm_num
private theorem certP2753 : Nat.Prime 2753 := by norm_num
private theorem certP8803 : Nat.Prime 8803 := by norm_num
private theorem certP290815909 : Nat.Prime 290815909 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 2753, 8803]
  · decide
  · simp [certP2, certP3, certP2753, certP8803]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP80929 : Nat.Prime 80929 := by norm_num
private theorem certP2861 : Nat.Prime 2861 := by norm_num
private theorem certP174599 : Nat.Prime 174599 := by norm_num
private theorem certP1998110957 : Nat.Prime 1998110957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2861, 174599]
  · decide
  · simp [certP2, certP2861, certP174599]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP36221947247147873 : Nat.Prime 36221947247147873 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 7, 80929, 1998110957]
  · decide
  · simp [certP2, certP7, certP80929, certP1998110957]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row738 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (738*q^2) := by
  apply repeatCertificate 738 2 369 241127 240 29889 3 [(2,4), (9293,1), (290815909,1), (36221947247147873,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP9293, certP290815909, certP36221947247147873]
  · decide +kernel
private theorem certP9109 : Nat.Prime 9109 := by norm_num
private theorem certP44433703 : Nat.Prime 44433703 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 271, 9109]
  · decide
  · simp [certP2, certP3, certP271, certP9109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3110359211 : Nat.Prime 3110359211 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 7, 44433703]
  · decide
  · simp [certP2, certP5, certP7, certP44433703]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP771369084329 : Nat.Prime 771369084329 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 31, 3110359211]
  · decide
  · simp [certP2, certP31, certP3110359211]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP265987 : Nat.Prime 265987 := by norm_num
private theorem certP2437 : Nat.Prime 2437 := by norm_num
private theorem certP249737 : Nat.Prime 249737 := by norm_num
private theorem certP817970588737 : Nat.Prime 817970588737 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 2, 2, 2, 2, 3, 7, 2437, 249737]
  · decide
  · simp [certP2, certP3, certP7, certP2437, certP249737]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31330014190039932337 : Nat.Prime 31330014190039932337 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 265987, 817970588737]
  · decide
  · simp [certP2, certP3, certP265987, certP817970588737]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row739 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (739*q^2) := by
  apply repeatCertificate 739 1 739 482254 738 739 1 [(2,4), (5,1), (13,1), (771369084329,1), (31330014190039932337,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP771369084329, certP31330014190039932337]
  · decide +kernel
private theorem certP13613 : Nat.Prime 13613 := by norm_num
private theorem certP16453 : Nat.Prime 16453 := by norm_num
private theorem certP347 : Nat.Prime 347 := by norm_num
private theorem certP3511 : Nat.Prime 3511 := by norm_num
private theorem certP784596149 : Nat.Prime 784596149 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 23, 347, 3511]
  · decide
  · simp [certP2, certP7, certP23, certP347, certP3511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2383 : Nat.Prime 2383 := by norm_num
private theorem certP16963 : Nat.Prime 16963 := by norm_num
private theorem certP3630778500781 : Nat.Prime 3630778500781 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 499, 2383, 16963]
  · decide
  · simp [certP2, certP3, certP5, certP499, certP2383, certP16963]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row740 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (740*q^2) := by
  apply repeatCertificate 740 2 370 241127 288 94720 9 [(13613,1), (16453,1), (784596149,1), (3630778500781,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13613, certP16453, certP784596149, certP3630778500781]
  · decide +kernel
private theorem certP541 : Nat.Prime 541 := by norm_num
private theorem certP431 : Nat.Prime 431 := by norm_num
private theorem certP4337 : Nat.Prime 4337 := by norm_num
private theorem certP38119 : Nat.Prime 38119 := by norm_num
private theorem certP330644207 : Nat.Prime 330644207 := by
  apply prime_of_lucas_residues _ 5 [2, 4337, 38119]
  · decide
  · simp [certP2, certP4337, certP38119]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP716197836168077 : Nat.Prime 716197836168077 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 29, 71, 263, 330644207]
  · decide
  · simp [certP2, certP29, certP71, certP263, certP330644207]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1685399719940888881021 : Nat.Prime 1685399719940888881021 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 7, 13, 431, 716197836168077]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP13, certP431, certP716197836168077]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3182034671248398207367649 : Nat.Prime 3182034671248398207367649 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 59, 1685399719940888881021]
  · decide
  · simp [certP2, certP59, certP1685399719940888881021]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4379447046177855446392924789297 : Nat.Prime 4379447046177855446392924789297 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 3, 53, 541, 3182034671248398207367649]
  · decide
  · simp [certP2, certP3, certP53, certP541, certP3182034671248398207367649]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row741 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (741*q^2) := by
  apply repeatCertificate 741 1 741 482254 432 60021 5 [(2,4), (4379447046177855446392924789297,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP4379447046177855446392924789297]
  · decide +kernel
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP315977 : Nat.Prime 315977 := by norm_num
private theorem certP6319541 : Nat.Prime 6319541 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 315977]
  · decide
  · simp [certP2, certP5, certP315977]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9689 : Nat.Prime 9689 := by norm_num
private theorem certP64717 : Nat.Prime 64717 := by norm_num
private theorem certP80766817 : Nat.Prime 80766817 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 13, 64717]
  · decide
  · simp [certP2, certP3, certP13, certP64717]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4361408119 : Nat.Prime 4361408119 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 3, 80766817]
  · decide
  · simp [certP2, certP3, certP80766817]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP338061466119929 : Nat.Prime 338061466119929 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 9689, 4361408119]
  · decide
  · simp [certP2, certP9689, certP4361408119]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP77754137207583671 : Nat.Prime 77754137207583671 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 23, 338061466119929]
  · decide
  · simp [certP2, certP5, certP23, certP338061466119929]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP100769361821028437617 : Nat.Prime 100769361821028437617 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 3, 3, 3, 3, 77754137207583671]
  · decide
  · simp [certP2, certP3, certP77754137207583671]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7658471498398161258893 : Nat.Prime 7658471498398161258893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 19, 100769361821028437617]
  · decide
  · simp [certP2, certP19, certP100769361821028437617]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row742 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (742*q^2) := by
  apply repeatCertificate 742 2 371 241127 312 371 1 [(2,4), (241,1), (6319541,1), (7658471498398161258893,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP241, certP6319541, certP7658471498398161258893]
  · decide +kernel
private theorem certP6571 : Nat.Prime 6571 := by norm_num
private theorem certP38237 : Nat.Prime 38237 := by norm_num
private theorem certP1376533 : Nat.Prime 1376533 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 38237]
  · decide
  · simp [certP2, certP3, certP38237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP439 : Nat.Prime 439 := by norm_num
private theorem certP309479 : Nat.Prime 309479 := by norm_num
private theorem certP176891387863 : Nat.Prime 176891387863 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 31, 439, 309479]
  · decide
  · simp [certP2, certP3, certP7, certP31, certP439, certP309479]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8137003841699 : Nat.Prime 8137003841699 := by
  apply prime_of_lucas_residues _ 2 [2, 23, 176891387863]
  · decide
  · simp [certP2, certP23, certP176891387863]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16274007683399 : Nat.Prime 16274007683399 := by
  apply prime_of_lucas_residues _ 7 [2, 8137003841699]
  · decide
  · simp [certP2, certP8137003841699]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9715307403902093624918563 : Nat.Prime 9715307403902093624918563 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 11, 6571, 1376533, 16274007683399]
  · decide
  · simp [certP2, certP3, certP11, certP6571, certP1376533, certP16274007683399]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP131778429626527997928395388533 : Nat.Prime 131778429626527997928395388533 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3391, 9715307403902093624918563]
  · decide
  · simp [certP2, certP3391, certP9715307403902093624918563]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row743 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (743*q^2) := by
  apply repeatCertificate 743 1 743 482254 742 743 1 [(2,4), (13,1), (937,1), (131778429626527997928395388533,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP937, certP131778429626527997928395388533]
  · decide +kernel
private theorem certP5437 : Nat.Prime 5437 := by norm_num
private theorem certP24121 : Nat.Prime 24121 := by norm_num
private theorem certP6078493 : Nat.Prime 6078493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 7, 24121]
  · decide
  · simp [certP2, certP3, certP7, certP24121]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP877 : Nat.Prime 877 := by norm_num
private theorem certP1192721 : Nat.Prime 1192721 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 17, 877]
  · decide
  · simp [certP2, certP5, certP17, certP877]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14239193 : Nat.Prime 14239193 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 43, 53, 71]
  · decide
  · simp [certP2, certP11, certP43, certP53, certP71]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row744 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (744*q^2) := by
  apply repeatCertificate 744 2 372 241127 240 123420672 7 [(17,1), (41,1), (5437,1), (6078493,1), (1192721,1), (14239193,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP41, certP5437, certP6078493, certP1192721, certP14239193]
  · decide +kernel
private theorem certP178021 : Nat.Prime 178021 := by norm_num
private theorem certP328709 : Nat.Prime 328709 := by norm_num
private theorem certP3944509 : Nat.Prime 3944509 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 328709]
  · decide
  · simp [certP2, certP3, certP328709]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP8101 : Nat.Prime 8101 := by norm_num
private theorem certP17502178097 : Nat.Prime 17502178097 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 13, 13, 17, 47, 8101]
  · decide
  · simp [certP2, certP13, certP17, certP47, certP8101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP1777 : Nat.Prime 1777 := by norm_num
private theorem certP65894657137 : Nat.Prime 65894657137 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 3, 7, 11, 79, 127, 1777]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP79, certP127, certP1777]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row745 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (745*q^2) := by
  apply repeatCertificate 745 1 745 482254 592 745 1 [(2,4), (178021,1), (3944509,1), (17502178097,1), (65894657137,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP178021, certP3944509, certP17502178097, certP65894657137]
  · decide +kernel
private theorem certP14173 : Nat.Prime 14173 := by norm_num
private theorem certP941 : Nat.Prime 941 := by norm_num
private theorem certP301403 : Nat.Prime 301403 := by norm_num
private theorem certP20420656057 : Nat.Prime 20420656057 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 941, 301403]
  · decide
  · simp [certP2, certP3, certP941, certP301403]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3469 : Nat.Prime 3469 := by norm_num
private theorem certP1602761 : Nat.Prime 1602761 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 17, 2357]
  · decide
  · simp [certP2, certP5, certP17, certP2357]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3205523 : Nat.Prime 3205523 := by
  apply prime_of_lucas_residues _ 2 [2, 1602761]
  · decide
  · simp [certP2, certP1602761]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP332664702029893 : Nat.Prime 332664702029893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 277, 3469, 3205523]
  · decide
  · simp [certP2, certP3, certP277, certP3469, certP3205523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row746 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (746*q^2) := by
  apply repeatCertificate 746 2 373 241127 372 373 1 [(2,4), (13,2), (14173,1), (20420656057,1), (332664702029893,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP14173, certP20420656057, certP332664702029893]
  · decide +kernel
private theorem certP3529 : Nat.Prime 3529 := by norm_num
private theorem certP60952889 : Nat.Prime 60952889 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 127, 3529]
  · decide
  · simp [certP2, certP17, certP127, certP3529]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29959 : Nat.Prime 29959 := by norm_num
private theorem certP3415327 : Nat.Prime 3415327 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 19, 29959]
  · decide
  · simp [certP2, certP3, certP19, certP29959]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP81967849 : Nat.Prime 81967849 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3415327]
  · decide
  · simp [certP2, certP3, certP3415327]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP819678491 : Nat.Prime 819678491 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 81967849]
  · decide
  · simp [certP2, certP5, certP81967849]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16393569821 : Nat.Prime 16393569821 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 819678491]
  · decide
  · simp [certP2, certP5, certP819678491]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP43313 : Nat.Prime 43313 := by norm_num
private theorem certP413143 : Nat.Prime 413143 := by norm_num
private theorem certP357889255181 : Nat.Prime 357889255181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 43313, 413143]
  · decide
  · simp [certP2, certP5, certP43313, certP413143]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row747 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (747*q^2) := by
  apply repeatCertificate 747 1 747 482254 492 60507 3 [(2,4), (17,1), (60952889,1), (16393569821,1), (357889255181,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP60952889, certP16393569821, certP357889255181]
  · decide +kernel
private theorem certP136397 : Nat.Prime 136397 := by norm_num
private theorem certP344117 : Nat.Prime 344117 := by norm_num
private theorem certP467 : Nat.Prime 467 := by norm_num
private theorem certP22027 : Nat.Prime 22027 := by norm_num
private theorem certP67247 : Nat.Prime 67247 := by norm_num
private theorem certP30261151 : Nat.Prime 30261151 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5, 5, 67247]
  · decide
  · simp [certP2, certP3, certP5, certP67247]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1815669061 : Nat.Prime 1815669061 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 30261151]
  · decide
  · simp [certP2, certP3, certP5, certP30261151]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1270041283865482133 : Nat.Prime 1270041283865482133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 467, 22027, 1815669061]
  · decide
  · simp [certP2, certP17, certP467, certP22027, certP1815669061]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row748 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (748*q^2) := by
  apply repeatCertificate 748 2 374 241127 320 95744 9 [(13,1), (136397,1), (344117,1), (1270041283865482133,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP136397, certP344117, certP1270041283865482133]
  · decide +kernel
private theorem certP6961 : Nat.Prime 6961 := by norm_num
private theorem certP16057 : Nat.Prime 16057 := by norm_num
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP491 : Nat.Prime 491 := by norm_num
private theorem certP87121 : Nat.Prime 87121 := by norm_num
private theorem certP479862469 : Nat.Prime 479862469 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 3, 3, 17, 87121]
  · decide
  · simp [certP2, certP3, certP17, certP87121]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP784148466140963713 : Nat.Prime 784148466140963713 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 107, 491, 479862469]
  · decide
  · simp [certP2, certP3, certP107, certP491, certP479862469]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row749 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (749*q^2) := by
  apply repeatCertificate 749 1 749 482254 636 749 1 [(2,4), (5,1), (37,1), (241,1), (257,1), (6961,1), (16057,1), (784148466140963713,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP37, certP241, certP257, certP6961, certP16057, certP784148466140963713]
  · decide +kernel
private theorem certP4001 : Nat.Prime 4001 := by norm_num
private theorem certP96329 : Nat.Prime 96329 := by norm_num
private theorem certP683 : Nat.Prime 683 := by norm_num
private theorem certP45751 : Nat.Prime 45751 := by norm_num
private theorem certP265904813 : Nat.Prime 265904813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1453, 45751]
  · decide
  · simp [certP2, certP1453, certP45751]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2692230923423897 : Nat.Prime 2692230923423897 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 109, 683, 265904813]
  · decide
  · simp [certP2, certP17, certP109, certP683, certP265904813]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row750 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (750*q^2) := by
  apply repeatCertificate 750 2 375 241127 200 146484375 4 [(2,4), (17,1), (4001,1), (96329,1), (2692230923423897,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP4001, certP96329, certP2692230923423897]
  · decide +kernel
private theorem certP22769 : Nat.Prime 22769 := by norm_num
private theorem certP14663237 : Nat.Prime 14663237 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 23, 22769]
  · decide
  · simp [certP2, certP7, certP23, certP22769]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP521 : Nat.Prime 521 := by norm_num
private theorem certP773389073 : Nat.Prime 773389073 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 19, 19, 257, 521]
  · decide
  · simp [certP2, certP19, certP257, certP521]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2239 : Nat.Prime 2239 := by norm_num
private theorem certP86293 : Nat.Prime 86293 := by norm_num
private theorem certP1898447 : Nat.Prime 1898447 := by
  apply prime_of_lucas_residues _ 5 [2, 11, 86293]
  · decide
  · simp [certP2, certP11, certP86293]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5308057813 : Nat.Prime 5308057813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 233, 1898447]
  · decide
  · simp [certP2, certP3, certP233, certP1898447]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3993273124951153 : Nat.Prime 3993273124951153 := by
  apply prime_of_lucas_residues _ 34 [2, 2, 2, 2, 3, 7, 2239, 5308057813]
  · decide
  · simp [certP2, certP3, certP7, certP2239, certP5308057813]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row751 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (751*q^2) := by
  apply repeatCertificate 751 1 751 482254 750 751 1 [(2,4), (37,1), (14663237,1), (773389073,1), (3993273124951153,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP14663237, certP773389073, certP3993273124951153]
  · decide +kernel
private theorem certP473287 : Nat.Prime 473287 := by norm_num
private theorem certP39756109 : Nat.Prime 39756109 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 473287]
  · decide
  · simp [certP2, certP3, certP7, certP473287]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6659 : Nat.Prime 6659 := by norm_num
private theorem certP1110774473 : Nat.Prime 1110774473 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 29, 719, 6659]
  · decide
  · simp [certP2, certP29, certP719, certP6659]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1621 : Nat.Prime 1621 := by norm_num
private theorem certP3539 : Nat.Prime 3539 := by norm_num
private theorem certP22373204101 : Nat.Prime 22373204101 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 5, 13, 1621, 3539]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP1621, certP3539]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row752 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (752*q^2) := by
  apply repeatCertificate 752 2 376 241127 368 98566144 7 [(39756109,1), (1110774473,1), (22373204101,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP39756109, certP1110774473, certP22373204101]
  · decide +kernel
private theorem certP435401 : Nat.Prime 435401 := by norm_num
private theorem certP831541 : Nat.Prime 831541 := by norm_num
private theorem certP27613813529 : Nat.Prime 27613813529 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 593, 831541]
  · decide
  · simp [certP2, certP7, certP593, certP831541]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP53863501 : Nat.Prime 53863501 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 5, 149, 241]
  · decide
  · simp [certP2, certP3, certP5, certP149, certP241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12173151227 : Nat.Prime 12173151227 := by
  apply prime_of_lucas_residues _ 2 [2, 113, 53863501]
  · decide
  · simp [certP2, certP113, certP53863501]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1488776395062101 : Nat.Prime 1488776395062101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 1223, 12173151227]
  · decide
  · simp [certP2, certP5, certP1223, certP12173151227]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row753 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (753*q^2) := by
  apply repeatCertificate 753 1 753 482254 500 753 1 [(2,4), (29,1), (435401,1), (27613813529,1), (1488776395062101,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP435401, certP27613813529, certP1488776395062101]
  · decide +kernel
private theorem certP835973 : Nat.Prime 835973 := by norm_num
private theorem certP272287 : Nat.Prime 272287 := by norm_num
private theorem certP40298477 : Nat.Prime 40298477 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 37, 272287]
  · decide
  · simp [certP2, certP37, certP272287]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2740296437 : Nat.Prime 2740296437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 40298477]
  · decide
  · simp [certP2, certP17, certP40298477]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP751661 : Nat.Prime 751661 := by norm_num
private theorem certP977 : Nat.Prime 977 := by norm_num
private theorem certP29167 : Nat.Prime 29167 := by norm_num
private theorem certP56992319 : Nat.Prime 56992319 := by
  apply prime_of_lucas_residues _ 13 [2, 977, 29167]
  · decide
  · simp [certP2, certP977, certP29167]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1199489297772053 : Nat.Prime 1199489297772053 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 751661, 56992319]
  · decide
  · simp [certP2, certP7, certP751661, certP56992319]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row754 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (754*q^2) := by
  apply repeatCertificate 754 2 377 241127 336 377 1 [(2,4), (5,1), (835973,1), (2740296437,1), (1199489297772053,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP835973, certP2740296437, certP1199489297772053]
  · decide +kernel
private theorem certP104149 : Nat.Prime 104149 := by norm_num
private theorem certP757 : Nat.Prime 757 := by norm_num
private theorem certP1724447 : Nat.Prime 1724447 := by
  apply prime_of_lucas_residues _ 5 [2, 17, 67, 757]
  · decide
  · simp [certP2, certP17, certP67, certP757]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4373 : Nat.Prime 4373 := by norm_num
private theorem certP8221 : Nat.Prime 8221 := by norm_num
private theorem certP71900867 : Nat.Prime 71900867 := by
  apply prime_of_lucas_residues _ 2 [2, 4373, 8221]
  · decide
  · simp [certP2, certP4373, certP8221]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP575206937 : Nat.Prime 575206937 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 71900867]
  · decide
  · simp [certP2, certP71900867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP452640218146904203084241 : Nat.Prime 452640218146904203084241 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 11, 13, 113, 353, 1724447, 575206937]
  · decide
  · simp [certP2, certP5, certP11, certP13, certP113, certP353, certP1724447, certP575206937]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row755 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (755*q^2) := by
  apply repeatCertificate 755 1 755 482254 600 471875 5 [(2,4), (29,1), (104149,1), (452640218146904203084241,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP104149, certP452640218146904203084241]
  · decide +kernel
private theorem certP10597 : Nat.Prime 10597 := by norm_num
private theorem certP267373 : Nat.Prime 267373 := by norm_num
private theorem certP12239 : Nat.Prime 12239 := by norm_num
private theorem certP3356031713 : Nat.Prime 3356031713 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 11, 19, 41, 12239]
  · decide
  · simp [certP2, certP11, certP19, certP41, certP12239]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP990632742988743697 : Nat.Prime 990632742988743697 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 23, 267373, 3356031713]
  · decide
  · simp [certP2, certP3, certP23, certP267373, certP3356031713]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row756 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (756*q^2) := by
  apply repeatCertificate 756 2 378 241127 216 51426482688 9 [(5,1), (17,1), (10597,1), (990632742988743697,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP17, certP10597, certP990632742988743697]
  · decide +kernel
private theorem certP433 : Nat.Prime 433 := by norm_num
private theorem certP5197 : Nat.Prime 5197 := by norm_num
private theorem certP2137 : Nat.Prime 2137 := by norm_num
private theorem certP1801 : Nat.Prime 1801 := by norm_num
private theorem certP87337 : Nat.Prime 87337 := by norm_num
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP1021 : Nat.Prime 1021 := by norm_num
private theorem certP313299977 : Nat.Prime 313299977 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 11, 317, 1021]
  · decide
  · simp [certP2, certP11, certP317, certP1021]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP171688387397 : Nat.Prime 171688387397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 137, 313299977]
  · decide
  · simp [certP2, certP137, certP313299977]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5995230410769879261559 : Nat.Prime 5995230410769879261559 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 37, 1801, 87337, 171688387397]
  · decide
  · simp [certP2, certP3, certP37, certP1801, certP87337, certP171688387397]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP768708443268913918917094981 : Nat.Prime 768708443268913918917094981 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 5, 2137, 5995230410769879261559]
  · decide
  · simp [certP2, certP3, certP5, certP2137, certP5995230410769879261559]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row757 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (757*q^2) := by
  apply repeatCertificate 757 1 757 482254 756 757 1 [(2,4), (433,1), (5197,1), (768708443268913918917094981,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP433, certP5197, certP768708443268913918917094981]
  · decide +kernel
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP18869 : Nat.Prime 18869 := by norm_num
private theorem certP20173 : Nat.Prime 20173 := by norm_num
private theorem certP13751 : Nat.Prime 13751 := by norm_num
private theorem certP1301 : Nat.Prime 1301 := by norm_num
private theorem certP2786743 : Nat.Prime 2786743 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 7, 17, 1301]
  · decide
  · simp [certP2, certP3, certP7, certP17, certP1301]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP250386166556263 : Nat.Prime 250386166556263 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 11, 11, 13751, 2786743]
  · decide
  · simp [certP2, certP3, certP11, certP13751, certP2786743]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15023169993375781 : Nat.Prime 15023169993375781 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 5, 250386166556263]
  · decide
  · simp [certP2, certP3, certP5, certP250386166556263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row758 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (758*q^2) := by
  apply repeatCertificate 758 2 379 241127 378 379 1 [(2,4), (89,1), (173,1), (197,1), (18869,1), (20173,1), (15023169993375781,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP89, certP173, certP197, certP18869, certP20173, certP15023169993375781]
  · decide +kernel
private theorem certP1229 : Nat.Prime 1229 := by norm_num
private theorem certP3109 : Nat.Prime 3109 := by norm_num
private theorem certP153407 : Nat.Prime 153407 := by norm_num
private theorem certP37514378504129 : Nat.Prime 37514378504129 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 1229, 3109, 153407]
  · decide
  · simp [certP2, certP1229, certP3109, certP153407]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP144961 : Nat.Prime 144961 := by norm_num
private theorem certP1449611 : Nat.Prime 1449611 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 144961]
  · decide
  · simp [certP2, certP5, certP144961]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP126067 : Nat.Prime 126067 := by norm_num
private theorem certP3782011 : Nat.Prime 3782011 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 126067]
  · decide
  · simp [certP2, certP3, certP5, certP126067]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP701752927708289 : Nat.Prime 701752927708289 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 1449611, 3782011]
  · decide
  · simp [certP2, certP1449611, certP3782011]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row759 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (759*q^2) := by
  apply repeatCertificate 759 1 759 482254 440 11112519 5 [(2,4), (37514378504129,1), (701752927708289,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37514378504129, certP701752927708289]
  · decide +kernel
private theorem certP1129 : Nat.Prime 1129 := by norm_num
private theorem certP193469 : Nat.Prime 193469 := by norm_num
private theorem certP12889 : Nat.Prime 12889 := by norm_num
private theorem certP37369 : Nat.Prime 37369 := by norm_num
private theorem certP49028129 : Nat.Prime 49028129 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 41, 37369]
  · decide
  · simp [certP2, certP41, certP37369]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2059181419 : Nat.Prime 2059181419 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 49028129]
  · decide
  · simp [certP2, certP3, certP7, certP49028129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1310265686630951689 : Nat.Prime 1310265686630951689 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 11, 11, 17, 12889, 2059181419]
  · decide
  · simp [certP2, certP3, certP11, certP17, certP12889, certP2059181419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row760 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (760*q^2) := by
  apply repeatCertificate 760 2 380 241127 288 1556480 7 [(149,1), (1129,1), (193469,1), (1310265686630951689,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP149, certP1129, certP193469, certP1310265686630951689]
  · decide +kernel
private theorem certP929 : Nat.Prime 929 := by norm_num
private theorem certP509 : Nat.Prime 509 := by norm_num
private theorem certP723353 : Nat.Prime 723353 := by norm_num
private theorem certP1151 : Nat.Prime 1151 := by norm_num
private theorem certP1321349 : Nat.Prime 1321349 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 41, 1151]
  · decide
  · simp [certP2, certP7, certP41, certP1151]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31051 : Nat.Prime 31051 := by norm_num
private theorem certP1800959 : Nat.Prime 1800959 := by
  apply prime_of_lucas_residues _ 19 [2, 29, 31051]
  · decide
  · simp [certP2, certP29, certP31051]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP114339284993 : Nat.Prime 114339284993 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 31, 1800959]
  · decide
  · simp [certP2, certP31, certP1800959]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP51398808671629912450681498237 : Nat.Prime 51398808671629912450681498237 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 3, 7, 11, 509, 723353, 1321349, 114339284993]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP509, certP723353, certP1321349, certP114339284993]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row761 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (761*q^2) := by
  apply repeatCertificate 761 1 761 482254 760 761 1 [(2,4), (37,1), (929,1), (51398808671629912450681498237,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP929, certP51398808671629912450681498237]
  · decide +kernel
private theorem certP8501 : Nat.Prime 8501 := by norm_num
private theorem certP1083391 : Nat.Prime 1083391 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 7, 7, 11, 67]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP11, certP67]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP160341869 : Nat.Prime 160341869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 37, 1083391]
  · decide
  · simp [certP2, certP37, certP1083391]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP503 : Nat.Prime 503 := by norm_num
private theorem certP91867 : Nat.Prime 91867 := by norm_num
private theorem certP17087263 : Nat.Prime 17087263 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 31, 91867]
  · decide
  · simp [certP2, certP3, certP31, certP91867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP68349053 : Nat.Prime 68349053 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17087263]
  · decide
  · simp [certP2, certP17087263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP192800649079673 : Nat.Prime 192800649079673 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 503, 701, 68349053]
  · decide
  · simp [certP2, certP503, certP701, certP68349053]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP83289880402418737 : Nat.Prime 83289880402418737 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 3, 3, 192800649079673]
  · decide
  · simp [certP2, certP3, certP192800649079673]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row762 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (762*q^2) := by
  apply repeatCertificate 762 2 381 241127 252 30861 5 [(2,4), (8501,1), (160341869,1), (83289880402418737,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP8501, certP160341869, certP83289880402418737]
  · decide +kernel
private theorem certP856469 : Nat.Prime 856469 := by norm_num
private theorem certP675079 : Nat.Prime 675079 := by norm_num
private theorem certP95861219 : Nat.Prime 95861219 := by
  apply prime_of_lucas_residues _ 2 [2, 71, 675079]
  · decide
  · simp [certP2, certP71, certP675079]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP191722439 : Nat.Prime 191722439 := by
  apply prime_of_lucas_residues _ 29 [2, 95861219]
  · decide
  · simp [certP2, certP95861219]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9202677073 : Nat.Prime 9202677073 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 191722439]
  · decide
  · simp [certP2, certP3, certP191722439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5591 : Nat.Prime 5591 := by norm_num
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP2309 : Nat.Prime 2309 := by norm_num
private theorem certP65838827 : Nat.Prime 65838827 := by
  apply prime_of_lucas_residues _ 2 [2, 53, 269, 2309]
  · decide
  · simp [certP2, certP53, certP269, certP2309]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3681048817571 : Nat.Prime 3681048817571 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 5591, 65838827]
  · decide
  · simp [certP2, certP5, certP5591, certP65838827]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7362097635143 : Nat.Prime 7362097635143 := by
  apply prime_of_lucas_residues _ 5 [2, 3681048817571]
  · decide
  · simp [certP2, certP3681048817571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP34322099175036667 : Nat.Prime 34322099175036667 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 7, 37, 7362097635143]
  · decide
  · simp [certP2, certP3, certP7, certP37, certP7362097635143]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP137288396700146669 : Nat.Prime 137288396700146669 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 34322099175036667]
  · decide
  · simp [certP2, certP34322099175036667]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row763 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (763*q^2) := by
  apply repeatCertificate 763 1 763 482254 648 763 1 [(2,4), (856469,1), (9202677073,1), (137288396700146669,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP856469, certP9202677073, certP137288396700146669]
  · decide +kernel
private theorem certP14033 : Nat.Prime 14033 := by norm_num
private theorem certP15497 : Nat.Prime 15497 := by norm_num
private theorem certP50929 : Nat.Prime 50929 := by norm_num
private theorem certP517499 : Nat.Prime 517499 := by norm_num
private theorem certP10349981 : Nat.Prime 10349981 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 517499]
  · decide
  · simp [certP2, certP5, certP517499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2953 : Nat.Prime 2953 := by norm_num
private theorem certP9341 : Nat.Prime 9341 := by norm_num
private theorem certP1213694813 : Nat.Prime 1213694813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 2953, 9341]
  · decide
  · simp [certP2, certP11, certP2953, certP9341]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row764 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (764*q^2) := by
  apply repeatCertificate 764 2 382 241127 380 782336 12 [(14033,1), (15497,1), (50929,1), (10349981,1), (1213694813,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP14033, certP15497, certP50929, certP10349981, certP1213694813]
  · decide +kernel
private theorem certP5081 : Nat.Prime 5081 := by norm_num
private theorem certP601 : Nat.Prime 601 := by norm_num
private theorem certP162059 : Nat.Prime 162059 := by norm_num
private theorem certP4090693279 : Nat.Prime 4090693279 := by
  apply prime_of_lucas_residues _ 17 [2, 3, 7, 601, 162059]
  · decide
  · simp [certP2, certP3, certP7, certP601, certP162059]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP853 : Nat.Prime 853 := by norm_num
private theorem certP12049 : Nat.Prime 12049 := by norm_num
private theorem certP12744468281 : Nat.Prime 12744468281 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 31, 853, 12049]
  · decide
  · simp [certP2, certP5, certP31, certP853, certP12049]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP202695867363011810655313 : Nat.Prime 202695867363011810655313 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 3, 3, 3, 4090693279, 12744468281]
  · decide
  · simp [certP2, certP3, certP4090693279, certP12744468281]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row765 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (765*q^2) := by
  apply repeatCertificate 765 1 765 482254 384 61965 3 [(2,4), (13,1), (269,1), (5081,1), (202695867363011810655313,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP269, certP5081, certP202695867363011810655313]
  · decide +kernel
private theorem certP5233 : Nat.Prime 5233 := by norm_num
private theorem certP30773 : Nat.Prime 30773 := by norm_num
private theorem certP653 : Nat.Prime 653 := by norm_num
private theorem certP58049 : Nat.Prime 58049 := by norm_num
private theorem certP131837057567 : Nat.Prime 131837057567 := by
  apply prime_of_lucas_residues _ 5 [2, 37, 47, 653, 58049]
  · decide
  · simp [certP2, certP37, certP47, certP653, certP58049]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP730904647151449 : Nat.Prime 730904647151449 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 3, 3, 7, 11, 131837057567]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP131837057567]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP235402619045280258445883 : Nat.Prime 235402619045280258445883 := by
  apply prime_of_lucas_residues _ 2 [2, 5233, 30773, 730904647151449]
  · decide
  · simp [certP2, certP5233, certP30773, certP730904647151449]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP248585165711815952918852449 : Nat.Prime 248585165711815952918852449 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 11, 235402619045280258445883]
  · decide
  · simp [certP2, certP3, certP11, certP235402619045280258445883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row766 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (766*q^2) := by
  apply repeatCertificate 766 2 383 241127 382 383 1 [(2,4), (61,1), (1193,1), (248585165711815952918852449,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP1193, certP248585165711815952918852449]
  · decide +kernel
private theorem certP3121 : Nat.Prime 3121 := by norm_num
private theorem certP297317 : Nat.Prime 297317 := by norm_num
private theorem certP525221 : Nat.Prime 525221 := by norm_num
private theorem certP1002913 : Nat.Prime 1002913 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 31, 337]
  · decide
  · simp [certP2, certP3, certP31, certP337]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13394906029 : Nat.Prime 13394906029 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 7, 53, 1002913]
  · decide
  · simp [certP2, certP3, certP7, certP53, certP1002913]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2857901995470146513617 : Nat.Prime 2857901995470146513617 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 7, 13, 31, 525221, 13394906029]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP31, certP525221, certP13394906029]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row767 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (767*q^2) := by
  apply repeatCertificate 767 1 767 482254 696 767 1 [(2,4), (509,1), (3121,1), (297317,1), (2857901995470146513617,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP509, certP3121, certP297317, certP2857901995470146513617]
  · decide +kernel
private theorem certP5897 : Nat.Prime 5897 := by norm_num
private theorem certP213281 : Nat.Prime 213281 := by norm_num
private theorem certP13421 : Nat.Prime 13421 := by norm_num
private theorem certP732249761 : Nat.Prime 732249761 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 11, 31, 13421]
  · decide
  · simp [certP2, certP5, certP11, certP31, certP13421]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row768 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (768*q^2) := by
  apply repeatCertificate 768 2 384 241127 256 6597069766656 6 [(5897,1), (9689,1), (213281,1), (732249761,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5897, certP9689, certP213281, certP732249761]
  · decide +kernel
theorem range705_768 (s : ℕ) (lo : 705 ≤ s) (hi : s ≤ 768) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row705
  · exact row706
  · exact row707
  · exact row708
  · exact row709
  · exact row710
  · exact row711
  · exact row712
  · exact row713
  · exact row714
  · exact row715
  · exact row716
  · exact row717
  · exact row718
  · exact row719
  · exact row720
  · exact row721
  · exact row722
  · exact row723
  · exact row724
  · exact row725
  · exact row726
  · exact row727
  · exact row728
  · exact row729
  · exact row730
  · exact row731
  · exact row732
  · exact row733
  · exact row734
  · exact row735
  · exact row736
  · exact row737
  · exact row738
  · exact row739
  · exact row740
  · exact row741
  · exact row742
  · exact row743
  · exact row744
  · exact row745
  · exact row746
  · exact row747
  · exact row748
  · exact row749
  · exact row750
  · exact row751
  · exact row752
  · exact row753
  · exact row754
  · exact row755
  · exact row756
  · exact row757
  · exact row758
  · exact row759
  · exact row760
  · exact row761
  · exact row762
  · exact row763
  · exact row764
  · exact row765
  · exact row766
  · exact row767
  · exact row768
end TotientCounterexample.RepeatedRange_705_768
#print axioms TotientCounterexample.RepeatedRange_705_768.range705_768
