import Repeated
namespace TotientCounterexample.RepeatedRange_449_512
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
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP2663 : Nat.Prime 2663 := by norm_num
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP23718829 : Nat.Prime 23718829 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 41, 71, 97]
  · decide
  · simp [certP2, certP3, certP7, certP41, certP71, certP97]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13614607847 : Nat.Prime 13614607847 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 41, 23718829]
  · decide
  · simp [certP2, certP7, certP41, certP23718829]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17657 : Nat.Prime 17657 := by norm_num
private theorem certP275923 : Nat.Prime 275923 := by norm_num
private theorem certP353273547070237349157143 : Nat.Prime 353273547070237349157143 := by
  apply prime_of_lucas_residues _ 5 [2, 2663, 13614607847, 17657, 275923]
  · decide
  · simp [certP2, certP2663, certP13614607847, certP17657, certP275923]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6925574616764932992876631373 : Nat.Prime 6925574616764932992876631373 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 13, 29, 353273547070237349157143]
  · decide
  · simp [certP2, certP13, certP29, certP353273547070237349157143]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row449 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (449*q^2) := by
  apply repeatCertificate 449 1 449 482254 448 449 1 [(2,4), (5,1), (61,1), (101,1), (6925574616764932992876631373,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP61, certP101, certP6925574616764932992876631373]
  · decide +kernel
private theorem certP1949 : Nat.Prime 1949 := by norm_num
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP21139 : Nat.Prime 21139 := by norm_num
private theorem certP3547800649 : Nat.Prime 3547800649 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 3, 3, 7, 37, 21139]
  · decide
  · simp [certP2, certP3, certP7, certP37, certP21139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12893 : Nat.Prime 12893 := by norm_num
private theorem certP641 : Nat.Prime 641 := by norm_num
private theorem certP1979 : Nat.Prime 1979 := by norm_num
private theorem certP15222469 : Nat.Prime 15222469 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 641, 1979]
  · decide
  · simp [certP2, certP3, certP641, certP1979]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row450 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (450*q^2) := by
  apply repeatCertificate 450 2 225 241127 120 11390625 3 [(2,4), (13,1), (1949,1), (3547800649,1), (12893,1), (15222469,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP1949, certP3547800649, certP12893, certP15222469]
  · decide +kernel
private theorem certP4357 : Nat.Prime 4357 := by norm_num
private theorem certP643 : Nat.Prime 643 := by norm_num
private theorem certP4643 : Nat.Prime 4643 := by norm_num
private theorem certP23883593 : Nat.Prime 23883593 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 643, 4643]
  · decide
  · simp [certP2, certP643, certP4643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP42751 : Nat.Prime 42751 := by norm_num
private theorem certP1173001939 : Nat.Prime 1173001939 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 17, 269, 42751]
  · decide
  · simp [certP2, certP3, certP17, certP269, certP42751]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4692007757 : Nat.Prime 4692007757 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1173001939]
  · decide
  · simp [certP2, certP1173001939]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP953 : Nat.Prime 953 := by norm_num
private theorem certP38261 : Nat.Prime 38261 := by norm_num
private theorem certP3500422369 : Nat.Prime 3500422369 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 953, 38261]
  · decide
  · simp [certP2, certP3, certP953, certP38261]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP308037168473 : Nat.Prime 308037168473 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 3500422369]
  · decide
  · simp [certP2, certP11, certP3500422369]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row451 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (451*q^2) := by
  apply repeatCertificate 451 1 451 482254 400 451 1 [(2,4), (4357,1), (23883593,1), (4692007757,1), (308037168473,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP4357, certP23883593, certP4692007757, certP308037168473]
  · decide +kernel
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP7451 : Nat.Prime 7451 := by norm_num
private theorem certP77893 : Nat.Prime 77893 := by norm_num
private theorem certP48751982413 : Nat.Prime 48751982413 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 7451, 77893]
  · decide
  · simp [certP2, certP3, certP7, certP7451, certP77893]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP1451 : Nat.Prime 1451 := by norm_num
private theorem certP7603 : Nat.Prime 7603 := by norm_num
private theorem certP5524515231623 : Nat.Prime 5524515231623 := by
  apply prime_of_lucas_residues _ 5 [2, 31, 41, 197, 1451, 7603]
  · decide
  · simp [certP2, certP31, certP41, certP197, certP1451, certP7603]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP135376568729466387433207729361 : Nat.Prime 135376568729466387433207729361 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 61, 103, 48751982413, 5524515231623]
  · decide
  · simp [certP2, certP5, certP61, certP103, certP48751982413, certP5524515231623]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row452 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (452*q^2) := by
  apply repeatCertificate 452 2 226 241127 224 57856 9 [(135376568729466387433207729361,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP135376568729466387433207729361]
  · decide +kernel
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP421 : Nat.Prime 421 := by norm_num
private theorem certP521 : Nat.Prime 521 := by norm_num
private theorem certP569 : Nat.Prime 569 := by norm_num
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP2237 : Nat.Prime 2237 := by norm_num
private theorem certP46451 : Nat.Prime 46451 := by norm_num
private theorem certP15700439 : Nat.Prime 15700439 := by
  apply prime_of_lucas_residues _ 19 [2, 13, 13, 46451]
  · decide
  · simp [certP2, certP13, certP46451]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8569739218493 : Nat.Prime 8569739218493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 61, 2237, 15700439]
  · decide
  · simp [certP2, certP61, certP2237, certP15700439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP222813219680819 : Nat.Prime 222813219680819 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 8569739218493]
  · decide
  · simp [certP2, certP13, certP8569739218493]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP59105217158291494493 : Nat.Prime 59105217158291494493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 47, 83, 222813219680819]
  · decide
  · simp [certP2, certP17, certP47, certP83, certP222813219680819]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row453 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (453*q^2) := by
  apply repeatCertificate 453 1 453 482254 300 36693 5 [(2,4), (113,1), (421,1), (521,1), (569,1), (59105217158291494493,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP421, certP521, certP569, certP59105217158291494493]
  · decide +kernel
private theorem certP389 : Nat.Prime 389 := by norm_num
private theorem certP49069 : Nat.Prime 49069 := by norm_num
private theorem certP106121 : Nat.Prime 106121 := by norm_num
private theorem certP296477 : Nat.Prime 296477 := by norm_num
private theorem certP401 : Nat.Prime 401 := by norm_num
private theorem certP304429 : Nat.Prime 304429 := by norm_num
private theorem certP740757343973 : Nat.Prime 740757343973 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 37, 41, 401, 304429]
  · decide
  · simp [certP2, certP37, certP41, certP401, certP304429]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row454 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (454*q^2) := by
  apply repeatCertificate 454 2 227 241127 226 227 1 [(2,4), (5,1), (389,1), (49069,1), (106121,1), (296477,1), (740757343973,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP389, certP49069, certP106121, certP296477, certP740757343973]
  · decide +kernel
private theorem certP47653 : Nat.Prime 47653 := by norm_num
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP773 : Nat.Prime 773 := by norm_num
private theorem certP4475671 : Nat.Prime 4475671 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 193, 773]
  · decide
  · simp [certP2, certP3, certP5, certP193, certP773]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP402810391 : Nat.Prime 402810391 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5, 4475671]
  · decide
  · simp [certP2, certP3, certP5, certP4475671]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP911 : Nat.Prime 911 := by norm_num
private theorem certP1777 : Nat.Prime 1777 := by norm_num
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP24793 : Nat.Prime 24793 := by norm_num
private theorem certP29255741 : Nat.Prime 29255741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 59, 24793]
  · decide
  · simp [certP2, certP5, certP59, certP24793]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP189442274202509 : Nat.Prime 189442274202509 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 911, 1777, 29255741]
  · decide
  · simp [certP2, certP911, certP1777, certP29255741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5646889424214697896855407 : Nat.Prime 5646889424214697896855407 := by
  apply prime_of_lucas_residues _ 5 [2, 37, 402810391, 189442274202509]
  · decide
  · simp [certP2, certP37, certP402810391, certP189442274202509]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1287490788720951120483032797 : Nat.Prime 1287490788720951120483032797 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 19, 5646889424214697896855407]
  · decide
  · simp [certP2, certP3, certP19, certP5646889424214697896855407]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row455 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (455*q^2) := by
  apply repeatCertificate 455 1 455 482254 288 455 1 [(2,4), (47653,1), (1287490788720951120483032797,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP47653, certP1287490788720951120483032797]
  · decide +kernel
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP89303 : Nat.Prime 89303 := by norm_num
private theorem certP380073569 : Nat.Prime 380073569 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 7, 19, 89303]
  · decide
  · simp [certP2, certP7, certP19, certP89303]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP286249 : Nat.Prime 286249 := by norm_num
private theorem certP661 : Nat.Prime 661 := by norm_num
private theorem certP630752641 : Nat.Prime 630752641 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 71, 661]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP71, certP661]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row456 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (456*q^2) := by
  apply repeatCertificate 456 2 228 241127 144 75644928 7 [(5,1), (157,1), (380073569,1), (286249,1), (630752641,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP157, certP380073569, certP286249, certP630752641]
  · decide +kernel
private theorem certP624089 : Nat.Prime 624089 := by norm_num
private theorem certP10279994009 : Nat.Prime 10279994009 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 29, 71, 624089]
  · decide
  · simp [certP2, certP29, certP71, certP624089]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP655637 : Nat.Prime 655637 := by norm_num
private theorem certP9720474163 : Nat.Prime 9720474163 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 353, 655637]
  · decide
  · simp [certP2, certP3, certP7, certP353, certP655637]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP116645689957 : Nat.Prime 116645689957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 9720474163]
  · decide
  · simp [certP2, certP3, certP9720474163]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24495594890971 : Nat.Prime 24495594890971 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 7, 116645689957]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP116645689957]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP979823795638841 : Nat.Prime 979823795638841 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 24495594890971]
  · decide
  · simp [certP2, certP5, certP24495594890971]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row457 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (457*q^2) := by
  apply repeatCertificate 457 1 457 482254 456 457 1 [(2,4), (13,2), (17,1), (41,1), (193,1), (10279994009,1), (979823795638841,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP17, certP41, certP193, certP10279994009, certP979823795638841]
  · decide +kernel
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP443687 : Nat.Prime 443687 := by norm_num
private theorem certP6211619 : Nat.Prime 6211619 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 443687]
  · decide
  · simp [certP2, certP7, certP443687]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP49692953 : Nat.Prime 49692953 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 6211619]
  · decide
  · simp [certP2, certP6211619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1021 : Nat.Prime 1021 := by norm_num
private theorem certP24907 : Nat.Prime 24907 := by norm_num
private theorem certP1494421 : Nat.Prime 1494421 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 24907]
  · decide
  · simp [certP2, certP3, certP5, certP24907]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP471173 : Nat.Prime 471173 := by norm_num
private theorem certP104600407 : Nat.Prime 104600407 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 37, 471173]
  · decide
  · simp [certP2, certP3, certP37, certP471173]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP520933429843771368769 : Nat.Prime 520933429843771368769 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 2, 3, 17, 1021, 1494421, 104600407]
  · decide
  · simp [certP2, certP3, certP17, certP1021, certP1494421, certP104600407]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row458 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (458*q^2) := by
  apply repeatCertificate 458 2 229 241127 228 229 1 [(2,4), (89,1), (49692953,1), (520933429843771368769,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP89, certP49692953, certP520933429843771368769]
  · decide +kernel
private theorem certP857 : Nat.Prime 857 := by norm_num
private theorem certP90011 : Nat.Prime 90011 := by norm_num
private theorem certP654450898669 : Nat.Prime 654450898669 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 7, 101, 857, 90011]
  · decide
  · simp [certP2, certP3, certP7, certP101, certP857, certP90011]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP76667 : Nat.Prime 76667 := by norm_num
private theorem certP487602121 : Nat.Prime 487602121 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 5, 53, 76667]
  · decide
  · simp [certP2, certP3, certP5, certP53, certP76667]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP49735416343 : Nat.Prime 49735416343 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 17, 487602121]
  · decide
  · simp [certP2, certP3, certP17, certP487602121]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2896590647816321 : Nat.Prime 2896590647816321 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 5, 7, 13, 49735416343]
  · decide
  · simp [certP2, certP5, certP7, certP13, certP49735416343]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row459 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (459*q^2) := by
  apply repeatCertificate 459 1 459 482254 288 3011499 4 [(2,4), (5,1), (654450898669,1), (2896590647816321,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP654450898669, certP2896590647816321]
  · decide +kernel
private theorem certP593 : Nat.Prime 593 := by norm_num
private theorem certP5749 : Nat.Prime 5749 := by norm_num
private theorem certP146987 : Nat.Prime 146987 := by norm_num
private theorem certP21166129 : Nat.Prime 21166129 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 3, 146987]
  · decide
  · simp [certP2, certP3, certP146987]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1523961289 : Nat.Prime 1523961289 := by
  apply prime_of_lucas_residues _ 26 [2, 2, 2, 3, 3, 21166129]
  · decide
  · simp [certP2, certP3, certP21166129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP625661 : Nat.Prime 625661 := by norm_num
private theorem certP5005289 : Nat.Prime 5005289 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 625661]
  · decide
  · simp [certP2, certP625661]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10010579 : Nat.Prime 10010579 := by
  apply prime_of_lucas_residues _ 2 [2, 5005289]
  · decide
  · simp [certP2, certP5005289]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP540571267 : Nat.Prime 540571267 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 10010579]
  · decide
  · simp [certP2, certP3, certP10010579]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP134807834581762940684332369 : Nat.Prime 134807834581762940684332369 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 593, 5749, 1523961289, 540571267]
  · decide
  · simp [certP2, certP3, certP593, certP5749, certP1523961289, certP540571267]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row460 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (460*q^2) := by
  apply repeatCertificate 460 2 230 241127 176 58880 9 [(13,1), (53,1), (134807834581762940684332369,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP53, certP134807834581762940684332369]
  · decide +kernel
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP1181 : Nat.Prime 1181 := by norm_num
private theorem certP5573 : Nat.Prime 5573 := by norm_num
private theorem certP66027744817 : Nat.Prime 66027744817 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 11, 19, 1181, 5573]
  · decide
  · simp [certP2, certP3, certP11, certP19, certP1181, certP5573]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP483323092060441 : Nat.Prime 483323092060441 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 5, 61, 66027744817]
  · decide
  · simp [certP2, certP3, certP5, certP61, certP66027744817]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP283 : Nat.Prime 283 := by norm_num
private theorem certP7927 : Nat.Prime 7927 := by norm_num
private theorem certP13460047 : Nat.Prime 13460047 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 283, 7927]
  · decide
  · simp [certP2, certP3, certP283, certP7927]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP412200479329 : Nat.Prime 412200479329 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 3, 11, 29, 13460047]
  · decide
  · simp [certP2, certP3, certP11, certP29, certP13460047]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3581197764410353 : Nat.Prime 3581197764410353 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 181, 412200479329]
  · decide
  · simp [certP2, certP3, certP181, certP412200479329]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row461 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (461*q^2) := by
  apply repeatCertificate 461 1 461 482254 460 461 1 [(2,4), (137,1), (483323092060441,1), (3581197764410353,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP137, certP483323092060441, certP3581197764410353]
  · decide +kernel
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP2999 : Nat.Prime 2999 := by norm_num
private theorem certP1103633 : Nat.Prime 1103633 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 23, 2999]
  · decide
  · simp [certP2, certP23, certP2999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2137 : Nat.Prime 2137 := by norm_num
private theorem certP11596345021 : Nat.Prime 11596345021 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 3, 3, 5, 13, 773, 2137]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP773, certP2137]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP172093 : Nat.Prime 172093 := by norm_num
private theorem certP17652611569 : Nat.Prime 17652611569 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 2137, 172093]
  · decide
  · simp [certP2, certP3, certP2137, certP172093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row462 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (462*q^2) := by
  apply repeatCertificate 462 2 231 241127 120 18711 5 [(2,4), (53,1), (1103633,1), (11596345021,1), (17652611569,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP1103633, certP11596345021, certP17652611569]
  · decide +kernel
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP1913 : Nat.Prime 1913 := by norm_num
private theorem certP375163 : Nat.Prime 375163 := by norm_num
private theorem certP126054769 : Nat.Prime 126054769 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 3, 7, 375163]
  · decide
  · simp [certP2, certP3, certP7, certP375163]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3659 : Nat.Prime 3659 := by norm_num
private theorem certP27943 : Nat.Prime 27943 := by norm_num
private theorem certP2215206306043 : Nat.Prime 2215206306043 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 23, 157, 3659, 27943]
  · decide
  · simp [certP2, certP3, certP23, certP157, certP3659, certP27943]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9330448961053117 : Nat.Prime 9330448961053117 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 3, 3, 13, 2215206306043]
  · decide
  · simp [certP2, certP3, certP13, certP2215206306043]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row463 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (463*q^2) := by
  apply repeatCertificate 463 1 463 482254 462 463 1 [(2,4), (13,1), (73,1), (113,1), (1913,1), (126054769,1), (9330448961053117,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP73, certP113, certP1913, certP126054769, certP9330448961053117]
  · decide +kernel
private theorem certP22277 : Nat.Prime 22277 := by norm_num
private theorem certP3607 : Nat.Prime 3607 := by norm_num
private theorem certP2654753 : Nat.Prime 2654753 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 23, 3607]
  · decide
  · simp [certP2, certP23, certP3607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12384121 : Nat.Prime 12384121 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 5, 7, 23, 641]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP23, certP641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4967 : Nat.Prime 4967 := by norm_num
private theorem certP6347827 : Nat.Prime 6347827 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 71, 4967]
  · decide
  · simp [certP2, certP3, certP71, certP4967]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP152347849 : Nat.Prime 152347849 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 6347827]
  · decide
  · simp [certP2, certP3, certP6347827]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row464 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (464*q^2) := by
  apply repeatCertificate 464 2 232 241127 224 15204352 7 [(5,1), (22277,1), (2654753,1), (12384121,1), (152347849,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP22277, certP2654753, certP12384121, certP152347849]
  · decide +kernel
private theorem certP5233 : Nat.Prime 5233 := by norm_num
private theorem certP31121 : Nat.Prime 31121 := by norm_num
private theorem certP907 : Nat.Prime 907 := by norm_num
private theorem certP1249847 : Nat.Prime 1249847 := by
  apply prime_of_lucas_residues _ 5 [2, 13, 53, 907]
  · decide
  · simp [certP2, certP13, certP53, certP907]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9998777 : Nat.Prime 9998777 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 1249847]
  · decide
  · simp [certP2, certP1249847]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP79990217 : Nat.Prime 79990217 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 9998777]
  · decide
  · simp [certP2, certP9998777]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15583 : Nat.Prime 15583 := by norm_num
private theorem certP9973121 : Nat.Prime 9973121 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 5, 15583]
  · decide
  · simp [certP2, certP5, certP15583]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP63907759369 : Nat.Prime 63907759369 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 89, 9973121]
  · decide
  · simp [certP2, certP3, certP89, certP9973121]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row465 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (465*q^2) := by
  apply repeatCertificate 465 1 465 482254 240 23540625 5 [(2,4), (5233,1), (31121,1), (79990217,1), (63907759369,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5233, certP31121, certP79990217, certP63907759369]
  · decide +kernel
private theorem certP1097 : Nat.Prime 1097 := by norm_num
private theorem certP19141 : Nat.Prime 19141 := by norm_num
private theorem certP208499 : Nat.Prime 208499 := by norm_num
private theorem certP22920812147521 : Nat.Prime 22920812147521 := by
  apply prime_of_lucas_residues _ 26 [2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 7, 19, 41, 208499]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP19, certP41, certP208499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP7774433 : Nat.Prime 7774433 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 127, 1913]
  · decide
  · simp [certP2, certP127, certP1913]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5131125781 : Nat.Prime 5131125781 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 11, 7774433]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP7774433]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row466 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (466*q^2) := by
  apply repeatCertificate 466 2 233 241127 232 233 1 [(2,4), (1097,1), (19141,1), (22920812147521,1), (5131125781,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1097, certP19141, certP22920812147521, certP5131125781]
  · decide +kernel
private theorem certP1297 : Nat.Prime 1297 := by norm_num
private theorem certP199 : Nat.Prime 199 := by norm_num
private theorem certP4435313 : Nat.Prime 4435313 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 199, 199]
  · decide
  · simp [certP2, certP7, certP199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP115318139 : Nat.Prime 115318139 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 4435313]
  · decide
  · simp [certP2, certP13, certP4435313]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP111627958553 : Nat.Prime 111627958553 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 11, 115318139]
  · decide
  · simp [certP2, certP11, certP115318139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4657 : Nat.Prime 4657 := by norm_num
private theorem certP3483437 : Nat.Prime 3483437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 17, 4657]
  · decide
  · simp [certP2, certP11, certP17, certP4657]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20566212049 : Nat.Prime 20566212049 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 3, 41, 3483437]
  · decide
  · simp [certP2, certP3, certP41, certP3483437]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10781055150630389 : Nat.Prime 10781055150630389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 17, 593, 20566212049]
  · decide
  · simp [certP2, certP13, certP17, certP593, certP20566212049]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21562110301260779 : Nat.Prime 21562110301260779 := by
  apply prime_of_lucas_residues _ 2 [2, 10781055150630389]
  · decide
  · simp [certP2, certP10781055150630389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP43124220602521559 : Nat.Prime 43124220602521559 := by
  apply prime_of_lucas_residues _ 7 [2, 21562110301260779]
  · decide
  · simp [certP2, certP21562110301260779]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP249743508677326829684688181308761 : Nat.Prime 249743508677326829684688181308761 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 1297, 111627958553, 43124220602521559]
  · decide
  · simp [certP2, certP5, certP1297, certP111627958553, certP43124220602521559]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row467 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (467*q^2) := by
  apply repeatCertificate 467 1 467 482254 466 467 1 [(2,4), (249743508677326829684688181308761,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP249743508677326829684688181308761]
  · decide +kernel
private theorem certP10601 : Nat.Prime 10601 := by norm_num
private theorem certP2393 : Nat.Prime 2393 := by norm_num
private theorem certP4099 : Nat.Prime 4099 := by norm_num
private theorem certP470827537 : Nat.Prime 470827537 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 2, 2, 3, 2393, 4099]
  · decide
  · simp [certP2, certP3, certP2393, certP4099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP941 : Nat.Prime 941 := by norm_num
private theorem certP1279 : Nat.Prime 1279 := by norm_num
private theorem certP56036775841 : Nat.Prime 56036775841 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 5, 97, 941, 1279]
  · decide
  · simp [certP2, certP3, certP5, certP97, certP941, certP1279]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row468 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (468*q^2) := by
  apply repeatCertificate 468 2 234 241127 144 393030144 9 [(41,1), (10601,1), (470827537,1), (56036775841,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP41, certP10601, certP470827537, certP56036775841]
  · decide +kernel
private theorem certP95857 : Nat.Prime 95857 := by norm_num
private theorem certP1533713 : Nat.Prime 1533713 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 95857]
  · decide
  · simp [certP2, certP95857]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7937 : Nat.Prime 7937 := by norm_num
private theorem certP7333789 : Nat.Prime 7333789 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 11, 7937]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP7937]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP347 : Nat.Prime 347 := by norm_num
private theorem certP463 : Nat.Prime 463 := by norm_num
private theorem certP1285289 : Nat.Prime 1285289 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 347, 463]
  · decide
  · simp [certP2, certP347, certP463]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP580369677373 : Nat.Prime 580369677373 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 37, 113, 1285289]
  · decide
  · simp [certP2, certP3, certP37, certP113, certP1285289]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP119176645163846376317 : Nat.Prime 119176645163846376317 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 7333789, 580369677373]
  · decide
  · simp [certP2, certP7, certP7333789, certP580369677373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP534864783495342536910697 : Nat.Prime 534864783495342536910697 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 11, 17, 119176645163846376317]
  · decide
  · simp [certP2, certP3, certP11, certP17, certP119176645163846376317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row469 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (469*q^2) := by
  apply repeatCertificate 469 1 469 482254 396 469 1 [(2,4), (5,1), (37,1), (1533713,1), (534864783495342536910697,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP37, certP1533713, certP534864783495342536910697]
  · decide +kernel
private theorem certP4481 : Nat.Prime 4481 := by norm_num
private theorem certP108761 : Nat.Prime 108761 := by norm_num
private theorem certP673 : Nat.Prime 673 := by norm_num
private theorem certP10675127 : Nat.Prime 10675127 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 11, 103, 673]
  · decide
  · simp [certP2, certP7, certP11, certP103, certP673]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP45377 : Nat.Prime 45377 := by norm_num
private theorem certP27498463 : Nat.Prime 27498463 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 101, 45377]
  · decide
  · simp [certP2, certP3, certP101, certP45377]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP75070803991 : Nat.Prime 75070803991 := by
  apply prime_of_lucas_residues _ 15 [2, 3, 5, 7, 13, 27498463]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP13, certP27498463]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP92961282525139695413 : Nat.Prime 92961282525139695413 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 29, 10675127, 75070803991]
  · decide
  · simp [certP2, certP29, certP10675127, certP75070803991]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row470 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (470*q^2) := by
  apply repeatCertificate 470 2 235 241127 184 235 1 [(2,4), (37,1), (4481,1), (108761,1), (92961282525139695413,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP4481, certP108761, certP92961282525139695413]
  · decide +kernel
private theorem certP2099 : Nat.Prime 2099 := by norm_num
private theorem certP15161 : Nat.Prime 15161 := by norm_num
private theorem certP475427 : Nat.Prime 475427 := by norm_num
private theorem certP108343 : Nat.Prime 108343 := by norm_num
private theorem certP523 : Nat.Prime 523 := by norm_num
private theorem certP37420651 : Nat.Prime 37420651 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 3, 3, 5, 5, 53, 523]
  · decide
  · simp [certP2, certP3, certP5, certP53, certP523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33613743557604801408403537493 : Nat.Prime 33613743557604801408403537493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 137, 2099, 15161, 475427, 108343, 37420651]
  · decide
  · simp [certP2, certP137, certP2099, certP15161, certP475427, certP108343, certP37420651]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row471 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (471*q^2) := by
  apply repeatCertificate 471 1 471 482254 312 38151 5 [(2,4), (29,1), (33613743557604801408403537493,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP33613743557604801408403537493]
  · decide +kernel
private theorem certP2591 : Nat.Prime 2591 := by norm_num
private theorem certP2041709 : Nat.Prime 2041709 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 197, 2591]
  · decide
  · simp [certP2, certP197, certP2591]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP36947 : Nat.Prime 36947 := by norm_num
private theorem certP28375297 : Nat.Prime 28375297 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 2, 2, 2, 3, 36947]
  · decide
  · simp [certP2, certP3, certP36947]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP349 : Nat.Prime 349 := by norm_num
private theorem certP6803 : Nat.Prime 6803 := by norm_num
private theorem certP6173042201 : Nat.Prime 6173042201 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 5, 13, 349, 6803]
  · decide
  · simp [certP2, certP5, certP13, certP349, certP6803]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP303030097115152045811 : Nat.Prime 303030097115152045811 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 173, 28375297, 6173042201]
  · decide
  · simp [certP2, certP5, certP173, certP28375297, certP6173042201]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2474797106203519873202923997 : Nat.Prime 2474797106203519873202923997 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2041709, 303030097115152045811]
  · decide
  · simp [certP2, certP2041709, certP303030097115152045811]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row472 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (472*q^2) := by
  apply repeatCertificate 472 2 236 241127 232 3866624 8 [(2474797106203519873202923997,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2474797106203519873202923997]
  · decide +kernel
private theorem certP52433 : Nat.Prime 52433 := by norm_num
private theorem certP2287 : Nat.Prime 2287 := by norm_num
private theorem certP477973 : Nat.Prime 477973 := by norm_num
private theorem certP5953 : Nat.Prime 5953 := by norm_num
private theorem certP5417231 : Nat.Prime 5417231 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 7, 13, 5953]
  · decide
  · simp [certP2, certP5, certP7, certP13, certP5953]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10834463 : Nat.Prime 10834463 := by
  apply prime_of_lucas_residues _ 5 [2, 5417231]
  · decide
  · simp [certP2, certP5417231]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11789 : Nat.Prime 11789 := by norm_num
private theorem certP1508993 : Nat.Prime 1508993 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 11789]
  · decide
  · simp [certP2, certP11789]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30179861 : Nat.Prime 30179861 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 1508993]
  · decide
  · simp [certP2, certP5, certP1508993]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4376087750251585581893 : Nat.Prime 4376087750251585581893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 477973, 10834463, 30179861]
  · decide
  · simp [certP2, certP7, certP477973, certP10834463, certP30179861]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP120097352217904514709471493 : Nat.Prime 120097352217904514709471493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 2287, 4376087750251585581893]
  · decide
  · simp [certP2, certP3, certP2287, certP4376087750251585581893]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row473 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (473*q^2) := by
  apply repeatCertificate 473 1 473 482254 420 473 1 [(2,4), (29,1), (52433,1), (120097352217904514709471493,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP52433, certP120097352217904514709471493]
  · decide +kernel
private theorem certP313 : Nat.Prime 313 := by norm_num
private theorem certP740461 : Nat.Prime 740461 := by norm_num
private theorem certP179 : Nat.Prime 179 := by norm_num
private theorem certP7151 : Nat.Prime 7151 := by norm_num
private theorem certP13486787 : Nat.Prime 13486787 := by
  apply prime_of_lucas_residues _ 2 [2, 23, 41, 7151]
  · decide
  · simp [certP2, certP23, certP41, certP7151]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4046036101 : Nat.Prime 4046036101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 13486787]
  · decide
  · simp [certP2, certP3, certP5, certP13486787]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6886353443903 : Nat.Prime 6886353443903 := by
  apply prime_of_lucas_residues _ 5 [2, 23, 37, 4046036101]
  · decide
  · simp [certP2, certP23, certP37, certP4046036101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP857929457455211353 : Nat.Prime 857929457455211353 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 29, 179, 6886353443903]
  · decide
  · simp [certP2, certP3, certP29, certP179, certP6886353443903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row474 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (474*q^2) := by
  apply repeatCertificate 474 2 237 241127 156 19197 5 [(2,4), (5,1), (17,1), (313,1), (740461,1), (857929457455211353,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP17, certP313, certP740461, certP857929457455211353]
  · decide +kernel
private theorem certP71473 : Nat.Prime 71473 := by norm_num
private theorem certP10639 : Nat.Prime 10639 := by norm_num
private theorem certP1532017 : Nat.Prime 1532017 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 10639]
  · decide
  · simp [certP2, certP3, certP10639]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1483 : Nat.Prime 1483 := by norm_num
private theorem certP56597 : Nat.Prime 56597 := by norm_num
private theorem certP67237237 : Nat.Prime 67237237 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 3, 11, 56597]
  · decide
  · simp [certP2, certP3, certP11, certP56597]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP429961690494953 : Nat.Prime 429961690494953 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 7, 11, 1483, 67237237]
  · decide
  · simp [certP2, certP7, certP11, certP1483, certP67237237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row475 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (475*q^2) := by
  apply repeatCertificate 475 1 475 482254 360 296875 3 [(2,4), (41,1), (97,1), (71473,1), (1532017,1), (429961690494953,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP97, certP71473, certP1532017, certP429961690494953]
  · decide +kernel
private theorem certP164837 : Nat.Prime 164837 := by norm_num
private theorem certP5934133 : Nat.Prime 5934133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 164837]
  · decide
  · simp [certP2, certP3, certP164837]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7417 : Nat.Prime 7417 := by norm_num
private theorem certP133733 : Nat.Prime 133733 := by norm_num
private theorem certP362951363 : Nat.Prime 362951363 := by
  apply prime_of_lucas_residues _ 2 [2, 23, 59, 133733]
  · decide
  · simp [certP2, certP23, certP59, certP133733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP974507713892303 : Nat.Prime 974507713892303 := by
  apply prime_of_lucas_residues _ 5 [2, 181, 7417, 362951363]
  · decide
  · simp [certP2, certP181, certP7417, certP362951363]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8267723444662298653 : Nat.Prime 8267723444662298653 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 7, 101, 974507713892303]
  · decide
  · simp [certP2, certP3, certP7, certP101, certP974507713892303]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row476 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (476*q^2) := by
  apply repeatCertificate 476 2 238 241127 192 60928 9 [(13,1), (181,1), (5934133,1), (8267723444662298653,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP181, certP5934133, certP8267723444662298653]
  · decide +kernel
private theorem certP1361 : Nat.Prime 1361 := by norm_num
private theorem certP2357 : Nat.Prime 2357 := by norm_num
private theorem certP11689 : Nat.Prime 11689 := by norm_num
private theorem certP751 : Nat.Prime 751 := by norm_num
private theorem certP461 : Nat.Prime 461 := by norm_num
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP757 : Nat.Prime 757 := by norm_num
private theorem certP5483 : Nat.Prime 5483 := by norm_num
private theorem certP8301263 : Nat.Prime 8301263 := by
  apply prime_of_lucas_residues _ 5 [2, 757, 5483]
  · decide
  · simp [certP2, certP757, certP5483]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP448268203 : Nat.Prime 448268203 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 8301263]
  · decide
  · simp [certP2, certP3, certP8301263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP212479128223 : Nat.Prime 212479128223 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 79, 448268203]
  · decide
  · simp [certP2, certP3, certP79, certP448268203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP195905756221607 : Nat.Prime 195905756221607 := by
  apply prime_of_lucas_residues _ 5 [2, 461, 212479128223]
  · decide
  · simp [certP2, certP461, certP212479128223]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26482540126036834261 : Nat.Prime 26482540126036834261 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 751, 195905756221607]
  · decide
  · simp [certP2, certP3, certP5, certP751, certP195905756221607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row477 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (477*q^2) := by
  apply repeatCertificate 477 1 477 482254 312 38637 3 [(2,4), (1361,1), (2357,1), (11689,1), (26482540126036834261,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1361, certP2357, certP11689, certP26482540126036834261]
  · decide +kernel
private theorem certP5741 : Nat.Prime 5741 := by norm_num
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP53777 : Nat.Prime 53777 := by norm_num
private theorem certP47861531 : Nat.Prime 47861531 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 89, 53777]
  · decide
  · simp [certP2, certP5, certP89, certP53777]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP250794422441 : Nat.Prime 250794422441 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 131, 47861531]
  · decide
  · simp [certP2, certP5, certP131, certP47861531]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP3559 : Nat.Prime 3559 := by norm_num
private theorem certP58332011 : Nat.Prime 58332011 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 11, 149, 3559]
  · decide
  · simp [certP2, certP5, certP11, certP149, certP3559]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP997477388101 : Nat.Prime 997477388101 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 3, 5, 5, 19, 58332011]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP58332011]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27929366866829 : Nat.Prime 27929366866829 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 997477388101]
  · decide
  · simp [certP2, certP7, certP997477388101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2734484236098394080439390230533 : Nat.Prime 2734484236098394080439390230533 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 5741, 250794422441, 27929366866829]
  · decide
  · simp [certP2, certP17, certP5741, certP250794422441, certP27929366866829]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row478 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (478*q^2) := by
  apply repeatCertificate 478 2 239 241127 238 239 1 [(2,4), (2734484236098394080439390230533,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2734484236098394080439390230533]
  · decide +kernel
private theorem certP2293 : Nat.Prime 2293 := by norm_num
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP1933 : Nat.Prime 1933 := by norm_num
private theorem certP3259 : Nat.Prime 3259 := by norm_num
private theorem certP1915092689 : Nat.Prime 1915092689 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 19, 1933, 3259]
  · decide
  · simp [certP2, certP19, certP1933, certP3259]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3830185379 : Nat.Prime 3830185379 := by
  apply prime_of_lucas_residues _ 2 [2, 1915092689]
  · decide
  · simp [certP2, certP1915092689]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP111611 : Nat.Prime 111611 := by norm_num
private theorem certP613297 : Nat.Prime 613297 := by norm_num
private theorem certP8214082976041 : Nat.Prime 8214082976041 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 5, 111611, 613297]
  · decide
  · simp [certP2, certP3, certP5, certP111611, certP613297]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP370993542413221736589523889 : Nat.Prime 370993542413221736589523889 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 11, 67, 3830185379, 8214082976041]
  · decide
  · simp [certP2, certP11, certP67, certP3830185379, certP8214082976041]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row479 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (479*q^2) := by
  apply repeatCertificate 479 1 479 482254 478 479 1 [(2,4), (5,2), (13,1), (2293,1), (370993542413221736589523889,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP2293, certP370993542413221736589523889]
  · decide +kernel
private theorem certP20477 : Nat.Prime 20477 := by norm_num
private theorem certP72073 : Nat.Prime 72073 := by norm_num
private theorem certP26393 : Nat.Prime 26393 := by norm_num
private theorem certP5278601 : Nat.Prime 5278601 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 26393]
  · decide
  · simp [certP2, certP5, certP26393]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP200586839 : Nat.Prime 200586839 := by
  apply prime_of_lucas_residues _ 13 [2, 19, 5278601]
  · decide
  · simp [certP2, certP19, certP5278601]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2988463079525401 : Nat.Prime 2988463079525401 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 3, 3, 5, 5, 31, 89, 200586839]
  · decide
  · simp [certP2, certP3, certP5, certP31, certP89, certP200586839]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP861549998122536905093 : Nat.Prime 861549998122536905093 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 72073, 2988463079525401]
  · decide
  · simp [certP2, certP72073, certP2988463079525401]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row480 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (480*q^2) := by
  apply repeatCertificate 480 2 240 241127 128 251658240 6 [(20477,1), (861549998122536905093,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP20477, certP861549998122536905093]
  · decide +kernel
private theorem certP449 : Nat.Prime 449 := by norm_num
private theorem certP505067 : Nat.Prime 505067 := by norm_num
private theorem certP18182413 : Nat.Prime 18182413 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 505067]
  · decide
  · simp [certP2, certP3, certP505067]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP211 : Nat.Prime 211 := by norm_num
private theorem certP4051 : Nat.Prime 4051 := by norm_num
private theorem certP56269 : Nat.Prime 56269 := by norm_num
private theorem certP21643446019051 : Nat.Prime 21643446019051 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 5, 5, 211, 4051, 56269]
  · decide
  · simp [certP2, certP3, certP5, certP211, certP4051, certP56269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP166217509884676022209 : Nat.Prime 166217509884676022209 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 2, 2, 3, 3, 67, 199, 21643446019051]
  · decide
  · simp [certP2, certP3, certP67, certP199, certP21643446019051]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row481 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (481*q^2) := by
  apply repeatCertificate 481 1 481 482254 432 481 1 [(2,4), (149,1), (449,1), (18182413,1), (166217509884676022209,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP149, certP449, certP18182413, certP166217509884676022209]
  · decide +kernel
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP9133 : Nat.Prime 9133 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP3511 : Nat.Prime 3511 := by norm_num
private theorem certP1117 : Nat.Prime 1117 := by norm_num
private theorem certP439 : Nat.Prime 439 := by norm_num
private theorem certP503 : Nat.Prime 503 := by norm_num
private theorem certP74636147 : Nat.Prime 74636147 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 13, 439, 503]
  · decide
  · simp [certP2, certP13, certP439, certP503]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP295291496896859 : Nat.Prime 295291496896859 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 11, 23, 1117, 74636147]
  · decide
  · simp [certP2, certP7, certP11, certP23, certP1117, certP74636147]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1204579786210476522665141 : Nat.Prime 1204579786210476522665141 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 43, 193, 3511, 295291496896859]
  · decide
  · simp [certP2, certP5, certP7, certP43, certP193, certP3511, certP295291496896859]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row482 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (482*q^2) := by
  apply repeatCertificate 482 2 241 241127 240 241 1 [(2,4), (257,1), (9133,1), (1204579786210476522665141,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP257, certP9133, certP1204579786210476522665141]
  · decide +kernel
private theorem certP423769 : Nat.Prime 423769 := by norm_num
private theorem certP56443 : Nat.Prime 56443 := by norm_num
private theorem certP36847 : Nat.Prime 36847 := by norm_num
private theorem certP367 : Nat.Prime 367 := by norm_num
private theorem certP746177 : Nat.Prime 746177 := by norm_num
private theorem certP547693919 : Nat.Prime 547693919 := by
  apply prime_of_lucas_residues _ 11 [2, 367, 746177]
  · decide
  · simp [certP2, certP367, certP746177]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP40361755666787 : Nat.Prime 40361755666787 := by
  apply prime_of_lucas_residues _ 2 [2, 36847, 547693919]
  · decide
  · simp [certP2, certP36847, certP547693919]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP164025977407233022153 : Nat.Prime 164025977407233022153 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 3, 56443, 40361755666787]
  · decide
  · simp [certP2, certP3, certP56443, certP40361755666787]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row483 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (483*q^2) := by
  apply repeatCertificate 483 1 483 482254 264 39123 5 [(2,4), (13,1), (757,1), (423769,1), (164025977407233022153,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP757, certP423769, certP164025977407233022153]
  · decide +kernel
private theorem certP12577 : Nat.Prime 12577 := by norm_num
private theorem certP3229 : Nat.Prime 3229 := by norm_num
private theorem certP16493 : Nat.Prime 16493 := by norm_num
private theorem certP132047 : Nat.Prime 132047 := by norm_num
private theorem certP65231219 : Nat.Prime 65231219 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 19, 132047]
  · decide
  · simp [certP2, certP13, certP19, certP132047]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP102550917808934037361 : Nat.Prime 102550917808934037361 := by
  apply prime_of_lucas_residues _ 31 [2, 2, 2, 2, 3, 3, 5, 41, 3229, 16493, 65231219]
  · decide
  · simp [certP2, certP3, certP5, certP41, certP3229, certP16493, certP65231219]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row484 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (484*q^2) := by
  apply repeatCertificate 484 2 242 241127 220 7256313856 12 [(12577,1), (102550917808934037361,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP12577, certP102550917808934037361]
  · decide +kernel
private theorem certP26437 : Nat.Prime 26437 := by norm_num
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP3353891 : Nat.Prime 3353891 := by
  apply prime_of_lucas_residues _ 13 [2, 5, 31, 31, 349]
  · decide
  · simp [certP2, certP5, certP31, certP349]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP528264663629 : Nat.Prime 528264663629 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 13, 233, 3353891]
  · decide
  · simp [certP2, certP13, certP233, certP3353891]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2269 : Nat.Prime 2269 := by norm_num
private theorem certP12689 : Nat.Prime 12689 := by norm_num
private theorem certP87721 : Nat.Prime 87721 := by norm_num
private theorem certP606145253726641 : Nat.Prime 606145253726641 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 5, 2269, 12689, 87721]
  · decide
  · simp [certP2, certP3, certP5, certP2269, certP12689, certP87721]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row485 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (485*q^2) := by
  apply repeatCertificate 485 1 485 482254 384 485 1 [(2,4), (17,1), (26437,1), (528264663629,1), (606145253726641,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP26437, certP528264663629, certP606145253726641]
  · decide +kernel
private theorem certP433 : Nat.Prime 433 := by norm_num
private theorem certP191 : Nat.Prime 191 := by norm_num
private theorem certP2219039 : Nat.Prime 2219039 := by
  apply prime_of_lucas_residues _ 7 [2, 37, 157, 191]
  · decide
  · simp [certP2, certP37, certP157, certP191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4438079 : Nat.Prime 4438079 := by
  apply prime_of_lucas_residues _ 7 [2, 2219039]
  · decide
  · simp [certP2, certP2219039]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP568074113 : Nat.Prime 568074113 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 4438079]
  · decide
  · simp [certP2, certP4438079]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13633778713 : Nat.Prime 13633778713 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 568074113]
  · decide
  · simp [certP2, certP3, certP568074113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1799658790117 : Nat.Prime 1799658790117 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 13633778713]
  · decide
  · simp [certP2, certP3, certP11, certP13633778713]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17143549634654543 : Nat.Prime 17143549634654543 := by
  apply prime_of_lucas_residues _ 5 [2, 11, 433, 1799658790117]
  · decide
  · simp [certP2, certP11, certP433, certP1799658790117]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2745985206280426079569 : Nat.Prime 2745985206280426079569 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 3, 47, 71, 17143549634654543]
  · decide
  · simp [certP2, certP3, certP47, certP71, certP17143549634654543]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row486 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (486*q^2) := by
  apply repeatCertificate 486 2 243 241127 162 10460353203 5 [(2,4), (13,1), (2745985206280426079569,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP2745985206280426079569]
  · decide +kernel
private theorem certP326437 : Nat.Prime 326437 := by norm_num
private theorem certP1305749 : Nat.Prime 1305749 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 326437]
  · decide
  · simp [certP2, certP326437]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP811 : Nat.Prime 811 := by norm_num
private theorem certP54998777 : Nat.Prime 54998777 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 7, 173, 811]
  · decide
  · simp [certP2, certP7, certP173, certP811]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP2339 : Nat.Prime 2339 := by norm_num
private theorem certP334823173 : Nat.Prime 334823173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 79, 151, 2339]
  · decide
  · simp [certP2, certP3, certP79, certP151, certP2339]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP1565651 : Nat.Prime 1565651 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 5, 173, 181]
  · decide
  · simp [certP2, certP5, certP173, certP181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12287229049 : Nat.Prime 12287229049 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 3, 3, 109, 1565651]
  · decide
  · simp [certP2, certP3, certP109, certP1565651]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row487 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (487*q^2) := by
  apply repeatCertificate 487 1 487 482254 486 487 1 [(2,4), (1305749,1), (54998777,1), (334823173,1), (12287229049,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1305749, certP54998777, certP334823173, certP12287229049]
  · decide +kernel
private theorem certP1063 : Nat.Prime 1063 := by norm_num
private theorem certP24203 : Nat.Prime 24203 := by norm_num
private theorem certP1016527 : Nat.Prime 1016527 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 24203]
  · decide
  · simp [certP2, certP3, certP7, certP24203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4370521 : Nat.Prime 4370521 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 3, 5, 7, 11, 11, 43]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP11, certP43]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP262331 : Nat.Prime 262331 := by norm_num
private theorem certP3147973 : Nat.Prime 3147973 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 262331]
  · decide
  · simp [certP2, certP3, certP262331]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17873680166834287483099 : Nat.Prime 17873680166834287483099 := by
  apply prime_of_lucas_residues _ 10 [2, 3, 3, 71, 1016527, 4370521, 3147973]
  · decide
  · simp [certP2, certP3, certP71, certP1016527, certP4370521, certP3147973]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP75998888069379390378136949 : Nat.Prime 75998888069379390378136949 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1063, 17873680166834287483099]
  · decide
  · simp [certP2, certP1063, certP17873680166834287483099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row488 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (488*q^2) := by
  apply repeatCertificate 488 2 244 241127 240 999424 7 [(149,1), (75998888069379390378136949,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP149, certP75998888069379390378136949]
  · decide +kernel
private theorem certP85297 : Nat.Prime 85297 := by norm_num
private theorem certP797 : Nat.Prime 797 := by norm_num
private theorem certP10303 : Nat.Prime 10303 := by norm_num
private theorem certP39551 : Nat.Prime 39551 := by norm_num
private theorem certP726149 : Nat.Prime 726149 := by norm_num
private theorem certP1206236602159 : Nat.Prime 1206236602159 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 39551, 726149]
  · decide
  · simp [certP2, certP3, certP7, certP39551, certP726149]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP178290018044985763243 : Nat.Prime 178290018044985763243 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 797, 10303, 1206236602159]
  · decide
  · simp [certP2, certP3, certP797, certP10303, certP1206236602159]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP664308607235616953843419 : Nat.Prime 664308607235616953843419 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 3, 23, 178290018044985763243]
  · decide
  · simp [certP2, certP3, certP23, certP178290018044985763243]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2657234428942467815373677 : Nat.Prime 2657234428942467815373677 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 664308607235616953843419]
  · decide
  · simp [certP2, certP664308607235616953843419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row489 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (489*q^2) := by
  apply repeatCertificate 489 1 489 482254 324 39609 5 [(2,4), (5,1), (85297,1), (2657234428942467815373677,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP85297, certP2657234428942467815373677]
  · decide +kernel
private theorem certP11549 : Nat.Prime 11549 := by norm_num
private theorem certP15649 : Nat.Prime 15649 := by norm_num
private theorem certP839 : Nat.Prime 839 := by norm_num
private theorem certP2371 : Nat.Prime 2371 := by norm_num
private theorem certP517209941 : Nat.Prime 517209941 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 13, 839, 2371]
  · decide
  · simp [certP2, certP5, certP13, certP839, certP2371]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP139229863544128219 : Nat.Prime 139229863544128219 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 47, 61, 15649, 517209941]
  · decide
  · simp [certP2, certP3, certP47, certP61, certP15649, certP517209941]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14831321984174714400757 : Nat.Prime 14831321984174714400757 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 11, 269, 139229863544128219]
  · decide
  · simp [certP2, certP3, certP11, certP269, certP139229863544128219]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP59325287936698857603029 : Nat.Prime 59325287936698857603029 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 14831321984174714400757]
  · decide
  · simp [certP2, certP14831321984174714400757]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row490 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (490*q^2) := by
  apply repeatCertificate 490 2 245 241127 168 588245 3 [(2,4), (11549,1), (59325287936698857603029,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP11549, certP59325287936698857603029]
  · decide +kernel
private theorem certP29453 : Nat.Prime 29453 := by norm_num
private theorem certP76577801 : Nat.Prime 76577801 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 13, 29453]
  · decide
  · simp [certP2, certP5, certP13, certP29453]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP153155603 : Nat.Prime 153155603 := by
  apply prime_of_lucas_residues _ 2 [2, 76577801]
  · decide
  · simp [certP2, certP76577801]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP196039171841 : Nat.Prime 196039171841 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 153155603]
  · decide
  · simp [certP2, certP5, certP153155603]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP607 : Nat.Prime 607 := by norm_num
private theorem certP2897819 : Nat.Prime 2897819 := by
  apply prime_of_lucas_residues _ 6 [2, 7, 11, 31, 607]
  · decide
  · simp [certP2, certP7, certP11, certP31, certP607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP88969 : Nat.Prime 88969 := by norm_num
private theorem certP126335981 : Nat.Prime 126335981 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 71, 88969]
  · decide
  · simp [certP2, certP5, certP71, certP88969]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3284735507 : Nat.Prime 3284735507 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 126335981]
  · decide
  · simp [certP2, certP13, certP126335981]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP228445655091821593 : Nat.Prime 228445655091821593 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 2897819, 3284735507]
  · decide
  · simp [certP2, certP3, certP2897819, certP3284735507]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row491 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (491*q^2) := by
  apply repeatCertificate 491 1 491 482254 490 491 1 [(2,4), (17,1), (401,1), (196039171841,1), (228445655091821593,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP401, certP196039171841, certP228445655091821593]
  · decide +kernel
private theorem certP24473 : Nat.Prime 24473 := by norm_num
private theorem certP169933 : Nat.Prime 169933 := by norm_num
private theorem certP163135681 : Nat.Prime 163135681 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 2, 3, 5, 169933]
  · decide
  · simp [certP2, certP3, certP5, certP169933]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP978814087 : Nat.Prime 978814087 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 163135681]
  · decide
  · simp [certP2, certP3, certP163135681]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1171 : Nat.Prime 1171 := by norm_num
private theorem certP739 : Nat.Prime 739 := by norm_num
private theorem certP1294729 : Nat.Prime 1294729 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 73, 739]
  · decide
  · simp [certP2, certP3, certP73, certP739]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1027934552803 : Nat.Prime 1027934552803 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 113, 1171, 1294729]
  · decide
  · simp [certP2, certP3, certP113, certP1171, certP1294729]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4000479519491344021783337 : Nat.Prime 4000479519491344021783337 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 7, 71, 978814087, 1027934552803]
  · decide
  · simp [certP2, certP7, certP71, certP978814087, certP1027934552803]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row492 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (492*q^2) := by
  apply repeatCertificate 492 2 246 241127 160 62976 9 [(24473,1), (4000479519491344021783337,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP24473, certP4000479519491344021783337]
  · decide +kernel
private theorem certP5689 : Nat.Prime 5689 := by norm_num
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP5171 : Nat.Prime 5171 := by norm_num
private theorem certP88527521 : Nat.Prime 88527521 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 107, 5171]
  · decide
  · simp [certP2, certP5, certP107, certP5171]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP255149 : Nat.Prime 255149 := by norm_num
private theorem certP997 : Nat.Prime 997 := by norm_num
private theorem certP45179 : Nat.Prime 45179 := by norm_num
private theorem certP32257807 : Nat.Prime 32257807 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 7, 17, 45179]
  · decide
  · simp [certP2, certP3, certP7, certP17, certP45179]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP128644134317 : Nat.Prime 128644134317 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 997, 32257807]
  · decide
  · simp [certP2, certP997, certP32257807]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP771864805903 : Nat.Prime 771864805903 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 128644134317]
  · decide
  · simp [certP2, certP3, certP128644134317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8665383467899160069 : Nat.Prime 8665383467899160069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 255149, 771864805903]
  · decide
  · simp [certP2, certP11, certP255149, certP771864805903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row493 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (493*q^2) := by
  apply repeatCertificate 493 1 493 482254 448 493 1 [(2,4), (53,1), (5689,1), (88527521,1), (8665383467899160069,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP5689, certP88527521, certP8665383467899160069]
  · decide +kernel
private theorem certP21727 : Nat.Prime 21727 := by norm_num
private theorem certP761 : Nat.Prime 761 := by norm_num
private theorem certP15737 : Nat.Prime 15737 := by norm_num
private theorem certP48023 : Nat.Prime 48023 := by norm_num
private theorem certP311364035813 : Nat.Prime 311364035813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 103, 15737, 48023]
  · decide
  · simp [certP2, certP103, certP15737, certP48023]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3791168500059089 : Nat.Prime 3791168500059089 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 761, 311364035813]
  · decide
  · simp [certP2, certP761, certP311364035813]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1759102184027417297 : Nat.Prime 1759102184027417297 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 29, 3791168500059089]
  · decide
  · simp [certP2, certP29, certP3791168500059089]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP489764243338860199227638118461 : Nat.Prime 489764243338860199227638118461 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 11, 53, 157, 21727, 1759102184027417297]
  · decide
  · simp [certP2, certP5, certP7, certP11, certP53, certP157, certP21727, certP1759102184027417297]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row494 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (494*q^2) := by
  apply repeatCertificate 494 2 247 241127 216 247 1 [(2,4), (5,1), (489764243338860199227638118461,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP489764243338860199227638118461]
  · decide +kernel
private theorem certP1049 : Nat.Prime 1049 := by norm_num
private theorem certP5581 : Nat.Prime 5581 := by norm_num
private theorem certP288383 : Nat.Prime 288383 := by norm_num
private theorem certP617 : Nat.Prime 617 := by norm_num
private theorem certP157901 : Nat.Prime 157901 := by norm_num
private theorem certP584549503 : Nat.Prime 584549503 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 617, 157901]
  · decide
  · simp [certP2, certP3, certP617, certP157901]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP32224632473108742841 : Nat.Prime 32224632473108742841 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 3, 3, 3, 5, 59, 288383, 584549503]
  · decide
  · simp [certP2, certP3, certP5, certP59, certP288383, certP584549503]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row495 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (495*q^2) := by
  apply repeatCertificate 495 1 495 482254 240 125296875 6 [(2,4), (1049,1), (5581,1), (32224632473108742841,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1049, certP5581, certP32224632473108742841]
  · decide +kernel
private theorem certP618029 : Nat.Prime 618029 := by norm_num
private theorem certP385403 : Nat.Prime 385403 := by norm_num
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP54751 : Nat.Prime 54751 := by norm_num
private theorem certP10731197 : Nat.Prime 10731197 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 7, 54751]
  · decide
  · simp [certP2, certP7, certP54751]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2258788194137 : Nat.Prime 2258788194137 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 83, 317, 10731197]
  · decide
  · simp [certP2, certP83, certP317, certP10731197]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP295984873770893951741 : Nat.Prime 295984873770893951741 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 5, 17, 385403, 2258788194137]
  · decide
  · simp [certP2, certP5, certP17, certP385403, certP2258788194137]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row496 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (496*q^2) := by
  apply repeatCertificate 496 2 248 241127 240 65011712 7 [(618029,1), (295984873770893951741,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP618029, certP295984873770893951741]
  · decide +kernel
private theorem certP5333 : Nat.Prime 5333 := by norm_num
private theorem certP50753 : Nat.Prime 50753 := by norm_num
private theorem certP25037 : Nat.Prime 25037 := by norm_num
private theorem certP487 : Nat.Prime 487 := by norm_num
private theorem certP6108929 : Nat.Prime 6108929 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 7, 7, 487]
  · decide
  · simp [certP2, certP7, certP487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12217859 : Nat.Prime 12217859 := by
  apply prime_of_lucas_residues _ 2 [2, 6108929]
  · decide
  · simp [certP2, certP6108929]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1759371697 : Nat.Prime 1759371697 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 3, 12217859]
  · decide
  · simp [certP2, certP3, certP12217859]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7037486789 : Nat.Prime 7037486789 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1759371697]
  · decide
  · simp [certP2, certP1759371697]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP506699048809 : Nat.Prime 506699048809 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 7037486789]
  · decide
  · simp [certP2, certP3, certP7037486789]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row497 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (497*q^2) := by
  apply repeatCertificate 497 1 497 482254 420 1193297 5 [(2,4), (17,1), (37,2), (5333,1), (50753,1), (25037,1), (506699048809,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP37, certP5333, certP50753, certP25037, certP506699048809]
  · decide +kernel
private theorem certP37493 : Nat.Prime 37493 := by norm_num
private theorem certP8719 : Nat.Prime 8719 := by norm_num
private theorem certP41201 : Nat.Prime 41201 := by norm_num
private theorem certP281 : Nat.Prime 281 := by norm_num
private theorem certP211681 : Nat.Prime 211681 := by norm_num
private theorem certP246375939263 : Nat.Prime 246375939263 := by
  apply prime_of_lucas_residues _ 5 [2, 19, 109, 281, 211681]
  · decide
  · simp [certP2, certP19, certP109, certP281, certP211681]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP492751878527 : Nat.Prime 492751878527 := by
  apply prime_of_lucas_residues _ 5 [2, 246375939263]
  · decide
  · simp [certP2, certP246375939263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2436224417662911241 : Nat.Prime 2436224417662911241 := by
  apply prime_of_lucas_residues _ 23 [2, 2, 2, 3, 5, 41201, 492751878527]
  · decide
  · simp [certP2, certP3, certP5, certP41201, certP492751878527]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP84965762790411692441117 : Nat.Prime 84965762790411692441117 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 8719, 2436224417662911241]
  · decide
  · simp [certP2, certP8719, certP2436224417662911241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP44522059702175726839145309 : Nat.Prime 44522059702175726839145309 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 131, 84965762790411692441117]
  · decide
  · simp [certP2, certP131, certP84965762790411692441117]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row498 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (498*q^2) := by
  apply repeatCertificate 498 2 249 241127 164 249 1 [(2,4), (37493,1), (44522059702175726839145309,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37493, certP44522059702175726839145309]
  · decide +kernel
private theorem certP1523 : Nat.Prime 1523 := by norm_num
private theorem certP3407 : Nat.Prime 3407 := by norm_num
private theorem certP518886101 : Nat.Prime 518886101 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 5, 1523, 3407]
  · decide
  · simp [certP2, certP5, certP1523, certP3407]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP251 : Nat.Prime 251 := by norm_num
private theorem certP108967 : Nat.Prime 108967 := by norm_num
private theorem certP647 : Nat.Prime 647 := by norm_num
private theorem certP5424449 : Nat.Prime 5424449 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 131, 647]
  · decide
  · simp [certP2, certP131, certP647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP911307433 : Nat.Prime 911307433 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 7, 5424449]
  · decide
  · simp [certP2, certP3, certP7, certP5424449]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1719818907298582809001 : Nat.Prime 1719818907298582809001 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 5, 5, 5, 23, 251, 108967, 911307433]
  · decide
  · simp [certP2, certP3, certP5, certP23, certP251, certP108967, certP911307433]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row499 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (499*q^2) := by
  apply repeatCertificate 499 1 499 482254 498 499 1 [(2,4), (5,1), (73,1), (518886101,1), (1719818907298582809001,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP73, certP518886101, certP1719818907298582809001]
  · decide +kernel
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP49339 : Nat.Prime 49339 := by norm_num
private theorem certP380591 : Nat.Prime 380591 := by norm_num
private theorem certP13701277 : Nat.Prime 13701277 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 380591]
  · decide
  · simp [certP2, certP3, certP380591]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2192204321 : Nat.Prime 2192204321 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 13701277]
  · decide
  · simp [certP2, certP5, certP13701277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4384408643 : Nat.Prime 4384408643 := by
  apply prime_of_lucas_residues _ 2 [2, 2192204321]
  · decide
  · simp [certP2, certP2192204321]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1550651301699532158389 : Nat.Prime 1550651301699532158389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 19, 257, 367, 49339, 4384408643]
  · decide
  · simp [certP2, certP19, certP257, certP367, certP49339, certP4384408643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row500 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (500*q^2) := by
  apply repeatCertificate 500 2 250 241127 200 25000000000 9 [(229,1), (1550651301699532158389,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP229, certP1550651301699532158389]
  · decide +kernel
private theorem certP4183664213 : Nat.Prime 4183664213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 13, 23, 23, 21727]
  · decide
  · simp [certP2, certP7, certP13, certP23, certP21727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP261329 : Nat.Prime 261329 := by norm_num
private theorem certP6271897 : Nat.Prime 6271897 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 261329]
  · decide
  · simp [certP2, certP3, certP261329]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2887 : Nat.Prime 2887 := by norm_num
private theorem certP51186511 : Nat.Prime 51186511 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5, 197, 2887]
  · decide
  · simp [certP2, certP3, certP5, certP197, certP2887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP139797280935194948353 : Nat.Prime 139797280935194948353 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 7, 6271897, 51186511]
  · decide
  · simp [certP2, certP3, certP7, certP6271897, certP51186511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row501 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (501*q^2) := by
  apply repeatCertificate 501 1 501 482254 332 501 1 [(2,4), (173,1), (4183664213,1), (139797280935194948353,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP173, certP4183664213, certP139797280935194948353]
  · decide +kernel
private theorem certP364717 : Nat.Prime 364717 := by norm_num
private theorem certP242729 : Nat.Prime 242729 := by norm_num
private theorem certP80100571 : Nat.Prime 80100571 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 11, 242729]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP242729]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13487 : Nat.Prime 13487 := by norm_num
private theorem certP31424711 : Nat.Prime 31424711 := by
  apply prime_of_lucas_residues _ 17 [2, 5, 233, 13487]
  · decide
  · simp [certP2, certP5, certP233, certP13487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP331537187347669817473 : Nat.Prime 331537187347669817473 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 7, 7, 7, 80100571, 31424711]
  · decide
  · simp [certP2, certP3, certP7, certP80100571, certP31424711]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row502 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (502*q^2) := by
  apply repeatCertificate 502 2 251 241127 250 251 1 [(2,4), (13,1), (29,1), (73,1), (364717,1), (331537187347669817473,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP29, certP73, certP364717, certP331537187347669817473]
  · decide +kernel
private theorem certP24953 : Nat.Prime 24953 := by norm_num
private theorem certP3209 : Nat.Prime 3209 := by norm_num
private theorem certP1511 : Nat.Prime 1511 := by norm_num
private theorem certP136189453 : Nat.Prime 136189453 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 7, 29, 37, 1511]
  · decide
  · simp [certP2, certP3, certP7, certP29, certP37, certP1511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9181 : Nat.Prime 9181 := by norm_num
private theorem certP53861 : Nat.Prime 53861 := by norm_num
private theorem certP97910572519 : Nat.Prime 97910572519 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 11, 9181, 53861]
  · decide
  · simp [certP2, certP3, certP11, certP9181, certP53861]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP69833359790965094905264417 : Nat.Prime 69833359790965094905264417 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 3, 17, 3209, 136189453, 97910572519]
  · decide
  · simp [certP2, certP3, certP17, certP3209, certP136189453, certP97910572519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row503 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (503*q^2) := by
  apply repeatCertificate 503 1 503 482254 502 503 1 [(2,4), (193,1), (24953,1), (69833359790965094905264417,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP193, certP24953, certP69833359790965094905264417]
  · decide +kernel
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP12049 : Nat.Prime 12049 := by norm_num
private theorem certP787537 : Nat.Prime 787537 := by norm_num
private theorem certP4621 : Nat.Prime 4621 := by norm_num
private theorem certP11443 : Nat.Prime 11443 := by norm_num
private theorem certP1903611709 : Nat.Prime 1903611709 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 4621, 11443]
  · decide
  · simp [certP2, certP3, certP4621, certP11443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row504 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (504*q^2) := by
  apply repeatCertificate 504 2 252 241127 144 6772211712 7 [(5,1), (41,1), (241,1), (12049,1), (787537,1), (1903611709,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP41, certP241, certP12049, certP787537, certP1903611709]
  · decide +kernel
private theorem certP14591 : Nat.Prime 14591 := by norm_num
private theorem certP3151657 : Nat.Prime 3151657 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 3, 14591]
  · decide
  · simp [certP2, certP3, certP14591]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP971237 : Nat.Prime 971237 := by norm_num
private theorem certP1994920799 : Nat.Prime 1994920799 := by
  apply prime_of_lucas_residues _ 7 [2, 13, 79, 971237]
  · decide
  · simp [certP2, certP13, certP79, certP971237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15959366393 : Nat.Prime 15959366393 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 1994920799]
  · decide
  · simp [certP2, certP1994920799]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53596212482680757 : Nat.Prime 53596212482680757 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 31, 53, 73, 15959366393]
  · decide
  · simp [certP2, certP7, certP31, certP53, certP73, certP15959366393]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP330688631018140270691 : Nat.Prime 330688631018140270691 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 617, 53596212482680757]
  · decide
  · simp [certP2, certP5, certP617, certP53596212482680757]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6613772620362805413821 : Nat.Prime 6613772620362805413821 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 330688631018140270691]
  · decide
  · simp [certP2, certP5, certP330688631018140270691]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row505 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (505*q^2) := by
  apply repeatCertificate 505 1 505 482254 400 315625 5 [(2,4), (13,1), (3151657,1), (6613772620362805413821,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP3151657, certP6613772620362805413821]
  · decide +kernel
private theorem certP108869 : Nat.Prime 108869 := by norm_num
private theorem certP382729 : Nat.Prime 382729 := by norm_num
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP9323 : Nat.Prime 9323 := by norm_num
private theorem certP10459 : Nat.Prime 10459 := by norm_num
private theorem certP5647861 : Nat.Prime 5647861 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 5, 10459]
  · decide
  · simp [certP2, certP3, certP5, certP10459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4375631173359301 : Nat.Prime 4375631173359301 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 277, 9323, 5647861]
  · decide
  · simp [certP2, certP3, certP5, certP277, certP9323, certP5647861]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row506 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (506*q^2) := by
  apply repeatCertificate 506 2 253 241127 220 3704173 5 [(2,4), (108869,1), (382729,1), (4375631173359301,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP108869, certP382729, certP4375631173359301]
  · decide +kernel
private theorem certP32083 : Nat.Prime 32083 := by norm_num
private theorem certP2099383189 : Nat.Prime 2099383189 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 19, 41, 32083]
  · decide
  · simp [certP2, certP3, certP7, certP19, certP41, certP32083]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP499 : Nat.Prime 499 := by norm_num
private theorem certP300499 : Nat.Prime 300499 := by norm_num
private theorem certP68513773 : Nat.Prime 68513773 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 19, 300499]
  · decide
  · simp [certP2, certP3, certP19, certP300499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1096220369 : Nat.Prime 1096220369 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 68513773]
  · decide
  · simp [certP2, certP68513773]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP65641675695721 : Nat.Prime 65641675695721 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 5, 499, 1096220369]
  · decide
  · simp [certP2, certP3, certP5, certP499, certP1096220369]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row507 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (507*q^2) := by
  apply repeatCertificate 507 1 507 482254 312 1172914587 5 [(2,4), (277,1), (2099383189,1), (65641675695721,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP277, certP2099383189, certP65641675695721]
  · decide +kernel
private theorem certP27487 : Nat.Prime 27487 := by norm_num
private theorem certP747536453 : Nat.Prime 747536453 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 523, 27487]
  · decide
  · simp [certP2, certP13, certP523, certP27487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP863 : Nat.Prime 863 := by norm_num
private theorem certP13399 : Nat.Prime 13399 := by norm_num
private theorem certP709349 : Nat.Prime 709349 := by norm_num
private theorem certP23918319523679509 : Nat.Prime 23918319523679509 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 3, 3, 863, 13399, 709349]
  · decide
  · simp [certP2, certP3, certP863, certP13399, certP709349]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row508 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (508*q^2) := by
  apply repeatCertificate 508 2 254 241127 252 520192 12 [(17,1), (89,1), (747536453,1), (23918319523679509,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP89, certP747536453, certP23918319523679509]
  · decide +kernel
private theorem certP397 : Nat.Prime 397 := by norm_num
private theorem certP709 : Nat.Prime 709 := by norm_num
private theorem certP5657 : Nat.Prime 5657 := by norm_num
private theorem certP47317 : Nat.Prime 47317 := by norm_num
private theorem certP173085587 : Nat.Prime 173085587 := by
  apply prime_of_lucas_residues _ 2 [2, 31, 59, 47317]
  · decide
  · simp [certP2, certP31, certP59, certP47317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21577541617769 : Nat.Prime 21577541617769 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 15583, 173085587]
  · decide
  · simp [certP2, certP15583, certP173085587]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row509 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (509*q^2) := by
  apply repeatCertificate 509 1 509 482254 508 509 1 [(2,4), (5,1), (13,1), (101,2), (113,1), (137,1), (397,1), (709,1), (5657,1), (21577541617769,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP101, certP113, certP137, certP397, certP709, certP5657, certP21577541617769]
  · decide +kernel
private theorem certP122777 : Nat.Prime 122777 := by norm_num
private theorem certP185869 : Nat.Prime 185869 := by norm_num
private theorem certP8291 : Nat.Prime 8291 := by norm_num
private theorem certP100984381 : Nat.Prime 100984381 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 7, 29, 8291]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP29, certP8291]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP273569 : Nat.Prime 273569 := by norm_num
private theorem certP4924243 : Nat.Prime 4924243 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 273569]
  · decide
  · simp [certP2, certP3, certP273569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2363636641 : Nat.Prime 2363636641 := by
  apply prime_of_lucas_residues _ 41 [2, 2, 2, 2, 2, 3, 5, 4924243]
  · decide
  · simp [certP2, certP3, certP5, certP4924243]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row510 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (510*q^2) := by
  apply repeatCertificate 510 2 255 241127 128 255 1 [(2,4), (257,1), (122777,1), (185869,1), (100984381,1), (2363636641,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP257, certP122777, certP185869, certP100984381, certP2363636641]
  · decide +kernel
private theorem certP405521 : Nat.Prime 405521 := by norm_num
private theorem certP827 : Nat.Prime 827 := by norm_num
private theorem certP2380897 : Nat.Prime 2380897 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 3, 3, 7, 1181]
  · decide
  · simp [certP2, certP3, certP7, certP1181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9523589 : Nat.Prime 9523589 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2380897]
  · decide
  · simp [certP2, certP2380897]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP58189128791 : Nat.Prime 58189128791 := by
  apply prime_of_lucas_residues _ 19 [2, 5, 13, 47, 9523589]
  · decide
  · simp [certP2, certP5, certP13, certP47, certP9523589]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30723860001649 : Nat.Prime 30723860001649 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 3, 11, 58189128791]
  · decide
  · simp [certP2, certP3, certP11, certP58189128791]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP304903586656364677 : Nat.Prime 304903586656364677 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 827, 30723860001649]
  · decide
  · simp [certP2, certP3, certP827, certP30723860001649]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2502648639275441268817 : Nat.Prime 2502648639275441268817 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 3, 19, 304903586656364677]
  · decide
  · simp [certP2, certP3, certP19, certP304903586656364677]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8119012630780929750175509257 : Nat.Prime 8119012630780929750175509257 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 405521, 2502648639275441268817]
  · decide
  · simp [certP2, certP405521, certP2502648639275441268817]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row511 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (511*q^2) := by
  apply repeatCertificate 511 1 511 482254 432 511 1 [(2,4), (137,1), (193,1), (8119012630780929750175509257,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP137, certP193, certP8119012630780929750175509257]
  · decide +kernel
private theorem certP13121 : Nat.Prime 13121 := by norm_num
private theorem certP13009 : Nat.Prime 13009 := by norm_num
private theorem certP52783 : Nat.Prime 52783 := by norm_num
private theorem certP174679 : Nat.Prime 174679 := by norm_num
private theorem certP3300789233207 : Nat.Prime 3300789233207 := by
  apply prime_of_lucas_residues _ 5 [2, 179, 52783, 174679]
  · decide
  · simp [certP2, certP179, certP52783, certP174679]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP79218941596969 : Nat.Prime 79218941596969 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 3300789233207]
  · decide
  · simp [certP2, certP3, certP3300789233207]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row512 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (512*q^2) := by
  apply repeatCertificate 512 2 256 241127 256 1099511627776 5 [(13121,1), (13009,1), (79218941596969,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13121, certP13009, certP79218941596969]
  · decide +kernel
theorem range449_512 (s : ℕ) (lo : 449 ≤ s) (hi : s ≤ 512) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row449
  · exact row450
  · exact row451
  · exact row452
  · exact row453
  · exact row454
  · exact row455
  · exact row456
  · exact row457
  · exact row458
  · exact row459
  · exact row460
  · exact row461
  · exact row462
  · exact row463
  · exact row464
  · exact row465
  · exact row466
  · exact row467
  · exact row468
  · exact row469
  · exact row470
  · exact row471
  · exact row472
  · exact row473
  · exact row474
  · exact row475
  · exact row476
  · exact row477
  · exact row478
  · exact row479
  · exact row480
  · exact row481
  · exact row482
  · exact row483
  · exact row484
  · exact row485
  · exact row486
  · exact row487
  · exact row488
  · exact row489
  · exact row490
  · exact row491
  · exact row492
  · exact row493
  · exact row494
  · exact row495
  · exact row496
  · exact row497
  · exact row498
  · exact row499
  · exact row500
  · exact row501
  · exact row502
  · exact row503
  · exact row504
  · exact row505
  · exact row506
  · exact row507
  · exact row508
  · exact row509
  · exact row510
  · exact row511
  · exact row512
end TotientCounterexample.RepeatedRange_449_512
#print axioms TotientCounterexample.RepeatedRange_449_512.range449_512
