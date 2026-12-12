import Repeated
namespace TotientCounterexample.RepeatedRange_2305_2325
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
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP661 : Nat.Prime 661 := by norm_num
private theorem certP10133 : Nat.Prime 10133 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP2269 : Nat.Prime 2269 := by norm_num
private theorem certP74713633 : Nat.Prime 74713633 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 7, 7, 7, 2269]
  · decide
  · simp [certP2, certP3, certP7, certP2269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP298854533 : Nat.Prime 298854533 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 74713633]
  · decide
  · simp [certP2, certP74713633]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP10723 : Nat.Prime 10723 := by norm_num
private theorem certP101477 : Nat.Prime 101477 := by norm_num
private theorem certP1175188900681 : Nat.Prime 1175188900681 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 3, 3, 5, 10723, 101477]
  · decide
  · simp [certP2, certP3, certP5, certP10723, certP101477]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2305 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2305*q^2) := by
  apply repeatCertificate 2305 1 2305 482254 1840 7203125 6 [(2,4), (37,1), (277,1), (661,1), (10133,1), (298854533,1), (1175188900681,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP277, certP661, certP10133, certP298854533, certP1175188900681]
  · decide +kernel
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP1069 : Nat.Prime 1069 := by norm_num
private theorem certP46471 : Nat.Prime 46471 := by norm_num
private theorem certP210792457 : Nat.Prime 210792457 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 3, 7, 46471]
  · decide
  · simp [certP2, certP3, certP7, certP46471]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP653 : Nat.Prime 653 := by norm_num
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP88223 : Nat.Prime 88223 := by norm_num
private theorem certP11821883 : Nat.Prime 11821883 := by
  apply prime_of_lucas_residues _ 2 [2, 67, 88223]
  · decide
  · simp [certP2, certP67, certP88223]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP552791249081 : Nat.Prime 552791249081 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 7, 167, 11821883]
  · decide
  · simp [certP2, certP5, certP7, certP167, certP11821883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12995016683396149 : Nat.Prime 12995016683396149 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 653, 552791249081]
  · decide
  · simp [certP2, certP3, certP653, certP552791249081]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP508988813455260364033 : Nat.Prime 508988813455260364033 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 17, 12995016683396149]
  · decide
  · simp [certP2, certP3, certP17, certP12995016683396149]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2306 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2306*q^2) := by
  apply repeatCertificate 2306 2 1153 241127 1152 1153 1 [(2,4), (13,1), (1069,1), (210792457,1), (508988813455260364033,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP1069, certP210792457, certP508988813455260364033]
  · decide +kernel
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP179 : Nat.Prime 179 := by norm_num
private theorem certP223 : Nat.Prime 223 := by norm_num
private theorem certP8581 : Nat.Prime 8581 := by norm_num
private theorem certP6850555541 : Nat.Prime 6850555541 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 179, 223, 8581]
  · decide
  · simp [certP2, certP5, certP179, certP223, certP8581]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP25717 : Nat.Prime 25717 := by norm_num
private theorem certP51991 : Nat.Prime 51991 := by norm_num
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP2593 : Nat.Prime 2593 := by norm_num
private theorem certP5564579 : Nat.Prime 5564579 := by
  apply prime_of_lucas_residues _ 2 [2, 29, 37, 2593]
  · decide
  · simp [certP2, certP29, certP37, certP2593]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP578616053579 : Nat.Prime 578616053579 := by
  apply prime_of_lucas_residues _ 2 [2, 51991, 5564579]
  · decide
  · simp [certP2, certP51991, certP5564579]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20891897746047164773 : Nat.Prime 20891897746047164773 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 3, 13, 25717, 578616053579]
  · decide
  · simp [certP2, certP3, certP13, certP25717, certP578616053579]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2307 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2307*q^2) := by
  apply repeatCertificate 2307 1 2307 482254 1536 186867 5 [(2,4), (41,1), (97,1), (6850555541,1), (20891897746047164773,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP97, certP6850555541, certP20891897746047164773]
  · decide +kernel
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP199 : Nat.Prime 199 := by norm_num
private theorem certP12409 : Nat.Prime 12409 := by norm_num
private theorem certP609421 : Nat.Prime 609421 := by norm_num
private theorem certP845981 : Nat.Prime 845981 := by norm_num
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP31673071 : Nat.Prime 31673071 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 5, 11, 13, 23, 107]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP13, certP23, certP107]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP322587880454252660673414089 : Nat.Prime 322587880454252660673414089 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 199, 12409, 609421, 845981, 31673071]
  · decide
  · simp [certP2, certP199, certP12409, certP609421, certP845981, certP31673071]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7180806218911664226590197621141 : Nat.Prime 7180806218911664226590197621141 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 7, 53, 322587880454252660673414089]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP53, certP322587880454252660673414089]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2308 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2308*q^2) := by
  apply repeatCertificate 2308 2 1154 241127 1152 295424 9 [(13,1), (7180806218911664226590197621141,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP7180806218911664226590197621141]
  · decide +kernel
private theorem certP1093 : Nat.Prime 1093 := by norm_num
private theorem certP1277 : Nat.Prime 1277 := by norm_num
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP925391 : Nat.Prime 925391 := by norm_num
private theorem certP33314077 : Nat.Prime 33314077 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 925391]
  · decide
  · simp [certP2, certP3, certP925391]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1327 : Nat.Prime 1327 := by norm_num
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP4159459 : Nat.Prime 4159459 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 17, 23, 197]
  · decide
  · simp [certP2, certP3, certP17, certP23, certP197]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33117612559 : Nat.Prime 33117612559 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 1327, 4159459]
  · decide
  · simp [certP2, certP3, certP1327, certP4159459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP728587476299 : Nat.Prime 728587476299 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 33117612559]
  · decide
  · simp [certP2, certP11, certP33117612559]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4951532734478754448693 : Nat.Prime 4951532734478754448693 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 17, 33314077, 728587476299]
  · decide
  · simp [certP2, certP3, certP17, certP33314077, certP728587476299]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1660229119739788451628968129 : Nat.Prime 1660229119739788451628968129 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 13, 13, 31, 4951532734478754448693]
  · decide
  · simp [certP2, certP13, certP31, certP4951532734478754448693]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2309 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2309*q^2) := by
  apply repeatCertificate 2309 1 2309 482254 2308 2309 1 [(2,4), (5,1), (13,1), (1093,1), (1277,1), (1660229119739788451628968129,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP1093, certP1277, certP1660229119739788451628968129]
  · decide +kernel
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP727 : Nat.Prime 727 := by norm_num
private theorem certP11210341 : Nat.Prime 11210341 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 257, 727]
  · decide
  · simp [certP2, certP3, certP5, certP257, certP727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP373 : Nat.Prime 373 := by norm_num
private theorem certP25969 : Nat.Prime 25969 := by norm_num
private theorem certP184153 : Nat.Prime 184153 := by norm_num
private theorem certP797311 : Nat.Prime 797311 := by norm_num
private theorem certP12756977 : Nat.Prime 12756977 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 797311]
  · decide
  · simp [certP2, certP797311]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP182045779975358569577 : Nat.Prime 182045779975358569577 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 373, 25969, 184153, 12756977]
  · decide
  · simp [certP2, certP373, certP25969, certP184153, certP12756977]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2310 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2310*q^2) := by
  apply repeatCertificate 2310 2 1155 241127 480 292359375 6 [(2,4), (11210341,1), (182045779975358569577,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP11210341, certP182045779975358569577]
  · decide +kernel
private theorem certP58937 : Nat.Prime 58937 := by norm_num
private theorem certP659 : Nat.Prime 659 := by norm_num
private theorem certP56701 : Nat.Prime 56701 := by norm_num
private theorem certP74731919 : Nat.Prime 74731919 := by
  apply prime_of_lucas_residues _ 11 [2, 659, 56701]
  · decide
  · simp [certP2, certP659, certP56701]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1046246867 : Nat.Prime 1046246867 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 74731919]
  · decide
  · simp [certP2, certP7, certP74731919]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9631 : Nat.Prime 9631 := by norm_num
private theorem certP41333 : Nat.Prime 41333 := by norm_num
private theorem certP572881 : Nat.Prime 572881 := by norm_num
private theorem certP456102786364727 : Nat.Prime 456102786364727 := by
  apply prime_of_lucas_residues _ 5 [2, 9631, 41333, 572881]
  · decide
  · simp [certP2, certP9631, certP41333, certP572881]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP151146726645672461659442778144648601 : Nat.Prime 151146726645672461659442778144648601 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 5, 5, 13, 13, 53, 58937, 1046246867, 456102786364727]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP53, certP58937, certP1046246867, certP456102786364727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2311 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2311*q^2) := by
  apply repeatCertificate 2311 1 2311 482254 2310 2311 1 [(2,4), (151146726645672461659442778144648601,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP151146726645672461659442778144648601]
  · decide +kernel
private theorem certP538487 : Nat.Prime 538487 := by norm_num
private theorem certP19385533 : Nat.Prime 19385533 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 538487]
  · decide
  · simp [certP2, certP3, certP538487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP509 : Nat.Prime 509 := by norm_num
private theorem certP481409 : Nat.Prime 481409 := by norm_num
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP5501 : Nat.Prime 5501 := by norm_num
private theorem certP16106929 : Nat.Prime 16106929 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 61, 5501]
  · decide
  · simp [certP2, certP3, certP61, certP5501]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3236373110916262181 : Nat.Prime 3236373110916262181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 41, 509, 481409, 16106929]
  · decide
  · simp [certP2, certP5, certP41, certP509, certP481409, certP16106929]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2312 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2312*q^2) := by
  apply repeatCertificate 2312 2 1156 241127 1088 395469930496 7 [(19385533,1), (3236373110916262181,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP19385533, certP3236373110916262181]
  · decide +kernel
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP50411 : Nat.Prime 50411 := by norm_num
private theorem certP29742491 : Nat.Prime 29742491 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 59, 50411]
  · decide
  · simp [certP2, certP5, certP59, certP50411]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1249184623 : Nat.Prime 1249184623 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 7, 29742491]
  · decide
  · simp [certP2, certP3, certP7, certP29742491]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1279 : Nat.Prime 1279 := by norm_num
private theorem certP385739 : Nat.Prime 385739 := by norm_num
private theorem certP304597 : Nat.Prime 304597 := by norm_num
private theorem certP82559 : Nat.Prime 82559 := by norm_num
private theorem certP50294447447 : Nat.Prime 50294447447 := by
  apply prime_of_lucas_residues _ 5 [2, 304597, 82559]
  · decide
  · simp [certP2, certP304597, certP82559]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1588049772527802106049 : Nat.Prime 1588049772527802106049 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 1279, 385739, 50294447447]
  · decide
  · simp [certP2, certP1279, certP385739, certP50294447447]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP571324998643308930488666712343777 : Nat.Prime 571324998643308930488666712343777 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 3, 1249184623, 1588049772527802106049]
  · decide
  · simp [certP2, certP3, certP1249184623, certP1588049772527802106049]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2313 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2313*q^2) := by
  apply repeatCertificate 2313 1 2313 482254 1536 187353 3 [(2,4), (571324998643308930488666712343777,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP571324998643308930488666712343777]
  · decide +kernel
private theorem certP1213 : Nat.Prime 1213 := by norm_num
private theorem certP1801 : Nat.Prime 1801 := by norm_num
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP607 : Nat.Prime 607 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP179749 : Nat.Prime 179749 := by norm_num
private theorem certP571 : Nat.Prime 571 := by norm_num
private theorem certP28034959 : Nat.Prime 28034959 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 7, 167, 571]
  · decide
  · simp [certP2, certP3, certP7, certP167, certP571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37703712234467263 : Nat.Prime 37703712234467263 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 29, 43, 179749, 28034959]
  · decide
  · simp [certP2, certP3, certP29, certP43, certP179749, certP28034959]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP646762693001849225394661 : Nat.Prime 646762693001849225394661 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 157, 607, 37703712234467263]
  · decide
  · simp [certP2, certP3, certP5, certP157, certP607, certP37703712234467263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23283456948066572114207797 : Nat.Prime 23283456948066572114207797 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 646762693001849225394661]
  · decide
  · simp [certP2, certP3, certP646762693001849225394661]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2314 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2314*q^2) := by
  apply repeatCertificate 2314 2 1157 241127 1056 1157 1 [(2,4), (5,2), (1213,1), (1801,1), (23283456948066572114207797,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP1213, certP1801, certP23283456948066572114207797]
  · decide +kernel
private theorem certP61813 : Nat.Prime 61813 := by norm_num
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP691 : Nat.Prime 691 := by norm_num
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP25301 : Nat.Prime 25301 := by norm_num
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP4356169 : Nat.Prime 4356169 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 19, 41, 233]
  · decide
  · simp [certP2, certP3, certP19, certP41, certP233]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10419956249 : Nat.Prime 10419956249 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 23, 4356169]
  · decide
  · simp [certP2, certP13, certP23, certP4356169]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1347176449715899391 : Nat.Prime 1347176449715899391 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 7, 73, 25301, 10419956249]
  · decide
  · simp [certP2, certP5, certP7, certP73, certP25301, certP10419956249]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16166117396590792693 : Nat.Prime 16166117396590792693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1347176449715899391]
  · decide
  · simp [certP2, certP3, certP1347176449715899391]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10768638784686645191831933 : Nat.Prime 10768638784686645191831933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 241, 691, 16166117396590792693]
  · decide
  · simp [certP2, certP241, certP691, certP16166117396590792693]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2315 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2315*q^2) := by
  apply repeatCertificate 2315 1 2315 482254 1848 2315 1 [(2,4), (41,1), (53,2), (61813,1), (10768638784686645191831933,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP53, certP61813, certP10768638784686645191831933]
  · decide +kernel
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP139 : Nat.Prime 139 := by norm_num
private theorem certP409 : Nat.Prime 409 := by norm_num
private theorem certP2357 : Nat.Prime 2357 := by norm_num
private theorem certP91922495603 : Nat.Prime 91922495603 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 7, 7, 139, 409, 2357]
  · decide
  · simp [certP2, certP7, certP139, certP409, certP2357]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP69125716693457 : Nat.Prime 69125716693457 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 47, 91922495603]
  · decide
  · simp [certP2, certP47, certP91922495603]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP109133 : Nat.Prime 109133 := by norm_num
private theorem certP51292511 : Nat.Prime 51292511 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 47, 109133]
  · decide
  · simp [certP2, certP5, certP47, certP109133]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP212966505673 : Nat.Prime 212966505673 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 173, 51292511]
  · decide
  · simp [certP2, certP3, certP173, certP51292511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP675529755994757 : Nat.Prime 675529755994757 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 61, 212966505673]
  · decide
  · simp [certP2, certP13, certP61, certP212966505673]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2316 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2316*q^2) := by
  apply repeatCertificate 2316 2 1158 241127 768 24012288 9 [(13,1), (69125716693457,1), (675529755994757,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP69125716693457, certP675529755994757]
  · decide +kernel
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP191748701 : Nat.Prime 191748701 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 5, 5, 11, 11, 13, 23, 53]
  · decide
  · simp [certP2, certP5, certP11, certP13, certP23, certP53]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP313307 : Nat.Prime 313307 := by norm_num
private theorem certP7145279443 : Nat.Prime 7145279443 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 7, 181, 313307]
  · decide
  · simp [certP2, certP3, certP7, certP181, certP313307]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP463 : Nat.Prime 463 := by norm_num
private theorem certP4993 : Nat.Prime 4993 := by norm_num
private theorem certP448989832981 : Nat.Prime 448989832981 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 13, 83, 463, 4993]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP83, certP463, certP4993]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5505198825495184889644429 : Nat.Prime 5505198825495184889644429 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 13, 7145279443, 448989832981]
  · decide
  · simp [certP2, certP3, certP11, certP13, certP7145279443, certP448989832981]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2317 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2317*q^2) := by
  apply repeatCertificate 2317 1 2317 482254 1980 2317 1 [(2,4), (89,1), (191748701,1), (5505198825495184889644429,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP89, certP191748701, certP5505198825495184889644429]
  · decide +kernel
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP2741 : Nat.Prime 2741 := by norm_num
private theorem certP491 : Nat.Prime 491 := by norm_num
private theorem certP8941 : Nat.Prime 8941 := by norm_num
private theorem certP3371543809 : Nat.Prime 3371543809 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 2, 2, 2, 3, 491, 8941]
  · decide
  · simp [certP2, certP3, certP491, certP8941]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP191 : Nat.Prime 191 := by norm_num
private theorem certP1301 : Nat.Prime 1301 := by norm_num
private theorem certP51873473 : Nat.Prime 51873473 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 7, 89, 1301]
  · decide
  · simp [certP2, certP7, certP89, certP1301]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP314217026639903 : Nat.Prime 314217026639903 := by
  apply prime_of_lucas_residues _ 5 [2, 101, 157, 191, 51873473]
  · decide
  · simp [certP2, certP101, certP157, certP191, certP51873473]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1425288432838600009 : Nat.Prime 1425288432838600009 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 3, 3, 3, 3, 7, 314217026639903]
  · decide
  · simp [certP2, certP3, certP7, certP314217026639903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2318 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2318*q^2) := by
  apply repeatCertificate 2318 2 1159 241127 1080 1159 1 [(2,4), (101,1), (2741,1), (3371543809,1), (1425288432838600009,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP101, certP2741, certP3371543809, certP1425288432838600009]
  · decide +kernel
private theorem certP5953 : Nat.Prime 5953 := by norm_num
private theorem certP997 : Nat.Prime 997 := by norm_num
private theorem certP33037 : Nat.Prime 33037 := by norm_num
private theorem certP46237 : Nat.Prime 46237 := by norm_num
private theorem certP674533 : Nat.Prime 674533 := by norm_num
private theorem certP187130293927 : Nat.Prime 187130293927 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 46237, 674533]
  · decide
  · simp [certP2, certP3, certP46237, certP674533]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3970156315955233 : Nat.Prime 3970156315955233 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 13, 17, 187130293927]
  · decide
  · simp [certP2, certP3, certP13, certP17, certP187130293927]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8623179518254766077 : Nat.Prime 8623179518254766077 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 181, 3970156315955233]
  · decide
  · simp [certP2, certP3, certP181, certP3970156315955233]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP54533631321475000082916758977 : Nat.Prime 54533631321475000082916758977 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 3, 997, 33037, 8623179518254766077]
  · decide
  · simp [certP2, certP3, certP997, certP33037, certP8623179518254766077]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2319 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2319*q^2) := by
  apply repeatCertificate 2319 1 2319 482254 1544 2319 1 [(2,4), (5,1), (29,1), (5953,1), (54533631321475000082916758977,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP29, certP5953, certP54533631321475000082916758977]
  · decide +kernel
private theorem certP117877 : Nat.Prime 117877 := by norm_num
private theorem certP980265133 : Nat.Prime 980265133 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 3, 7, 11, 117877]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP117877]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP619 : Nat.Prime 619 := by norm_num
private theorem certP7884823 : Nat.Prime 7884823 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 11, 193, 619]
  · decide
  · simp [certP2, certP3, certP11, certP193, certP619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2083 : Nat.Prime 2083 := by norm_num
private theorem certP30559 : Nat.Prime 30559 := by norm_num
private theorem certP381926383 : Nat.Prime 381926383 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 2083, 30559]
  · decide
  · simp [certP2, certP3, certP2083, certP30559]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14274139943389890661 : Nat.Prime 14274139943389890661 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 79, 7884823, 381926383]
  · decide
  · simp [certP2, certP3, certP5, certP79, certP7884823, certP381926383]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2320 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2320*q^2) := by
  apply repeatCertificate 2320 2 1160 241127 896 76021760 7 [(17,1), (980265133,1), (14274139943389890661,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP980265133, certP14274139943389890661]
  · decide +kernel
private theorem certP1229 : Nat.Prime 1229 := by norm_num
private theorem certP428957 : Nat.Prime 428957 := by norm_num
private theorem certP449093 : Nat.Prime 449093 := by norm_num
private theorem certP1877 : Nat.Prime 1877 := by norm_num
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP211 : Nat.Prime 211 := by norm_num
private theorem certP1335209 : Nat.Prime 1335209 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 113, 211]
  · decide
  · simp [certP2, certP7, certP113, certP211]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP223051 : Nat.Prime 223051 := by norm_num
private theorem certP14721367 : Nat.Prime 14721367 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 11, 223051]
  · decide
  · simp [certP2, certP3, certP11, certP223051]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP442734034931874373 : Nat.Prime 442734034931874373 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1877, 1335209, 14721367]
  · decide
  · simp [certP2, certP3, certP1877, certP1335209, certP14721367]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2321 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2321*q^2) := by
  apply repeatCertificate 2321 1 2321 482254 2100 2321 1 [(2,4), (29,1), (37,1), (1229,1), (428957,1), (449093,1), (442734034931874373,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP37, certP1229, certP428957, certP449093, certP442734034931874373]
  · decide +kernel
private theorem certP14843 : Nat.Prime 14843 := by norm_num
private theorem certP75164953 : Nat.Prime 75164953 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 211, 14843]
  · decide
  · simp [certP2, certP3, certP211, certP14843]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP503 : Nat.Prime 503 := by norm_num
private theorem certP2039 : Nat.Prime 2039 := by norm_num
private theorem certP86151829 : Nat.Prime 86151829 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 503, 2039]
  · decide
  · simp [certP2, certP3, certP7, certP503, certP2039]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP19972741 : Nat.Prime 19972741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 23, 41, 353]
  · decide
  · simp [certP2, certP3, certP5, certP23, certP41, certP353]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2236946993 : Nat.Prime 2236946993 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 19972741]
  · decide
  · simp [certP2, certP7, certP19972741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2322 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2322*q^2) := by
  apply repeatCertificate 2322 2 1161 241127 756 617003001 5 [(2,4), (101,1), (75164953,1), (86151829,1), (2236946993,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP101, certP75164953, certP86151829, certP2236946993]
  · decide +kernel
private theorem certP1201 : Nat.Prime 1201 := by norm_num
private theorem certP76542133 : Nat.Prime 76542133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 47, 113, 1201]
  · decide
  · simp [certP2, certP3, certP47, certP113, certP1201]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5081 : Nat.Prime 5081 := by norm_num
private theorem certP198965281 : Nat.Prime 198965281 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 3, 5, 17, 37, 659]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP37, certP659]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3331 : Nat.Prime 3331 := by norm_num
private theorem certP64095103 : Nat.Prime 64095103 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 1069, 3331]
  · decide
  · simp [certP2, certP3, certP1069, certP3331]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5755355678783 : Nat.Prime 5755355678783 := by
  apply prime_of_lucas_residues _ 5 [2, 17, 19, 139, 64095103]
  · decide
  · simp [certP2, certP17, certP19, certP139, certP64095103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1698953584113824280350239997 : Nat.Prime 1698953584113824280350239997 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 73, 5081, 198965281, 5755355678783]
  · decide
  · simp [certP2, certP73, certP5081, certP198965281, certP5755355678783]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2323 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2323*q^2) := by
  apply repeatCertificate 2323 1 2323 482254 2200 2323 1 [(2,4), (76542133,1), (1698953584113824280350239997,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP76542133, certP1698953584113824280350239997]
  · decide +kernel
private theorem certP1033 : Nat.Prime 1033 := by norm_num
private theorem certP23029 : Nat.Prime 23029 := by norm_num
private theorem certP45893 : Nat.Prime 45893 := by norm_num
private theorem certP342929 : Nat.Prime 342929 := by norm_num
private theorem certP1601 : Nat.Prime 1601 := by norm_num
private theorem certP1551762847 : Nat.Prime 1551762847 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 3, 3, 31, 193, 1601]
  · decide
  · simp [certP2, certP3, certP31, certP193, certP1601]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP76687634779609172548556667517 : Nat.Prime 76687634779609172548556667517 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 1033, 23029, 45893, 342929, 1551762847]
  · decide
  · simp [certP2, certP3, certP11, certP1033, certP23029, certP45893, certP342929, certP1551762847]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2324 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2324*q^2) := by
  apply repeatCertificate 2324 2 1162 241127 984 297472 9 [(5,2), (37,1), (76687634779609172548556667517,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP37, certP76687634779609172548556667517]
  · decide +kernel
private theorem certP3593 : Nat.Prime 3593 := by norm_num
private theorem certP4931 : Nat.Prime 4931 := by norm_num
private theorem certP1124269 : Nat.Prime 1124269 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 19, 4931]
  · decide
  · simp [certP2, certP3, certP19, certP4931]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16447 : Nat.Prime 16447 := by norm_num
private theorem certP596399 : Nat.Prime 596399 := by norm_num
private theorem certP148076276832889 : Nat.Prime 148076276832889 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 17, 37, 16447, 596399]
  · decide
  · simp [certP2, certP3, certP17, certP37, certP16447, certP596399]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7107661287978673 : Nat.Prime 7107661287978673 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 148076276832889]
  · decide
  · simp [certP2, certP3, certP148076276832889]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2325 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2325*q^2) := by
  apply repeatCertificate 2325 1 2325 482254 1200 73564453125 5 [(2,4), (29,1), (3593,1), (1124269,1), (7107661287978673,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP3593, certP1124269, certP7107661287978673]
  · decide +kernel
theorem range2305_2325 (s : ℕ) (lo : 2305 ≤ s) (hi : s ≤ 2325) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row2305
  · exact row2306
  · exact row2307
  · exact row2308
  · exact row2309
  · exact row2310
  · exact row2311
  · exact row2312
  · exact row2313
  · exact row2314
  · exact row2315
  · exact row2316
  · exact row2317
  · exact row2318
  · exact row2319
  · exact row2320
  · exact row2321
  · exact row2322
  · exact row2323
  · exact row2324
  · exact row2325
end TotientCounterexample.RepeatedRange_2305_2325
#print axioms TotientCounterexample.RepeatedRange_2305_2325.range2305_2325
