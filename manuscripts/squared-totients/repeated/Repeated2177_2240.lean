import Repeated
namespace TotientCounterexample.RepeatedRange_2177_2240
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
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP10243 : Nat.Prime 10243 := by norm_num
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP11699 : Nat.Prime 11699 := by norm_num
private theorem certP1193299 : Nat.Prime 1193299 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 17, 11699]
  · decide
  · simp [certP2, certP3, certP17, certP11699]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP120567293784649 : Nat.Prime 120567293784649 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 137, 10243, 1193299]
  · decide
  · simp [certP2, certP3, certP137, certP10243, certP1193299]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP111977 : Nat.Prime 111977 := by norm_num
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP1999243 : Nat.Prime 1999243 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 3, 7, 41, 43]
  · decide
  · simp [certP2, certP3, certP7, certP41, certP43]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP247906133 : Nat.Prime 247906133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 31, 1999243]
  · decide
  · simp [certP2, certP31, certP1999243]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11103914021976401 : Nat.Prime 11103914021976401 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 5, 111977, 247906133]
  · decide
  · simp [certP2, certP5, certP111977, certP247906133]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP606806693472966361849 : Nat.Prime 606806693472966361849 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 3, 3, 11, 23, 11103914021976401]
  · decide
  · simp [certP2, certP3, certP11, certP23, certP11103914021976401]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2177 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2177*q^2) := by
  apply repeatCertificate 2177 1 2177 482254 1860 2177 1 [(2,4), (120567293784649,1), (606806693472966361849,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP120567293784649, certP606806693472966361849]
  · decide +kernel
private theorem certP1249 : Nat.Prime 1249 := by norm_num
private theorem certP69119 : Nat.Prime 69119 := by norm_num
private theorem certP5805997 : Nat.Prime 5805997 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 69119]
  · decide
  · simp [certP2, certP3, certP7, certP69119]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP41597 : Nat.Prime 41597 := by norm_num
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP15139 : Nat.Prime 15139 := by norm_num
private theorem certP1077200407 : Nat.Prime 1077200407 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 59, 67, 15139]
  · decide
  · simp [certP2, certP3, certP59, certP67, certP15139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP467907769461393594712349281 : Nat.Prime 467907769461393594712349281 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 3, 5, 1249, 5805997, 41597, 1077200407]
  · decide
  · simp [certP2, certP3, certP5, certP1249, certP5805997, certP41597, certP1077200407]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2178 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2178*q^2) := by
  apply repeatCertificate 2178 2 1089 241127 660 1291467969 3 [(2,4), (467907769461393594712349281,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP467907769461393594712349281]
  · decide +kernel
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP647 : Nat.Prime 647 := by norm_num
private theorem certP109589 : Nat.Prime 109589 := by norm_num
private theorem certP678731 : Nat.Prime 678731 := by norm_num
private theorem certP1357463 : Nat.Prime 1357463 := by
  apply prime_of_lucas_residues _ 5 [2, 678731]
  · decide
  · simp [certP2, certP678731]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4673 : Nat.Prime 4673 := by norm_num
private theorem certP439897529 : Nat.Prime 439897529 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 41, 41, 4673]
  · decide
  · simp [certP2, certP7, certP41, certP4673]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP35828677164535621 : Nat.Prime 35828677164535621 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 1357463, 439897529]
  · decide
  · simp [certP2, certP3, certP5, certP1357463, certP439897529]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4944357448705915699 : Nat.Prime 4944357448705915699 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 23, 35828677164535621]
  · decide
  · simp [certP2, certP3, certP23, certP35828677164535621]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8962102646959350076794950470589 : Nat.Prime 8962102646959350076794950470589 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 11, 83, 647, 109589, 4944357448705915699]
  · decide
  · simp [certP2, certP7, certP11, certP83, certP647, certP109589, certP4944357448705915699]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2179 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2179*q^2) := by
  apply repeatCertificate 2179 1 2179 482254 2178 2179 1 [(2,4), (5,2), (13,1), (41,1), (8962102646959350076794950470589,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP41, certP8962102646959350076794950470589]
  · decide +kernel
private theorem certP2473 : Nat.Prime 2473 := by norm_num
private theorem certP169327 : Nat.Prime 169327 := by norm_num
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP40531 : Nat.Prime 40531 := by norm_num
private theorem certP8997883 : Nat.Prime 8997883 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 37, 40531]
  · decide
  · simp [certP2, certP3, certP37, certP40531]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19139 : Nat.Prime 19139 := by norm_num
private theorem certP980146469 : Nat.Prime 980146469 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 31, 59, 19139]
  · decide
  · simp [certP2, certP7, certP31, certP59, certP19139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13722050567 : Nat.Prime 13722050567 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 980146469]
  · decide
  · simp [certP2, certP7, certP980146469]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP192108707939 : Nat.Prime 192108707939 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 13722050567]
  · decide
  · simp [certP2, certP7, certP13722050567]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP487042577057813450766641537 : Nat.Prime 487042577057813450766641537 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 13, 169327, 8997883, 192108707939]
  · decide
  · simp [certP2, certP13, certP169327, certP8997883, certP192108707939]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2180 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2180*q^2) := by
  apply repeatCertificate 2180 2 1090 241127 864 279040 9 [(41,1), (2473,1), (487042577057813450766641537,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP41, certP2473, certP487042577057813450766641537]
  · decide +kernel
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP39499 : Nat.Prime 39499 := by norm_num
private theorem certP1374031647509 : Nat.Prime 1374031647509 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 13, 19, 137, 257, 39499]
  · decide
  · simp [certP2, certP13, certP19, certP137, certP257, certP39499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11287 : Nat.Prime 11287 := by norm_num
private theorem certP67261 : Nat.Prime 67261 := by norm_num
private theorem certP1327 : Nat.Prime 1327 := by norm_num
private theorem certP17171381 : Nat.Prime 17171381 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 647, 1327]
  · decide
  · simp [certP2, certP5, certP647, certP1327]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5423009934674411873 : Nat.Prime 5423009934674411873 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 13, 11287, 67261, 17171381]
  · decide
  · simp [certP2, certP13, certP11287, certP67261, certP17171381]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2181 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2181*q^2) := by
  apply repeatCertificate 2181 1 2181 482254 1452 176661 5 [(2,4), (61,1), (1374031647509,1), (5423009934674411873,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP1374031647509, certP5423009934674411873]
  · decide +kernel
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP1259 : Nat.Prime 1259 := by norm_num
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP4093 : Nat.Prime 4093 := by norm_num
private theorem certP5169213421 : Nat.Prime 5169213421 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 7, 31, 97, 4093]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP31, certP97, certP4093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37307 : Nat.Prime 37307 := by norm_num
private theorem certP202613 : Nat.Prime 202613 := by norm_num
private theorem certP302355327641 : Nat.Prime 302355327641 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 37307, 202613]
  · decide
  · simp [certP2, certP5, certP37307, certP202613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13428671709785487313539005835589 : Nat.Prime 13428671709785487313539005835589 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 3, 3, 3, 3, 7, 17, 59, 1259, 5169213421, 302355327641]
  · decide
  · simp [certP2, certP3, certP7, certP17, certP59, certP1259, certP5169213421, certP302355327641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2182 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2182*q^2) := by
  apply repeatCertificate 2182 2 1091 241127 1090 1091 1 [(2,4), (89,1), (13428671709785487313539005835589,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP89, certP13428671709785487313539005835589]
  · decide +kernel
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP732493 : Nat.Prime 732493 := by norm_num
private theorem certP131848741 : Nat.Prime 131848741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 732493]
  · decide
  · simp [certP2, certP3, certP5, certP732493]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8086546983013 : Nat.Prime 8086546983013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 19, 269, 131848741]
  · decide
  · simp [certP2, certP3, certP19, certP269, certP131848741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP271 : Nat.Prime 271 := by norm_num
private theorem certP2947939 : Nat.Prime 2947939 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 7, 37, 271]
  · decide
  · simp [certP2, certP3, certP7, certP37, certP271]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP239 : Nat.Prime 239 := by norm_num
private theorem certP733 : Nat.Prime 733 := by norm_num
private theorem certP44497499 : Nat.Prime 44497499 := by
  apply prime_of_lucas_residues _ 2 [2, 127, 239, 733]
  · decide
  · simp [certP2, certP127, certP239, certP733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP622964987 : Nat.Prime 622964987 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 44497499]
  · decide
  · simp [certP2, certP7, certP44497499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2159680230234668569 : Nat.Prime 2159680230234668569 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 7, 7, 2947939, 622964987]
  · decide
  · simp [certP2, certP3, certP7, certP2947939, certP622964987]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2183 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2183*q^2) := by
  apply repeatCertificate 2183 1 2183 482254 2088 2183 1 [(2,4), (53,1), (113,1), (8086546983013,1), (2159680230234668569,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP113, certP8086546983013, certP2159680230234668569]
  · decide +kernel
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP5669 : Nat.Prime 5669 := by norm_num
private theorem certP1972813 : Nat.Prime 1972813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 29, 5669]
  · decide
  · simp [certP2, certP3, certP29, certP5669]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP72953 : Nat.Prime 72953 := by norm_num
private theorem certP245473 : Nat.Prime 245473 := by norm_num
private theorem certP5959102549 : Nat.Prime 5959102549 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 17, 17, 245473]
  · decide
  · simp [certP2, certP3, certP7, certP17, certP245473]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP532114915706809129 : Nat.Prime 532114915706809129 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 17, 72953, 5959102549]
  · decide
  · simp [certP2, certP3, certP17, certP72953, certP5959102549]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2184 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2184*q^2) := by
  apply repeatCertificate 2184 2 1092 241127 576 362299392 7 [(5,2), (17,1), (53,1), (1972813,1), (532114915706809129,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP17, certP53, certP1972813, certP532114915706809129]
  · decide +kernel
private theorem certP601 : Nat.Prime 601 := by norm_num
private theorem certP3623 : Nat.Prime 3623 := by norm_num
private theorem certP4353621427 : Nat.Prime 4353621427 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 3, 7, 11, 17, 17, 3623]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP17, certP3623]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21011 : Nat.Prime 21011 := by norm_num
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP3727 : Nat.Prime 3727 := by norm_num
private theorem certP1177733 : Nat.Prime 1177733 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 79, 3727]
  · decide
  · simp [certP2, certP79, certP3727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP199 : Nat.Prime 199 := by norm_num
private theorem certP883 : Nat.Prime 883 := by norm_num
private theorem certP12300191 : Nat.Prime 12300191 := by
  apply prime_of_lucas_residues _ 13 [2, 5, 7, 199, 883]
  · decide
  · simp [certP2, certP5, certP7, certP199, certP883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16436115406964521783 : Nat.Prime 16436115406964521783 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 21011, 1177733, 12300191]
  · decide
  · simp [certP2, certP3, certP21011, certP1177733, certP12300191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP77281154149398012428339207888281 : Nat.Prime 77281154149398012428339207888281 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 3, 5, 4353621427, 16436115406964521783]
  · decide
  · simp [certP2, certP3, certP5, certP4353621427, certP16436115406964521783]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2185 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2185*q^2) := by
  apply repeatCertificate 2185 1 2185 482254 1584 2185 1 [(2,4), (601,1), (77281154149398012428339207888281,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP601, certP77281154149398012428339207888281]
  · decide +kernel
private theorem certP1201 : Nat.Prime 1201 := by norm_num
private theorem certP6121 : Nat.Prime 6121 := by norm_num
private theorem certP281 : Nat.Prime 281 := by norm_num
private theorem certP251 : Nat.Prime 251 := by norm_num
private theorem certP3401051 : Nat.Prime 3401051 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 5, 251, 271]
  · decide
  · simp [certP2, certP5, certP251, certP271]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP57341719861 : Nat.Prime 57341719861 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 281, 3401051]
  · decide
  · simp [certP2, certP3, certP5, certP281, certP3401051]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP349 : Nat.Prime 349 := by norm_num
private theorem certP6250591 : Nat.Prime 6250591 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5, 199, 349]
  · decide
  · simp [certP2, certP3, certP5, certP199, certP349]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP300028369 : Nat.Prime 300028369 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 3, 6250591]
  · decide
  · simp [certP2, certP3, certP6250591]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP321630411569 : Nat.Prime 321630411569 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 67, 300028369]
  · decide
  · simp [certP2, certP67, certP300028369]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP77191298776561 : Nat.Prime 77191298776561 := by
  apply prime_of_lucas_residues _ 23 [2, 2, 2, 2, 3, 5, 321630411569]
  · decide
  · simp [certP2, certP3, certP5, certP321630411569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2186 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2186*q^2) := by
  apply repeatCertificate 2186 2 1093 241127 1092 1093 1 [(2,4), (37,1), (1201,1), (6121,1), (57341719861,1), (77191298776561,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP1201, certP6121, certP57341719861, certP77191298776561]
  · decide +kernel
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP145823 : Nat.Prime 145823 := by norm_num
private theorem certP1697 : Nat.Prime 1697 := by norm_num
private theorem certP81727 : Nat.Prime 81727 := by norm_num
private theorem certP900304633 : Nat.Prime 900304633 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 3, 3, 17, 81727]
  · decide
  · simp [certP2, certP3, certP17, certP81727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30556339244021 : Nat.Prime 30556339244021 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 1697, 900304633]
  · decide
  · simp [certP2, certP5, certP1697, certP900304633]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17823268230323497133 : Nat.Prime 17823268230323497133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 145823, 30556339244021]
  · decide
  · simp [certP2, certP145823, certP30556339244021]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2187 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2187*q^2) := by
  apply repeatCertificate 2187 1 2187 482254 1458 617673396283947 5 [(2,4), (41,1), (181,1), (17823268230323497133,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP181, certP17823268230323497133]
  · decide +kernel
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP306577 : Nat.Prime 306577 := by norm_num
private theorem certP449 : Nat.Prime 449 := by norm_num
private theorem certP48673 : Nat.Prime 48673 := by norm_num
private theorem certP445789 : Nat.Prime 445789 := by norm_num
private theorem certP18723139 : Nat.Prime 18723139 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 445789]
  · decide
  · simp [certP2, certP3, certP7, certP445789]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP818357587403207 : Nat.Prime 818357587403207 := by
  apply prime_of_lucas_residues _ 5 [2, 449, 48673, 18723139]
  · decide
  · simp [certP2, certP449, certP48673, certP18723139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP191495675452350439 : Nat.Prime 191495675452350439 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 13, 818357587403207]
  · decide
  · simp [certP2, certP3, certP13, certP818357587403207]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP637680599256326961871 : Nat.Prime 637680599256326961871 := by
  apply prime_of_lucas_residues _ 12 [2, 3, 3, 5, 37, 191495675452350439]
  · decide
  · simp [certP2, certP3, certP5, certP37, certP191495675452350439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6376805992563269618711 : Nat.Prime 6376805992563269618711 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 637680599256326961871]
  · decide
  · simp [certP2, certP5, certP637680599256326961871]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9423013484769575037696610030541 : Nat.Prime 9423013484769575037696610030541 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 241, 306577, 6376805992563269618711]
  · decide
  · simp [certP2, certP5, certP241, certP306577, certP6376805992563269618711]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2188 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2188*q^2) := by
  apply repeatCertificate 2188 2 1094 241127 1092 2240512 12 [(9423013484769575037696610030541,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP9423013484769575037696610030541]
  · decide +kernel
private theorem certP2693 : Nat.Prime 2693 := by norm_num
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP87323 : Nat.Prime 87323 := by norm_num
private theorem certP373742441 : Nat.Prime 373742441 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 107, 87323]
  · decide
  · simp [certP2, certP5, certP107, certP87323]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1751289804886621 : Nat.Prime 1751289804886621 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 29, 2693, 373742441]
  · decide
  · simp [certP2, certP3, certP5, certP29, certP2693, certP373742441]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP967 : Nat.Prime 967 := by norm_num
private theorem certP1153 : Nat.Prime 1153 := by norm_num
private theorem certP2003 : Nat.Prime 2003 := by norm_num
private theorem certP4318469 : Nat.Prime 4318469 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 7, 11, 2003]
  · decide
  · simp [certP2, certP7, certP11, certP2003]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP51821629 : Nat.Prime 51821629 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 4318469]
  · decide
  · simp [certP2, certP3, certP4318469]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3466714624510741 : Nat.Prime 3466714624510741 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 967, 1153, 51821629]
  · decide
  · simp [certP2, certP3, certP5, certP967, certP1153, certP51821629]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2189 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2189*q^2) := by
  apply repeatCertificate 2189 1 2189 482254 1980 32049149 5 [(2,4), (1751289804886621,1), (3466714624510741,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1751289804886621, certP3466714624510741]
  · decide +kernel
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP1033 : Nat.Prime 1033 := by norm_num
private theorem certP52147 : Nat.Prime 52147 := by norm_num
private theorem certP7649234843 : Nat.Prime 7649234843 := by
  apply prime_of_lucas_residues _ 2 [2, 71, 1033, 52147]
  · decide
  · simp [certP2, certP71, certP1033, certP52147]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16399959503393 : Nat.Prime 16399959503393 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 67, 7649234843]
  · decide
  · simp [certP2, certP67, certP7649234843]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP541 : Nat.Prime 541 := by norm_num
private theorem certP677 : Nat.Prime 677 := by norm_num
private theorem certP571 : Nat.Prime 571 := by norm_num
private theorem certP25190237 : Nat.Prime 25190237 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 41, 269, 571]
  · decide
  · simp [certP2, certP41, certP269, certP571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP201521897 : Nat.Prime 201521897 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 25190237]
  · decide
  · simp [certP2, certP25190237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP295235221718117 : Nat.Prime 295235221718117 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 541, 677, 201521897]
  · decide
  · simp [certP2, certP541, certP677, certP201521897]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2190 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2190*q^2) := by
  apply repeatCertificate 2190 2 1095 241127 576 88695 5 [(2,4), (13,1), (97,1), (16399959503393,1), (295235221718117,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP97, certP16399959503393, certP295235221718117]
  · decide +kernel
private theorem certP43973 : Nat.Prime 43973 := by norm_num
private theorem certP401 : Nat.Prime 401 := by norm_num
private theorem certP24281 : Nat.Prime 24281 := by norm_num
private theorem certP888157 : Nat.Prime 888157 := by norm_num
private theorem certP1061 : Nat.Prime 1061 := by norm_num
private theorem certP11969 : Nat.Prime 11969 := by norm_num
private theorem certP3518887 : Nat.Prime 3518887 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 7, 7, 11969]
  · decide
  · simp [certP2, certP3, certP7, certP11969]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP35188871 : Nat.Prime 35188871 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 3518887]
  · decide
  · simp [certP2, certP5, certP3518887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27478848608417 : Nat.Prime 27478848608417 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 23, 1061, 35188871]
  · decide
  · simp [certP2, certP23, certP1061, certP35188871]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP532146463205130149060380523 : Nat.Prime 532146463205130149060380523 := by
  apply prime_of_lucas_residues _ 2 [2, 449, 24281, 888157, 27478848608417]
  · decide
  · simp [certP2, certP449, certP24281, certP888157, certP27478848608417]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1064292926410260298120761047 : Nat.Prime 1064292926410260298120761047 := by
  apply prime_of_lucas_residues _ 5 [2, 532146463205130149060380523]
  · decide
  · simp [certP2, certP532146463205130149060380523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1707125853962057518185700719389 : Nat.Prime 1707125853962057518185700719389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 401, 1064292926410260298120761047]
  · decide
  · simp [certP2, certP401, certP1064292926410260298120761047]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2191 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2191*q^2) := by
  apply repeatCertificate 2191 1 2191 482254 1872 2191 1 [(2,4), (43973,1), (1707125853962057518185700719389,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP43973, certP1707125853962057518185700719389]
  · decide +kernel
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP4567 : Nat.Prime 4567 := by norm_num
private theorem certP6133 : Nat.Prime 6133 := by norm_num
private theorem certP7043 : Nat.Prime 7043 := by norm_num
private theorem certP829 : Nat.Prime 829 := by norm_num
private theorem certP15887 : Nat.Prime 15887 := by norm_num
private theorem certP26340647 : Nat.Prime 26340647 := by
  apply prime_of_lucas_residues _ 5 [2, 829, 15887]
  · decide
  · simp [certP2, certP829, certP15887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3160877641 : Nat.Prime 3160877641 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 26340647]
  · decide
  · simp [certP2, certP3, certP5, certP26340647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP445241224511261 : Nat.Prime 445241224511261 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7043, 3160877641]
  · decide
  · simp [certP2, certP5, certP7043, certP3160877641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2904882032971949165727688573 : Nat.Prime 2904882032971949165727688573 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 3, 7, 47, 59, 4567, 6133, 445241224511261]
  · decide
  · simp [certP2, certP3, certP7, certP47, certP59, certP4567, certP6133, certP445241224511261]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2192 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2192*q^2) := by
  apply repeatCertificate 2192 2 1096 241127 1088 71827456 7 [(101,1), (2904882032971949165727688573,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP101, certP2904882032971949165727688573]
  · decide +kernel
private theorem certP4566721 : Nat.Prime 4566721 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 2, 2, 3, 5, 67, 71]
  · decide
  · simp [certP2, certP3, certP5, certP67, certP71]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP379459 : Nat.Prime 379459 := by norm_num
private theorem certP11867 : Nat.Prime 11867 := by norm_num
private theorem certP1381 : Nat.Prime 1381 := by norm_num
private theorem certP15731 : Nat.Prime 15731 := by norm_num
private theorem certP3041431541 : Nat.Prime 3041431541 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 1381, 15731]
  · decide
  · simp [certP2, certP5, certP7, certP1381, certP15731]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP216556008582283 : Nat.Prime 216556008582283 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 11867, 3041431541]
  · decide
  · simp [certP2, certP3, certP11867, certP3041431541]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP82815742040029081187395777 : Nat.Prime 82815742040029081187395777 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 3, 29, 181, 379459, 216556008582283]
  · decide
  · simp [certP2, certP3, certP29, certP181, certP379459, certP216556008582283]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2193 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2193*q^2) := by
  apply repeatCertificate 2193 1 2193 482254 1344 177633 5 [(2,4), (4566721,1), (82815742040029081187395777,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP4566721, certP82815742040029081187395777]
  · decide +kernel
private theorem certP1109 : Nat.Prime 1109 := by norm_num
private theorem certP11897 : Nat.Prime 11897 := by norm_num
private theorem certP322783 : Nat.Prime 322783 := by norm_num
private theorem certP15131 : Nat.Prime 15131 := by norm_num
private theorem certP52727 : Nat.Prime 52727 := by norm_num
private theorem certP867001 : Nat.Prime 867001 := by norm_num
private theorem certP31212037 : Nat.Prime 31212037 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 867001]
  · decide
  · simp [certP2, certP3, certP867001]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP124848149 : Nat.Prime 124848149 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 31212037]
  · decide
  · simp [certP2, certP31212037]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1195264572467991757 : Nat.Prime 1195264572467991757 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 15131, 52727, 124848149]
  · decide
  · simp [certP2, certP3, certP15131, certP52727, certP124848149]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18518932055756917598387089 : Nat.Prime 18518932055756917598387089 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 322783, 1195264572467991757]
  · decide
  · simp [certP2, certP3, certP322783, certP1195264572467991757]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2194 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2194*q^2) := by
  apply repeatCertificate 2194 2 1097 241127 1096 1097 1 [(2,4), (5,1), (1109,1), (11897,1), (18518932055756917598387089,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP1109, certP11897, certP18518932055756917598387089]
  · decide +kernel
private theorem certP639839 : Nat.Prime 639839 := by norm_num
private theorem certP1279679 : Nat.Prime 1279679 := by
  apply prime_of_lucas_residues _ 7 [2, 639839]
  · decide
  · simp [certP2, certP639839]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1666142059 : Nat.Prime 1666142059 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 31, 1279679]
  · decide
  · simp [certP2, certP3, certP7, certP31, certP1279679]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP186607910609 : Nat.Prime 186607910609 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 1666142059]
  · decide
  · simp [certP2, certP7, certP1666142059]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1453 : Nat.Prime 1453 := by norm_num
private theorem certP3121 : Nat.Prime 3121 := by norm_num
private theorem certP10529 : Nat.Prime 10529 := by norm_num
private theorem certP1087 : Nat.Prime 1087 := by norm_num
private theorem certP7232899 : Nat.Prime 7232899 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 1087, 1109]
  · decide
  · simp [certP2, certP3, certP1087, certP1109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1518908791 : Nat.Prime 1518908791 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 5, 7, 7232899]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP7232899]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP133663973609 : Nat.Prime 133663973609 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 1518908791]
  · decide
  · simp [certP2, certP11, certP1518908791]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP25528239626975339927573 : Nat.Prime 25528239626975339927573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1453, 3121, 10529, 133663973609]
  · decide
  · simp [certP2, certP1453, certP3121, certP10529, certP133663973609]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2195 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2195*q^2) := by
  apply repeatCertificate 2195 1 2195 482254 1752 2195 1 [(2,4), (13,1), (186607910609,1), (25528239626975339927573,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP186607910609, certP25528239626975339927573]
  · decide +kernel
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP7143319 : Nat.Prime 7143319 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 7, 7, 7, 13, 89]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP89]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12487 : Nat.Prime 12487 := by norm_num
private theorem certP987606174221893 : Nat.Prime 987606174221893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 19, 101, 829, 1381, 12487]
  · decide
  · simp [certP2, certP3, certP19, certP101, certP829, certP1381, certP12487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8635058001375947583029209 : Nat.Prime 8635058001375947583029209 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 17, 7143319, 987606174221893]
  · decide
  · simp [certP2, certP3, certP17, certP7143319, certP987606174221893]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP34540232005503790332116837 : Nat.Prime 34540232005503790332116837 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 8635058001375947583029209]
  · decide
  · simp [certP2, certP8635058001375947583029209]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2196 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2196*q^2) := by
  apply repeatCertificate 2196 2 1098 241127 720 1844218368 9 [(173,1), (34540232005503790332116837,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP173, certP34540232005503790332116837]
  · decide +kernel
private theorem certP614569 : Nat.Prime 614569 := by norm_num
private theorem certP1187 : Nat.Prime 1187 := by norm_num
private theorem certP35999 : Nat.Prime 35999 := by norm_num
private theorem certP29997030727 : Nat.Prime 29997030727 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 13, 1187, 35999]
  · decide
  · simp [certP2, certP3, certP13, certP1187, certP35999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP82191864191981 : Nat.Prime 82191864191981 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 137, 29997030727]
  · decide
  · simp [certP2, certP5, certP137, certP29997030727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP176054973099223303 : Nat.Prime 176054973099223303 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 7, 17, 82191864191981]
  · decide
  · simp [certP2, certP3, certP7, certP17, certP82191864191981]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6924667440807460230490049 : Nat.Prime 6924667440807460230490049 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 614569, 176054973099223303]
  · decide
  · simp [certP2, certP614569, certP176054973099223303]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2197 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2197*q^2) := by
  apply repeatCertificate 2197 1 2197 482254 2028 1792160394037 4 [(2,4), (17,1), (6924667440807460230490049,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP6924667440807460230490049]
  · decide +kernel
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP653 : Nat.Prime 653 := by norm_num
private theorem certP13163 : Nat.Prime 13163 := by norm_num
private theorem certP511591 : Nat.Prime 511591 := by norm_num
private theorem certP179 : Nat.Prime 179 := by norm_num
private theorem certP4349 : Nat.Prime 4349 := by norm_num
private theorem certP122869 : Nat.Prime 122869 := by norm_num
private theorem certP26717864051 : Nat.Prime 26717864051 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 5, 4349, 122869]
  · decide
  · simp [certP2, certP5, certP4349, certP122869]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53435728103 : Nat.Prime 53435728103 := by
  apply prime_of_lucas_residues _ 5 [2, 26717864051]
  · decide
  · simp [certP2, certP26717864051]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP172169915947867 : Nat.Prime 172169915947867 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 179, 53435728103]
  · decide
  · simp [certP2, certP3, certP179, certP53435728103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3028364991665326850786413133 : Nat.Prime 3028364991665326850786413133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 653, 13163, 511591, 172169915947867]
  · decide
  · simp [certP2, certP653, certP13163, certP511591, certP172169915947867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2198 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2198*q^2) := by
  apply repeatCertificate 2198 2 1099 241127 936 1099 1 [(2,4), (29,1), (53,1), (197,1), (3028364991665326850786413133,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP53, certP197, certP3028364991665326850786413133]
  · decide +kernel
private theorem certP5953 : Nat.Prime 5953 := by norm_num
private theorem certP390751 : Nat.Prime 390751 := by norm_num
private theorem certP6252017 : Nat.Prime 6252017 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 390751]
  · decide
  · simp [certP2, certP390751]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3319 : Nat.Prime 3319 := by norm_num
private theorem certP563 : Nat.Prime 563 := by norm_num
private theorem certP136979 : Nat.Prime 136979 := by norm_num
private theorem certP156397690957 : Nat.Prime 156397690957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 13, 563, 136979]
  · decide
  · simp [certP2, certP3, certP13, certP563, certP136979]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP635358738014410393 : Nat.Prime 635358738014410393 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 17, 3319, 156397690957]
  · decide
  · simp [certP2, certP3, certP17, certP3319, certP156397690957]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2199 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2199*q^2) := by
  apply repeatCertificate 2199 1 2199 482254 1464 178119 5 [(2,4), (5,1), (29,1), (137,1), (5953,1), (6252017,1), (635358738014410393,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP29, certP137, certP5953, certP6252017, certP635358738014410393]
  · decide +kernel
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP1499 : Nat.Prime 1499 := by norm_num
private theorem certP1571 : Nat.Prime 1571 := by norm_num
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP201121 : Nat.Prime 201121 := by norm_num
private theorem certP1671315511 : Nat.Prime 1671315511 := by
  apply prime_of_lucas_residues _ 13 [2, 3, 5, 277, 201121]
  · decide
  · simp [certP2, certP3, certP5, certP277, certP201121]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26741048177 : Nat.Prime 26741048177 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 1671315511]
  · decide
  · simp [certP2, certP1671315511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP125946539684828867 : Nat.Prime 125946539684828867 := by
  apply prime_of_lucas_residues _ 2 [2, 1499, 1571, 26741048177]
  · decide
  · simp [certP2, certP1499, certP1571, certP26741048177]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21159018667051249657 : Nat.Prime 21159018667051249657 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 7, 125946539684828867]
  · decide
  · simp [certP2, certP3, certP7, certP125946539684828867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2200 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2200*q^2) := by
  apply repeatCertificate 2200 2 1100 241127 800 1760000000000 7 [(29,1), (61,1), (193,1), (21159018667051249657,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP29, certP61, certP193, certP21159018667051249657]
  · decide +kernel
private theorem certP2677 : Nat.Prime 2677 := by norm_num
private theorem certP924421 : Nat.Prime 924421 := by norm_num
private theorem certP887 : Nat.Prime 887 := by norm_num
private theorem certP3613 : Nat.Prime 3613 := by norm_num
private theorem certP239167 : Nat.Prime 239167 := by norm_num
private theorem certP67400608939 : Nat.Prime 67400608939 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 13, 3613, 239167]
  · decide
  · simp [certP2, certP3, certP13, certP3613, certP239167]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2989217006444651 : Nat.Prime 2989217006444651 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 5, 887, 67400608939]
  · decide
  · simp [certP2, certP5, certP887, certP67400608939]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1558057623401119662127 : Nat.Prime 1558057623401119662127 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 23, 1259, 2989217006444651]
  · decide
  · simp [certP2, certP3, certP23, certP1259, certP2989217006444651]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP43338930852525544521724633 : Nat.Prime 43338930852525544521724633 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 19, 61, 1558057623401119662127]
  · decide
  · simp [certP2, certP3, certP19, certP61, certP1558057623401119662127]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2201 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2201*q^2) := by
  apply repeatCertificate 2201 1 2201 482254 2100 2201 1 [(2,4), (2677,1), (924421,1), (43338930852525544521724633,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2677, certP924421, certP43338930852525544521724633]
  · decide +kernel
private theorem certP1283 : Nat.Prime 1283 := by norm_num
private theorem certP2689 : Nat.Prime 2689 := by norm_num
private theorem certP289798909 : Nat.Prime 289798909 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 7, 1283, 2689]
  · decide
  · simp [certP2, certP3, certP7, certP1283, certP2689]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP593 : Nat.Prime 593 := by norm_num
private theorem certP29063 : Nat.Prime 29063 := by norm_num
private theorem certP723843079 : Nat.Prime 723843079 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 593, 29063]
  · decide
  · simp [certP2, certP3, certP7, certP593, certP29063]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP166597 : Nat.Prime 166597 := by norm_num
private theorem certP73019 : Nat.Prime 73019 := by norm_num
private theorem certP18984941 : Nat.Prime 18984941 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 13, 73019]
  · decide
  · simp [certP2, certP5, certP13, certP73019]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27472747885374888688597 : Nat.Prime 27472747885374888688597 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 723843079, 166597, 18984941]
  · decide
  · simp [certP2, certP3, certP723843079, certP166597, certP18984941]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2202 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2202*q^2) := by
  apply repeatCertificate 2202 2 1101 241127 732 89181 5 [(2,4), (289798909,1), (27472747885374888688597,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP289798909, certP27472747885374888688597]
  · decide +kernel
private theorem certP40093 : Nat.Prime 40093 := by norm_num
private theorem certP47591 : Nat.Prime 47591 := by norm_num
private theorem certP4378373 : Nat.Prime 4378373 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 47591]
  · decide
  · simp [certP2, certP23, certP47591]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP399409 : Nat.Prime 399409 := by norm_num
private theorem certP533671 : Nat.Prime 533671 := by norm_num
private theorem certP111003569 : Nat.Prime 111003569 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 13, 533671]
  · decide
  · simp [certP2, certP13, certP533671]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1291 : Nat.Prime 1291 := by norm_num
private theorem certP1239361 : Nat.Prime 1239361 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 2, 2, 3, 5, 1291]
  · decide
  · simp [certP2, certP3, certP5, certP1291]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16032373897 : Nat.Prime 16032373897 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 7, 7, 11, 1239361]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP1239361]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2203 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2203*q^2) := by
  apply repeatCertificate 2203 1 2203 482254 2202 2203 1 [(2,4), (40093,1), (4378373,1), (399409,1), (111003569,1), (16032373897,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP40093, certP4378373, certP399409, certP111003569, certP16032373897]
  · decide +kernel
private theorem certP1789 : Nat.Prime 1789 := by norm_num
private theorem certP350093 : Nat.Prime 350093 := by norm_num
private theorem certP3523335953 : Nat.Prime 3523335953 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 17, 37, 350093]
  · decide
  · simp [certP2, certP17, certP37, certP350093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP499 : Nat.Prime 499 := by norm_num
private theorem certP757 : Nat.Prime 757 := by norm_num
private theorem certP751 : Nat.Prime 751 := by norm_num
private theorem certP3221791 : Nat.Prime 3221791 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 11, 13, 751]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP13, certP751]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP299384213437399 : Nat.Prime 299384213437399 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 41, 499, 757, 3221791]
  · decide
  · simp [certP2, certP3, certP41, certP499, certP757, certP3221791]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2083714125524297041 : Nat.Prime 2083714125524297041 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 3, 5, 29, 299384213437399]
  · decide
  · simp [certP2, certP3, certP5, certP29, certP299384213437399]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2204 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2204*q^2) := by
  apply repeatCertificate 2204 2 1102 241127 1008 282112 9 [(5,1), (1789,1), (3523335953,1), (2083714125524297041,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP1789, certP3523335953, certP2083714125524297041]
  · decide +kernel
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP1709 : Nat.Prime 1709 := by norm_num
private theorem certP6373 : Nat.Prime 6373 := by norm_num
private theorem certP6194557 : Nat.Prime 6194557 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 3, 3, 3, 6373]
  · decide
  · simp [certP2, certP3, certP6373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP51361 : Nat.Prime 51361 := by norm_num
private theorem certP272231 : Nat.Prime 272231 := by norm_num
private theorem certP49440551398577 : Nat.Prime 49440551398577 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 13, 17, 51361, 272231]
  · decide
  · simp [certP2, certP13, certP17, certP51361, certP272231]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2205 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2205*q^2) := by
  apply repeatCertificate 2205 1 2205 482254 1008 34735279005 5 [(2,4), (13,1), (157,1), (1709,1), (6194557,1), (49440551398577,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP157, certP1709, certP6194557, certP49440551398577]
  · decide +kernel
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP937 : Nat.Prime 937 := by norm_num
private theorem certP5076890881 : Nat.Prime 5076890881 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 83, 937]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP83, certP937]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP1011583 : Nat.Prime 1011583 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 11, 13, 131]
  · decide
  · simp [certP2, certP3, certP11, certP13, certP131]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP797 : Nat.Prime 797 := by norm_num
private theorem certP827 : Nat.Prime 827 := by norm_num
private theorem certP158188561 : Nat.Prime 158188561 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 5, 797, 827]
  · decide
  · simp [certP2, certP3, certP5, certP797, certP827]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP607444074241 : Nat.Prime 607444074241 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 158188561]
  · decide
  · simp [certP2, certP3, certP5, certP158188561]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP132727701373833636649 : Nat.Prime 132727701373833636649 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 3, 1011583, 607444074241]
  · decide
  · simp [certP2, certP3, certP1011583, certP607444074241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2206 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2206*q^2) := by
  apply repeatCertificate 2206 2 1103 241127 1102 1103 1 [(2,4), (17,1), (109,1), (5076890881,1), (132727701373833636649,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP109, certP5076890881, certP132727701373833636649]
  · decide +kernel
private theorem certP538523 : Nat.Prime 538523 := by norm_num
private theorem certP1077047 : Nat.Prime 1077047 := by
  apply prime_of_lucas_residues _ 5 [2, 538523]
  · decide
  · simp [certP2, certP538523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP581599 : Nat.Prime 581599 := by norm_num
private theorem certP1523427802228097 : Nat.Prime 1523427802228097 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 19, 1077047, 581599]
  · decide
  · simp [certP2, certP19, certP1077047, certP581599]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP307 : Nat.Prime 307 := by norm_num
private theorem certP42017 : Nat.Prime 42017 := by norm_num
private theorem certP11932829 : Nat.Prime 11932829 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 71, 42017]
  · decide
  · simp [certP2, certP71, certP42017]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP143193949 : Nat.Prime 143193949 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11932829]
  · decide
  · simp [certP2, certP3, certP11932829]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP80847876381197 : Nat.Prime 80847876381197 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 19, 19, 23, 143193949]
  · decide
  · simp [certP2, certP17, certP19, certP23, certP143193949]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP297843576588329749 : Nat.Prime 297843576588329749 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 307, 80847876381197]
  · decide
  · simp [certP2, certP3, certP307, certP80847876381197]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2207 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2207*q^2) := by
  apply repeatCertificate 2207 1 2207 482254 2206 2207 1 [(2,4), (277,1), (1523427802228097,1), (297843576588329749,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP277, certP1523427802228097, certP297843576588329749]
  · decide +kernel
private theorem certP10289 : Nat.Prime 10289 := by norm_num
private theorem certP33601 : Nat.Prime 33601 := by norm_num
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP106031 : Nat.Prime 106031 := by norm_num
private theorem certP2120621 : Nat.Prime 2120621 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 106031]
  · decide
  · simp [certP2, certP5, certP106031]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16133684569 : Nat.Prime 16133684569 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 317, 2120621]
  · decide
  · simp [certP2, certP3, certP317, certP2120621]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP354941060519 : Nat.Prime 354941060519 := by
  apply prime_of_lucas_residues _ 11 [2, 11, 16133684569]
  · decide
  · simp [certP2, certP11, certP16133684569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3032616421074337 : Nat.Prime 3032616421074337 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 89, 354941060519]
  · decide
  · simp [certP2, certP3, certP89, certP354941060519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP739958406742138229 : Nat.Prime 739958406742138229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 61, 3032616421074337]
  · decide
  · simp [certP2, certP61, certP3032616421074337]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2208 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2208*q^2) := by
  apply repeatCertificate 2208 2 1104 241127 704 1157627904 6 [(37,1), (10289,1), (33601,1), (739958406742138229,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP37, certP10289, certP33601, certP739958406742138229]
  · decide +kernel
private theorem certP337 : Nat.Prime 337 := by norm_num
private theorem certP405827 : Nat.Prime 405827 := by norm_num
private theorem certP3723868553 : Nat.Prime 3723868553 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 31, 37, 405827]
  · decide
  · simp [certP2, certP31, certP37, certP405827]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP139 : Nat.Prime 139 := by norm_num
private theorem certP223 : Nat.Prime 223 := by norm_num
private theorem certP1733 : Nat.Prime 1733 := by norm_num
private theorem certP16661 : Nat.Prime 16661 := by norm_num
private theorem certP17927237 : Nat.Prime 17927237 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 269, 16661]
  · decide
  · simp [certP2, certP269, certP16661]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3852046998583349 : Nat.Prime 3852046998583349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 139, 223, 1733, 17927237]
  · decide
  · simp [certP2, certP139, certP223, certP1733, certP17927237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2209 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2209*q^2) := by
  apply repeatCertificate 2209 1 2209 482254 2162 10779215329 3 [(2,4), (5,1), (337,1), (3723868553,1), (3852046998583349,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP337, certP3723868553, certP3852046998583349]
  · decide +kernel
private theorem certP2549 : Nat.Prime 2549 := by norm_num
private theorem certP2311 : Nat.Prime 2311 := by norm_num
private theorem certP302667049 : Nat.Prime 302667049 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 17, 107, 2311]
  · decide
  · simp [certP2, certP3, certP17, certP107, certP2311]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1210668197 : Nat.Prime 1210668197 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 302667049]
  · decide
  · simp [certP2, certP302667049]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP261504330553 : Nat.Prime 261504330553 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 1210668197]
  · decide
  · simp [certP2, certP3, certP1210668197]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP683 : Nat.Prime 683 := by norm_num
private theorem certP27631 : Nat.Prime 27631 := by norm_num
private theorem certP41707060331 : Nat.Prime 41707060331 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 13, 17, 683, 27631]
  · decide
  · simp [certP2, certP5, certP13, certP17, certP683, certP27631]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP315305376102361 : Nat.Prime 315305376102361 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 3, 5, 7, 41707060331]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP41707060331]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2210 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2210*q^2) := by
  apply repeatCertificate 2210 2 1105 241127 768 1105 1 [(2,4), (37,1), (89,1), (2549,1), (261504330553,1), (315305376102361,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP89, certP2549, certP261504330553, certP315305376102361]
  · decide +kernel
private theorem certP7045309 : Nat.Prime 7045309 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 31, 59, 107]
  · decide
  · simp [certP2, certP3, certP31, certP59, certP107]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1437243037 : Nat.Prime 1437243037 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 17, 7045309]
  · decide
  · simp [certP2, certP3, certP17, certP7045309]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3075700099181 : Nat.Prime 3075700099181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 107, 1437243037]
  · decide
  · simp [certP2, certP5, certP107, certP1437243037]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1667 : Nat.Prime 1667 := by norm_num
private theorem certP16649 : Nat.Prime 16649 := by norm_num
private theorem certP2830896067 : Nat.Prime 2830896067 := by
  apply prime_of_lucas_residues _ 14 [2, 3, 17, 1667, 16649]
  · decide
  · simp [certP2, certP3, certP17, certP1667, certP16649]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3612223381493 : Nat.Prime 3612223381493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 29, 2830896067]
  · decide
  · simp [certP2, certP11, certP29, certP2830896067]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2211 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2211*q^2) := by
  apply repeatCertificate 2211 1 2211 482254 1320 2622071331 5 [(2,4), (37,1), (61,1), (3075700099181,1), (3612223381493,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP61, certP3075700099181, certP3612223381493]
  · decide +kernel
private theorem certP709 : Nat.Prime 709 := by norm_num
private theorem certP498781 : Nat.Prime 498781 := by norm_num
private theorem certP2933233 : Nat.Prime 2933233 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 3, 53, 1153]
  · decide
  · simp [certP2, certP3, certP53, certP1153]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP120067 : Nat.Prime 120067 := by norm_num
private theorem certP495749 : Nat.Prime 495749 := by norm_num
private theorem certP52499369951407 : Nat.Prime 52499369951407 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 7, 7, 120067, 495749]
  · decide
  · simp [certP2, certP3, certP7, certP120067, certP495749]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP82031718176356466366400191749 : Nat.Prime 82031718176356466366400191749 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 89, 498781, 2933233, 52499369951407]
  · decide
  · simp [certP2, certP3, certP89, certP498781, certP2933233, certP52499369951407]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2212 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2212*q^2) := by
  apply repeatCertificate 2212 2 1106 241127 936 283136 9 [(709,1), (82031718176356466366400191749,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP709, certP82031718176356466366400191749]
  · decide +kernel
private theorem certP1049 : Nat.Prime 1049 := by norm_num
private theorem certP1627 : Nat.Prime 1627 := by norm_num
private theorem certP2376802930477 : Nat.Prime 2376802930477 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 13, 79, 113, 1049, 1627]
  · decide
  · simp [certP2, certP3, certP13, certP79, certP113, certP1049, certP1627]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP569 : Nat.Prime 569 := by norm_num
private theorem certP28793 : Nat.Prime 28793 := by norm_num
private theorem certP163832171 : Nat.Prime 163832171 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 569, 28793]
  · decide
  · simp [certP2, certP5, certP569, certP28793]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1597 : Nat.Prime 1597 := by norm_num
private theorem certP521 : Nat.Prime 521 := by norm_num
private theorem certP46073 : Nat.Prime 46073 := by norm_num
private theorem certP96016133 : Nat.Prime 96016133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 521, 46073]
  · decide
  · simp [certP2, certP521, certP46073]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP25540291379 : Nat.Prime 25540291379 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 19, 96016133]
  · decide
  · simp [certP2, certP7, certP19, certP96016133]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP81575690664527 : Nat.Prime 81575690664527 := by
  apply prime_of_lucas_residues _ 5 [2, 1597, 25540291379]
  · decide
  · simp [certP2, certP1597, certP25540291379]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53458890009575564392469 : Nat.Prime 53458890009575564392469 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 163832171, 81575690664527]
  · decide
  · simp [certP2, certP163832171, certP81575690664527]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2213 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2213*q^2) := by
  apply repeatCertificate 2213 1 2213 482254 2212 2213 1 [(2,4), (2376802930477,1), (53458890009575564392469,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2376802930477, certP53458890009575564392469]
  · decide +kernel
private theorem certP20771 : Nat.Prime 20771 := by norm_num
private theorem certP42165131 : Nat.Prime 42165131 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 7, 29, 20771]
  · decide
  · simp [certP2, certP5, certP7, certP29, certP20771]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5683 : Nat.Prime 5683 := by norm_num
private theorem certP187531 : Nat.Prime 187531 := by norm_num
private theorem certP133013 : Nat.Prime 133013 := by norm_num
private theorem certP283514196223499 : Nat.Prime 283514196223499 := by
  apply prime_of_lucas_residues _ 2 [2, 5683, 187531, 133013]
  · decide
  · simp [certP2, certP5683, certP187531, certP133013]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2268113569787993 : Nat.Prime 2268113569787993 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 283514196223499]
  · decide
  · simp [certP2, certP283514196223499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP348112513086477656142382121 : Nat.Prime 348112513086477656142382121 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 7, 13, 42165131, 2268113569787993]
  · decide
  · simp [certP2, certP5, certP7, certP13, certP42165131, certP2268113569787993]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2214 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2214*q^2) := by
  apply repeatCertificate 2214 2 1107 241127 720 7263027 4 [(2,4), (281,1), (348112513086477656142382121,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP281, certP348112513086477656142382121]
  · decide +kernel
private theorem certP1777 : Nat.Prime 1777 := by norm_num
private theorem certP16447 : Nat.Prime 16447 := by norm_num
private theorem certP2763097 : Nat.Prime 2763097 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 2, 3, 7, 16447]
  · decide
  · simp [certP2, certP3, certP7, certP16447]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12641 : Nat.Prime 12641 := by norm_num
private theorem certP1308748013 : Nat.Prime 1308748013 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 11, 13, 181, 12641]
  · decide
  · simp [certP2, certP11, certP13, certP181, certP12641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP457 : Nat.Prime 457 := by norm_num
private theorem certP4493 : Nat.Prime 4493 := by norm_num
private theorem certP579451 : Nat.Prime 579451 := by norm_num
private theorem certP405615701 : Nat.Prime 405615701 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 7, 579451]
  · decide
  · simp [certP2, certP5, certP7, certP579451]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9994213493748013 : Nat.Prime 9994213493748013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 457, 4493, 405615701]
  · decide
  · simp [certP2, certP3, certP457, certP4493, certP405615701]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2215 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2215*q^2) := by
  apply repeatCertificate 2215 1 2215 482254 1768 2215 1 [(2,4), (1777,1), (2763097,1), (1308748013,1), (9994213493748013,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1777, certP2763097, certP1308748013, certP9994213493748013]
  · decide +kernel
private theorem certP7457 : Nat.Prime 7457 := by norm_num
private theorem certP17419 : Nat.Prime 17419 := by norm_num
private theorem certP1428359 : Nat.Prime 1428359 := by
  apply prime_of_lucas_residues _ 7 [2, 41, 17419]
  · decide
  · simp [certP2, certP41, certP17419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP645618269 : Nat.Prime 645618269 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 113, 1428359]
  · decide
  · simp [certP2, certP113, certP1428359]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP175608169169 : Nat.Prime 175608169169 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 17, 645618269]
  · decide
  · simp [certP2, certP17, certP645618269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1583 : Nat.Prime 1583 := by norm_num
private theorem certP18379 : Nat.Prime 18379 := by norm_num
private theorem certP119145727091 : Nat.Prime 119145727091 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 13, 47, 1061, 18379]
  · decide
  · simp [certP2, certP5, certP13, certP47, certP1061, certP18379]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP754430743940213 : Nat.Prime 754430743940213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1583, 119145727091]
  · decide
  · simp [certP2, certP1583, certP119145727091]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2216 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2216*q^2) := by
  apply repeatCertificate 2216 2 1108 241127 1104 4538368 7 [(5,1), (7457,1), (175608169169,1), (754430743940213,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP7457, certP175608169169, certP754430743940213]
  · decide +kernel
private theorem certP46273 : Nat.Prime 46273 := by norm_num
private theorem certP954103 : Nat.Prime 954103 := by norm_num
private theorem certP178613 : Nat.Prime 178613 := by norm_num
private theorem certP61223 : Nat.Prime 61223 := by norm_num
private theorem certP5142733 : Nat.Prime 5142733 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 7, 61223]
  · decide
  · simp [certP2, certP3, certP7, certP61223]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12859825570607 : Nat.Prime 12859825570607 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 178613, 5142733]
  · decide
  · simp [certP2, certP7, certP178613, certP5142733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP771589534236421 : Nat.Prime 771589534236421 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 12859825570607]
  · decide
  · simp [certP2, certP3, certP5, certP12859825570607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP138886116162555781 : Nat.Prime 138886116162555781 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 771589534236421]
  · decide
  · simp [certP2, certP3, certP5, certP771589534236421]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10488562919367928236900552337 : Nat.Prime 10488562919367928236900552337 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 3, 17, 97, 954103, 138886116162555781]
  · decide
  · simp [certP2, certP3, certP17, certP97, certP954103, certP138886116162555781]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2217 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2217*q^2) := by
  apply repeatCertificate 2217 1 2217 482254 1476 179577 5 [(2,4), (46273,1), (10488562919367928236900552337,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP46273, certP10488562919367928236900552337]
  · decide +kernel
private theorem certP42221 : Nat.Prime 42221 := by norm_num
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP863 : Nat.Prime 863 := by norm_num
private theorem certP2017 : Nat.Prime 2017 := by norm_num
private theorem certP2936753 : Nat.Prime 2936753 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 13, 2017]
  · decide
  · simp [certP2, certP7, certP13, certP2017]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP626177 : Nat.Prime 626177 := by norm_num
private theorem certP429557423 : Nat.Prime 429557423 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 7, 7, 626177]
  · decide
  · simp [certP2, certP7, certP626177]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31787249303 : Nat.Prime 31787249303 := by
  apply prime_of_lucas_residues _ 5 [2, 37, 429557423]
  · decide
  · simp [certP2, certP37, certP429557423]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1120215597027997909 : Nat.Prime 1120215597027997909 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 2936753, 31787249303]
  · decide
  · simp [certP2, certP3, certP2936753, certP31787249303]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP44808623881119916361 : Nat.Prime 44808623881119916361 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 1120215597027997909]
  · decide
  · simp [certP2, certP5, certP1120215597027997909]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2324830925653518047710925161 : Nat.Prime 2324830925653518047710925161 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 3, 3, 5, 167, 863, 44808623881119916361]
  · decide
  · simp [certP2, certP3, certP5, certP167, certP863, certP44808623881119916361]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2218 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2218*q^2) := by
  apply repeatCertificate 2218 2 1109 241127 1108 1109 1 [(2,4), (13,1), (42221,1), (2324830925653518047710925161,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP42221, certP2324830925653518047710925161]
  · decide +kernel
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP409 : Nat.Prime 409 := by norm_num
private theorem certP1202881 : Nat.Prime 1202881 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 2, 2, 3, 5, 7, 179]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP179]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1103 : Nat.Prime 1103 := by norm_num
private theorem certP29153 : Nat.Prime 29153 := by norm_num
private theorem certP911 : Nat.Prime 911 := by norm_num
private theorem certP255517 : Nat.Prime 255517 := by norm_num
private theorem certP455775382547 : Nat.Prime 455775382547 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 89, 911, 255517]
  · decide
  · simp [certP2, certP11, certP89, certP911, certP255517]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11850159946223 : Nat.Prime 11850159946223 := by
  apply prime_of_lucas_residues _ 5 [2, 13, 455775382547]
  · decide
  · simp [certP2, certP13, certP455775382547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP140226726541929507358577 : Nat.Prime 140226726541929507358577 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 23, 1103, 29153, 11850159946223]
  · decide
  · simp [certP2, certP23, certP1103, certP29153, certP11850159946223]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2219 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2219*q^2) := by
  apply repeatCertificate 2219 1 2219 482254 1896 2219 1 [(2,4), (5,1), (229,1), (409,1), (1202881,1), (140226726541929507358577,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP229, certP409, certP1202881, certP140226726541929507358577]
  · decide +kernel
private theorem certP1721 : Nat.Prime 1721 := by norm_num
private theorem certP1231 : Nat.Prime 1231 := by norm_num
private theorem certP28433 : Nat.Prime 28433 := by norm_num
private theorem certP684666641 : Nat.Prime 684666641 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 5, 7, 43, 28433]
  · decide
  · simp [certP2, certP5, certP7, certP43, certP28433]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP821 : Nat.Prime 821 := by norm_num
private theorem certP3943 : Nat.Prime 3943 := by norm_num
private theorem certP37570978019 : Nat.Prime 37570978019 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 821, 829, 3943]
  · decide
  · simp [certP2, certP7, certP821, certP829, certP3943]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7979767951207307851095949 : Nat.Prime 7979767951207307851095949 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 7, 1231, 684666641, 37570978019]
  · decide
  · simp [certP2, certP3, certP7, certP1231, certP684666641, certP37570978019]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2220 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2220*q^2) := by
  apply repeatCertificate 2220 2 1110 241127 576 23016960 9 [(29,1), (1721,1), (7979767951207307851095949,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP29, certP1721, certP7979767951207307851095949]
  · decide +kernel
private theorem certP617293 : Nat.Prime 617293 := by norm_num
private theorem certP13242529 : Nat.Prime 13242529 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 13, 131]
  · decide
  · simp [certP2, certP3, certP13, certP131]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP439 : Nat.Prime 439 := by norm_num
private theorem certP15749 : Nat.Prime 15749 := by norm_num
private theorem certP17609 : Nat.Prime 17609 := by norm_num
private theorem certP34593021373 : Nat.Prime 34593021373 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 7, 7, 13, 257, 17609]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP257, certP17609]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP138372085493 : Nat.Prime 138372085493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 34593021373]
  · decide
  · simp [certP2, certP34593021373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3826713787097775293 : Nat.Prime 3826713787097775293 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 439, 15749, 138372085493]
  · decide
  · simp [certP2, certP439, certP15749, certP138372085493]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2221 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2221*q^2) := by
  apply repeatCertificate 2221 1 2221 482254 2220 2221 1 [(2,4), (13,1), (317,1), (617293,1), (13242529,1), (3826713787097775293,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP317, certP617293, certP13242529, certP3826713787097775293]
  · decide +kernel
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP1097 : Nat.Prime 1097 := by norm_num
private theorem certP197713 : Nat.Prime 197713 := by norm_num
private theorem certP95009 : Nat.Prime 95009 := by norm_num
private theorem certP227451547 : Nat.Prime 227451547 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 7, 19, 95009]
  · decide
  · simp [certP2, certP3, certP7, certP19, certP95009]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP909806189 : Nat.Prime 909806189 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 227451547]
  · decide
  · simp [certP2, certP227451547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP36746477 : Nat.Prime 36746477 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 37, 71, 269]
  · decide
  · simp [certP2, certP13, certP37, certP71, certP269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP170062695557 : Nat.Prime 170062695557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 89, 36746477]
  · decide
  · simp [certP2, certP13, certP89, certP36746477]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2222 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2222*q^2) := by
  apply repeatCertificate 2222 2 1111 241127 1000 1111 1 [(2,4), (89,1), (353,1), (1097,1), (197713,1), (909806189,1), (170062695557,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP89, certP353, certP1097, certP197713, certP909806189, certP170062695557]
  · decide +kernel
private theorem certP2777 : Nat.Prime 2777 := by norm_num
private theorem certP991 : Nat.Prime 991 := by norm_num
private theorem certP7829 : Nat.Prime 7829 := by norm_num
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP953 : Nat.Prime 953 := by norm_num
private theorem certP185299 : Nat.Prime 185299 := by norm_num
private theorem certP492770715304561 : Nat.Prime 492770715304561 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 5, 7, 11, 151, 953, 185299]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP11, certP151, certP953, certP185299]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP512306228908276675114787 : Nat.Prime 512306228908276675114787 := by
  apply prime_of_lucas_residues _ 2 [2, 67, 991, 7829, 492770715304561]
  · decide
  · simp [certP2, certP67, certP991, certP7829, certP492770715304561]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1577903185037492159353543961 : Nat.Prime 1577903185037492159353543961 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 7, 11, 512306228908276675114787]
  · decide
  · simp [certP2, certP5, certP7, certP11, certP512306228908276675114787]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2223 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2223*q^2) := by
  apply repeatCertificate 2223 1 2223 482254 1296 14585103 5 [(2,4), (2777,1), (1577903185037492159353543961,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2777, certP1577903185037492159353543961]
  · decide +kernel
private theorem certP1973 : Nat.Prime 1973 := by norm_num
private theorem certP111497 : Nat.Prime 111497 := by norm_num
private theorem certP207329 : Nat.Prime 207329 := by norm_num
private theorem certP1987 : Nat.Prime 1987 := by norm_num
private theorem certP39503 : Nat.Prime 39503 := by norm_num
private theorem certP156984923 : Nat.Prime 156984923 := by
  apply prime_of_lucas_residues _ 2 [2, 1987, 39503]
  · decide
  · simp [certP2, certP1987, certP39503]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP144836495597968151 : Nat.Prime 144836495597968151 := by
  apply prime_of_lucas_residues _ 23 [2, 5, 5, 89, 207329, 156984923]
  · decide
  · simp [certP2, certP5, certP89, certP207329, certP156984923]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP70680209851808457689 : Nat.Prime 70680209851808457689 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 61, 144836495597968151]
  · decide
  · simp [certP2, certP61, certP144836495597968151]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2224 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2224*q^2) := by
  apply repeatCertificate 2224 2 1112 241127 1104 291504128 7 [(5,1), (1973,1), (111497,1), (70680209851808457689,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP1973, certP111497, certP70680209851808457689]
  · decide +kernel
private theorem certP108883 : Nat.Prime 108883 := by norm_num
private theorem certP4363 : Nat.Prime 4363 := by norm_num
private theorem certP30497 : Nat.Prime 30497 := by norm_num
private theorem certP1524851 : Nat.Prime 1524851 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 5, 30497]
  · decide
  · simp [certP2, certP5, certP30497]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13305849827 : Nat.Prime 13305849827 := by
  apply prime_of_lucas_residues _ 2 [2, 4363, 1524851]
  · decide
  · simp [certP2, certP4363, certP1524851]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP840053 : Nat.Prime 840053 := by norm_num
private theorem certP36962333 : Nat.Prime 36962333 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 840053]
  · decide
  · simp [certP2, certP11, certP840053]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2291664647 : Nat.Prime 2291664647 := by
  apply prime_of_lucas_residues _ 5 [2, 31, 36962333]
  · decide
  · simp [certP2, certP31, certP36962333]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7209576979463 : Nat.Prime 7209576979463 := by
  apply prime_of_lucas_residues _ 5 [2, 11, 11, 13, 2291664647]
  · decide
  · simp [certP2, certP11, certP13, certP2291664647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP101944147117726789642645975130081 : Nat.Prime 101944147117726789642645975130081 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 61, 108883, 13305849827, 7209576979463]
  · decide
  · simp [certP2, certP5, certP61, certP108883, certP13305849827, certP7209576979463]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2225 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2225*q^2) := by
  apply repeatCertificate 2225 1 2225 482254 1760 1390625 3 [(2,4), (101944147117726789642645975130081,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP101944147117726789642645975130081]
  · decide +kernel
private theorem certP1913 : Nat.Prime 1913 := by norm_num
private theorem certP231557173 : Nat.Prime 231557173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 11, 131, 1913]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP131, certP1913]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP39607 : Nat.Prime 39607 := by norm_num
private theorem certP2741 : Nat.Prime 2741 := by norm_num
private theorem certP613 : Nat.Prime 613 := by norm_num
private theorem certP2387023 : Nat.Prime 2387023 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 11, 59, 613]
  · decide
  · simp [certP2, certP3, certP11, certP59, certP613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP868876373 : Nat.Prime 868876373 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 13, 2387023]
  · decide
  · simp [certP2, certP7, certP13, certP2387023]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP442975765741099 : Nat.Prime 442975765741099 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 31, 2741, 868876373]
  · decide
  · simp [certP2, certP3, certP31, certP2741, certP868876373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP70179764614830832373 : Nat.Prime 70179764614830832373 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 39607, 442975765741099]
  · decide
  · simp [certP2, certP39607, certP442975765741099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2226 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2226*q^2) := by
  apply repeatCertificate 2226 2 1113 241127 624 90153 5 [(2,4), (5,2), (17,1), (231557173,1), (70179764614830832373,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP17, certP231557173, certP70179764614830832373]
  · decide +kernel
private theorem certP65581 : Nat.Prime 65581 := by norm_num
private theorem certP136393 : Nat.Prime 136393 := by norm_num
private theorem certP2011 : Nat.Prime 2011 := by norm_num
private theorem certP14623993 : Nat.Prime 14623993 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 101, 2011]
  · decide
  · simp [certP2, certP3, certP101, certP2011]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP258337 : Nat.Prime 258337 := by norm_num
private theorem certP488641 : Nat.Prime 488641 := by norm_num
private theorem certP2931847 : Nat.Prime 2931847 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 488641]
  · decide
  · simp [certP2, certP3, certP488641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27721006838867401 : Nat.Prime 27721006838867401 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 5, 61, 258337, 2931847]
  · decide
  · simp [certP2, certP3, certP5, certP61, certP258337, certP2931847]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2227 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2227*q^2) := by
  apply repeatCertificate 2227 1 2227 482254 2080 2227 1 [(2,4), (29,1), (65581,1), (136393,1), (14623993,1), (27721006838867401,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP65581, certP136393, certP14623993, certP27721006838867401]
  · decide +kernel
private theorem certP4007 : Nat.Prime 4007 := by norm_num
private theorem certP3251 : Nat.Prime 3251 := by norm_num
private theorem certP155821 : Nat.Prime 155821 := by norm_num
private theorem certP68611 : Nat.Prime 68611 := by norm_num
private theorem certP513169662289 : Nat.Prime 513169662289 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 2, 3, 155821, 68611]
  · decide
  · simp [certP2, certP3, certP155821, certP68611]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13443278821994201263 : Nat.Prime 13443278821994201263 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 17, 79, 3251, 513169662289]
  · decide
  · simp [certP2, certP3, certP17, certP79, certP3251, certP513169662289]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27227077724835435435203161769 : Nat.Prime 27227077724835435435203161769 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 23, 41, 67, 4007, 13443278821994201263]
  · decide
  · simp [certP2, certP23, certP41, certP67, certP4007, certP13443278821994201263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2228 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2228*q^2) := by
  apply repeatCertificate 2228 2 1114 241127 1112 285184 9 [(13,1), (229,1), (27227077724835435435203161769,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP229, certP27227077724835435435203161769]
  · decide +kernel
private theorem certP8969 : Nat.Prime 8969 := by norm_num
private theorem certP1076281 : Nat.Prime 1076281 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 5, 8969]
  · decide
  · simp [certP2, certP3, certP5, certP8969]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP467 : Nat.Prime 467 := by norm_num
private theorem certP6977 : Nat.Prime 6977 := by norm_num
private theorem certP4535496529 : Nat.Prime 4535496529 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 29, 467, 6977]
  · decide
  · simp [certP2, certP3, certP29, certP467, certP6977]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP144973 : Nat.Prime 144973 := by norm_num
private theorem certP447509 : Nat.Prime 447509 := by norm_num
private theorem certP7464874264489887338774178149 : Nat.Prime 7464874264489887338774178149 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 29, 157, 199, 4535496529, 144973, 447509]
  · decide
  · simp [certP2, certP7, certP29, certP157, certP199, certP4535496529, certP144973, certP447509]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2229 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2229*q^2) := by
  apply repeatCertificate 2229 1 2229 482254 1484 2229 1 [(2,4), (5,1), (1076281,1), (7464874264489887338774178149,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP1076281, certP7464874264489887338774178149]
  · decide +kernel
private theorem certP4013 : Nat.Prime 4013 := by norm_num
private theorem certP51853 : Nat.Prime 51853 := by norm_num
private theorem certP7561 : Nat.Prime 7561 := by norm_num
private theorem certP1587900733 : Nat.Prime 1587900733 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 37, 43, 7561]
  · decide
  · simp [certP2, certP3, certP11, certP37, certP43, certP7561]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3489883 : Nat.Prime 3489883 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 11, 11, 11, 19, 23]
  · decide
  · simp [certP2, certP3, certP11, certP19, certP23]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP312204933181 : Nat.Prime 312204933181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 7, 71, 3489883]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP71, certP3489883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29971673585377 : Nat.Prime 29971673585377 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 312204933181]
  · decide
  · simp [certP2, certP3, certP312204933181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4188099736080205121558009 : Nat.Prime 4188099736080205121558009 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 1587900733, 29971673585377]
  · decide
  · simp [certP2, certP11, certP1587900733, certP29971673585377]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2230 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2230*q^2) := by
  apply repeatCertificate 2230 2 1115 241127 888 1115 1 [(2,4), (4013,1), (51853,1), (4188099736080205121558009,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP4013, certP51853, certP4188099736080205121558009]
  · decide +kernel
private theorem certP287437 : Nat.Prime 287437 := by norm_num
private theorem certP5107 : Nat.Prime 5107 := by norm_num
private theorem certP1307393 : Nat.Prime 1307393 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 5107]
  · decide
  · simp [certP2, certP5107]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7723 : Nat.Prime 7723 := by norm_num
private theorem certP7305959 : Nat.Prime 7305959 := by
  apply prime_of_lucas_residues _ 13 [2, 11, 43, 7723]
  · decide
  · simp [certP2, certP11, certP43, certP7723]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP124633 : Nat.Prime 124633 := by norm_num
private theorem certP1390156483 : Nat.Prime 1390156483 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 11, 13, 13, 124633]
  · decide
  · simp [certP2, certP3, certP11, certP13, certP124633]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5560625933 : Nat.Prime 5560625933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1390156483]
  · decide
  · simp [certP2, certP1390156483]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP106227524885495564769143 : Nat.Prime 106227524885495564769143 := by
  apply prime_of_lucas_residues _ 5 [2, 1307393, 7305959, 5560625933]
  · decide
  · simp [certP2, certP1307393, certP7305959, certP5560625933]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP207262898626636736559920886260909 : Nat.Prime 207262898626636736559920886260909 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1697, 287437, 106227524885495564769143]
  · decide
  · simp [certP2, certP1697, certP287437, certP106227524885495564769143]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2231 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2231*q^2) := by
  apply repeatCertificate 2231 1 2231 482254 2112 2231 1 [(2,4), (13,1), (41,1), (207262898626636736559920886260909,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP41, certP207262898626636736559920886260909]
  · decide +kernel
private theorem certP397 : Nat.Prime 397 := by norm_num
private theorem certP7309 : Nat.Prime 7309 := by norm_num
private theorem certP674759 : Nat.Prime 674759 := by norm_num
private theorem certP178136377 : Nat.Prime 178136377 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 11, 674759]
  · decide
  · simp [certP2, certP3, certP11, certP674759]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP568193 : Nat.Prime 568193 := by norm_num
private theorem certP134093549 : Nat.Prime 134093549 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 59, 568193]
  · decide
  · simp [certP2, certP59, certP568193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP756287616361 : Nat.Prime 756287616361 := by
  apply prime_of_lucas_residues _ 22 [2, 2, 2, 3, 5, 47, 134093549]
  · decide
  · simp [certP2, certP3, certP5, certP47, certP134093549]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2232 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2232*q^2) := by
  apply repeatCertificate 2232 2 1116 241127 720 29991223296 7 [(397,1), (7309,1), (178136377,1), (756287616361,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP397, certP7309, certP178136377, certP756287616361]
  · decide +kernel
private theorem certP1229 : Nat.Prime 1229 := by norm_num
private theorem certP2029 : Nat.Prime 2029 := by norm_num
private theorem certP12941 : Nat.Prime 12941 := by norm_num
private theorem certP53927 : Nat.Prime 53927 := by norm_num
private theorem certP311 : Nat.Prime 311 := by norm_num
private theorem certP6825829 : Nat.Prime 6825829 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 31, 59, 311]
  · decide
  · simp [certP2, certP3, certP31, certP59, certP311]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP329598621239559363577 : Nat.Prime 329598621239559363577 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 31, 31, 12941, 53927, 6825829]
  · decide
  · simp [certP2, certP3, certP31, certP12941, certP53927, certP6825829]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2233 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2233*q^2) := by
  apply repeatCertificate 2233 1 2233 482254 1680 5361433 5 [(2,4), (1229,1), (2029,1), (28433,1), (329598621239559363577,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1229, certP2029, certP28433, certP329598621239559363577]
  · decide +kernel
private theorem certP203417 : Nat.Prime 203417 := by norm_num
private theorem certP823 : Nat.Prime 823 := by norm_num
private theorem certP1601 : Nat.Prime 1601 := by norm_num
private theorem certP478943 : Nat.Prime 478943 := by norm_num
private theorem certP37863978749341 : Nat.Prime 37863978749341 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 823, 1601, 478943]
  · decide
  · simp [certP2, certP3, certP5, certP823, certP1601, certP478943]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP203245045759140976022437 : Nat.Prime 203245045759140976022437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 733, 203417, 37863978749341]
  · decide
  · simp [certP2, certP3, certP733, certP203417, certP37863978749341]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP485498757626507378499932069633 : Nat.Prime 485498757626507378499932069633 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 7, 31, 43, 203245045759140976022437]
  · decide
  · simp [certP2, certP7, certP31, certP43, certP203245045759140976022437]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2234 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2234*q^2) := by
  apply repeatCertificate 2234 2 1117 241127 1116 1117 1 [(2,4), (5,1), (541,1), (485498757626507378499932069633,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP541, certP485498757626507378499932069633]
  · decide +kernel
private theorem certP24373 : Nat.Prime 24373 := by norm_num
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP1471583 : Nat.Prime 1471583 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 257, 409]
  · decide
  · simp [certP2, certP7, certP257, certP409]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2943167 : Nat.Prime 2943167 := by
  apply prime_of_lucas_residues _ 5 [2, 1471583]
  · decide
  · simp [certP2, certP1471583]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP110321 : Nat.Prime 110321 := by norm_num
private theorem certP105619 : Nat.Prime 105619 := by norm_num
private theorem certP1088086939 : Nat.Prime 1088086939 := by
  apply prime_of_lucas_residues _ 10 [2, 3, 17, 101, 105619]
  · decide
  · simp [certP2, certP3, certP17, certP101, certP105619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4256668392094043287446034393 : Nat.Prime 4256668392094043287446034393 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 13, 23, 23, 73, 2943167, 110321, 1088086939]
  · decide
  · simp [certP2, certP3, certP13, certP23, certP73, certP2943167, certP110321, certP1088086939]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2235 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2235*q^2) := by
  apply repeatCertificate 2235 1 2235 482254 1184 2235 1 [(2,4), (229,1), (24373,1), (4256668392094043287446034393,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP229, certP24373, certP4256668392094043287446034393]
  · decide +kernel
private theorem certP2963 : Nat.Prime 2963 := by norm_num
private theorem certP40787 : Nat.Prime 40787 := by norm_num
private theorem certP503710640009 : Nat.Prime 503710640009 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 521, 2963, 40787]
  · decide
  · simp [certP2, certP521, certP2963, certP40787]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2063 : Nat.Prime 2063 := by norm_num
private theorem certP36721 : Nat.Prime 36721 := by norm_num
private theorem certP35977 : Nat.Prime 35977 := by norm_num
private theorem certP184705919 : Nat.Prime 184705919 := by
  apply prime_of_lucas_residues _ 13 [2, 17, 151, 35977]
  · decide
  · simp [certP2, certP17, certP151, certP35977]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP223879600391179793 : Nat.Prime 223879600391179793 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2063, 36721, 184705919]
  · decide
  · simp [certP2, certP2063, certP36721, certP184705919]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2236 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2236*q^2) := by
  apply repeatCertificate 2236 2 1118 241127 1008 286208 9 [(601,1), (503710640009,1), (223879600391179793,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP601, certP503710640009, certP223879600391179793]
  · decide +kernel
private theorem certP2081 : Nat.Prime 2081 := by norm_num
private theorem certP4201 : Nat.Prime 4201 := by norm_num
private theorem certP28057 : Nat.Prime 28057 := by norm_num
private theorem certP673 : Nat.Prime 673 := by norm_num
private theorem certP1025653 : Nat.Prime 1025653 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 127, 673]
  · decide
  · simp [certP2, certP3, certP127, certP673]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1787 : Nat.Prime 1787 := by norm_num
private theorem certP44753 : Nat.Prime 44753 := by norm_num
private theorem certP36947808283 : Nat.Prime 36947808283 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 11, 1787, 44753]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP1787, certP44753]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21281937571009 : Nat.Prime 21281937571009 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 3, 3, 36947808283]
  · decide
  · simp [certP2, certP3, certP36947808283]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP527366413009603021 : Nat.Prime 527366413009603021 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 7, 59, 21281937571009]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP59, certP21281937571009]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2237 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2237*q^2) := by
  apply repeatCertificate 2237 1 2237 482254 2236 2237 1 [(2,4), (2081,1), (4201,1), (28057,1), (1025653,1), (527366413009603021,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2081, certP4201, certP28057, certP1025653, certP527366413009603021]
  · decide +kernel
private theorem certP1543 : Nat.Prime 1543 := by norm_num
private theorem certP12809987 : Nat.Prime 12809987 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 593, 1543]
  · decide
  · simp [certP2, certP7, certP593, certP1543]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8454591421 : Nat.Prime 8454591421 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 11, 12809987]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP12809987]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24571 : Nat.Prime 24571 := by norm_num
private theorem certP99497 : Nat.Prime 99497 := by norm_num
private theorem certP2596187589273077 : Nat.Prime 2596187589273077 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 19, 89, 157, 24571, 99497]
  · decide
  · simp [certP2, certP19, certP89, certP157, certP24571, certP99497]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2238 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2238*q^2) := by
  apply repeatCertificate 2238 2 1119 241127 744 90639 5 [(2,4), (349,1), (1109,1), (8454591421,1), (2596187589273077,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP349, certP1109, certP8454591421, certP2596187589273077]
  · decide +kernel
private theorem certP1129477 : Nat.Prime 1129477 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 61, 1543]
  · decide
  · simp [certP2, certP3, certP61, certP1543]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1110773 : Nat.Prime 1110773 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 41, 521]
  · decide
  · simp [certP2, certP13, certP41, certP521]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP22501 : Nat.Prime 22501 := by norm_num
private theorem certP1980089 : Nat.Prime 1980089 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 22501]
  · decide
  · simp [certP2, certP11, certP22501]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3540399133 : Nat.Prime 3540399133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 149, 1980089]
  · decide
  · simp [certP2, certP3, certP149, certP1980089]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21529 : Nat.Prime 21529 := by norm_num
private theorem certP800213 : Nat.Prime 800213 := by norm_num
private theorem certP21225646641077495078269 : Nat.Prime 21225646641077495078269 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 29, 3540399133, 21529, 800213]
  · decide
  · simp [certP2, certP3, certP29, certP3540399133, certP21529, certP800213]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2239 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2239*q^2) := by
  apply repeatCertificate 2239 1 2239 482254 2238 2239 1 [(2,4), (5,1), (1129477,1), (1110773,1), (21225646641077495078269,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP1129477, certP1110773, certP21225646641077495078269]
  · decide +kernel
private theorem certP218987 : Nat.Prime 218987 := by norm_num
private theorem certP123508669 : Nat.Prime 123508669 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 47, 218987]
  · decide
  · simp [certP2, certP3, certP47, certP218987]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9719 : Nat.Prime 9719 := by norm_num
private theorem certP1302347 : Nat.Prime 1302347 := by
  apply prime_of_lucas_residues _ 2 [2, 67, 9719]
  · decide
  · simp [certP2, certP67, certP9719]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP244971470701 : Nat.Prime 244971470701 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 5, 11, 19, 1302347]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP19, certP1302347]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP188138089498369 : Nat.Prime 188138089498369 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 244971470701]
  · decide
  · simp [certP2, certP3, certP244971470701]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2240 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2240*q^2) := by
  apply repeatCertificate 2240 2 1120 241127 768 18790481920 6 [(17,1), (1733,1), (123508669,1), (188138089498369,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP1733, certP123508669, certP188138089498369]
  · decide +kernel
theorem range2177_2240 (s : ℕ) (lo : 2177 ≤ s) (hi : s ≤ 2240) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row2177
  · exact row2178
  · exact row2179
  · exact row2180
  · exact row2181
  · exact row2182
  · exact row2183
  · exact row2184
  · exact row2185
  · exact row2186
  · exact row2187
  · exact row2188
  · exact row2189
  · exact row2190
  · exact row2191
  · exact row2192
  · exact row2193
  · exact row2194
  · exact row2195
  · exact row2196
  · exact row2197
  · exact row2198
  · exact row2199
  · exact row2200
  · exact row2201
  · exact row2202
  · exact row2203
  · exact row2204
  · exact row2205
  · exact row2206
  · exact row2207
  · exact row2208
  · exact row2209
  · exact row2210
  · exact row2211
  · exact row2212
  · exact row2213
  · exact row2214
  · exact row2215
  · exact row2216
  · exact row2217
  · exact row2218
  · exact row2219
  · exact row2220
  · exact row2221
  · exact row2222
  · exact row2223
  · exact row2224
  · exact row2225
  · exact row2226
  · exact row2227
  · exact row2228
  · exact row2229
  · exact row2230
  · exact row2231
  · exact row2232
  · exact row2233
  · exact row2234
  · exact row2235
  · exact row2236
  · exact row2237
  · exact row2238
  · exact row2239
  · exact row2240
end TotientCounterexample.RepeatedRange_2177_2240
#print axioms TotientCounterexample.RepeatedRange_2177_2240.range2177_2240
