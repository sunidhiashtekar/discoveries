import Repeated
namespace TotientCounterexample.RepeatedRange_1281_1344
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
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP809 : Nat.Prime 809 := by norm_num
private theorem certP349 : Nat.Prime 349 := by norm_num
private theorem certP2017 : Nat.Prime 2017 := by norm_num
private theorem certP2815733 : Nat.Prime 2815733 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 349, 2017]
  · decide
  · simp [certP2, certP349, certP2017]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP863 : Nat.Prime 863 := by norm_num
private theorem certP4297 : Nat.Prime 4297 := by norm_num
private theorem certP994657 : Nat.Prime 994657 := by norm_num
private theorem certP51638964920578001 : Nat.Prime 51638964920578001 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 5, 5, 7, 863, 4297, 994657]
  · decide
  · simp [certP2, certP5, certP7, certP863, certP4297, certP994657]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP25408046288596070138441903353 : Nat.Prime 25408046288596070138441903353 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 809, 2815733, 51638964920578001]
  · decide
  · simp [certP2, certP3, certP809, certP2815733, certP51638964920578001]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1281 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1281*q^2) := by
  apply repeatCertificate 1281 1 1281 482254 720 103761 5 [(2,4), (13,1), (109,1), (25408046288596070138441903353,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP109, certP25408046288596070138441903353]
  · decide +kernel
private theorem certP84697 : Nat.Prime 84697 := by norm_num
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP178693 : Nat.Prime 178693 := by norm_num
private theorem certP8219879 : Nat.Prime 8219879 := by
  apply prime_of_lucas_residues _ 13 [2, 23, 178693]
  · decide
  · simp [certP2, certP23, certP178693]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP58480723699693 : Nat.Prime 58480723699693 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 7, 84697, 8219879]
  · decide
  · simp [certP2, certP3, certP7, certP84697, certP8219879]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP953 : Nat.Prime 953 := by norm_num
private theorem certP251 : Nat.Prime 251 := by norm_num
private theorem certP8737 : Nat.Prime 8737 := by norm_num
private theorem certP701755841 : Nat.Prime 701755841 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 5, 251, 8737]
  · decide
  · simp [certP2, certP5, certP251, certP8737]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16050559595353 : Nat.Prime 16050559595353 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 953, 701755841]
  · decide
  · simp [certP2, certP3, certP953, certP701755841]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP187085322643434569 : Nat.Prime 187085322643434569 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 31, 47, 16050559595353]
  · decide
  · simp [certP2, certP31, certP47, certP16050559595353]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1282 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1282*q^2) := by
  apply repeatCertificate 1282 2 641 241127 640 641 1 [(2,4), (13,1), (58480723699693,1), (187085322643434569,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP58480723699693, certP187085322643434569]
  · decide +kernel
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP20441 : Nat.Prime 20441 := by norm_num
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP7789 : Nat.Prime 7789 := by norm_num
private theorem certP23561 : Nat.Prime 23561 := by norm_num
private theorem certP51199 : Nat.Prime 51199 := by norm_num
private theorem certP397 : Nat.Prime 397 := by norm_num
private theorem certP346963 : Nat.Prime 346963 := by norm_num
private theorem certP5509772441 : Nat.Prime 5509772441 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 397, 346963]
  · decide
  · simp [certP2, certP5, certP397, certP346963]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5111059107448353290616537209 : Nat.Prime 5111059107448353290616537209 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 41, 43, 7789, 23561, 51199, 5509772441]
  · decide
  · simp [certP2, certP7, certP41, certP43, certP7789, certP23561, certP51199, certP5509772441]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1283 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1283*q^2) := by
  apply repeatCertificate 1283 1 1283 482254 1282 1283 1 [(2,4), (137,1), (20441,1), (5111059107448353290616537209,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP137, certP20441, certP5111059107448353290616537209]
  · decide +kernel
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP79901 : Nat.Prime 79901 := by norm_num
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP1439 : Nat.Prime 1439 := by norm_num
private theorem certP37907 : Nat.Prime 37907 := by norm_num
private theorem certP83137 : Nat.Prime 83137 := by norm_num
private theorem certP6971 : Nat.Prime 6971 := by norm_num
private theorem certP6483031 : Nat.Prime 6483031 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 31, 6971]
  · decide
  · simp [certP2, certP3, certP5, certP31, certP6971]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP62563967252259452211569 : Nat.Prime 62563967252259452211569 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 19, 1439, 37907, 83137, 6483031]
  · decide
  · simp [certP2, certP7, certP19, certP1439, certP37907, certP83137, certP6483031]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1284 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1284*q^2) := by
  apply repeatCertificate 1284 2 642 241127 424 164352 9 [(5,2), (37,1), (79901,1), (62563967252259452211569,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP37, certP79901, certP62563967252259452211569]
  · decide +kernel
private theorem certP761 : Nat.Prime 761 := by norm_num
private theorem certP1109 : Nat.Prime 1109 := by norm_num
private theorem certP1069 : Nat.Prime 1069 := by norm_num
private theorem certP21187 : Nat.Prime 21187 := by norm_num
private theorem certP2923807 : Nat.Prime 2923807 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 23, 21187]
  · decide
  · simp [certP2, certP3, certP23, certP21187]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP959008697 : Nat.Prime 959008697 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 41, 2923807]
  · decide
  · simp [certP2, certP41, certP2923807]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP722369 : Nat.Prime 722369 := by norm_num
private theorem certP163 : Nat.Prime 163 := by norm_num
private theorem certP6563 : Nat.Prime 6563 := by norm_num
private theorem certP2139539 : Nat.Prime 2139539 := by
  apply prime_of_lucas_residues _ 2 [2, 163, 6563]
  · decide
  · simp [certP2, certP163, certP6563]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP41195796716178382508902439 : Nat.Prime 41195796716178382508902439 := by
  apply prime_of_lucas_residues _ 11 [2, 13, 1069, 959008697, 722369, 2139539]
  · decide
  · simp [certP2, certP13, certP1069, certP959008697, certP722369, certP2139539]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP82391593432356765017804879 : Nat.Prime 82391593432356765017804879 := by
  apply prime_of_lucas_residues _ 7 [2, 41195796716178382508902439]
  · decide
  · simp [certP2, certP41195796716178382508902439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP659132747458854120142439033 : Nat.Prime 659132747458854120142439033 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 82391593432356765017804879]
  · decide
  · simp [certP2, certP82391593432356765017804879]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1285 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1285*q^2) := by
  apply repeatCertificate 1285 1 1285 482254 1024 1285 1 [(2,4), (13,1), (761,1), (1109,1), (659132747458854120142439033,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP761, certP1109, certP659132747458854120142439033]
  · decide +kernel
private theorem certP281 : Nat.Prime 281 := by norm_num
private theorem certP1189193 : Nat.Prime 1189193 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 23, 23, 281]
  · decide
  · simp [certP2, certP23, certP281]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP619 : Nat.Prime 619 := by norm_num
private theorem certP19278137 : Nat.Prime 19278137 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 229, 619]
  · decide
  · simp [certP2, certP17, certP229, certP619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP6257 : Nat.Prime 6257 := by norm_num
private theorem certP65247997 : Nat.Prime 65247997 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 11, 79, 6257]
  · decide
  · simp [certP2, certP3, certP11, certP79, certP6257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP8023169449 : Nat.Prime 8023169449 := by
  apply prime_of_lucas_residues _ 23 [2, 2, 2, 3, 3, 3, 7, 7, 17, 17, 43, 61]
  · decide
  · simp [certP2, certP3, certP7, certP17, certP43, certP61]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6281948833666123837 : Nat.Prime 6281948833666123837 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 65247997, 8023169449]
  · decide
  · simp [certP2, certP3, certP65247997, certP8023169449]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1286 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1286*q^2) := by
  apply repeatCertificate 1286 2 643 241127 642 643 1 [(2,4), (1189193,1), (19278137,1), (6281948833666123837,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1189193, certP19278137, certP6281948833666123837]
  · decide +kernel
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP65839 : Nat.Prime 65839 := by norm_num
private theorem certP34367959 : Nat.Prime 34367959 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 29, 65839]
  · decide
  · simp [certP2, certP3, certP29, certP65839]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5879 : Nat.Prime 5879 := by norm_num
private theorem certP4673 : Nat.Prime 4673 := by norm_num
private theorem certP1949 : Nat.Prime 1949 := by norm_num
private theorem certP1114829 : Nat.Prime 1114829 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 13, 1949]
  · decide
  · simp [certP2, certP11, certP13, certP1949]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP52095959171 : Nat.Prime 52095959171 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 4673, 1114829]
  · decide
  · simp [certP2, certP5, certP4673, certP1114829]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1225088575865237 : Nat.Prime 1225088575865237 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5879, 52095959171]
  · decide
  · simp [certP2, certP5879, certP52095959171]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP705651019698376513 : Nat.Prime 705651019698376513 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 3, 3, 1225088575865237]
  · decide
  · simp [certP2, certP3, certP1225088575865237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP448172992589820892831611950161 : Nat.Prime 448172992589820892831611950161 := by
  apply prime_of_lucas_residues _ 41 [2, 2, 2, 2, 3, 5, 7, 11, 34367959, 705651019698376513]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP11, certP34367959, certP705651019698376513]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1287 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1287*q^2) := by
  apply repeatCertificate 1287 1 1287 482254 720 8444007 5 [(2,4), (448172992589820892831611950161,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP448172992589820892831611950161]
  · decide +kernel
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP457 : Nat.Prime 457 := by norm_num
private theorem certP2072953 : Nat.Prime 2072953 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 3, 7, 457]
  · decide
  · simp [certP2, certP3, certP7, certP457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8291813 : Nat.Prime 8291813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2072953]
  · decide
  · simp [certP2, certP2072953]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP199 : Nat.Prime 199 := by norm_num
private theorem certP45719057 : Nat.Prime 45719057 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 83, 173, 199]
  · decide
  · simp [certP2, certP83, certP173, certP199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP191 : Nat.Prime 191 := by norm_num
private theorem certP227 : Nat.Prime 227 := by norm_num
private theorem certP1129 : Nat.Prime 1129 := by norm_num
private theorem certP4013904347 : Nat.Prime 4013904347 := by
  apply prime_of_lucas_residues _ 2 [2, 41, 191, 227, 1129]
  · decide
  · simp [certP2, certP41, certP191, certP227, certP1129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP481668521641 : Nat.Prime 481668521641 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 4013904347]
  · decide
  · simp [certP2, certP3, certP5, certP4013904347]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1288 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1288*q^2) := by
  apply repeatCertificate 1288 2 644 241127 528 2637824 7 [(41,1), (53,1), (8291813,1), (45719057,1), (481668521641,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP41, certP53, certP8291813, certP45719057, certP481668521641]
  · decide +kernel
private theorem certP4933 : Nat.Prime 4933 := by norm_num
private theorem certP6869 : Nat.Prime 6869 := by norm_num
private theorem certP2251 : Nat.Prime 2251 := by norm_num
private theorem certP15802021 : Nat.Prime 15802021 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 3, 5, 13, 2251]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP2251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1232557639 : Nat.Prime 1232557639 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 13, 15802021]
  · decide
  · simp [certP2, certP3, certP13, certP15802021]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP59162766673 : Nat.Prime 59162766673 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 1232557639]
  · decide
  · simp [certP2, certP3, certP1232557639]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2477 : Nat.Prime 2477 := by norm_num
private theorem certP43331 : Nat.Prime 43331 := by norm_num
private theorem certP130337 : Nat.Prime 130337 := by norm_num
private theorem certP111913486551353 : Nat.Prime 111913486551353 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2477, 43331, 130337]
  · decide
  · simp [certP2, certP2477, certP43331, certP130337]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1289 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1289*q^2) := by
  apply repeatCertificate 1289 1 1289 482254 1288 1289 1 [(2,4), (5,1), (13,1), (4933,1), (6869,1), (59162766673,1), (111913486551353,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP4933, certP6869, certP59162766673, certP111913486551353]
  · decide +kernel
private theorem certP106993 : Nat.Prime 106993 := by norm_num
private theorem certP1459 : Nat.Prime 1459 := by norm_num
private theorem certP5344439557 : Nat.Prime 5344439557 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 31, 43, 229, 1459]
  · decide
  · simp [certP2, certP3, certP31, certP43, certP229, certP1459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP85991 : Nat.Prime 85991 := by norm_num
private theorem certP2089 : Nat.Prime 2089 := by norm_num
private theorem certP2311 : Nat.Prime 2311 := by norm_num
private theorem certP19310717 : Nat.Prime 19310717 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2089, 2311]
  · decide
  · simp [certP2, certP2089, certP2311]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6642191462189 : Nat.Prime 6642191462189 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 85991, 19310717]
  · decide
  · simp [certP2, certP85991, certP19310717]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6815767832772587790772417 : Nat.Prime 6815767832772587790772417 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 3, 5344439557, 6642191462189]
  · decide
  · simp [certP2, certP3, certP5344439557, certP6642191462189]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1290 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1290*q^2) := by
  apply repeatCertificate 1290 2 645 241127 336 52245 5 [(2,4), (106993,1), (6815767832772587790772417,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP106993, certP6815767832772587790772417]
  · decide +kernel
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP541 : Nat.Prime 541 := by norm_num
private theorem certP523261 : Nat.Prime 523261 := by norm_num
private theorem certP8537 : Nat.Prime 8537 := by norm_num
private theorem certP55201 : Nat.Prime 55201 := by norm_num
private theorem certP3770007497 : Nat.Prime 3770007497 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 8537, 55201]
  · decide
  · simp [certP2, certP8537, certP55201]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP313 : Nat.Prime 313 := by norm_num
private theorem certP3319 : Nat.Prime 3319 := by norm_num
private theorem certP50093 : Nat.Prime 50093 := by norm_num
private theorem certP36244389407 : Nat.Prime 36244389407 := by
  apply prime_of_lucas_residues _ 5 [2, 109, 3319, 50093]
  · decide
  · simp [certP2, certP109, certP3319, certP50093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP136133926612693 : Nat.Prime 136133926612693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 313, 36244389407]
  · decide
  · simp [certP2, certP3, certP313, certP36244389407]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1291 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1291*q^2) := by
  apply repeatCertificate 1291 1 1291 482254 1290 1291 1 [(2,4), (101,1), (541,1), (523261,1), (3770007497,1), (136133926612693,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP101, certP541, certP523261, certP3770007497, certP136133926612693]
  · decide +kernel
private theorem certP86689 : Nat.Prime 86689 := by norm_num
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP6469 : Nat.Prime 6469 := by norm_num
private theorem certP1358491 : Nat.Prime 1358491 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 7, 6469]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP6469]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP396679373 : Nat.Prime 396679373 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 73, 1358491]
  · decide
  · simp [certP2, certP73, certP1358491]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP55871 : Nat.Prime 55871 := by norm_num
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP426137713 : Nat.Prime 426137713 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 7, 7, 7, 11, 13, 181]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP13, certP181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7428326930863177 : Nat.Prime 7428326930863177 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 13, 55871, 426137713]
  · decide
  · simp [certP2, certP3, certP13, certP55871, certP426137713]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1292 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1292*q^2) := by
  apply repeatCertificate 1292 2 646 241127 576 165376 9 [(29,1), (86689,1), (396679373,1), (7428326930863177,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP29, certP86689, certP396679373, certP7428326930863177]
  · decide +kernel
private theorem certP509 : Nat.Prime 509 := by norm_num
private theorem certP36037 : Nat.Prime 36037 := by norm_num
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP2713 : Nat.Prime 2713 := by norm_num
private theorem certP123696523 : Nat.Prime 123696523 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 17, 149, 2713]
  · decide
  · simp [certP2, certP3, certP17, certP149, certP2713]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2213 : Nat.Prime 2213 := by norm_num
private theorem certP751 : Nat.Prime 751 := by norm_num
private theorem certP821 : Nat.Prime 821 := by norm_num
private theorem certP2069 : Nat.Prime 2069 := by norm_num
private theorem certP5102741597 : Nat.Prime 5102741597 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 751, 821, 2069]
  · decide
  · simp [certP2, certP751, certP821, certP2069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP62446790362510331 : Nat.Prime 62446790362510331 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 7, 79, 2213, 5102741597]
  · decide
  · simp [certP2, certP5, certP7, certP79, certP2213, certP5102741597]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP247182426891277999880931617 : Nat.Prime 247182426891277999880931617 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 123696523, 62446790362510331]
  · decide
  · simp [certP2, certP123696523, certP62446790362510331]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1293 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1293*q^2) := by
  apply repeatCertificate 1293 1 1293 482254 860 1293 1 [(2,4), (509,1), (36037,1), (247182426891277999880931617,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP509, certP36037, certP247182426891277999880931617]
  · decide +kernel
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP727 : Nat.Prime 727 := by norm_num
private theorem certP3419809 : Nat.Prime 3419809 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 7, 7, 727]
  · decide
  · simp [certP2, certP3, certP7, certP727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16421 : Nat.Prime 16421 := by norm_num
private theorem certP289283 : Nat.Prime 289283 := by norm_num
private theorem certP743 : Nat.Prime 743 := by norm_num
private theorem certP504767 : Nat.Prime 504767 := by norm_num
private theorem certP48755444531 : Nat.Prime 48755444531 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 13, 743, 504767]
  · decide
  · simp [certP2, certP5, certP13, certP743, certP504767]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP56416485041045093 : Nat.Prime 56416485041045093 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 289283, 48755444531]
  · decide
  · simp [certP2, certP289283, certP48755444531]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37056604034360058886121 : Nat.Prime 37056604034360058886121 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 5, 16421, 56416485041045093]
  · decide
  · simp [certP2, certP5, certP16421, certP56416485041045093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1294 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1294*q^2) := by
  apply repeatCertificate 1294 2 647 241127 646 647 1 [(2,4), (5,1), (233,1), (3419809,1), (37056604034360058886121,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP233, certP3419809, certP37056604034360058886121]
  · decide +kernel
private theorem certP92077 : Nat.Prime 92077 := by norm_num
private theorem certP599 : Nat.Prime 599 := by norm_num
private theorem certP1979 : Nat.Prime 1979 := by norm_num
private theorem certP6451541 : Nat.Prime 6451541 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 163, 1979]
  · decide
  · simp [certP2, certP5, certP163, certP1979]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP324615736957 : Nat.Prime 324615736957 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 3, 7, 599, 6451541]
  · decide
  · simp [certP2, certP3, certP7, certP599, certP6451541]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP488473 : Nat.Prime 488473 := by norm_num
private theorem certP421 : Nat.Prime 421 := by norm_num
private theorem certP9787 : Nat.Prime 9787 := by norm_num
private theorem certP288422891 : Nat.Prime 288422891 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 7, 421, 9787]
  · decide
  · simp [certP2, certP5, certP7, certP421, certP9787]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11834490766177213 : Nat.Prime 11834490766177213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 488473, 288422891]
  · decide
  · simp [certP2, certP3, certP7, certP488473, certP288422891]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1295 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1295*q^2) := by
  apply repeatCertificate 1295 1 1295 482254 864 1295 1 [(2,4), (13,1), (92077,1), (324615736957,1), (11834490766177213,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP92077, certP324615736957, certP11834490766177213]
  · decide +kernel
private theorem certP773 : Nat.Prime 773 := by norm_num
private theorem certP42592301 : Nat.Prime 42592301 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 5, 19, 29, 773]
  · decide
  · simp [certP2, certP5, certP19, certP29, certP773]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1151 : Nat.Prime 1151 := by norm_num
private theorem certP861019 : Nat.Prime 861019 := by norm_num
private theorem certP73336432307 : Nat.Prime 73336432307 := by
  apply prime_of_lucas_residues _ 2 [2, 37, 1151, 861019]
  · decide
  · simp [certP2, certP37, certP1151, certP861019]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1026710052299 : Nat.Prime 1026710052299 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 73336432307]
  · decide
  · simp [certP2, certP7, certP73336432307]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12320520627589 : Nat.Prime 12320520627589 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 1026710052299]
  · decide
  · simp [certP2, certP3, certP1026710052299]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1296 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1296*q^2) := by
  apply repeatCertificate 1296 2 648 241127 432 90275517038592 7 [(17,1), (42592301,1), (12320520627589,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP42592301, certP12320520627589]
  · decide +kernel
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP461 : Nat.Prime 461 := by norm_num
private theorem certP929 : Nat.Prime 929 := by norm_num
private theorem certP84421 : Nat.Prime 84421 := by norm_num
private theorem certP138197 : Nat.Prime 138197 := by norm_num
private theorem certP271 : Nat.Prime 271 := by norm_num
private theorem certP1366291 : Nat.Prime 1366291 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5, 17, 19, 47]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP19, certP47]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13662911 : Nat.Prime 13662911 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 1366291]
  · decide
  · simp [certP2, certP5, certP1366291]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33616689834296053 : Nat.Prime 33616689834296053 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 11, 101, 227, 271, 13662911]
  · decide
  · simp [certP2, certP3, certP11, certP101, certP227, certP271, certP13662911]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1297 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1297*q^2) := by
  apply repeatCertificate 1297 1 1297 482254 1296 1297 1 [(2,4), (89,1), (461,1), (929,1), (84421,1), (138197,1), (33616689834296053,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP89, certP461, certP929, certP84421, certP138197, certP33616689834296053]
  · decide +kernel
private theorem certP155557 : Nat.Prime 155557 := by norm_num
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP508907449 : Nat.Prime 508907449 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 3, 3, 3, 7, 151, 743]
  · decide
  · simp [certP2, certP3, certP7, certP151, certP743]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP97710230209 : Nat.Prime 97710230209 := by
  apply prime_of_lucas_residues _ 23 [2, 2, 2, 2, 2, 2, 3, 508907449]
  · decide
  · simp [certP2, certP3, certP508907449]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP390840920837 : Nat.Prime 390840920837 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 97710230209]
  · decide
  · simp [certP2, certP97710230209]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1237 : Nat.Prime 1237 := by norm_num
private theorem certP761628323 : Nat.Prime 761628323 := by
  apply prime_of_lucas_residues _ 7 [2, 7, 13, 17, 199, 1237]
  · decide
  · simp [certP2, certP7, certP13, certP17, certP199, certP1237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1994046531065929 : Nat.Prime 1994046531065929 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 3, 17, 23, 31, 761628323]
  · decide
  · simp [certP2, certP3, certP17, certP23, certP31, certP761628323]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1298 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1298*q^2) := by
  apply repeatCertificate 1298 2 649 241127 580 649 1 [(2,4), (155557,1), (390840920837,1), (1994046531065929,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP155557, certP390840920837, certP1994046531065929]
  · decide +kernel
private theorem certP373 : Nat.Prime 373 := by norm_num
private theorem certP42013 : Nat.Prime 42013 := by norm_num
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP151573 : Nat.Prime 151573 := by norm_num
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP3041 : Nat.Prime 3041 := by norm_num
private theorem certP1131253 : Nat.Prime 1131253 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 31, 3041]
  · decide
  · simp [certP2, certP3, certP31, certP3041]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6787519 : Nat.Prime 6787519 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 1131253]
  · decide
  · simp [certP2, certP3, certP1131253]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP335534214247 : Nat.Prime 335534214247 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 11, 107, 6787519]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP107, certP6787519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17750433840714246529621 : Nat.Prime 17750433840714246529621 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 7, 277, 151573, 335534214247]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP277, certP151573, certP335534214247]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1299 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1299*q^2) := by
  apply repeatCertificate 1299 1 1299 482254 864 105219 5 [(2,4), (5,1), (41,1), (373,1), (42013,1), (17750433840714246529621,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP41, certP373, certP42013, certP17750433840714246529621]
  · decide +kernel
private theorem certP613 : Nat.Prime 613 := by norm_num
private theorem certP1013 : Nat.Prime 1013 := by norm_num
private theorem certP43889 : Nat.Prime 43889 := by norm_num
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP1446001 : Nat.Prime 1446001 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 5, 5, 5, 241]
  · decide
  · simp [certP2, certP3, certP5, certP241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16073 : Nat.Prime 16073 := by norm_num
private theorem certP4275419 : Nat.Prime 4275419 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 19, 16073]
  · decide
  · simp [certP2, certP7, certP19, certP16073]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3255998588374205893 : Nat.Prime 3255998588374205893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 43889, 1446001, 4275419]
  · decide
  · simp [certP2, certP3, certP43889, certP1446001, certP4275419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP273503881423433295013 : Nat.Prime 273503881423433295013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 3255998588374205893]
  · decide
  · simp [certP2, certP3, certP7, certP3255998588374205893]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1300 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1300*q^2) := by
  apply repeatCertificate 1300 2 650 241127 480 104000000 9 [(53,1), (613,1), (1013,1), (273503881423433295013,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP53, certP613, certP1013, certP273503881423433295013]
  · decide +kernel
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP270539 : Nat.Prime 270539 := by norm_num
private theorem certP1161034350841 : Nat.Prime 1161034350841 := by
  apply prime_of_lucas_residues _ 31 [2, 2, 2, 3, 3, 5, 7, 13, 131, 270539]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP13, certP131, certP270539]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP129197 : Nat.Prime 129197 := by norm_num
private theorem certP859935233 : Nat.Prime 859935233 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 129197]
  · decide
  · simp [certP2, certP13, certP129197]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17129197402218164161 : Nat.Prime 17129197402218164161 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 3, 3, 5, 31, 47, 47, 101, 859935233]
  · decide
  · simp [certP2, certP3, certP5, certP31, certP47, certP101, certP859935233]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1301 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1301*q^2) := by
  apply repeatCertificate 1301 1 1301 482254 1300 1301 1 [(2,4), (761,1), (1161034350841,1), (17129197402218164161,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP761, certP1161034350841, certP17129197402218164161]
  · decide +kernel
private theorem certP853 : Nat.Prime 853 := by norm_num
private theorem certP309289 : Nat.Prime 309289 := by norm_num
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP419 : Nat.Prime 419 := by norm_num
private theorem certP1693 : Nat.Prime 1693 := by norm_num
private theorem certP473579 : Nat.Prime 473579 := by norm_num
private theorem certP583688011817 : Nat.Prime 583688011817 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 13, 1693, 473579]
  · decide
  · simp [certP2, certP7, certP13, certP1693, certP473579]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP232757665380113125561 : Nat.Prime 232757665380113125561 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 5, 7, 11, 103, 419, 583688011817]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP11, certP103, certP419, certP583688011817]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1302 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1302*q^2) := by
  apply repeatCertificate 1302 2 651 241127 360 52731 5 [(2,4), (13,1), (853,1), (309289,1), (232757665380113125561,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP853, certP309289, certP232757665380113125561]
  · decide +kernel
private theorem certP2437 : Nat.Prime 2437 := by norm_num
private theorem certP24001 : Nat.Prime 24001 := by norm_num
private theorem certP420305513 : Nat.Prime 420305513 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 199, 24001]
  · decide
  · simp [certP2, certP11, certP199, certP24001]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1669 : Nat.Prime 1669 := by norm_num
private theorem certP9161 : Nat.Prime 9161 := by norm_num
private theorem certP1721749 : Nat.Prime 1721749 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 7, 103, 199]
  · decide
  · simp [certP2, certP3, certP7, certP103, certP199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17217491 : Nat.Prime 17217491 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 1721749]
  · decide
  · simp [certP2, certP5, certP1721749]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP613899995997477509 : Nat.Prime 613899995997477509 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 53, 1669, 9161, 17217491]
  · decide
  · simp [certP2, certP11, certP53, certP1669, certP9161, certP17217491]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1303 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1303*q^2) := by
  apply repeatCertificate 1303 1 1303 482254 1302 1303 1 [(2,4), (61,1), (397,1), (2437,1), (420305513,1), (613899995997477509,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP397, certP2437, certP420305513, certP613899995997477509]
  · decide +kernel
private theorem certP2609 : Nat.Prime 2609 := by norm_num
private theorem certP16763 : Nat.Prime 16763 := by norm_num
private theorem certP1049632009 : Nat.Prime 1049632009 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 2609, 16763]
  · decide
  · simp [certP2, certP3, certP2609, certP16763]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP104123 : Nat.Prime 104123 := by norm_num
private theorem certP16243189 : Nat.Prime 16243189 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 13, 104123]
  · decide
  · simp [certP2, certP3, certP13, certP104123]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP327312631 : Nat.Prime 327312631 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 5, 53, 89, 257]
  · decide
  · simp [certP2, certP3, certP5, certP53, certP89, certP257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19638757861 : Nat.Prime 19638757861 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 327312631]
  · decide
  · simp [certP2, certP3, certP5, certP327312631]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28071652898208368153 : Nat.Prime 28071652898208368153 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 16243189, 19638757861]
  · decide
  · simp [certP2, certP11, certP16243189, certP19638757861]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1304 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1304*q^2) := by
  apply repeatCertificate 1304 2 652 241127 648 10682368 8 [(5,1), (1049632009,1), (28071652898208368153,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP1049632009, certP28071652898208368153]
  · decide +kernel
private theorem certP139 : Nat.Prime 139 := by norm_num
private theorem certP7328359 : Nat.Prime 7328359 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 29, 101, 139]
  · decide
  · simp [certP2, certP3, certP29, certP101, certP139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29313437 : Nat.Prime 29313437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7328359]
  · decide
  · simp [certP2, certP7328359]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP34897 : Nat.Prime 34897 := by norm_num
private theorem certP442027 : Nat.Prime 442027 := by norm_num
private theorem certP259411 : Nat.Prime 259411 := by norm_num
private theorem certP182106523 : Nat.Prime 182106523 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 13, 259411]
  · decide
  · simp [certP2, certP3, certP13, certP259411]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26731099780579535446093 : Nat.Prime 26731099780579535446093 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 61, 34897, 442027, 182106523]
  · decide
  · simp [certP2, certP3, certP13, certP61, certP34897, certP442027, certP182106523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1305 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1305*q^2) := by
  apply repeatCertificate 1305 1 1305 482254 672 105705 3 [(2,4), (41,1), (29313437,1), (26731099780579535446093,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP29313437, certP26731099780579535446093]
  · decide +kernel
private theorem certP54059 : Nat.Prime 54059 := by norm_num
private theorem certP65203 : Nat.Prime 65203 := by norm_num
private theorem certP211488538621 : Nat.Prime 211488538621 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 5, 54059, 65203]
  · decide
  · simp [certP2, certP3, certP5, certP54059, certP65203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1279 : Nat.Prime 1279 := by norm_num
private theorem certP4463 : Nat.Prime 4463 := by norm_num
private theorem certP554849 : Nat.Prime 554849 := by norm_num
private theorem certP163125607 : Nat.Prime 163125607 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 7, 554849]
  · decide
  · simp [certP2, certP3, certP7, certP554849]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21206328911 : Nat.Prime 21206328911 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 13, 163125607]
  · decide
  · simp [certP2, certP5, certP13, certP163125607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10652354147090061737 : Nat.Prime 10652354147090061737 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 1279, 4463, 21206328911]
  · decide
  · simp [certP2, certP11, certP1279, certP4463, certP21206328911]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP724360082002124198117 : Nat.Prime 724360082002124198117 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 10652354147090061737]
  · decide
  · simp [certP2, certP17, certP10652354147090061737]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1306 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1306*q^2) := by
  apply repeatCertificate 1306 2 653 241127 652 653 1 [(2,4), (211488538621,1), (724360082002124198117,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP211488538621, certP724360082002124198117]
  · decide +kernel
private theorem certP60397 : Nat.Prime 60397 := by norm_num
private theorem certP658613 : Nat.Prime 658613 := by norm_num
private theorem certP92369 : Nat.Prime 92369 := by norm_num
private theorem certP443 : Nat.Prime 443 := by norm_num
private theorem certP83459 : Nat.Prime 83459 := by norm_num
private theorem certP221834023 : Nat.Prime 221834023 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 443, 83459]
  · decide
  · simp [certP2, certP3, certP443, certP83459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP491651141370465079 : Nat.Prime 491651141370465079 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 31, 43, 92369, 221834023]
  · decide
  · simp [certP2, certP3, certP31, certP43, certP92369, certP221834023]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7771387996114226809810249 : Nat.Prime 7771387996114226809810249 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 658613, 491651141370465079]
  · decide
  · simp [certP2, certP3, certP658613, certP491651141370465079]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15014321608492686196553401069 : Nat.Prime 15014321608492686196553401069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 23, 7771387996114226809810249]
  · decide
  · simp [certP2, certP3, certP7, certP23, certP7771387996114226809810249]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1307 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1307*q^2) := by
  apply repeatCertificate 1307 1 1307 482254 1306 1307 1 [(2,4), (17,1), (60397,1), (15014321608492686196553401069,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP60397, certP15014321608492686196553401069]
  · decide +kernel
private theorem certP433 : Nat.Prime 433 := by norm_num
private theorem certP23833 : Nat.Prime 23833 := by norm_num
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP1627 : Nat.Prime 1627 := by norm_num
private theorem certP3481781 : Nat.Prime 3481781 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 107, 1627]
  · decide
  · simp [certP2, certP5, certP107, certP1627]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP647 : Nat.Prime 647 := by norm_num
private theorem certP11617 : Nat.Prime 11617 := by norm_num
private theorem certP15032399 : Nat.Prime 15032399 := by
  apply prime_of_lucas_residues _ 7 [2, 647, 11617]
  · decide
  · simp [certP2, certP647, certP11617]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30064799 : Nat.Prime 30064799 := by
  apply prime_of_lucas_residues _ 7 [2, 15032399]
  · decide
  · simp [certP2, certP15032399]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP458332177997248194589 : Nat.Prime 458332177997248194589 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 13, 13, 17, 127, 3481781, 30064799]
  · decide
  · simp [certP2, certP3, certP13, certP17, certP127, certP3481781, certP30064799]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1308 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1308*q^2) := by
  apply repeatCertificate 1308 2 654 241127 432 13561344 9 [(13,1), (433,1), (23833,1), (458332177997248194589,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP433, certP23833, certP458332177997248194589]
  · decide +kernel
private theorem certP1783 : Nat.Prime 1783 := by norm_num
private theorem certP59309713 : Nat.Prime 59309713 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 3, 7, 11, 1783]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP1783]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP237238853 : Nat.Prime 237238853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 59309713]
  · decide
  · simp [certP2, certP59309713]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP374837387741 : Nat.Prime 374837387741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 79, 237238853]
  · decide
  · simp [certP2, certP5, certP79, certP237238853]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15199 : Nat.Prime 15199 := by norm_num
private theorem certP63059 : Nat.Prime 63059 := by norm_num
private theorem certP19168674821 : Nat.Prime 19168674821 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 15199, 63059]
  · decide
  · simp [certP2, certP5, certP15199, certP63059]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8740915718377 : Nat.Prime 8740915718377 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 19, 19168674821]
  · decide
  · simp [certP2, certP3, certP19, certP19168674821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26432529132372049 : Nat.Prime 26432529132372049 := by
  apply prime_of_lucas_residues _ 23 [2, 2, 2, 2, 3, 3, 3, 7, 8740915718377]
  · decide
  · simp [certP2, certP3, certP7, certP8740915718377]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4546395010767992429 : Nat.Prime 4546395010767992429 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 43, 26432529132372049]
  · decide
  · simp [certP2, certP43, certP26432529132372049]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16457949938980132592981 : Nat.Prime 16457949938980132592981 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 181, 4546395010767992429]
  · decide
  · simp [certP2, certP5, certP181, certP4546395010767992429]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1309 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1309*q^2) := by
  apply repeatCertificate 1309 1 1309 482254 960 1309 1 [(2,4), (374837387741,1), (16457949938980132592981,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP374837387741, certP16457949938980132592981]
  · decide +kernel
private theorem certP3769 : Nat.Prime 3769 := by norm_num
private theorem certP2638301 : Nat.Prime 2638301 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 5, 7, 3769]
  · decide
  · simp [certP2, certP5, certP7, certP3769]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3197620813 : Nat.Prime 3197620813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 101, 2638301]
  · decide
  · simp [certP2, certP3, certP101, certP2638301]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP43397 : Nat.Prime 43397 := by norm_num
private theorem certP4723 : Nat.Prime 4723 := by norm_num
private theorem certP135979 : Nat.Prime 135979 := by norm_num
private theorem certP118170102329 : Nat.Prime 118170102329 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 23, 4723, 135979]
  · decide
  · simp [certP2, certP23, certP4723, certP135979]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10338507508435571809 : Nat.Prime 10338507508435571809 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 2, 2, 3, 3, 7, 43397, 118170102329]
  · decide
  · simp [certP2, certP3, certP7, certP43397, certP118170102329]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1310 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1310*q^2) := by
  apply repeatCertificate 1310 2 655 241127 520 2046875 6 [(2,4), (3197620813,1), (10338507508435571809,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP3197620813, certP10338507508435571809]
  · decide +kernel
private theorem certP223 : Nat.Prime 223 := by norm_num
private theorem certP250489 : Nat.Prime 250489 := by norm_num
private theorem certP2569516163 : Nat.Prime 2569516163 := by
  apply prime_of_lucas_residues _ 2 [2, 23, 223, 250489]
  · decide
  · simp [certP2, certP23, certP223, certP250489]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1607 : Nat.Prime 1607 := by norm_num
private theorem certP6547 : Nat.Prime 6547 := by norm_num
private theorem certP13049 : Nat.Prime 13049 := by norm_num
private theorem certP543664073387161 : Nat.Prime 543664073387161 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 3, 5, 11, 1607, 6547, 13049]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP1607, certP6547, certP13049]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP524170526540756732968261171433 : Nat.Prime 524170526540756732968261171433 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 31, 89, 2569516163, 543664073387161]
  · decide
  · simp [certP2, certP17, certP31, certP89, certP2569516163, certP543664073387161]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1311 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1311*q^2) := by
  apply repeatCertificate 1311 1 1311 482254 792 106191 5 [(2,4), (89,1), (524170526540756732968261171433,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP89, certP524170526540756732968261171433]
  · decide +kernel
private theorem certP5741 : Nat.Prime 5741 := by norm_num
private theorem certP25343 : Nat.Prime 25343 := by norm_num
private theorem certP268297 : Nat.Prime 268297 := by norm_num
private theorem certP135989017421 : Nat.Prime 135989017421 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 25343, 268297]
  · decide
  · simp [certP2, certP5, certP25343, certP268297]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP911 : Nat.Prime 911 := by norm_num
private theorem certP80263 : Nat.Prime 80263 := by norm_num
private theorem certP72827114629 : Nat.Prime 72827114629 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 83, 911, 80263]
  · decide
  · simp [certP2, certP3, certP83, certP911, certP80263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2913084585161 : Nat.Prime 2913084585161 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 72827114629]
  · decide
  · simp [certP2, certP5, certP72827114629]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1312 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1312*q^2) := by
  apply repeatCertificate 1312 2 656 241127 640 687865856 6 [(5741,1), (135989017421,1), (2913084585161,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5741, certP135989017421, certP2913084585161]
  · decide +kernel
private theorem certP334021 : Nat.Prime 334021 := by norm_num
private theorem certP15641 : Nat.Prime 15641 := by norm_num
private theorem certP11762033 : Nat.Prime 11762033 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 47, 15641]
  · decide
  · simp [certP2, certP47, certP15641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP47659 : Nat.Prime 47659 := by norm_num
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP3391 : Nat.Prime 3391 := by norm_num
private theorem certP5471 : Nat.Prime 5471 := by norm_num
private theorem certP2263363643 : Nat.Prime 2263363643 := by
  apply prime_of_lucas_residues _ 2 [2, 61, 3391, 5471]
  · decide
  · simp [certP2, certP61, certP3391, certP5471]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3653068919803 : Nat.Prime 3653068919803 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 269, 2263363643]
  · decide
  · simp [certP2, certP3, certP269, certP2263363643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP177583643881869000541 : Nat.Prime 177583643881869000541 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 17, 47659, 3653068919803]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP47659, certP3653068919803]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1313 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1313*q^2) := by
  apply repeatCertificate 1313 1 1313 482254 1200 1313 1 [(2,4), (17,1), (334021,1), (11762033,1), (177583643881869000541,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP334021, certP11762033, certP177583643881869000541]
  · decide +kernel
private theorem certP23557 : Nat.Prime 23557 := by norm_num
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP769 : Nat.Prime 769 := by norm_num
private theorem certP3469 : Nat.Prime 3469 := by norm_num
private theorem certP17749 : Nat.Prime 17749 := by norm_num
private theorem certP18457 : Nat.Prime 18457 := by norm_num
private theorem certP602771659121 : Nat.Prime 602771659121 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 23, 17749, 18457]
  · decide
  · simp [certP2, certP5, certP23, certP17749, certP18457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP104442195509801854237913 : Nat.Prime 104442195509801854237913 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 23, 353, 769, 3469, 602771659121]
  · decide
  · simp [certP2, certP23, certP353, certP769, certP3469, certP602771659121]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1314 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1314*q^2) := by
  apply repeatCertificate 1314 2 657 241127 432 4310577 5 [(2,4), (5,1), (23557,1), (104442195509801854237913,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP23557, certP104442195509801854237913]
  · decide +kernel
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP11437 : Nat.Prime 11437 := by norm_num
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP14029 : Nat.Prime 14029 := by norm_num
private theorem certP1543 : Nat.Prime 1543 := by norm_num
private theorem certP442703 : Nat.Prime 442703 := by norm_num
private theorem certP26562181 : Nat.Prime 26562181 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 442703]
  · decide
  · simp [certP2, certP3, certP5, certP442703]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP324276843079097 : Nat.Prime 324276843079097 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 23, 43, 1543, 26562181]
  · decide
  · simp [certP2, certP23, certP43, certP1543, certP26562181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP664194855407271164699 : Nat.Prime 664194855407271164699 := by
  apply prime_of_lucas_residues _ 2 [2, 73, 14029, 324276843079097]
  · decide
  · simp [certP2, certP73, certP14029, certP324276843079097]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6138475569776891958724864021 : Nat.Prime 6138475569776891958724864021 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 11, 11, 19, 67, 664194855407271164699]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP19, certP67, certP664194855407271164699]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1315 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1315*q^2) := by
  apply repeatCertificate 1315 1 1315 482254 1048 1315 1 [(2,4), (113,1), (11437,1), (6138475569776891958724864021,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP11437, certP6138475569776891958724864021]
  · decide +kernel
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP337 : Nat.Prime 337 := by norm_num
private theorem certP2269 : Nat.Prime 2269 := by norm_num
private theorem certP9679416077 : Nat.Prime 9679416077 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 53, 89, 149, 313]
  · decide
  · simp [certP2, certP11, certP53, certP89, certP149, certP313]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4357 : Nat.Prime 4357 := by norm_num
private theorem certP16453 : Nat.Prime 16453 := by norm_num
private theorem certP270398539613 : Nat.Prime 270398539613 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 41, 4357, 16453]
  · decide
  · simp [certP2, certP23, certP41, certP4357, certP16453]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1316 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1316*q^2) := by
  apply repeatCertificate 1316 2 658 241127 552 168448 9 [(37,1), (97,1), (337,1), (2269,1), (9679416077,1), (270398539613,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP37, certP97, certP337, certP2269, certP9679416077, certP270398539613]
  · decide +kernel
private theorem certP310789 : Nat.Prime 310789 := by norm_num
private theorem certP412157 : Nat.Prime 412157 := by norm_num
private theorem certP413713 : Nat.Prime 413713 := by norm_num
private theorem certP1654853 : Nat.Prime 1654853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 413713]
  · decide
  · simp [certP2, certP413713]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP102667 : Nat.Prime 102667 := by norm_num
private theorem certP73363657986585409 : Nat.Prime 73363657986585409 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 2, 2, 2, 3, 13, 173, 1654853, 102667]
  · decide
  · simp [certP2, certP3, certP13, certP173, certP1654853, certP102667]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2054182423624391453 : Nat.Prime 2054182423624391453 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 73363657986585409]
  · decide
  · simp [certP2, certP7, certP73363657986585409]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1317 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1317*q^2) := by
  apply repeatCertificate 1317 1 1317 482254 876 106677 5 [(2,4), (229,1), (310789,1), (412157,1), (2054182423624391453,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP229, certP310789, certP412157, certP2054182423624391453]
  · decide +kernel
private theorem certP441109 : Nat.Prime 441109 := by norm_num
private theorem certP3709 : Nat.Prime 3709 := by norm_num
private theorem certP66539461 : Nat.Prime 66539461 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 13, 23, 3709]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP23, certP3709]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP877 : Nat.Prime 877 := by norm_num
private theorem certP34217 : Nat.Prime 34217 := by norm_num
private theorem certP2258323 : Nat.Prime 2258323 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 11, 34217]
  · decide
  · simp [certP2, certP3, certP11, certP34217]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2170682001017 : Nat.Prime 2170682001017 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 137, 877, 2258323]
  · decide
  · simp [certP2, certP137, certP877, certP2258323]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1318 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1318*q^2) := by
  apply repeatCertificate 1318 2 659 241127 658 659 1 [(2,4), (13,1), (173,1), (1109,1), (441109,1), (66539461,1), (2170682001017,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP173, certP1109, certP441109, certP66539461, certP2170682001017]
  · decide +kernel
private theorem certP3803 : Nat.Prime 3803 := by norm_num
private theorem certP5929853 : Nat.Prime 5929853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 53, 83, 337]
  · decide
  · simp [certP2, certP53, certP83, certP337]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11859707 : Nat.Prime 11859707 := by
  apply prime_of_lucas_residues _ 2 [2, 5929853]
  · decide
  · simp [certP2, certP5929853]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP84761 : Nat.Prime 84761 := by norm_num
private theorem certP6522867517 : Nat.Prime 6522867517 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 11, 11, 53, 84761]
  · decide
  · simp [certP2, certP3, certP11, certP53, certP84761]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10214810531623 : Nat.Prime 10214810531623 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 29, 6522867517]
  · decide
  · simp [certP2, certP3, certP29, certP6522867517]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP51840364147137244994625981527 : Nat.Prime 51840364147137244994625981527 := by
  apply prime_of_lucas_residues _ 5 [2, 127, 443, 3803, 11859707, 10214810531623]
  · decide
  · simp [certP2, certP127, certP443, certP3803, certP11859707, certP10214810531623]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP32970471597579287816582124251173 : Nat.Prime 32970471597579287816582124251173 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 53, 51840364147137244994625981527]
  · decide
  · simp [certP2, certP3, certP53, certP51840364147137244994625981527]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1319 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1319*q^2) := by
  apply repeatCertificate 1319 1 1319 482254 1318 1319 1 [(2,4), (5,1), (97,1), (32970471597579287816582124251173,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP97, certP32970471597579287816582124251173]
  · decide +kernel
private theorem certP3529 : Nat.Prime 3529 := by norm_num
private theorem certP983863 : Nat.Prime 983863 := by norm_num
private theorem certP3935453 : Nat.Prime 3935453 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 983863]
  · decide
  · simp [certP2, certP983863]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP758179 : Nat.Prime 758179 := by norm_num
private theorem certP1409 : Nat.Prime 1409 := by norm_num
private theorem certP174397567 : Nat.Prime 174397567 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 7, 421, 1409]
  · decide
  · simp [certP2, certP3, certP7, certP421, certP1409]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2115593167207889 : Nat.Prime 2115593167207889 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 758179, 174397567]
  · decide
  · simp [certP2, certP758179, certP174397567]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1320 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1320*q^2) := by
  apply repeatCertificate 1320 2 660 241127 320 1689600000 7 [(13,1), (3529,1), (3935453,1), (2115593167207889,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP3529, certP3935453, certP2115593167207889]
  · decide +kernel
private theorem certP7393 : Nat.Prime 7393 := by norm_num
private theorem certP163363 : Nat.Prime 163363 := by norm_num
private theorem certP5881069 : Nat.Prime 5881069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 163363]
  · decide
  · simp [certP2, certP3, certP163363]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1427 : Nat.Prime 1427 := by norm_num
private theorem certP3613 : Nat.Prime 3613 := by norm_num
private theorem certP4003 : Nat.Prime 4003 := by norm_num
private theorem certP21577 : Nat.Prime 21577 := by norm_num
private theorem certP237793283952487 : Nat.Prime 237793283952487 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 127, 3613, 4003, 21577]
  · decide
  · simp [certP2, certP3, certP127, certP3613, certP4003, certP21577]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28463085638872687842121 : Nat.Prime 28463085638872687842121 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 5, 233, 1427, 237793283952487]
  · decide
  · simp [certP2, certP3, certP5, certP233, certP1427, certP237793283952487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1321 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1321*q^2) := by
  apply repeatCertificate 1321 1 1321 482254 1320 1321 1 [(2,4), (13,1), (7393,1), (5881069,1), (28463085638872687842121,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP7393, certP5881069, certP28463085638872687842121]
  · decide +kernel
private theorem certP421997 : Nat.Prime 421997 := by norm_num
private theorem certP49937 : Nat.Prime 49937 := by norm_num
private theorem certP5867 : Nat.Prime 5867 := by norm_num
private theorem certP28211 : Nat.Prime 28211 := by norm_num
private theorem certP64999554551 : Nat.Prime 64999554551 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 5, 7, 29, 227, 28211]
  · decide
  · simp [certP2, certP5, certP7, certP29, certP227, certP28211]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1525409546202869 : Nat.Prime 1525409546202869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5867, 64999554551]
  · decide
  · simp [certP2, certP5867, certP64999554551]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3050819092405739 : Nat.Prime 3050819092405739 := by
  apply prime_of_lucas_residues _ 2 [2, 1525409546202869]
  · decide
  · simp [certP2, certP1525409546202869]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24406552739245913 : Nat.Prime 24406552739245913 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 3050819092405739]
  · decide
  · simp [certP2, certP3050819092405739]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP307135086083210235685213 : Nat.Prime 307135086083210235685213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 7, 49937, 24406552739245913]
  · decide
  · simp [certP2, certP3, certP7, certP49937, certP24406552739245913]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1322 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1322*q^2) := by
  apply repeatCertificate 1322 2 661 241127 660 661 1 [(2,4), (17,1), (73,1), (421997,1), (307135086083210235685213,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP73, certP421997, certP307135086083210235685213]
  · decide +kernel
private theorem certP2003 : Nat.Prime 2003 := by norm_num
private theorem certP7109 : Nat.Prime 7109 := by norm_num
private theorem certP188143 : Nat.Prime 188143 := by norm_num
private theorem certP32360597 : Nat.Prime 32360597 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 43, 188143]
  · decide
  · simp [certP2, certP43, certP188143]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP204265904902809696949 : Nat.Prime 204265904902809696949 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 17, 41, 53, 2003, 7109, 32360597]
  · decide
  · simp [certP2, certP3, certP17, certP41, certP53, certP2003, certP7109, certP32360597]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1323 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1323*q^2) := by
  apply repeatCertificate 1323 1 1323 482254 756 1688134559643 5 [(2,4), (73,1), (181,1), (204265904902809696949,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP181, certP204265904902809696949]
  · decide +kernel
private theorem certP19997 : Nat.Prime 19997 := by norm_num
private theorem certP470161 : Nat.Prime 470161 := by norm_num
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP2677 : Nat.Prime 2677 := by norm_num
private theorem certP25033 : Nat.Prime 25033 := by norm_num
private theorem certP402080047 : Nat.Prime 402080047 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 2677, 25033]
  · decide
  · simp [certP2, certP3, certP2677, certP25033]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP606612175916199701 : Nat.Prime 606612175916199701 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 13, 43, 137, 197, 402080047]
  · decide
  · simp [certP2, certP5, certP13, certP43, certP137, certP197, certP402080047]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1324 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1324*q^2) := by
  apply repeatCertificate 1324 2 662 241127 660 1355776 12 [(13,1), (17,1), (19997,1), (470161,1), (606612175916199701,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP17, certP19997, certP470161, certP606612175916199701]
  · decide +kernel
private theorem certP881 : Nat.Prime 881 := by norm_num
private theorem certP4567 : Nat.Prime 4567 := by norm_num
private theorem certP1726327 : Nat.Prime 1726327 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 3, 7, 4567]
  · decide
  · simp [certP2, certP3, certP7, certP4567]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP110208715681 : Nat.Prime 110208715681 := by
  apply prime_of_lucas_residues _ 23 [2, 2, 2, 2, 2, 3, 5, 7, 19, 1726327]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP19, certP1726327]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5437 : Nat.Prime 5437 := by norm_num
private theorem certP476977 : Nat.Prime 476977 := by norm_num
private theorem certP129004381178215201 : Nat.Prime 129004381178215201 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 7, 7, 47, 5437, 476977]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP47, certP5437, certP476977]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1325 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1325*q^2) := by
  apply repeatCertificate 1325 1 1325 482254 1040 828125 3 [(2,4), (881,1), (110208715681,1), (129004381178215201,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP881, certP110208715681, certP129004381178215201]
  · decide +kernel
private theorem certP13177 : Nat.Prime 13177 := by norm_num
private theorem certP1736281 : Nat.Prime 1736281 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 5, 7, 13, 53]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP13, certP53]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5119 : Nat.Prime 5119 := by norm_num
private theorem certP24509773 : Nat.Prime 24509773 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 7, 19, 5119]
  · decide
  · simp [certP2, certP3, certP7, certP19, certP5119]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP4391 : Nat.Prime 4391 := by norm_num
private theorem certP29015729 : Nat.Prime 29015729 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 59, 4391]
  · decide
  · simp [certP2, certP7, certP59, certP4391]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1326 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1326*q^2) := by
  apply repeatCertificate 1326 2 663 241127 384 53703 5 [(2,4), (5,1), (61,1), (181,1), (13177,1), (1736281,1), (24509773,1), (29015729,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP61, certP181, certP13177, certP1736281, certP24509773, certP29015729]
  · decide +kernel
private theorem certP9001 : Nat.Prime 9001 := by norm_num
private theorem certP629767 : Nat.Prime 629767 := by norm_num
private theorem certP10076273 : Nat.Prime 10076273 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 629767]
  · decide
  · simp [certP2, certP629767]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP283 : Nat.Prime 283 := by norm_num
private theorem certP518389 : Nat.Prime 518389 := by norm_num
private theorem certP1467040871 : Nat.Prime 1467040871 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 283, 518389]
  · decide
  · simp [certP2, certP5, certP283, certP518389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP134967760133 : Nat.Prime 134967760133 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 23, 1467040871]
  · decide
  · simp [certP2, certP23, certP1467040871]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4519 : Nat.Prime 4519 := by norm_num
private theorem certP516331903 : Nat.Prime 516331903 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 137, 139, 4519]
  · decide
  · simp [certP2, certP3, certP137, certP139, certP4519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2065327613 : Nat.Prime 2065327613 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 516331903]
  · decide
  · simp [certP2, certP516331903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4130655227 : Nat.Prime 4130655227 := by
  apply prime_of_lucas_residues _ 2 [2, 2065327613]
  · decide
  · simp [certP2, certP2065327613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1338332293549 : Nat.Prime 1338332293549 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 4130655227]
  · decide
  · simp [certP2, certP3, certP4130655227]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1327 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1327*q^2) := by
  apply repeatCertificate 1327 1 1327 482254 1326 1327 1 [(2,4), (9001,1), (10076273,1), (134967760133,1), (1338332293549,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP9001, certP10076273, certP134967760133, certP1338332293549]
  · decide +kernel
private theorem certP1789 : Nat.Prime 1789 := by norm_num
private theorem certP487 : Nat.Prime 487 := by norm_num
private theorem certP32792633 : Nat.Prime 32792633 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 19, 443, 487]
  · decide
  · simp [certP2, certP19, certP443, certP487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2207 : Nat.Prime 2207 := by norm_num
private theorem certP6337 : Nat.Prime 6337 := by norm_num
private theorem certP279715181 : Nat.Prime 279715181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 2207, 6337]
  · decide
  · simp [certP2, certP5, certP2207, certP6337]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP971 : Nat.Prime 971 := by norm_num
private theorem certP38393 : Nat.Prime 38393 := by norm_num
private theorem certP596473649 : Nat.Prime 596473649 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 971, 38393]
  · decide
  · simp [certP2, certP971, certP38393]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1328 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1328*q^2) := by
  apply repeatCertificate 1328 2 664 241127 656 174063616 7 [(1789,1), (32792633,1), (279715181,1), (596473649,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP1789, certP32792633, certP279715181, certP596473649]
  · decide +kernel
private theorem certP794743 : Nat.Prime 794743 := by norm_num
private theorem certP7947431 : Nat.Prime 7947431 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 794743]
  · decide
  · simp [certP2, certP5, certP794743]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5099 : Nat.Prime 5099 := by norm_num
private theorem certP4270708243 : Nat.Prime 4270708243 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 19, 31, 79, 5099]
  · decide
  · simp [certP2, certP3, certP19, certP31, certP79, certP5099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP974273 : Nat.Prime 974273 := by norm_num
private theorem certP9522544303 : Nat.Prime 9522544303 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 181, 974273]
  · decide
  · simp [certP2, certP3, certP181, certP974273]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1428381645451 : Nat.Prime 1428381645451 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 5, 9522544303]
  · decide
  · simp [certP2, certP3, certP5, certP9522544303]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP34906268634188505115306563779761 : Nat.Prime 34906268634188505115306563779761 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 3, 5, 7947431, 4270708243, 1428381645451]
  · decide
  · simp [certP2, certP3, certP5, certP7947431, certP4270708243, certP1428381645451]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1329 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1329*q^2) := by
  apply repeatCertificate 1329 1 1329 482254 884 1329 1 [(2,4), (5,1), (29,1), (34906268634188505115306563779761,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP29, certP34906268634188505115306563779761]
  · decide +kernel
private theorem certP32401 : Nat.Prime 32401 := by norm_num
private theorem certP577 : Nat.Prime 577 := by norm_num
private theorem certP3423283301 : Nat.Prime 3423283301 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 79, 577, 751]
  · decide
  · simp [certP2, certP5, certP79, certP577, certP751]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP331 : Nat.Prime 331 := by norm_num
private theorem certP9067 : Nat.Prime 9067 := by norm_num
private theorem certP144311 : Nat.Prime 144311 := by norm_num
private theorem certP1731733 : Nat.Prime 1731733 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 144311]
  · decide
  · simp [certP2, certP3, certP144311]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP51972372497411 : Nat.Prime 51972372497411 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 331, 9067, 1731733]
  · decide
  · simp [certP2, certP5, certP331, certP9067, certP1731733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP44280461367794173 : Nat.Prime 44280461367794173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 71, 51972372497411]
  · decide
  · simp [certP2, certP3, certP71, certP51972372497411]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1330 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1330*q^2) := by
  apply repeatCertificate 1330 2 665 241127 432 665 1 [(2,4), (17,1), (32401,1), (3423283301,1), (44280461367794173,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP32401, certP3423283301, certP44280461367794173]
  · decide +kernel
private theorem certP857 : Nat.Prime 857 := by norm_num
private theorem certP617 : Nat.Prime 617 := by norm_num
private theorem certP10357 : Nat.Prime 10357 := by norm_num
private theorem certP81761 : Nat.Prime 81761 := by norm_num
private theorem certP257953 : Nat.Prime 257953 := by norm_num
private theorem certP1031813 : Nat.Prime 1031813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 257953]
  · decide
  · simp [certP2, certP257953]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2063627 : Nat.Prime 2063627 := by
  apply prime_of_lucas_residues _ 2 [2, 1031813]
  · decide
  · simp [certP2, certP1031813]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37145287 : Nat.Prime 37145287 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 2063627]
  · decide
  · simp [certP2, certP3, certP2063627]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18222214862443 : Nat.Prime 18222214862443 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 81761, 37145287]
  · decide
  · simp [certP2, certP3, certP81761, certP37145287]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP67072236334161849888193 : Nat.Prime 67072236334161849888193 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 3, 3, 617, 10357, 18222214862443]
  · decide
  · simp [certP2, certP3, certP617, certP10357, certP18222214862443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1331 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1331*q^2) := by
  apply repeatCertificate 1331 1 1331 482254 1210 285311670611 4 [(2,4), (857,1), (67072236334161849888193,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP857, certP67072236334161849888193]
  · decide +kernel
private theorem certP1601 : Nat.Prime 1601 := by norm_num
private theorem certP15691393 : Nat.Prime 15691393 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 2, 2, 2, 2, 2, 3, 3, 53, 257]
  · decide
  · simp [certP2, certP3, certP53, certP257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8087 : Nat.Prime 8087 := by norm_num
private theorem certP156240841 : Nat.Prime 156240841 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 5, 7, 23, 8087]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP23, certP8087]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP34372985021 : Nat.Prime 34372985021 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 11, 156240841]
  · decide
  · simp [certP2, certP5, certP11, certP156240841]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5143337117798144876609 : Nat.Prime 5143337117798144876609 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 149, 15691393, 34372985021]
  · decide
  · simp [certP2, certP149, certP15691393, certP34372985021]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1332 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1332*q^2) := by
  apply repeatCertificate 1332 2 666 241127 432 1118624256 9 [(97,1), (1601,1), (5143337117798144876609,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP97, certP1601, certP5143337117798144876609]
  · decide +kernel
private theorem certP8429 : Nat.Prime 8429 := by norm_num
private theorem certP14714573 : Nat.Prime 14714573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 41, 47, 83]
  · decide
  · simp [certP2, certP23, certP41, certP47, certP83]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1088878403 : Nat.Prime 1088878403 := by
  apply prime_of_lucas_residues _ 2 [2, 37, 14714573]
  · decide
  · simp [certP2, certP37, certP14714573]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP731726286817 : Nat.Prime 731726286817 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 7, 1088878403]
  · decide
  · simp [certP2, certP3, certP7, certP1088878403]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP36131 : Nat.Prime 36131 := by norm_num
private theorem certP293 : Nat.Prime 293 := by norm_num
private theorem certP439 : Nat.Prime 439 := by norm_num
private theorem certP454567819 : Nat.Prime 454567819 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 19, 31, 293, 439]
  · decide
  · simp [certP2, certP3, certP19, certP31, certP293, certP439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37183913061806297 : Nat.Prime 37183913061806297 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 283, 36131, 454567819]
  · decide
  · simp [certP2, certP283, certP36131, certP454567819]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1333 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1333*q^2) := by
  apply repeatCertificate 1333 1 1333 482254 1260 1333 1 [(2,4), (61,1), (8429,1), (731726286817,1), (37183913061806297,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP8429, certP731726286817, certP37183913061806297]
  · decide +kernel
private theorem certP142297 : Nat.Prime 142297 := by norm_num
private theorem certP10139 : Nat.Prime 10139 := by norm_num
private theorem certP3487817 : Nat.Prime 3487817 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 43, 10139]
  · decide
  · simp [certP2, certP43, certP10139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1871 : Nat.Prime 1871 := by norm_num
private theorem certP25073 : Nat.Prime 25073 := by norm_num
private theorem certP10151 : Nat.Prime 10151 := by norm_num
private theorem certP281189 : Nat.Prime 281189 := by norm_num
private theorem certP308269750213 : Nat.Prime 308269750213 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 3, 10151, 281189]
  · decide
  · simp [certP2, certP3, certP10151, certP281189]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP57845687894025668717 : Nat.Prime 57845687894025668717 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1871, 25073, 308269750213]
  · decide
  · simp [certP2, certP1871, certP25073, certP308269750213]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1334 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1334*q^2) := by
  apply repeatCertificate 1334 2 667 241127 616 667 1 [(2,4), (5,1), (142297,1), (3487817,1), (57845687894025668717,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP142297, certP3487817, certP57845687894025668717]
  · decide +kernel
private theorem certP479 : Nat.Prime 479 := by norm_num
private theorem certP1091 : Nat.Prime 1091 := by norm_num
private theorem certP2090357 : Nat.Prime 2090357 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 479, 1091]
  · decide
  · simp [certP2, certP479, certP1091]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12379 : Nat.Prime 12379 := by norm_num
private theorem certP320237 : Nat.Prime 320237 := by norm_num
private theorem certP1021 : Nat.Prime 1021 := by norm_num
private theorem certP1021008169 : Nat.Prime 1021008169 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 17, 19, 43, 1021]
  · decide
  · simp [certP2, certP3, certP17, certP19, certP43, certP1021]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30630245071 : Nat.Prime 30630245071 := by
  apply prime_of_lucas_residues _ 15 [2, 3, 5, 1021008169]
  · decide
  · simp [certP2, certP3, certP5, certP1021008169]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP47279080151664806141 : Nat.Prime 47279080151664806141 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 241, 320237, 30630245071]
  · decide
  · simp [certP2, certP5, certP241, certP320237, certP30630245071]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7023212798369503622633269 : Nat.Prime 7023212798369503622633269 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 12379, 47279080151664806141]
  · decide
  · simp [certP2, certP3, certP12379, certP47279080151664806141]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP84278553580434043471599229 : Nat.Prime 84278553580434043471599229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7023212798369503622633269]
  · decide
  · simp [certP2, certP3, certP7023212798369503622633269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1335 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1335*q^2) := by
  apply repeatCertificate 1335 1 1335 482254 704 1335 1 [(2,4), (17,1), (2090357,1), (84278553580434043471599229,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP2090357, certP84278553580434043471599229]
  · decide +kernel
private theorem certP214849 : Nat.Prime 214849 := by norm_num
private theorem certP51563761 : Nat.Prime 51563761 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 5, 214849]
  · decide
  · simp [certP2, certP3, certP5, certP214849]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26711 : Nat.Prime 26711 := by norm_num
private theorem certP20719 : Nat.Prime 20719 := by norm_num
private theorem certP32570269 : Nat.Prime 32570269 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 131, 20719]
  · decide
  · simp [certP2, certP3, certP131, certP20719]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1444751992303 : Nat.Prime 1444751992303 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 7393, 32570269]
  · decide
  · simp [certP2, certP3, certP7393, certP32570269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP629801374011736666561 : Nat.Prime 629801374011736666561 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 3, 5, 17, 26711, 1444751992303]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP26711, certP1444751992303]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1336 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1336*q^2) := by
  apply repeatCertificate 1336 2 668 241127 664 10944512 8 [(5,1), (51563761,1), (629801374011736666561,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP51563761, certP629801374011736666561]
  · decide +kernel
private theorem certP3517 : Nat.Prime 3517 := by norm_num
private theorem certP11535761 : Nat.Prime 11535761 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 41, 3517]
  · decide
  · simp [certP2, certP5, certP41, certP3517]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP138429133 : Nat.Prime 138429133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11535761]
  · decide
  · simp [certP2, certP3, certP11535761]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1213 : Nat.Prime 1213 := by norm_num
private theorem certP709321 : Nat.Prime 709321 := by norm_num
private theorem certP25061729573 : Nat.Prime 25061729573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 11, 73, 709321]
  · decide
  · simp [certP2, certP11, certP73, certP709321]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP62939 : Nat.Prime 62939 := by norm_num
private theorem certP16238263 : Nat.Prime 16238263 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 43, 62939]
  · decide
  · simp [certP2, certP3, certP43, certP62939]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2046021139 : Nat.Prime 2046021139 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 7, 16238263]
  · decide
  · simp [certP2, certP3, certP7, certP16238263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20460211391 : Nat.Prime 20460211391 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 2046021139]
  · decide
  · simp [certP2, certP5, certP2046021139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5127682848876561660431 : Nat.Prime 5127682848876561660431 := by
  apply prime_of_lucas_residues _ 17 [2, 5, 25061729573, 20460211391]
  · decide
  · simp [certP2, certP5, certP25061729573, certP20460211391]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP74638551548247231529233637 : Nat.Prime 74638551548247231529233637 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1213, 5127682848876561660431]
  · decide
  · simp [certP2, certP3, certP1213, certP5127682848876561660431]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1337 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1337*q^2) := by
  apply repeatCertificate 1337 1 1337 482254 1140 1337 1 [(2,4), (138429133,1), (74638551548247231529233637,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP138429133, certP74638551548247231529233637]
  · decide +kernel
private theorem certP13613 : Nat.Prime 13613 := by norm_num
private theorem certP341123 : Nat.Prime 341123 := by norm_num
private theorem certP953779909 : Nat.Prime 953779909 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 233, 341123]
  · decide
  · simp [certP2, certP3, certP233, certP341123]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18169 : Nat.Prime 18169 := by norm_num
private theorem certP1051 : Nat.Prime 1051 := by norm_num
private theorem certP12271477 : Nat.Prime 12271477 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 7, 139, 1051]
  · decide
  · simp [certP2, certP3, certP7, certP139, certP1051]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP738445062110257 : Nat.Prime 738445062110257 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 23, 18169, 12271477]
  · decide
  · simp [certP2, certP3, certP23, certP18169, certP12271477]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1338 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1338*q^2) := by
  apply repeatCertificate 1338 2 669 241127 444 54189 5 [(2,4), (113,1), (13613,1), (953779909,1), (738445062110257,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP13613, certP953779909, certP738445062110257]
  · decide +kernel
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP381713 : Nat.Prime 381713 := by norm_num
private theorem certP9743 : Nat.Prime 9743 := by norm_num
private theorem certP161051791 : Nat.Prime 161051791 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 19, 29, 9743]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP29, certP9743]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP46060812227 : Nat.Prime 46060812227 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 13, 161051791]
  · decide
  · simp [certP2, certP11, certP13, certP161051791]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11183933695213417 : Nat.Prime 11183933695213417 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 67, 151, 46060812227]
  · decide
  · simp [certP2, certP3, certP67, certP151, certP46060812227]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1990740197747988227 : Nat.Prime 1990740197747988227 := by
  apply prime_of_lucas_residues _ 2 [2, 89, 11183933695213417]
  · decide
  · simp [certP2, certP89, certP11183933695213417]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16352389037734306645432175580977 : Nat.Prime 16352389037734306645432175580977 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 313, 4297, 381713, 1990740197747988227]
  · decide
  · simp [certP2, certP313, certP4297, certP381713, certP1990740197747988227]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1339 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1339*q^2) := by
  apply repeatCertificate 1339 1 1339 482254 1224 1339 1 [(2,4), (5,1), (157,1), (16352389037734306645432175580977,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP157, certP16352389037734306645432175580977]
  · decide +kernel
private theorem certP8059 : Nat.Prime 8059 := by norm_num
private theorem certP11443781 : Nat.Prime 11443781 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 71, 8059]
  · decide
  · simp [certP2, certP5, certP71, certP8059]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP793999 : Nat.Prime 793999 := by norm_num
private theorem certP176267779 : Nat.Prime 176267779 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 37, 793999]
  · decide
  · simp [certP2, certP3, certP37, certP793999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6427 : Nat.Prime 6427 := by norm_num
private theorem certP6176475541 : Nat.Prime 6176475541 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 19, 281, 6427]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP281, certP6427]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11522945013984312158377 : Nat.Prime 11522945013984312158377 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 7, 7, 176267779, 6176475541]
  · decide
  · simp [certP2, certP3, certP7, certP176267779, certP6176475541]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1340 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1340*q^2) := by
  apply repeatCertificate 1340 2 670 241127 528 171520 9 [(53,1), (11443781,1), (11522945013984312158377,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP53, certP11443781, certP11522945013984312158377]
  · decide +kernel
private theorem certP1663 : Nat.Prime 1663 := by norm_num
private theorem certP151607 : Nat.Prime 151607 := by norm_num
private theorem certP1212857 : Nat.Prime 1212857 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 151607]
  · decide
  · simp [certP2, certP151607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2315494407269 : Nat.Prime 2315494407269 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 41, 1663, 1212857]
  · decide
  · simp [certP2, certP7, certP41, certP1663, certP1212857]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4363 : Nat.Prime 4363 := by norm_num
private theorem certP872071 : Nat.Prime 872071 := by norm_num
private theorem certP62789113 : Nat.Prime 62789113 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 872071]
  · decide
  · simp [certP2, certP3, certP872071]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP147932406010261 : Nat.Prime 147932406010261 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 5, 4363, 62789113]
  · decide
  · simp [certP2, certP3, certP5, certP4363, certP62789113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1341 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1341*q^2) := by
  apply repeatCertificate 1341 1 1341 482254 888 108621 3 [(2,4), (13,1), (73,1), (197,1), (2315494407269,1), (147932406010261,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP73, certP197, certP2315494407269, certP147932406010261]
  · decide +kernel
private theorem certP17489 : Nat.Prime 17489 := by norm_num
private theorem certP506461 : Nat.Prime 506461 := by norm_num
private theorem certP1571 : Nat.Prime 1571 := by norm_num
private theorem certP2812421 : Nat.Prime 2812421 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 13, 29, 373]
  · decide
  · simp [certP2, certP5, certP13, certP29, certP373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP424158085537 : Nat.Prime 424158085537 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 1571, 2812421]
  · decide
  · simp [certP2, certP3, certP1571, certP2812421]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1165586419055677 : Nat.Prime 1165586419055677 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 229, 424158085537]
  · decide
  · simp [certP2, certP3, certP229, certP424158085537]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP920892530930480616037 : Nat.Prime 920892530930480616037 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 65839, 1165586419055677]
  · decide
  · simp [certP2, certP3, certP65839, certP1165586419055677]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1342 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1342*q^2) := by
  apply repeatCertificate 1342 2 671 241127 600 671 1 [(2,4), (17,1), (17489,1), (506461,1), (920892530930480616037,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP17489, certP506461, certP920892530930480616037]
  · decide +kernel
private theorem certP43661 : Nat.Prime 43661 := by norm_num
private theorem certP44497 : Nat.Prime 44497 := by norm_num
private theorem certP477329 : Nat.Prime 477329 := by norm_num
private theorem certP3242018569 : Nat.Prime 3242018569 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 283, 477329]
  · decide
  · simp [certP2, certP3, certP283, certP477329]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3539 : Nat.Prime 3539 := by norm_num
private theorem certP95214084127 : Nat.Prime 95214084127 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 7, 7, 7, 17, 769, 3539]
  · decide
  · simp [certP2, certP3, certP7, certP17, certP769, certP3539]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP58651875822233 : Nat.Prime 58651875822233 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 11, 95214084127]
  · decide
  · simp [certP2, certP7, certP11, certP95214084127]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1343 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1343*q^2) := by
  apply repeatCertificate 1343 1 1343 482254 1248 1343 1 [(2,4), (37,1), (43661,1), (44497,1), (3242018569,1), (58651875822233,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP43661, certP44497, certP3242018569, certP58651875822233]
  · decide +kernel
private theorem certP334133 : Nat.Prime 334133 := by norm_num
private theorem certP612637 : Nat.Prime 612637 := by norm_num
private theorem certP23173 : Nat.Prime 23173 := by norm_num
private theorem certP2793412459 : Nat.Prime 2793412459 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 37, 181, 23173]
  · decide
  · simp [certP2, certP3, certP37, certP181, certP23173]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP67041899017 : Nat.Prime 67041899017 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 2793412459]
  · decide
  · simp [certP2, certP3, certP2793412459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1344 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1344*q^2) := by
  apply repeatCertificate 1344 2 672 241127 384 913217421312 6 [(5,1), (13,1), (334133,1), (612637,1), (67041899017,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP13, certP334133, certP612637, certP67041899017]
  · decide +kernel
theorem range1281_1344 (s : ℕ) (lo : 1281 ≤ s) (hi : s ≤ 1344) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row1281
  · exact row1282
  · exact row1283
  · exact row1284
  · exact row1285
  · exact row1286
  · exact row1287
  · exact row1288
  · exact row1289
  · exact row1290
  · exact row1291
  · exact row1292
  · exact row1293
  · exact row1294
  · exact row1295
  · exact row1296
  · exact row1297
  · exact row1298
  · exact row1299
  · exact row1300
  · exact row1301
  · exact row1302
  · exact row1303
  · exact row1304
  · exact row1305
  · exact row1306
  · exact row1307
  · exact row1308
  · exact row1309
  · exact row1310
  · exact row1311
  · exact row1312
  · exact row1313
  · exact row1314
  · exact row1315
  · exact row1316
  · exact row1317
  · exact row1318
  · exact row1319
  · exact row1320
  · exact row1321
  · exact row1322
  · exact row1323
  · exact row1324
  · exact row1325
  · exact row1326
  · exact row1327
  · exact row1328
  · exact row1329
  · exact row1330
  · exact row1331
  · exact row1332
  · exact row1333
  · exact row1334
  · exact row1335
  · exact row1336
  · exact row1337
  · exact row1338
  · exact row1339
  · exact row1340
  · exact row1341
  · exact row1342
  · exact row1343
  · exact row1344
end TotientCounterexample.RepeatedRange_1281_1344
#print axioms TotientCounterexample.RepeatedRange_1281_1344.range1281_1344
