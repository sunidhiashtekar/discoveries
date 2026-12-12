import Repeated
namespace TotientCounterexample.RepeatedRange_129_192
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
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP5669 : Nat.Prime 5669 := by norm_num
private theorem certP5011 : Nat.Prime 5011 := by norm_num
private theorem certP285667 : Nat.Prime 285667 := by norm_num
private theorem certP1714003 : Nat.Prime 1714003 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 285667]
  · decide
  · simp [certP2, certP3, certP285667]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP149993 : Nat.Prime 149993 := by norm_num
private theorem certP38648106986003071 : Nat.Prime 38648106986003071 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 5011, 1714003, 149993]
  · decide
  · simp [certP2, certP3, certP5, certP5011, certP1714003, certP149993]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP231888641916018427 : Nat.Prime 231888641916018427 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 38648106986003071]
  · decide
  · simp [certP2, certP3, certP38648106986003071]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP268173649048469326383253 : Nat.Prime 268173649048469326383253 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 17, 5669, 231888641916018427]
  · decide
  · simp [certP2, certP3, certP17, certP5669, certP231888641916018427]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1050168009673805882116818749 : Nat.Prime 1050168009673805882116818749 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 89, 268173649048469326383253]
  · decide
  · simp [certP2, certP11, certP89, certP268173649048469326383253]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row129 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (129*q^2) := by
  apply repeatCertificate 129 1 129 482254 84 10449 5 [(2,4), (5,1), (1050168009673805882116818749,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP1050168009673805882116818749]
  · decide +kernel
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP199 : Nat.Prime 199 := by norm_num
private theorem certP23993 : Nat.Prime 23993 := by norm_num
private theorem certP152099880593 : Nat.Prime 152099880593 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 11, 181, 199, 23993]
  · decide
  · simp [certP2, certP11, certP181, certP199, certP23993]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1831 : Nat.Prime 1831 := by norm_num
private theorem certP3947 : Nat.Prime 3947 := by norm_num
private theorem certP533399 : Nat.Prime 533399 := by norm_num
private theorem certP126319551181 : Nat.Prime 126319551181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 3947, 533399]
  · decide
  · simp [certP2, certP3, certP5, certP3947, certP533399]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP59210521142377217 : Nat.Prime 59210521142377217 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 1831, 126319551181]
  · decide
  · simp [certP2, certP1831, certP126319551181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row130 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (130*q^2) := by
  apply repeatCertificate 130 2 65 241127 48 65 1 [(2,4), (152099880593,1), (59210521142377217,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP152099880593, certP59210521142377217]
  · decide +kernel
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP2927 : Nat.Prime 2927 := by norm_num
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP330103 : Nat.Prime 330103 := by norm_num
private theorem certP1320413 : Nat.Prime 1320413 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 330103]
  · decide
  · simp [certP2, certP330103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP121477997 : Nat.Prime 121477997 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 1320413]
  · decide
  · simp [certP2, certP23, certP1320413]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23561 : Nat.Prime 23561 := by norm_num
private theorem certP2293 : Nat.Prime 2293 := by norm_num
private theorem certP3271 : Nat.Prime 3271 := by norm_num
private theorem certP75004031 : Nat.Prime 75004031 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 2293, 3271]
  · decide
  · simp [certP2, certP5, certP2293, certP3271]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13436545109925023262477562537 : Nat.Prime 13436545109925023262477562537 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 3, 3, 11, 2927, 121477997, 23561, 75004031]
  · decide
  · simp [certP2, certP3, certP11, certP2927, certP121477997, certP23561, certP75004031]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row131 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (131*q^2) := by
  apply repeatCertificate 131 1 131 482254 130 131 1 [(2,4), (113,1), (13436545109925023262477562537,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP13436545109925023262477562537]
  · decide +kernel
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP313 : Nat.Prime 313 := by norm_num
private theorem certP6997 : Nat.Prime 6997 := by norm_num
private theorem certP431797 : Nat.Prime 431797 := by norm_num
private theorem certP532949 : Nat.Prime 532949 := by norm_num
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP457 : Nat.Prime 457 := by norm_num
private theorem certP1932197 : Nat.Prime 1932197 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 151, 457]
  · decide
  · simp [certP2, certP7, certP151, certP457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row132 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (132*q^2) := by
  apply repeatCertificate 132 2 66 241127 40 16896 9 [(13,1), (37,1), (313,1), (6997,1), (431797,1), (532949,1), (1932197,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP37, certP313, certP6997, certP431797, certP532949, certP1932197]
  · decide +kernel
private theorem certP9257 : Nat.Prime 9257 := by norm_num
private theorem certP133157 : Nat.Prime 133157 := by norm_num
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP64577 : Nat.Prime 64577 := by norm_num
private theorem certP11623861 : Nat.Prime 11623861 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 64577]
  · decide
  · simp [certP2, certP3, certP5, certP64577]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2696735753 : Nat.Prime 2696735753 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 29, 11623861]
  · decide
  · simp [certP2, certP29, certP11623861]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1171 : Nat.Prime 1171 := by norm_num
private theorem certP1852523 : Nat.Prime 1852523 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 113, 1171]
  · decide
  · simp [certP2, certP7, certP113, certP1171]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP59280737 : Nat.Prime 59280737 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 1852523]
  · decide
  · simp [certP2, certP1852523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1778422111 : Nat.Prime 1778422111 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 59280737]
  · decide
  · simp [certP2, certP3, certP5, certP59280737]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP263206472429 : Nat.Prime 263206472429 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 37, 1778422111]
  · decide
  · simp [certP2, certP37, certP1778422111]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row133 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (133*q^2) := by
  apply repeatCertificate 133 1 133 482254 108 133 1 [(2,4), (9257,1), (133157,1), (2696735753,1), (263206472429,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP9257, certP133157, certP2696735753, certP263206472429]
  · decide +kernel
private theorem certP1129 : Nat.Prime 1129 := by norm_num
private theorem certP1693 : Nat.Prime 1693 := by norm_num
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP1871 : Nat.Prime 1871 := by norm_num
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP887 : Nat.Prime 887 := by norm_num
private theorem certP73752277 : Nat.Prime 73752277 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 13, 13, 41, 887]
  · decide
  · simp [certP2, certP3, certP13, certP41, certP887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1103924082137 : Nat.Prime 1103924082137 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 1871, 73752277]
  · decide
  · simp [certP2, certP1871, certP73752277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15442396572344923681 : Nat.Prime 15442396572344923681 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 3, 5, 151, 193, 1103924082137]
  · decide
  · simp [certP2, certP3, certP5, certP151, certP193, certP1103924082137]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2928125468461755048696497 : Nat.Prime 2928125468461755048696497 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 1693, 15442396572344923681]
  · decide
  · simp [certP2, certP7, certP1693, certP15442396572344923681]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row134 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (134*q^2) := by
  apply repeatCertificate 134 2 67 241127 66 67 1 [(2,4), (5,1), (1129,1), (2928125468461755048696497,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP1129, certP2928125468461755048696497]
  · decide +kernel
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP447521 : Nat.Prime 447521 := by norm_num
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP1213 : Nat.Prime 1213 := by norm_num
private theorem certP5051 : Nat.Prime 5051 := by norm_num
private theorem certP7222931 : Nat.Prime 7222931 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 11, 13, 5051]
  · decide
  · simp [certP2, certP5, certP11, certP13, certP5051]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5561656871 : Nat.Prime 5561656871 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 7, 11, 7222931]
  · decide
  · simp [certP2, certP5, certP7, certP11, certP7222931]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP40477738707139 : Nat.Prime 40477738707139 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 1213, 5561656871]
  · decide
  · simp [certP2, certP3, certP1213, certP5561656871]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP86622360833277461 : Nat.Prime 86622360833277461 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 107, 40477738707139]
  · decide
  · simp [certP2, certP5, certP107, certP40477738707139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row135 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (135*q^2) := by
  apply repeatCertificate 135 1 135 482254 72 885735 4 [(2,4), (13,1), (97,1), (447521,1), (86622360833277461,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP97, certP447521, certP86622360833277461]
  · decide +kernel
private theorem certP1289 : Nat.Prime 1289 := by norm_num
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP797 : Nat.Prime 797 := by norm_num
private theorem certP1570091 : Nat.Prime 1570091 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 197, 797]
  · decide
  · simp [certP2, certP5, certP197, certP797]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP48572335177 : Nat.Prime 48572335177 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 1289, 1570091]
  · decide
  · simp [certP2, certP3, certP1289, certP1570091]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP8627 : Nat.Prime 8627 := by norm_num
private theorem certP66617 : Nat.Prime 66617 := by norm_num
private theorem certP65516353927 : Nat.Prime 65516353927 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 19, 8627, 66617]
  · decide
  · simp [certP2, certP3, certP19, certP8627, certP66617]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8910224134073 : Nat.Prime 8910224134073 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 65516353927]
  · decide
  · simp [certP2, certP17, certP65516353927]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row136 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (136*q^2) := by
  apply repeatCertificate 136 2 68 241127 64 278528 7 [(5,1), (29,1), (48572335177,1), (8910224134073,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP29, certP48572335177, certP8910224134073]
  · decide +kernel
private theorem certP6397 : Nat.Prime 6397 := by norm_num
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP249728597 : Nat.Prime 249728597 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 13, 13, 157, 181]
  · decide
  · simp [certP2, certP13, certP157, certP181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1409 : Nat.Prime 1409 := by norm_num
private theorem certP3613 : Nat.Prime 3613 := by norm_num
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP47093 : Nat.Prime 47093 := by norm_num
private theorem certP4657686073 : Nat.Prime 4657686073 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 13, 317, 47093]
  · decide
  · simp [certP2, certP3, certP13, certP317, certP47093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1138126160279248369 : Nat.Prime 1138126160279248369 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 1409, 3613, 4657686073]
  · decide
  · simp [certP2, certP3, certP1409, certP3613, certP4657686073]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row137 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (137*q^2) := by
  apply repeatCertificate 137 1 137 482254 136 137 1 [(2,4), (6397,1), (249728597,1), (1138126160279248369,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP6397, certP249728597, certP1138126160279248369]
  · decide +kernel
private theorem certP25537 : Nat.Prime 25537 := by norm_num
private theorem certP205763 : Nat.Prime 205763 := by norm_num
private theorem certP383130707 : Nat.Prime 383130707 := by
  apply prime_of_lucas_residues _ 7 [2, 7, 7, 19, 205763]
  · decide
  · simp [certP2, certP7, certP19, certP205763]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP383 : Nat.Prime 383 := by norm_num
private theorem certP4363 : Nat.Prime 4363 := by norm_num
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP1207387 : Nat.Prime 1207387 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 3, 29, 257]
  · decide
  · simp [certP2, certP3, certP29, certP257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4035157382447 : Nat.Prime 4035157382447 := by
  apply prime_of_lucas_residues _ 5 [2, 383, 4363, 1207387]
  · decide
  · simp [certP2, certP383, certP4363, certP1207387]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP371038248190365240006961 : Nat.Prime 371038248190365240006961 := by
  apply prime_of_lucas_residues _ 21 [2, 2, 2, 2, 3, 5, 383130707, 4035157382447]
  · decide
  · simp [certP2, certP3, certP5, certP383130707, certP4035157382447]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row138 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (138*q^2) := by
  apply repeatCertificate 138 2 69 241127 44 69 1 [(2,4), (25537,1), (371038248190365240006961,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP25537, certP371038248190365240006961]
  · decide +kernel
private theorem certP349 : Nat.Prime 349 := by norm_num
private theorem certP28181 : Nat.Prime 28181 := by norm_num
private theorem certP73045153 : Nat.Prime 73045153 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 3, 3, 3, 28181]
  · decide
  · simp [certP2, certP3, certP28181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP42366188741 : Nat.Prime 42366188741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 29, 73045153]
  · decide
  · simp [certP2, certP5, certP29, certP73045153]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP32119 : Nat.Prime 32119 := by norm_num
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP4733 : Nat.Prime 4733 := by norm_num
private theorem certP11415997 : Nat.Prime 11415997 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 3, 3, 67, 4733]
  · decide
  · simp [certP2, certP3, certP67, certP4733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26070265983417301 : Nat.Prime 26070265983417301 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 3, 5, 5, 79, 32119, 11415997]
  · decide
  · simp [certP2, certP3, certP5, certP79, certP32119, certP11415997]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row139 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (139*q^2) := by
  apply repeatCertificate 139 1 139 482254 138 139 1 [(2,4), (5,1), (349,1), (42366188741,1), (26070265983417301,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP349, certP42366188741, certP26070265983417301]
  · decide +kernel
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP1907 : Nat.Prime 1907 := by norm_num
private theorem certP603821 : Nat.Prime 603821 := by norm_num
private theorem certP591744581 : Nat.Prime 591744581 := by
  apply prime_of_lucas_residues _ 12 [2, 2, 5, 7, 7, 603821]
  · decide
  · simp [certP2, certP5, certP7, certP603821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP683 : Nat.Prime 683 := by norm_num
private theorem certP1163 : Nat.Prime 1163 := by norm_num
private theorem certP451178873 : Nat.Prime 451178873 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 71, 683, 1163]
  · decide
  · simp [certP2, certP71, certP683, certP1163]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6286810334912677456578469 : Nat.Prime 6286810334912677456578469 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 7, 7, 7, 1907, 591744581, 451178873]
  · decide
  · simp [certP2, certP3, certP7, certP1907, certP591744581, certP451178873]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row140 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (140*q^2) := by
  apply repeatCertificate 140 2 70 241127 48 17920 9 [(109,1), (6286810334912677456578469,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP109, certP6286810334912677456578469]
  · decide +kernel
private theorem certP281 : Nat.Prime 281 := by norm_num
private theorem certP19889 : Nat.Prime 19889 := by norm_num
private theorem certP1561519 : Nat.Prime 1561519 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 3, 3, 3, 3, 3, 3, 3, 7, 17]
  · decide
  · simp [certP2, certP3, certP7, certP17]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15615191 : Nat.Prime 15615191 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 1561519]
  · decide
  · simp [certP2, certP5, certP1561519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP97847 : Nat.Prime 97847 := by norm_num
private theorem certP94520203 : Nat.Prime 94520203 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 23, 97847]
  · decide
  · simp [certP2, certP3, certP7, certP23, certP97847]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3969848527 : Nat.Prime 3969848527 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 94520203]
  · decide
  · simp [certP2, certP3, certP7, certP94520203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1349748499181 : Nat.Prime 1349748499181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 17, 3969848527]
  · decide
  · simp [certP2, certP5, certP17, certP3969848527]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP58686895663905919804606661 : Nat.Prime 58686895663905919804606661 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 5, 7, 19889, 15615191, 1349748499181]
  · decide
  · simp [certP2, certP5, certP7, certP19889, certP15615191, certP1349748499181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row141 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (141*q^2) := by
  apply repeatCertificate 141 1 141 482254 92 141 1 [(2,4), (37,1), (281,1), (58686895663905919804606661,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP281, certP58686895663905919804606661]
  · decide +kernel
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP2557 : Nat.Prime 2557 := by norm_num
private theorem certP32341 : Nat.Prime 32341 := by norm_num
private theorem certP648217 : Nat.Prime 648217 := by norm_num
private theorem certP2592869 : Nat.Prime 2592869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 648217]
  · decide
  · simp [certP2, certP648217]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP114086237 : Nat.Prime 114086237 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 2592869]
  · decide
  · simp [certP2, certP11, certP2592869]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1009 : Nat.Prime 1009 := by norm_num
private theorem certP11197 : Nat.Prime 11197 := by norm_num
private theorem certP10439142253 : Nat.Prime 10439142253 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 7, 11, 1009, 11197]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP1009, certP11197]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP41756569013 : Nat.Prime 41756569013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 10439142253]
  · decide
  · simp [certP2, certP10439142253]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row142 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (142*q^2) := by
  apply repeatCertificate 142 2 71 241127 70 71 1 [(2,4), (53,1), (2557,1), (32341,1), (114086237,1), (41756569013,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP2557, certP32341, certP114086237, certP41756569013]
  · decide +kernel
private theorem certP397 : Nat.Prime 397 := by norm_num
private theorem certP1009201 : Nat.Prime 1009201 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 5, 5, 29, 29]
  · decide
  · simp [certP2, certP3, certP5, certP29]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP211 : Nat.Prime 211 := by norm_num
private theorem certP1223 : Nat.Prime 1223 := by norm_num
private theorem certP11354333 : Nat.Prime 11354333 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 211, 1223]
  · decide
  · simp [certP2, certP11, certP211, certP1223]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2693 : Nat.Prime 2693 := by norm_num
private theorem certP315011 : Nat.Prime 315011 := by norm_num
private theorem certP2504254287097 : Nat.Prime 2504254287097 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 41, 2693, 315011]
  · decide
  · simp [certP2, certP3, certP41, certP2693, certP315011]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row143 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (143*q^2) := by
  apply repeatCertificate 143 1 143 482254 120 143 1 [(2,4), (113,1), (397,1), (1009201,1), (11354333,1), (2504254287097,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP397, certP1009201, certP11354333, certP2504254287097]
  · decide +kernel
private theorem certP27337 : Nat.Prime 27337 := by norm_num
private theorem certP1312177 : Nat.Prime 1312177 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 27337]
  · decide
  · simp [certP2, certP3, certP27337]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP7069 : Nat.Prime 7069 := by norm_num
private theorem certP19726242433 : Nat.Prime 19726242433 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 13, 13, 43, 7069]
  · decide
  · simp [certP2, certP3, certP13, certP43, certP7069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP36769715895113 : Nat.Prime 36769715895113 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 233, 19726242433]
  · decide
  · simp [certP2, certP233, certP19726242433]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row144 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (144*q^2) := by
  apply repeatCertificate 144 2 72 241127 48 1528823808 7 [(5,1), (37,1), (1312177,1), (36769715895113,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP37, certP1312177, certP36769715895113]
  · decide +kernel
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP2341 : Nat.Prime 2341 := by norm_num
private theorem certP541 : Nat.Prime 541 := by norm_num
private theorem certP455603 : Nat.Prime 455603 := by norm_num
private theorem certP39181859 : Nat.Prime 39181859 := by
  apply prime_of_lucas_residues _ 2 [2, 43, 455603]
  · decide
  · simp [certP2, certP43, certP455603]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2591 : Nat.Prime 2591 := by norm_num
private theorem certP172687 : Nat.Prime 172687 := by norm_num
private theorem certP289935947017 : Nat.Prime 289935947017 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 3, 2591, 172687]
  · decide
  · simp [certP2, certP3, certP2591, certP172687]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP368753046163373787013381 : Nat.Prime 368753046163373787013381 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 541, 39181859, 289935947017]
  · decide
  · simp [certP2, certP3, certP5, certP541, certP39181859, certP289935947017]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row145 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (145*q^2) := by
  apply repeatCertificate 145 1 145 482254 112 145 1 [(2,4), (17,1), (73,1), (2341,1), (368753046163373787013381,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP73, certP2341, certP368753046163373787013381]
  · decide +kernel
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP96443 : Nat.Prime 96443 := by norm_num
private theorem certP176104919 : Nat.Prime 176104919 := by
  apply prime_of_lucas_residues _ 7 [2, 11, 83, 96443]
  · decide
  · simp [certP2, certP11, certP83, certP96443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP35925403477 : Nat.Prime 35925403477 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 17, 176104919]
  · decide
  · simp [certP2, certP3, certP17, certP176104919]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1373 : Nat.Prime 1373 := by norm_num
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP1087 : Nat.Prime 1087 := by norm_num
private theorem certP14669 : Nat.Prime 14669 := by norm_num
private theorem certP31890407 : Nat.Prime 31890407 := by
  apply prime_of_lucas_residues _ 5 [2, 1087, 14669]
  · decide
  · simp [certP2, certP1087, certP14669]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP191342443 : Nat.Prime 191342443 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 31890407]
  · decide
  · simp [certP2, certP3, certP31890407]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP606938229197 : Nat.Prime 606938229197 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 61, 191342443]
  · decide
  · simp [certP2, certP13, certP61, certP191342443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP649994427176235181 : Nat.Prime 649994427176235181 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 5, 13, 1373, 606938229197]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP1373, certP606938229197]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row146 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (146*q^2) := by
  apply repeatCertificate 146 2 73 241127 72 73 1 [(2,4), (35925403477,1), (649994427176235181,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP35925403477, certP649994427176235181]
  · decide +kernel
private theorem certP769 : Nat.Prime 769 := by norm_num
private theorem certP736147 : Nat.Prime 736147 := by norm_num
private theorem certP353350561 : Nat.Prime 353350561 := by
  apply prime_of_lucas_residues _ 26 [2, 2, 2, 2, 2, 3, 5, 736147]
  · decide
  · simp [certP2, certP3, certP5, certP736147]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP40897 : Nat.Prime 40897 := by norm_num
private theorem certP31722003433 : Nat.Prime 31722003433 := by
  apply prime_of_lucas_residues _ 30 [2, 2, 2, 3, 3, 3, 3, 3, 3, 7, 19, 40897]
  · decide
  · simp [certP2, certP3, certP7, certP19, certP40897]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row147 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (147*q^2) := by
  apply repeatCertificate 147 1 147 482254 84 28588707 5 [(2,4), (313,1), (769,1), (353350561,1), (31722003433,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP313, certP769, certP353350561, certP31722003433]
  · decide +kernel
private theorem certP1601 : Nat.Prime 1601 := by norm_num
private theorem certP2153 : Nat.Prime 2153 := by norm_num
private theorem certP647263 : Nat.Prime 647263 := by norm_num
private theorem certP886511 : Nat.Prime 886511 := by norm_num
private theorem certP505311271 : Nat.Prime 505311271 := by
  apply prime_of_lucas_residues _ 12 [2, 3, 5, 19, 886511]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP886511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP479035084909 : Nat.Prime 479035084909 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 79, 505311271]
  · decide
  · simp [certP2, certP3, certP79, certP505311271]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33486662105653039237 : Nat.Prime 33486662105653039237 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 647263, 479035084909]
  · decide
  · simp [certP2, certP3, certP647263, certP479035084909]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row148 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (148*q^2) := by
  apply repeatCertificate 148 2 74 241127 72 18944 9 [(13,1), (1601,1), (2153,1), (33486662105653039237,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP1601, certP2153, certP33486662105653039237]
  · decide +kernel
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP3221 : Nat.Prime 3221 := by norm_num
private theorem certP3111487 : Nat.Prime 3111487 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 23, 3221]
  · decide
  · simp [certP2, certP3, certP7, certP23, certP3221]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP647189297 : Nat.Prime 647189297 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 13, 3111487]
  · decide
  · simp [certP2, certP13, certP3111487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3883135783 : Nat.Prime 3883135783 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 647189297]
  · decide
  · simp [certP2, certP3, certP647189297]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1770709917049 : Nat.Prime 1770709917049 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 19, 3883135783]
  · decide
  · simp [certP2, certP3, certP19, certP3883135783]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP179 : Nat.Prime 179 := by norm_num
private theorem certP7621 : Nat.Prime 7621 := by norm_num
private theorem certP4886417539 : Nat.Prime 4886417539 := by
  apply prime_of_lucas_residues _ 10 [2, 3, 3, 179, 199, 7621]
  · decide
  · simp [certP2, certP3, certP179, certP199, certP7621]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3342309596677 : Nat.Prime 3342309596677 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 19, 4886417539]
  · decide
  · simp [certP2, certP3, certP19, certP4886417539]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP815523541589189 : Nat.Prime 815523541589189 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 61, 3342309596677]
  · decide
  · simp [certP2, certP61, certP3342309596677]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row149 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (149*q^2) := by
  apply repeatCertificate 149 1 149 482254 148 149 1 [(2,4), (5,1), (353,1), (1770709917049,1), (815523541589189,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP353, certP1770709917049, certP815523541589189]
  · decide +kernel
private theorem certP337 : Nat.Prime 337 := by norm_num
private theorem certP307 : Nat.Prime 307 := by norm_num
private theorem certP5054449 : Nat.Prime 5054449 := by
  apply prime_of_lucas_residues _ 29 [2, 2, 2, 2, 3, 7, 7, 7, 307]
  · decide
  · simp [certP2, certP3, certP7, certP307]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP202177961 : Nat.Prime 202177961 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5054449]
  · decide
  · simp [certP2, certP5, certP5054449]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP163 : Nat.Prime 163 := by norm_num
private theorem certP22369 : Nat.Prime 22369 := by norm_num
private theorem certP56879893201 : Nat.Prime 56879893201 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 5, 5, 13, 163, 22369]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP163, certP22369]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row150 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (150*q^2) := by
  apply repeatCertificate 150 2 75 241127 40 46875 3 [(2,4), (29,1), (157,1), (337,1), (202177961,1), (56879893201,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP157, certP337, certP202177961, certP56879893201]
  · decide +kernel
private theorem certP563 : Nat.Prime 563 := by norm_num
private theorem certP1362461 : Nat.Prime 1362461 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 11, 11, 563]
  · decide
  · simp [certP2, certP5, certP11, certP563]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP784777537 : Nat.Prime 784777537 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 3, 3, 1362461]
  · decide
  · simp [certP2, certP3, certP1362461]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP8707 : Nat.Prime 8707 := by norm_num
private theorem certP118453 : Nat.Prime 118453 := by norm_num
private theorem certP1895249 : Nat.Prime 1895249 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 118453]
  · decide
  · simp [certP2, certP118453]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2410756729 : Nat.Prime 2410756729 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 53, 1895249]
  · decide
  · simp [certP2, certP3, certP53, certP1895249]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7545668561771 : Nat.Prime 7545668561771 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 313, 2410756729]
  · decide
  · simp [certP2, certP5, certP313, certP2410756729]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15505232135492262893 : Nat.Prime 15505232135492262893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 59, 8707, 7545668561771]
  · decide
  · simp [certP2, certP59, certP8707, certP7545668561771]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row151 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (151*q^2) := by
  apply repeatCertificate 151 1 151 482254 150 151 1 [(2,4), (13,1), (17,1), (784777537,1), (15505232135492262893,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP17, certP784777537, certP15505232135492262893]
  · decide +kernel
private theorem certP1181 : Nat.Prime 1181 := by norm_num
private theorem certP16411177 : Nat.Prime 16411177 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 193, 1181]
  · decide
  · simp [certP2, certP3, certP193, certP1181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP577 : Nat.Prime 577 := by norm_num
private theorem certP1103 : Nat.Prime 1103 := by norm_num
private theorem certP1272863 : Nat.Prime 1272863 := by
  apply prime_of_lucas_residues _ 5 [2, 577, 1103]
  · decide
  · simp [certP2, certP577, certP1103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP39631 : Nat.Prime 39631 := by norm_num
private theorem certP1426717 : Nat.Prime 1426717 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 39631]
  · decide
  · simp [certP2, certP3, certP39631]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8560303 : Nat.Prime 8560303 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 1426717]
  · decide
  · simp [certP2, certP3, certP1426717]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3595710675971371 : Nat.Prime 3595710675971371 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 11, 1272863, 8560303]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP1272863, certP8560303]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1510198483907975821 : Nat.Prime 1510198483907975821 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 7, 3595710675971371]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP3595710675971371]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row152 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (152*q^2) := by
  apply repeatCertificate 152 2 76 241127 72 1245184 8 [(16411177,1), (1510198483907975821,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP16411177, certP1510198483907975821]
  · decide +kernel
private theorem certP1237 : Nat.Prime 1237 := by norm_num
private theorem certP1483 : Nat.Prime 1483 := by norm_num
private theorem certP192667 : Nat.Prime 192667 := by norm_num
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP743 : Nat.Prime 743 := by norm_num
private theorem certP38465111 : Nat.Prime 38465111 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 31, 167, 743]
  · decide
  · simp [certP2, certP5, certP31, certP167, certP743]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP230790667 : Nat.Prime 230790667 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 38465111]
  · decide
  · simp [certP2, certP3, certP38465111]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20309578697 : Nat.Prime 20309578697 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 230790667]
  · decide
  · simp [certP2, certP11, certP230790667]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1334680257899773899911 : Nat.Prime 1334680257899773899911 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 23, 1483, 192667, 20309578697]
  · decide
  · simp [certP2, certP5, certP23, certP1483, certP192667, certP20309578697]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP186855236105968345987541 : Nat.Prime 186855236105968345987541 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 5, 7, 1334680257899773899911]
  · decide
  · simp [certP2, certP5, certP7, certP1334680257899773899911]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row153 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (153*q^2) := by
  apply repeatCertificate 153 1 153 482254 96 12393 3 [(2,4), (41,1), (1237,1), (186855236105968345987541,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP1237, certP186855236105968345987541]
  · decide +kernel
private theorem certP499 : Nat.Prime 499 := by norm_num
private theorem certP3766453 : Nat.Prime 3766453 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 17, 37, 499]
  · decide
  · simp [certP2, certP3, certP17, certP37, certP499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7556957 : Nat.Prime 7556957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 41, 59, 71]
  · decide
  · simp [certP2, certP11, certP41, certP59, certP71]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP271 : Nat.Prime 271 := by norm_num
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP288839 : Nat.Prime 288839 := by norm_num
private theorem certP31087741571 : Nat.Prime 31087741571 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 47, 229, 288839]
  · decide
  · simp [certP2, certP5, certP47, certP229, certP288839]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP673982237259281 : Nat.Prime 673982237259281 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 271, 31087741571]
  · decide
  · simp [certP2, certP5, certP271, certP31087741571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row154 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (154*q^2) := by
  apply repeatCertificate 154 2 77 241127 60 77 1 [(2,4), (3766453,1), (7556957,1), (673982237259281,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP3766453, certP7556957, certP673982237259281]
  · decide +kernel
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP30559 : Nat.Prime 30559 := by norm_num
private theorem certP8556521 : Nat.Prime 8556521 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 7, 30559]
  · decide
  · simp [certP2, certP5, certP7, certP30559]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26557 : Nat.Prime 26557 := by norm_num
private theorem certP3704170361 : Nat.Prime 3704170361 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 11, 317, 26557]
  · decide
  · simp [certP2, certP5, certP11, certP317, certP26557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row155 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (155*q^2) := by
  apply repeatCertificate 155 1 155 482254 120 96875 5 [(2,4), (37,1), (73,1), (137,1), (241,1), (797,1), (8556521,1), (3704170361,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP73, certP137, certP241, certP797, certP8556521, certP3704170361]
  · decide +kernel
private theorem certP3413 : Nat.Prime 3413 := by norm_num
private theorem certP35851 : Nat.Prime 35851 := by norm_num
private theorem certP5592757 : Nat.Prime 5592757 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 35851]
  · decide
  · simp [certP2, certP3, certP13, certP35851]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP1372991 : Nat.Prime 1372991 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 31, 43, 103]
  · decide
  · simp [certP2, certP5, certP31, certP43, certP103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1782966112601 : Nat.Prime 1782966112601 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 43, 151, 1372991]
  · decide
  · simp [certP2, certP5, certP43, certP151, certP1372991]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row156 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (156*q^2) := by
  apply repeatCertificate 156 2 78 241127 48 1617408 9 [(337,1), (3413,1), (5592757,1), (1782966112601,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP337, certP3413, certP5592757, certP1782966112601]
  · decide +kernel
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP1069 : Nat.Prime 1069 := by norm_num
private theorem certP2089 : Nat.Prime 2089 := by norm_num
private theorem certP63208963 : Nat.Prime 63208963 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 41, 41, 2089]
  · decide
  · simp [certP2, certP3, certP41, certP2089]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5135348989973 : Nat.Prime 5135348989973 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 19, 1069, 63208963]
  · decide
  · simp [certP2, certP19, certP1069, certP63208963]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10391 : Nat.Prime 10391 := by norm_num
private theorem certP14713 : Nat.Prime 14713 := by norm_num
private theorem certP6421076887 : Nat.Prime 6421076887 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 10391, 14713]
  · decide
  · simp [certP2, certP3, certP7, certP10391, certP14713]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6010127966233 : Nat.Prime 6010127966233 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 13, 6421076887]
  · decide
  · simp [certP2, certP3, certP13, certP6421076887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row157 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (157*q^2) := by
  apply repeatCertificate 157 1 157 482254 156 157 1 [(2,4), (101,1), (1009,1), (5135348989973,1), (6010127966233,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP101, certP1009, certP5135348989973, certP6010127966233]
  · decide +kernel
private theorem certP632381 : Nat.Prime 632381 := by norm_num
private theorem certP1264763 : Nat.Prime 1264763 := by
  apply prime_of_lucas_residues _ 2 [2, 632381]
  · decide
  · simp [certP2, certP632381]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP45531469 : Nat.Prime 45531469 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 1264763]
  · decide
  · simp [certP2, certP3, certP1264763]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5463776281 : Nat.Prime 5463776281 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 5, 45531469]
  · decide
  · simp [certP2, certP3, certP5, certP45531469]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5507486491249 : Nat.Prime 5507486491249 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 2, 3, 3, 7, 5463776281]
  · decide
  · simp [certP2, certP3, certP7, certP5463776281]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3347 : Nat.Prime 3347 := by norm_num
private theorem certP15887 : Nat.Prime 15887 := by norm_num
private theorem certP45893 : Nat.Prime 45893 := by norm_num
private theorem certP5827447620201877 : Nat.Prime 5827447620201877 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 199, 3347, 15887, 45893]
  · decide
  · simp [certP2, certP3, certP199, certP3347, certP15887, certP45893]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row158 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (158*q^2) := by
  apply repeatCertificate 158 2 79 241127 78 79 1 [(2,4), (5507486491249,1), (5827447620201877,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5507486491249, certP5827447620201877]
  · decide +kernel
private theorem certP11489 : Nat.Prime 11489 := by norm_num
private theorem certP727 : Nat.Prime 727 := by norm_num
private theorem certP28051 : Nat.Prime 28051 := by norm_num
private theorem certP8157230801 : Nat.Prime 8157230801 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 5, 727, 28051]
  · decide
  · simp [certP2, certP5, certP727, certP28051]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9161 : Nat.Prime 9161 := by norm_num
private theorem certP28927 : Nat.Prime 28927 := by norm_num
private theorem certP889505251 : Nat.Prime 889505251 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 5, 5, 41, 28927]
  · decide
  · simp [certP2, certP3, certP5, certP41, certP28927]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2118676977146861 : Nat.Prime 2118676977146861 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 13, 9161, 889505251]
  · decide
  · simp [certP2, certP5, certP13, certP9161, certP889505251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row159 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (159*q^2) := by
  apply repeatCertificate 159 1 159 482254 104 159 1 [(2,4), (5,1), (11489,1), (8157230801,1), (2118676977146861,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP11489, certP8157230801, certP2118676977146861]
  · decide +kernel
private theorem certP11549 : Nat.Prime 11549 := by norm_num
private theorem certP665897 : Nat.Prime 665897 := by norm_num
private theorem certP449 : Nat.Prime 449 := by norm_num
private theorem certP311 : Nat.Prime 311 := by norm_num
private theorem certP1201 : Nat.Prime 1201 := by norm_num
private theorem certP1721 : Nat.Prime 1721 := by norm_num
private theorem certP25712497241 : Nat.Prime 25712497241 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 311, 1201, 1721]
  · decide
  · simp [certP2, certP5, certP311, certP1201, certP1721]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP46179645044837 : Nat.Prime 46179645044837 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 449, 25712497241]
  · decide
  · simp [certP2, certP449, certP25712497241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row160 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (160*q^2) := by
  apply repeatCertificate 160 2 80 241127 64 83886080 6 [(11549,1), (665897,1), (46179645044837,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP11549, certP665897, certP46179645044837]
  · decide +kernel
private theorem certP1801 : Nat.Prime 1801 := by norm_num
private theorem certP2137 : Nat.Prime 2137 := by norm_num
private theorem certP14447 : Nat.Prime 14447 := by norm_num
private theorem certP647 : Nat.Prime 647 := by norm_num
private theorem certP3463 : Nat.Prime 3463 := by norm_num
private theorem certP11491 : Nat.Prime 11491 := by norm_num
private theorem certP3861942967651 : Nat.Prime 3861942967651 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 5, 647, 3463, 11491]
  · decide
  · simp [certP2, certP3, certP5, certP647, certP3463, certP11491]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP502007506106757203407201 : Nat.Prime 502007506106757203407201 := by
  apply prime_of_lucas_residues _ 33 [2, 2, 2, 2, 2, 3, 5, 5, 23, 163, 14447, 3861942967651]
  · decide
  · simp [certP2, certP3, certP5, certP23, certP163, certP14447, certP3861942967651]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row161 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (161*q^2) := by
  apply repeatCertificate 161 1 161 482254 132 161 1 [(2,4), (1801,1), (2137,1), (502007506106757203407201,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1801, certP2137, certP502007506106757203407201]
  · decide +kernel
private theorem certP473009 : Nat.Prime 473009 := by norm_num
private theorem certP897137 : Nat.Prime 897137 := by norm_num
private theorem certP7603 : Nat.Prime 7603 := by norm_num
private theorem certP70937 : Nat.Prime 70937 := by norm_num
private theorem certP84136105717 : Nat.Prime 84136105717 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 13, 7603, 70937]
  · decide
  · simp [certP2, certP3, certP13, certP7603, certP70937]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row162 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (162*q^2) := by
  apply repeatCertificate 162 2 81 241127 54 43046721 4 [(2,4), (473009,1), (897137,1), (84136105717,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP473009, certP897137, certP84136105717]
  · decide +kernel
private theorem certP491 : Nat.Prime 491 := by norm_num
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP919 : Nat.Prime 919 := by norm_num
private theorem certP6324559 : Nat.Prime 6324559 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 31, 37, 919]
  · decide
  · simp [certP2, certP3, certP31, certP37, certP919]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33735197707 : Nat.Prime 33735197707 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 127, 6324559]
  · decide
  · simp [certP2, certP3, certP7, certP127, certP6324559]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP709 : Nat.Prime 709 := by norm_num
private theorem certP1091 : Nat.Prime 1091 := by norm_num
private theorem certP1361 : Nat.Prime 1361 := by norm_num
private theorem certP4211037437 : Nat.Prime 4211037437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 709, 1091, 1361]
  · decide
  · simp [certP2, certP709, certP1091, certP1361]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1953921370769 : Nat.Prime 1953921370769 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 29, 4211037437]
  · decide
  · simp [certP2, certP29, certP4211037437]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP32364718559690910822701353001 : Nat.Prime 32364718559690910822701353001 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 5, 491, 33735197707, 1953921370769]
  · decide
  · simp [certP2, certP5, certP491, certP33735197707, certP1953921370769]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row163 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (163*q^2) := by
  apply repeatCertificate 163 1 163 482254 162 163 1 [(2,4), (113,1), (32364718559690910822701353001,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP32364718559690910822701353001]
  · decide +kernel
private theorem certP318641 : Nat.Prime 318641 := by norm_num
private theorem certP443 : Nat.Prime 443 := by norm_num
private theorem certP6623737 : Nat.Prime 6623737 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 7, 89, 443]
  · decide
  · simp [certP2, certP3, certP7, certP89, certP443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53149 : Nat.Prime 53149 := by norm_num
private theorem certP37204301 : Nat.Prime 37204301 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 7, 53149]
  · decide
  · simp [certP2, certP5, certP7, certP53149]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row164 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (164*q^2) := by
  apply repeatCertificate 164 2 82 241127 80 20992 9 [(61,1), (337,1), (1409,1), (318641,1), (6623737,1), (37204301,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP61, certP337, certP1409, certP318641, certP6623737, certP37204301]
  · decide +kernel
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP139 : Nat.Prime 139 := by norm_num
private theorem certP857 : Nat.Prime 857 := by norm_num
private theorem certP125715266821 : Nat.Prime 125715266821 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 11, 13, 41, 139, 857]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP13, certP41, certP139, certP857]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP379 : Nat.Prime 379 := by norm_num
private theorem certP2403619 : Nat.Prime 2403619 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 7, 151, 379]
  · decide
  · simp [certP2, certP3, certP7, certP151, certP379]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP102221108833 : Nat.Prime 102221108833 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 443, 2403619]
  · decide
  · simp [certP2, certP3, certP443, certP2403619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row165 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (165*q^2) := by
  apply repeatCertificate 165 1 165 482254 80 515625 6 [(2,4), (53,1), (277,1), (125715266821,1), (102221108833,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP277, certP125715266821, certP102221108833]
  · decide +kernel
private theorem certP19997 : Nat.Prime 19997 := by norm_num
private theorem certP10723 : Nat.Prime 10723 := by norm_num
private theorem certP4725169 : Nat.Prime 4725169 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 2, 3, 7, 7, 7, 7, 41]
  · decide
  · simp [certP2, certP3, certP7, certP41]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP116435034555727 : Nat.Prime 116435034555727 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 383, 10723, 4725169]
  · decide
  · simp [certP2, certP3, certP383, certP10723, certP4725169]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1648472781295697955853 : Nat.Prime 1648472781295697955853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 59, 19997, 116435034555727]
  · decide
  · simp [certP2, certP3, certP59, certP19997, certP116435034555727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP59345020126645126410709 : Nat.Prime 59345020126645126410709 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 1648472781295697955853]
  · decide
  · simp [certP2, certP3, certP1648472781295697955853]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row166 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (166*q^2) := by
  apply repeatCertificate 166 2 83 241127 82 83 1 [(2,4), (17,1), (197,2), (59345020126645126410709,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP197, certP59345020126645126410709]
  · decide +kernel
private theorem certP6689 : Nat.Prime 6689 := by norm_num
private theorem certP9364601 : Nat.Prime 9364601 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 5, 7, 6689]
  · decide
  · simp [certP2, certP5, certP7, certP6689]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10244053 : Nat.Prime 10244053 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 7, 13, 53, 59]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP53, certP59]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP40976213 : Nat.Prime 40976213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 10244053]
  · decide
  · simp [certP2, certP10244053]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP819524261 : Nat.Prime 819524261 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 40976213]
  · decide
  · simp [certP2, certP5, certP40976213]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP90289 : Nat.Prime 90289 := by norm_num
private theorem certP65203 : Nat.Prime 65203 := by norm_num
private theorem certP18648059 : Nat.Prime 18648059 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 13, 65203]
  · decide
  · simp [certP2, certP11, certP13, certP65203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3367429198103 : Nat.Prime 3367429198103 := by
  apply prime_of_lucas_residues _ 5 [2, 90289, 18648059]
  · decide
  · simp [certP2, certP90289, certP18648059]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33116279100542204122597 : Nat.Prime 33116279100542204122597 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 819524261, 3367429198103]
  · decide
  · simp [certP2, certP3, certP819524261, certP3367429198103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row167 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (167*q^2) := by
  apply repeatCertificate 167 1 167 482254 166 167 1 [(2,4), (13,1), (9364601,1), (33116279100542204122597,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP9364601, certP33116279100542204122597]
  · decide +kernel
private theorem certP2633 : Nat.Prime 2633 := by norm_num
private theorem certP3121 : Nat.Prime 3121 := by norm_num
private theorem certP2218750111 : Nat.Prime 2218750111 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 5, 2633, 3121]
  · decide
  · simp [certP2, certP3, certP5, certP2633, certP3121]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1723 : Nat.Prime 1723 := by norm_num
private theorem certP15818232383 : Nat.Prime 15818232383 := by
  apply prime_of_lucas_residues _ 5 [2, 23, 109, 1723, 1831]
  · decide
  · simp [certP2, certP23, certP109, certP1723, certP1831]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP52504670463985146591449 : Nat.Prime 52504670463985146591449 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 17, 2218750111, 15818232383]
  · decide
  · simp [certP2, certP11, certP17, certP2218750111, certP15818232383]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row168 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (168*q^2) := by
  apply repeatCertificate 168 2 84 241127 48 27869184 7 [(17,1), (52504670463985146591449,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP52504670463985146591449]
  · decide +kernel
private theorem certP8861 : Nat.Prime 8861 := by norm_num
private theorem certP306437 : Nat.Prime 306437 := by norm_num
private theorem certP927869 : Nat.Prime 927869 := by norm_num
private theorem certP11597 : Nat.Prime 11597 := by norm_num
private theorem certP34744613 : Nat.Prime 34744613 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 107, 11597]
  · decide
  · simp [certP2, certP7, certP107, certP11597]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8639904417678797 : Nat.Prime 8639904417678797 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 67, 927869, 34744613]
  · decide
  · simp [certP2, certP67, certP927869, certP34744613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row169 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (169*q^2) := by
  apply repeatCertificate 169 1 169 482254 156 4826809 3 [(2,4), (5,1), (8861,1), (306437,1), (8639904417678797,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP8861, certP306437, certP8639904417678797]
  · decide +kernel
private theorem certP941 : Nat.Prime 941 := by norm_num
private theorem certP437677 : Nat.Prime 437677 := by norm_num
private theorem certP373 : Nat.Prime 373 := by norm_num
private theorem certP10799 : Nat.Prime 10799 := by norm_num
private theorem certP193345297 : Nat.Prime 193345297 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 373, 10799]
  · decide
  · simp [certP2, certP3, certP373, certP10799]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3313 : Nat.Prime 3313 := by norm_num
private theorem certP4523 : Nat.Prime 4523 := by norm_num
private theorem certP5574308029 : Nat.Prime 5574308029 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 31, 3313, 4523]
  · decide
  · simp [certP2, certP3, certP31, certP3313, certP4523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row170 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (170*q^2) := by
  apply repeatCertificate 170 2 85 241127 64 85 1 [(2,4), (61,1), (941,1), (437677,1), (193345297,1), (5574308029,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP941, certP437677, certP193345297, certP5574308029]
  · decide +kernel
private theorem certP9943208969 : Nat.Prime 9943208969 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 7, 11, 67, 127, 271]
  · decide
  · simp [certP2, certP7, certP11, certP67, certP127, certP271]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3391 : Nat.Prime 3391 := by norm_num
private theorem certP3739 : Nat.Prime 3739 := by norm_num
private theorem certP17203 : Nat.Prime 17203 := by norm_num
private theorem certP1435203014477261 : Nat.Prime 1435203014477261 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 47, 3391, 3739, 17203]
  · decide
  · simp [certP2, certP5, certP7, certP47, certP3391, certP3739, certP17203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row171 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (171*q^2) := by
  apply repeatCertificate 171 1 171 482254 108 1121931 5 [(2,4), (13,1), (9943208969,1), (1435203014477261,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP9943208969, certP1435203014477261]
  · decide +kernel
private theorem certP12253 : Nat.Prime 12253 := by norm_num
private theorem certP293 : Nat.Prime 293 := by norm_num
private theorem certP4241 : Nat.Prime 4241 := by norm_num
private theorem certP4970453 : Nat.Prime 4970453 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 293, 4241]
  · decide
  · simp [certP2, certP293, certP4241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28753 : Nat.Prime 28753 := by norm_num
private theorem certP5348059 : Nat.Prime 5348059 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 31, 28753]
  · decide
  · simp [certP2, certP3, certP31, certP28753]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21392237 : Nat.Prime 21392237 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5348059]
  · decide
  · simp [certP2, certP5348059]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1758489086192918836093 : Nat.Prime 1758489086192918836093 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 7, 47, 59, 71, 4970453, 21392237]
  · decide
  · simp [certP2, certP3, certP7, certP47, certP59, certP71, certP4970453, certP21392237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28135825379086701377489 : Nat.Prime 28135825379086701377489 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 1758489086192918836093]
  · decide
  · simp [certP2, certP1758489086192918836093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row172 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (172*q^2) := by
  apply repeatCertificate 172 2 86 241127 84 176128 12 [(12253,1), (28135825379086701377489,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP12253, certP28135825379086701377489]
  · decide +kernel
private theorem certP3673 : Nat.Prime 3673 := by norm_num
private theorem certP21001 : Nat.Prime 21001 := by norm_num
private theorem certP3061 : Nat.Prime 3061 := by norm_num
private theorem certP47269 : Nat.Prime 47269 := by norm_num
private theorem certP393749 : Nat.Prime 393749 := by norm_num
private theorem certP37224242963 : Nat.Prime 37224242963 := by
  apply prime_of_lucas_residues _ 2 [2, 47269, 393749]
  · decide
  · simp [certP2, certP47269, certP393749]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22360453850902249 : Nat.Prime 22360453850902249 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 3, 3, 3, 3, 103, 37224242963]
  · decide
  · simp [certP2, certP3, certP103, certP37224242963]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP60231907329098370086321 : Nat.Prime 60231907329098370086321 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 11, 3061, 22360453850902249]
  · decide
  · simp [certP2, certP5, certP11, certP3061, certP22360453850902249]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row173 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (173*q^2) := by
  apply repeatCertificate 173 1 173 482254 172 173 1 [(2,4), (3673,1), (21001,1), (60231907329098370086321,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP3673, certP21001, certP60231907329098370086321]
  · decide +kernel
private theorem certP817277 : Nat.Prime 817277 := by norm_num
private theorem certP9857 : Nat.Prime 9857 := by norm_num
private theorem certP24307363 : Nat.Prime 24307363 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 137, 9857]
  · decide
  · simp [certP2, certP3, certP137, certP9857]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10271 : Nat.Prime 10271 := by norm_num
private theorem certP47162192923 : Nat.Prime 47162192923 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 13, 31, 211, 10271]
  · decide
  · simp [certP2, certP3, certP13, certP31, certP211, certP10271]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP348502117149639182897 : Nat.Prime 348502117149639182897 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 19, 24307363, 47162192923]
  · decide
  · simp [certP2, certP19, certP24307363, certP47162192923]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row174 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (174*q^2) := by
  apply repeatCertificate 174 2 87 241127 56 87 1 [(2,4), (5,1), (17,1), (817277,1), (348502117149639182897,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP17, certP817277, certP348502117149639182897]
  · decide +kernel
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP3889 : Nat.Prime 3889 := by norm_num
private theorem certP28649 : Nat.Prime 28649 := by norm_num
private theorem certP101603 : Nat.Prime 101603 := by norm_num
private theorem certP1219237 : Nat.Prime 1219237 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 101603]
  · decide
  · simp [certP2, certP3, certP101603]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16889 : Nat.Prime 16889 := by norm_num
private theorem certP1655123 : Nat.Prime 1655123 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 7, 16889]
  · decide
  · simp [certP2, certP7, certP16889]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2373152948553577 : Nat.Prime 2373152948553577 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 7, 7, 1219237, 1655123]
  · decide
  · simp [certP2, certP3, certP7, certP1219237, certP1655123]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row175 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (175*q^2) := by
  apply repeatCertificate 175 1 175 482254 120 109375 3 [(2,4), (37,1), (269,1), (3889,1), (28649,1), (2373152948553577,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP269, certP3889, certP28649, certP2373152948553577]
  · decide +kernel
private theorem certP599 : Nat.Prime 599 := by norm_num
private theorem certP2819 : Nat.Prime 2819 := by norm_num
private theorem certP20262973 : Nat.Prime 20262973 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 599, 2819]
  · decide
  · simp [certP2, certP3, certP599, certP2819]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP907 : Nat.Prime 907 := by norm_num
private theorem certP757 : Nat.Prime 757 := by norm_num
private theorem certP4933 : Nat.Prime 4933 := by norm_num
private theorem certP22405687 : Nat.Prime 22405687 := by
  apply prime_of_lucas_residues _ 13 [2, 3, 757, 4933]
  · decide
  · simp [certP2, certP3, certP757, certP4933]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1882077709 : Nat.Prime 1882077709 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 7, 22405687]
  · decide
  · simp [certP2, certP3, certP7, certP22405687]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1126649358161581 : Nat.Prime 1126649358161581 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 11, 907, 1882077709]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP907, certP1882077709]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row176 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (176*q^2) := by
  apply repeatCertificate 176 2 88 241127 80 23068672 7 [(113,1), (20262973,1), (1126649358161581,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP113, certP20262973, certP1126649358161581]
  · decide +kernel
private theorem certP6577 : Nat.Prime 6577 := by norm_num
private theorem certP36607 : Nat.Prime 36607 := by norm_num
private theorem certP80251 : Nat.Prime 80251 := by norm_num
private theorem certP14251 : Nat.Prime 14251 := by norm_num
private theorem certP62732903 : Nat.Prime 62732903 := by
  apply prime_of_lucas_residues _ 5 [2, 31, 71, 14251]
  · decide
  · simp [certP2, certP31, certP71, certP14251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP376397419 : Nat.Prime 376397419 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 62732903]
  · decide
  · simp [certP2, certP3, certP62732903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP183724384931569672946617 : Nat.Prime 183724384931569672946617 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 2, 3, 7, 23, 43, 36607, 80251, 376397419]
  · decide
  · simp [certP2, certP3, certP7, certP23, certP43, certP36607, certP80251, certP376397419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP734897539726278691786469 : Nat.Prime 734897539726278691786469 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 183724384931569672946617]
  · decide
  · simp [certP2, certP183724384931569672946617]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row177 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (177*q^2) := by
  apply repeatCertificate 177 1 177 482254 116 177 1 [(2,4), (317,1), (6577,1), (734897539726278691786469,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP317, certP6577, certP734897539726278691786469]
  · decide +kernel
private theorem certP16369 : Nat.Prime 16369 := by norm_num
private theorem certP523 : Nat.Prime 523 := by norm_num
private theorem certP2833 : Nat.Prime 2833 := by norm_num
private theorem certP5926637 : Nat.Prime 5926637 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 523, 2833]
  · decide
  · simp [certP2, certP523, certP2833]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1019 : Nat.Prime 1019 := by norm_num
private theorem certP3733 : Nat.Prime 3733 := by norm_num
private theorem certP2777353 : Nat.Prime 2777353 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 31, 3733]
  · decide
  · simp [certP2, certP3, certP31, certP3733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6611166643553 : Nat.Prime 6611166643553 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 73, 1019, 2777353]
  · decide
  · simp [certP2, certP73, certP1019, certP2777353]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row178 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (178*q^2) := by
  apply repeatCertificate 178 2 89 241127 88 89 1 [(2,4), (229,1), (353,1), (16369,1), (5926637,1), (6611166643553,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP229, certP353, certP16369, certP5926637, certP6611166643553]
  · decide +kernel
private theorem certP1429 : Nat.Prime 1429 := by norm_num
private theorem certP2585166193 : Nat.Prime 2585166193 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 2, 2, 3, 3, 3, 3, 3, 7, 43, 47, 47]
  · decide
  · simp [certP2, certP3, certP7, certP43, certP47]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP85016003957 : Nat.Prime 85016003957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 19, 19, 47, 167, 577]
  · decide
  · simp [certP2, certP13, certP19, certP47, certP167, certP577]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP510096023743 : Nat.Prime 510096023743 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 85016003957]
  · decide
  · simp [certP2, certP3, certP85016003957]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8161536379889 : Nat.Prime 8161536379889 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 510096023743]
  · decide
  · simp [certP2, certP510096023743]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row179 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (179*q^2) := by
  apply repeatCertificate 179 1 179 482254 178 179 1 [(2,4), (5,2), (1429,1), (7069,1), (2585166193,1), (8161536379889,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP1429, certP7069, certP2585166193, certP8161536379889]
  · decide +kernel
private theorem certP9967 : Nat.Prime 9967 := by norm_num
private theorem certP478111 : Nat.Prime 478111 := by norm_num
private theorem certP3891823541 : Nat.Prime 3891823541 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 11, 37, 478111]
  · decide
  · simp [certP2, certP5, certP11, certP37, certP478111]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP163456588723 : Nat.Prime 163456588723 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 3891823541]
  · decide
  · simp [certP2, certP3, certP7, certP3891823541]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP48056237084563 : Nat.Prime 48056237084563 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 7, 163456588723]
  · decide
  · simp [certP2, certP3, certP7, certP163456588723]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP380220947813062457 : Nat.Prime 380220947813062457 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 23, 43, 48056237084563]
  · decide
  · simp [certP2, certP23, certP43, certP48056237084563]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP181903784968934088428113 : Nat.Prime 181903784968934088428113 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 9967, 380220947813062457]
  · decide
  · simp [certP2, certP3, certP9967, certP380220947813062457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row180 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (180*q^2) := by
  apply repeatCertificate 180 2 90 241127 48 1866240 9 [(97,1), (181903784968934088428113,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP97, certP181903784968934088428113]
  · decide +kernel
private theorem certP809 : Nat.Prime 809 := by norm_num
private theorem certP39623 : Nat.Prime 39623 := by norm_num
private theorem certP643 : Nat.Prime 643 := by norm_num
private theorem certP427151 : Nat.Prime 427151 := by norm_num
private theorem certP17333 : Nat.Prime 17333 := by norm_num
private theorem certP91518241 : Nat.Prime 91518241 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 5, 11, 17333]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP17333]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP50272451095548827 : Nat.Prime 50272451095548827 := by
  apply prime_of_lucas_residues _ 2 [2, 643, 427151, 91518241]
  · decide
  · simp [certP2, certP643, certP427151, certP91518241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP703814315337683579 : Nat.Prime 703814315337683579 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 50272451095548827]
  · decide
  · simp [certP2, certP7, certP50272451095548827]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5571608451885670672512077888881 : Nat.Prime 5571608451885670672512077888881 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 2, 3, 3, 5, 7, 7, 7, 809, 39623, 703814315337683579]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP809, certP39623, certP703814315337683579]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row181 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (181*q^2) := by
  apply repeatCertificate 181 1 181 482254 180 181 1 [(2,4), (5571608451885670672512077888881,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5571608451885670672512077888881]
  · decide +kernel
private theorem certP178853 : Nat.Prime 178853 := by norm_num
private theorem certP3691 : Nat.Prime 3691 := by norm_num
private theorem certP632483 : Nat.Prime 632483 := by norm_num
private theorem certP9961607251 : Nat.Prime 9961607251 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 5, 5, 5, 7, 632483]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP632483]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP99616072511 : Nat.Prime 99616072511 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 9961607251]
  · decide
  · simp [certP2, certP5, certP9961607251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP181341217938311413201 : Nat.Prime 181341217938311413201 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 3, 3, 5, 5, 137, 3691, 99616072511]
  · decide
  · simp [certP2, certP3, certP5, certP137, certP3691, certP99616072511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row182 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (182*q^2) := by
  apply repeatCertificate 182 2 91 241127 72 91 1 [(2,4), (1181,1), (178853,1), (181341217938311413201,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1181, certP178853, certP181341217938311413201]
  · decide +kernel
private theorem certP619 : Nat.Prime 619 := by norm_num
private theorem certP32803 : Nat.Prime 32803 := by norm_num
private theorem certP263 : Nat.Prime 263 := by norm_num
private theorem certP1150363 : Nat.Prime 1150363 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 3, 3, 3, 3, 3, 263]
  · decide
  · simp [certP2, certP3, certP263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP937 : Nat.Prime 937 := by norm_num
private theorem certP2803 : Nat.Prime 2803 := by norm_num
private theorem certP51367346339 : Nat.Prime 51367346339 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 11, 127, 937, 2803]
  · decide
  · simp [certP2, certP7, certP11, certP127, certP937, certP2803]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP527933139706706622651509561 : Nat.Prime 527933139706706622651509561 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 11, 619, 32803, 1150363, 51367346339]
  · decide
  · simp [certP2, certP5, certP11, certP619, certP32803, certP1150363, certP51367346339]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row183 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (183*q^2) := by
  apply repeatCertificate 183 1 183 482254 120 14823 5 [(2,4), (41,1), (527933139706706622651509561,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP527933139706706622651509561]
  · decide +kernel
private theorem certP1609 : Nat.Prime 1609 := by norm_num
private theorem certP408713 : Nat.Prime 408713 := by norm_num
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP389 : Nat.Prime 389 := by norm_num
private theorem certP66923 : Nat.Prime 66923 := by norm_num
private theorem certP416528753 : Nat.Prime 416528753 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 389, 66923]
  · decide
  · simp [certP2, certP389, certP66923]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP311022019865101 : Nat.Prime 311022019865101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 19, 131, 416528753]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP131, certP416528753]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row184 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (184*q^2) := by
  apply repeatCertificate 184 2 92 241127 88 1507328 8 [(5,1), (53,1), (1609,1), (408713,1), (311022019865101,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP53, certP1609, certP408713, certP311022019865101]
  · decide +kernel
private theorem certP6047 : Nat.Prime 6047 := by norm_num
private theorem certP3676577 : Nat.Prime 3676577 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 19, 6047]
  · decide
  · simp [certP2, certP19, certP6047]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP32437938856529 : Nat.Prime 32437938856529 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 17, 163, 199, 3676577]
  · decide
  · simp [certP2, certP17, certP163, certP199, certP3676577]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP227 : Nat.Prime 227 := by norm_num
private theorem certP14243 : Nat.Prime 14243 := by norm_num
private theorem certP212507 : Nat.Prime 212507 := by norm_num
private theorem certP5100169 : Nat.Prime 5100169 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 212507]
  · decide
  · simp [certP2, certP3, certP212507]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP791504040202033 : Nat.Prime 791504040202033 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 3, 227, 14243, 5100169]
  · decide
  · simp [certP2, certP3, certP227, certP14243, certP5100169]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row185 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (185*q^2) := by
  apply repeatCertificate 185 1 185 482254 144 185 1 [(2,4), (113,1), (32437938856529,1), (791504040202033,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP32437938856529, certP791504040202033]
  · decide +kernel
private theorem certP20233 : Nat.Prime 20233 := by norm_num
private theorem certP5737 : Nat.Prime 5737 := by norm_num
private theorem certP859 : Nat.Prime 859 := by norm_num
private theorem certP35677 : Nat.Prime 35677 := by norm_num
private theorem certP490344689 : Nat.Prime 490344689 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 859, 35677]
  · decide
  · simp [certP2, certP859, certP35677]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1609986420977526589 : Nat.Prime 1609986420977526589 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 37, 1289, 5737, 490344689]
  · decide
  · simp [certP2, certP3, certP37, certP1289, certP5737, certP490344689]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row186 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (186*q^2) := by
  apply repeatCertificate 186 2 93 241127 60 7533 5 [(2,4), (41,1), (293,1), (20233,1), (1609986420977526589,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP293, certP20233, certP1609986420977526589]
  · decide +kernel
private theorem certP2953 : Nat.Prime 2953 := by norm_num
private theorem certP6389 : Nat.Prime 6389 := by norm_num
private theorem certP7901 : Nat.Prime 7901 := by norm_num
private theorem certP7793 : Nat.Prime 7793 := by norm_num
private theorem certP476381 : Nat.Prime 476381 := by norm_num
private theorem certP120048013 : Nat.Prime 120048013 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 7, 476381]
  · decide
  · simp [certP2, certP3, certP7, certP476381]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1920768209 : Nat.Prime 1920768209 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 120048013]
  · decide
  · simp [certP2, certP120048013]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP76878455608457233 : Nat.Prime 76878455608457233 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 3, 107, 7793, 1920768209]
  · decide
  · simp [certP2, certP3, certP107, certP7793, certP1920768209]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP922541467301486797 : Nat.Prime 922541467301486797 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 76878455608457233]
  · decide
  · simp [certP2, certP3, certP76878455608457233]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row187 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (187*q^2) := by
  apply repeatCertificate 187 1 187 482254 160 187 1 [(2,4), (29,1), (2953,1), (6389,1), (7901,1), (922541467301486797,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP2953, certP6389, certP7901, certP922541467301486797]
  · decide +kernel
private theorem certP3461 : Nat.Prime 3461 := by norm_num
private theorem certP16183 : Nat.Prime 16183 := by norm_num
private theorem certP6373 : Nat.Prime 6373 := by norm_num
private theorem certP1402061 : Nat.Prime 1402061 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 5, 11, 6373]
  · decide
  · simp [certP2, certP5, certP11, certP6373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP45119 : Nat.Prime 45119 := by norm_num
private theorem certP8933563 : Nat.Prime 8933563 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 11, 45119]
  · decide
  · simp [certP2, certP3, certP11, certP45119]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15810487104633761983 : Nat.Prime 15810487104633761983 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 13, 16183, 1402061, 8933563]
  · decide
  · simp [certP2, certP3, certP13, certP16183, certP1402061, certP8933563]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP63241948418535047933 : Nat.Prime 63241948418535047933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 15810487104633761983]
  · decide
  · simp [certP2, certP15810487104633761983]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row188 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (188*q^2) := by
  apply repeatCertificate 188 2 94 241127 92 192512 12 [(37,1), (61,1), (3461,1), (63241948418535047933,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP37, certP61, certP3461, certP63241948418535047933]
  · decide +kernel
private theorem certP646897 : Nat.Prime 646897 := by norm_num
private theorem certP2587589 : Nat.Prime 2587589 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 646897]
  · decide
  · simp [certP2, certP646897]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22093 : Nat.Prime 22093 := by norm_num
private theorem certP17725291 : Nat.Prime 17725291 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 11, 11, 19, 257]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP19, certP257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP131096252237 : Nat.Prime 131096252237 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 43, 43, 17725291]
  · decide
  · simp [certP2, certP43, certP17725291]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP208534284048386953 : Nat.Prime 208534284048386953 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 22093, 131096252237]
  · decide
  · simp [certP2, certP3, certP22093, certP131096252237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row189 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (189*q^2) := by
  apply repeatCertificate 189 1 189 482254 108 100442349 5 [(2,4), (5,1), (2587589,1), (208534284048386953,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP2587589, certP208534284048386953]
  · decide +kernel
private theorem certP13820741041 : Nat.Prime 13820741041 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 5, 47, 47, 131, 199]
  · decide
  · simp [certP2, certP3, certP5, certP47, certP131, certP199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP552829641641 : Nat.Prime 552829641641 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 13820741041]
  · decide
  · simp [certP2, certP5, certP13820741041]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP100614994778663 : Nat.Prime 100614994778663 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 13, 552829641641]
  · decide
  · simp [certP2, certP7, certP13, certP552829641641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1446657412922967266796707 : Nat.Prime 1446657412922967266796707 := by
  apply prime_of_lucas_residues _ 2 [2, 17, 19, 83, 229, 1171, 100614994778663]
  · decide
  · simp [certP2, certP17, certP19, certP83, certP229, certP1171, certP100614994778663]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3281019012509289761094931477 : Nat.Prime 3281019012509289761094931477 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 7, 1446657412922967266796707]
  · decide
  · simp [certP2, certP3, certP7, certP1446657412922967266796707]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row190 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (190*q^2) := by
  apply repeatCertificate 190 2 95 241127 72 95 1 [(2,4), (13,1), (3281019012509289761094931477,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP3281019012509289761094931477]
  · decide +kernel
private theorem certP220057 : Nat.Prime 220057 := by norm_num
private theorem certP1320343 : Nat.Prime 1320343 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 220057]
  · decide
  · simp [certP2, certP3, certP220057]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3523447 : Nat.Prime 3523447 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 3, 71, 919]
  · decide
  · simp [certP2, certP3, certP71, certP919]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21140683 : Nat.Prime 21140683 := by
  apply prime_of_lucas_residues _ 17 [2, 3, 3523447]
  · decide
  · simp [certP2, certP3, certP3523447]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22831937641 : Nat.Prime 22831937641 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 3, 5, 21140683]
  · decide
  · simp [certP2, certP3, certP5, certP21140683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP162853 : Nat.Prime 162853 := by norm_num
private theorem certP108204744497 : Nat.Prime 108204744497 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 131, 317, 162853]
  · decide
  · simp [certP2, certP131, certP317, certP162853]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6915310768534687732961499131321 : Nat.Prime 6915310768534687732961499131321 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 5, 53, 1320343, 22831937641, 108204744497]
  · decide
  · simp [certP2, certP5, certP53, certP1320343, certP22831937641, certP108204744497]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row191 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (191*q^2) := by
  apply repeatCertificate 191 1 191 482254 190 191 1 [(2,4), (6915310768534687732961499131321,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP6915310768534687732961499131321]
  · decide +kernel
private theorem certP30161 : Nat.Prime 30161 := by norm_num
private theorem certP1097 : Nat.Prime 1097 := by norm_num
private theorem certP18149 : Nat.Prime 18149 := by norm_num
private theorem certP27427 : Nat.Prime 27427 := by norm_num
private theorem certP506740494575969 : Nat.Prime 506740494575969 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 29, 1097, 18149, 27427]
  · decide
  · simp [certP2, certP29, certP1097, certP18149, certP27427]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4053923956607753 : Nat.Prime 4053923956607753 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 506740494575969]
  · decide
  · simp [certP2, certP506740494575969]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row192 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (192*q^2) := by
  apply repeatCertificate 192 2 96 241127 64 6442450944 7 [(73,1), (30161,1), (4053923956607753,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP73, certP30161, certP4053923956607753]
  · decide +kernel
theorem range129_192 (s : ℕ) (lo : 129 ≤ s) (hi : s ≤ 192) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row129
  · exact row130
  · exact row131
  · exact row132
  · exact row133
  · exact row134
  · exact row135
  · exact row136
  · exact row137
  · exact row138
  · exact row139
  · exact row140
  · exact row141
  · exact row142
  · exact row143
  · exact row144
  · exact row145
  · exact row146
  · exact row147
  · exact row148
  · exact row149
  · exact row150
  · exact row151
  · exact row152
  · exact row153
  · exact row154
  · exact row155
  · exact row156
  · exact row157
  · exact row158
  · exact row159
  · exact row160
  · exact row161
  · exact row162
  · exact row163
  · exact row164
  · exact row165
  · exact row166
  · exact row167
  · exact row168
  · exact row169
  · exact row170
  · exact row171
  · exact row172
  · exact row173
  · exact row174
  · exact row175
  · exact row176
  · exact row177
  · exact row178
  · exact row179
  · exact row180
  · exact row181
  · exact row182
  · exact row183
  · exact row184
  · exact row185
  · exact row186
  · exact row187
  · exact row188
  · exact row189
  · exact row190
  · exact row191
  · exact row192
end TotientCounterexample.RepeatedRange_129_192
#print axioms TotientCounterexample.RepeatedRange_129_192.range129_192
