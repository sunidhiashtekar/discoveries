import Repeated
namespace TotientCounterexample.RepeatedRange_65_128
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
private theorem certP1373 : Nat.Prime 1373 := by norm_num
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP252481 : Nat.Prime 252481 := by norm_num
private theorem certP3158032349 : Nat.Prime 3158032349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 53, 59, 252481]
  · decide
  · simp [certP2, certP53, certP59, certP252481]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP79201 : Nat.Prime 79201 := by norm_num
private theorem certP1597 : Nat.Prime 1597 := by norm_num
private theorem certP241679 : Nat.Prime 241679 := by norm_num
private theorem certP771922727 : Nat.Prime 771922727 := by
  apply prime_of_lucas_residues _ 5 [2, 1597, 241679]
  · decide
  · simp [certP2, certP1597, certP241679]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4631536363 : Nat.Prime 4631536363 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 771922727]
  · decide
  · simp [certP2, certP3, certP771922727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8803735475663113 : Nat.Prime 8803735475663113 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 79201, 4631536363]
  · decide
  · simp [certP2, certP3, certP79201, certP4631536363]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row65 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (65*q^2) := by
  apply repeatCertificate 65 1 65 482254 48 65 1 [(2,4), (1373,1), (3158032349,1), (8803735475663113,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1373, certP3158032349, certP8803735475663113]
  · decide +kernel
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP5827 : Nat.Prime 5827 := by norm_num
private theorem certP39019 : Nat.Prime 39019 := by norm_num
private theorem certP909454853 : Nat.Prime 909454853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5827, 39019]
  · decide
  · simp [certP2, certP5827, certP39019]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP3637 : Nat.Prime 3637 := by norm_num
private theorem certP58043 : Nat.Prime 58043 := by norm_num
private theorem certP56105949070417 : Nat.Prime 56105949070417 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 2, 2, 3, 7, 7, 113, 3637, 58043]
  · decide
  · simp [certP2, certP3, certP7, certP113, certP3637, certP58043]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30297212498025181 : Nat.Prime 30297212498025181 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 3, 3, 3, 5, 56105949070417]
  · decide
  · simp [certP2, certP3, certP5, certP56105949070417]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row66 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (66*q^2) := by
  apply repeatCertificate 66 2 33 241127 20 33 1 [(2,4), (17,1), (909454853,1), (30297212498025181,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP909454853, certP30297212498025181]
  · decide +kernel
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP1153 : Nat.Prime 1153 := by norm_num
private theorem certP2047729 : Nat.Prime 2047729 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 37, 1153]
  · decide
  · simp [certP2, certP3, certP37, certP1153]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP2777 : Nat.Prime 2777 := by norm_num
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP11833 : Nat.Prime 11833 := by norm_num
private theorem certP1135969 : Nat.Prime 1135969 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 11833]
  · decide
  · simp [certP2, certP3, certP11833]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP89423479681 : Nat.Prime 89423479681 := by
  apply prime_of_lucas_residues _ 23 [2, 2, 2, 2, 2, 2, 2, 3, 5, 41, 1135969]
  · decide
  · simp [certP2, certP3, certP5, certP41, certP1135969]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP32192452685161 : Nat.Prime 32192452685161 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 5, 89423479681]
  · decide
  · simp [certP2, certP3, certP5, certP89423479681]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3811591935024924247693 : Nat.Prime 3811591935024924247693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 17, 19, 2777, 32192452685161]
  · decide
  · simp [certP2, certP3, certP11, certP17, certP19, certP2777, certP32192452685161]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row67 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (67*q^2) := by
  apply repeatCertificate 67 1 67 482254 66 67 1 [(2,4), (13,1), (2047729,1), (3811591935024924247693,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP2047729, certP3811591935024924247693]
  · decide +kernel
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP677 : Nat.Prime 677 := by norm_num
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP163 : Nat.Prime 163 := by norm_num
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP4099 : Nat.Prime 4099 := by norm_num
private theorem certP2869301 : Nat.Prime 2869301 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 5, 7, 4099]
  · decide
  · simp [certP2, certP5, certP7, certP4099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22954409 : Nat.Prime 22954409 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2869301]
  · decide
  · simp [certP2, certP2869301]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP410424832921 : Nat.Prime 410424832921 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 149, 22954409]
  · decide
  · simp [certP2, certP3, certP5, certP149, certP22954409]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP267596991064493 : Nat.Prime 267596991064493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 163, 410424832921]
  · decide
  · simp [certP2, certP163, certP410424832921]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP90171087691037948239 : Nat.Prime 90171087691037948239 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 71, 113, 267596991064493]
  · decide
  · simp [certP2, certP3, certP7, certP71, certP113, certP267596991064493]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP360684350764151792957 : Nat.Prime 360684350764151792957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 90171087691037948239]
  · decide
  · simp [certP2, certP90171087691037948239]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row68 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (68*q^2) := by
  apply repeatCertificate 68 2 34 241127 32 8704 9 [(257,1), (677,1), (360684350764151792957,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP257, certP677, certP360684350764151792957]
  · decide +kernel
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP139729 : Nat.Prime 139729 := by norm_num
private theorem certP349357 : Nat.Prime 349357 := by norm_num
private theorem certP22541 : Nat.Prime 22541 := by norm_num
private theorem certP59497 : Nat.Prime 59497 := by norm_num
private theorem certP59009362589 : Nat.Prime 59009362589 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 22541, 59497]
  · decide
  · simp [certP2, certP11, certP22541, certP59497]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP41230667772010547 : Nat.Prime 41230667772010547 := by
  apply prime_of_lucas_residues _ 2 [2, 349357, 59009362589]
  · decide
  · simp [certP2, certP349357, certP59009362589]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4287989448289096889 : Nat.Prime 4287989448289096889 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 41230667772010547]
  · decide
  · simp [certP2, certP13, certP41230667772010547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row69 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (69*q^2) := by
  apply repeatCertificate 69 1 69 482254 44 69 1 [(2,4), (5,1), (41,1), (269,1), (139729,1), (4287989448289096889,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP41, certP269, certP139729, certP4287989448289096889]
  · decide +kernel
private theorem certP31729 : Nat.Prime 31729 := by norm_num
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP383 : Nat.Prime 383 := by norm_num
private theorem certP5400301 : Nat.Prime 5400301 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 47, 383]
  · decide
  · simp [certP2, certP3, certP5, certP47, certP383]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP821 : Nat.Prime 821 := by norm_num
private theorem certP514747 : Nat.Prime 514747 := by norm_num
private theorem certP92654461 : Nat.Prime 92654461 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 514747]
  · decide
  · simp [certP2, certP3, certP5, certP514747]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP75460757981153 : Nat.Prime 75460757981153 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 31, 821, 92654461]
  · decide
  · simp [certP2, certP31, certP821, certP92654461]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row70 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (70*q^2) := by
  apply repeatCertificate 70 2 35 241127 24 35 1 [(2,4), (53,1), (31729,1), (5400301,1), (75460757981153,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP31729, certP5400301, certP75460757981153]
  · decide +kernel
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP13241 : Nat.Prime 13241 := by norm_num
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP34057 : Nat.Prime 34057 := by norm_num
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP1193 : Nat.Prime 1193 := by norm_num
private theorem certP2283403 : Nat.Prime 2283403 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 11, 29, 1193]
  · decide
  · simp [certP2, certP3, certP11, certP29, certP1193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4665951358261 : Nat.Prime 4665951358261 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 34057, 2283403]
  · decide
  · simp [certP2, certP3, certP5, certP34057, certP2283403]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP553643124365817217 : Nat.Prime 553643124365817217 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 103, 4665951358261]
  · decide
  · simp [certP2, certP3, certP103, certP4665951358261]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP219242677248863617933 : Nat.Prime 219242677248863617933 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 11, 553643124365817217]
  · decide
  · simp [certP2, certP3, certP11, certP553643124365817217]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row71 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (71*q^2) := by
  apply repeatCertificate 71 1 71 482254 70 71 1 [(2,4), (193,1), (229,1), (13241,1), (219242677248863617933,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP193, certP229, certP13241, certP219242677248863617933]
  · decide +kernel
private theorem certP75709 : Nat.Prime 75709 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP347 : Nat.Prime 347 := by norm_num
private theorem certP593 : Nat.Prime 593 := by norm_num
private theorem certP1109 : Nat.Prime 1109 := by norm_num
private theorem certP10244356150789 : Nat.Prime 10244356150789 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 29, 43, 347, 593, 1109]
  · decide
  · simp [certP2, certP3, certP29, certP43, certP347, certP593, certP1109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row72 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (72*q^2) := by
  apply repeatCertificate 72 2 36 241127 24 47775744 8 [(17,1), (677,1), (75709,1), (10244356150789,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP677, certP75709, certP10244356150789]
  · decide +kernel
private theorem certP67733 : Nat.Prime 67733 := by norm_num
private theorem certP32251 : Nat.Prime 32251 := by norm_num
private theorem certP103583 : Nat.Prime 103583 := by norm_num
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP647 : Nat.Prime 647 := by norm_num
private theorem certP1009321 : Nat.Prime 1009321 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 5, 13, 647]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1525154683471 : Nat.Prime 1525154683471 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 5, 11, 19, 241, 1009321]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP19, certP241, certP1009321]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP163040516063594339226977 : Nat.Prime 163040516063594339226977 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 32251, 103583, 1525154683471]
  · decide
  · simp [certP2, certP32251, certP103583, certP1525154683471]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row73 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (73*q^2) := by
  apply repeatCertificate 73 1 73 482254 72 73 1 [(2,4), (13,1), (67733,1), (163040516063594339226977,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP67733, certP163040516063594339226977]
  · decide +kernel
private theorem certP16217 : Nat.Prime 16217 := by norm_num
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP349 : Nat.Prime 349 := by norm_num
private theorem certP563 : Nat.Prime 563 := by norm_num
private theorem certP12274149917 : Nat.Prime 12274149917 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 23, 97, 349, 563]
  · decide
  · simp [certP2, certP7, certP23, certP97, certP349, certP563]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP653 : Nat.Prime 653 := by norm_num
private theorem certP2081 : Nat.Prime 2081 := by norm_num
private theorem certP562581703 : Nat.Prime 562581703 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 23, 653, 2081]
  · decide
  · simp [certP2, certP3, certP23, certP653, certP2081]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1507718964041 : Nat.Prime 1507718964041 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 67, 562581703]
  · decide
  · simp [certP2, certP5, certP67, certP562581703]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row74 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (74*q^2) := by
  apply repeatCertificate 74 2 37 241127 36 37 1 [(2,4), (5,1), (16217,1), (12274149917,1), (1507718964041,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP16217, certP12274149917, certP1507718964041]
  · decide +kernel
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP1912951 : Nat.Prime 1912951 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 3, 5, 5, 13, 109]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP313 : Nat.Prime 313 := by norm_num
private theorem certP739 : Nat.Prime 739 := by norm_num
private theorem certP15761 : Nat.Prime 15761 := by norm_num
private theorem certP23294759 : Nat.Prime 23294759 := by
  apply prime_of_lucas_residues _ 11 [2, 739, 15761]
  · decide
  · simp [certP2, certP739, certP15761]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP326126627 : Nat.Prime 326126627 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 23294759]
  · decide
  · simp [certP2, certP7, certP23294759]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP52672059273517 : Nat.Prime 52672059273517 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 43, 313, 326126627]
  · decide
  · simp [certP2, certP3, certP43, certP313, certP326126627]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8866798024421358442697 : Nat.Prime 8866798024421358442697 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 1912951, 52672059273517]
  · decide
  · simp [certP2, certP11, certP1912951, certP52672059273517]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row75 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (75*q^2) := by
  apply repeatCertificate 75 1 75 482254 40 46875 3 [(2,4), (37,1), (149,1), (8866798024421358442697,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP149, certP8866798024421358442697]
  · decide +kernel
private theorem certP1609 : Nat.Prime 1609 := by norm_num
private theorem certP177379 : Nat.Prime 177379 := by norm_num
private theorem certP8514193 : Nat.Prime 8514193 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 177379]
  · decide
  · simp [certP2, certP3, certP177379]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP271 : Nat.Prime 271 := by norm_num
private theorem certP549229 : Nat.Prime 549229 := by norm_num
private theorem certP818625824501 : Nat.Prime 818625824501 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 5, 11, 271, 549229]
  · decide
  · simp [certP2, certP5, certP11, certP271, certP549229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row76 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (76*q^2) := by
  apply repeatCertificate 76 2 38 241127 36 77824 12 [(5,1), (13,1), (17,1), (1609,1), (8514193,1), (818625824501,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP13, certP17, certP1609, certP8514193, certP818625824501]
  · decide +kernel
private theorem certP22433 : Nat.Prime 22433 := by norm_num
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP1250189 : Nat.Prime 1250189 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 107, 127]
  · decide
  · simp [certP2, certP23, certP107, certP127]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP250636817 : Nat.Prime 250636817 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 37, 67, 71, 89]
  · decide
  · simp [certP2, certP37, certP67, certP71, certP89]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2415637642247 : Nat.Prime 2415637642247 := by
  apply prime_of_lucas_residues _ 5 [2, 61, 79, 250636817]
  · decide
  · simp [certP2, certP61, certP79, certP250636817]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP58748307459447041 : Nat.Prime 58748307459447041 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 19, 2415637642247]
  · decide
  · simp [certP2, certP5, certP19, certP2415637642247]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row77 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (77*q^2) := by
  apply repeatCertificate 77 1 77 482254 60 77 1 [(2,4), (53,1), (22433,1), (1250189,1), (58748307459447041,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP22433, certP1250189, certP58748307459447041]
  · decide +kernel
private theorem certP6781 : Nat.Prime 6781 := by norm_num
private theorem certP821467 : Nat.Prime 821467 := by norm_num
private theorem certP420479 : Nat.Prime 420479 := by norm_num
private theorem certP37843111 : Nat.Prime 37843111 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 3, 5, 420479]
  · decide
  · simp [certP2, certP3, certP5, certP420479]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17097776775110351 : Nat.Prime 17097776775110351 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 5, 11, 821467, 37843111]
  · decide
  · simp [certP2, certP5, certP11, certP821467, certP37843111]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7386239566847671633 : Nat.Prime 7386239566847671633 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 3, 17097776775110351]
  · decide
  · simp [certP2, certP3, certP17097776775110351]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row78 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (78*q^2) := by
  apply repeatCertificate 78 2 39 241127 24 3159 5 [(2,4), (229,1), (6781,1), (7386239566847671633,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP229, certP6781, certP7386239566847671633]
  · decide +kernel
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP24413 : Nat.Prime 24413 := by norm_num
private theorem certP177269 : Nat.Prime 177269 := by norm_num
private theorem certP5672609 : Nat.Prime 5672609 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 177269]
  · decide
  · simp [certP2, certP177269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11345219 : Nat.Prime 11345219 := by
  apply prime_of_lucas_residues _ 2 [2, 5672609]
  · decide
  · simp [certP2, certP5672609]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22690439 : Nat.Prime 22690439 := by
  apply prime_of_lucas_residues _ 7 [2, 11345219]
  · decide
  · simp [certP2, certP11345219]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP105102113449 : Nat.Prime 105102113449 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 193, 22690439]
  · decide
  · simp [certP2, certP3, certP193, certP22690439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP163958456163532409 : Nat.Prime 163958456163532409 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 89, 313, 105102113449]
  · decide
  · simp [certP2, certP7, certP89, certP313, certP105102113449]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17707513265661500173 : Nat.Prime 17707513265661500173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 163958456163532409]
  · decide
  · simp [certP2, certP3, certP163958456163532409]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row79 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (79*q^2) := by
  apply repeatCertificate 79 1 79 482254 78 79 1 [(2,4), (5,2), (101,1), (181,1), (24413,1), (17707513265661500173,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP101, certP181, certP24413, certP17707513265661500173]
  · decide +kernel
private theorem certP977 : Nat.Prime 977 := by norm_num
private theorem certP2473 : Nat.Prime 2473 := by norm_num
private theorem certP46589 : Nat.Prime 46589 := by norm_num
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP239 : Nat.Prime 239 := by norm_num
private theorem certP1465549 : Nat.Prime 1465549 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 7, 73, 239]
  · decide
  · simp [certP2, certP3, certP7, certP73, certP239]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP503 : Nat.Prime 503 := by norm_num
private theorem certP2152841 : Nat.Prime 2152841 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 107, 503]
  · decide
  · simp [certP2, certP5, certP107, certP503]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row80 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (80*q^2) := by
  apply repeatCertificate 80 2 40 241127 32 2621440 7 [(977,1), (2473,1), (46589,1), (1465549,1), (2152841,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP977, certP2473, certP46589, certP1465549, certP2152841]
  · decide +kernel
private theorem certP2749 : Nat.Prime 2749 := by norm_num
private theorem certP150517 : Nat.Prime 150517 := by norm_num
private theorem certP256957 : Nat.Prime 256957 := by norm_num
private theorem certP304429 : Nat.Prime 304429 := by norm_num
private theorem certP14612593 : Nat.Prime 14612593 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 304429]
  · decide
  · simp [certP2, certP3, certP304429]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row81 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (81*q^2) := by
  apply repeatCertificate 81 1 81 482254 54 43046721 4 [(2,4), (5,1), (17,1), (2749,1), (150517,1), (256957,1), (14612593,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP17, certP2749, certP150517, certP256957, certP14612593]
  · decide +kernel
private theorem certP781897 : Nat.Prime 781897 := by norm_num
private theorem certP797 : Nat.Prime 797 := by norm_num
private theorem certP4127 : Nat.Prime 4127 := by norm_num
private theorem certP13156877 : Nat.Prime 13156877 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 797, 4127]
  · decide
  · simp [certP2, certP797, certP4127]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP296669 : Nat.Prime 296669 := by norm_num
private theorem certP1047241571 : Nat.Prime 1047241571 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 353, 296669]
  · decide
  · simp [certP2, certP5, certP353, certP296669]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3028622623333 : Nat.Prime 3028622623333 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 241, 1047241571]
  · decide
  · simp [certP2, certP3, certP241, certP1047241571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row82 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (82*q^2) := by
  apply repeatCertificate 82 2 41 241127 40 41 1 [(2,4), (73,1), (781897,1), (13156877,1), (3028622623333,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP781897, certP13156877, certP3028622623333]
  · decide +kernel
private theorem certP811 : Nat.Prime 811 := by norm_num
private theorem certP113497829 : Nat.Prime 113497829 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 59, 593, 811]
  · decide
  · simp [certP2, certP59, certP593, certP811]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15889696061 : Nat.Prime 15889696061 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 113497829]
  · decide
  · simp [certP2, certP5, certP7, certP113497829]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP991 : Nat.Prime 991 := by norm_num
private theorem certP251 : Nat.Prime 251 := by norm_num
private theorem certP241469 : Nat.Prime 241469 := by norm_num
private theorem certP1931753 : Nat.Prime 1931753 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 241469]
  · decide
  · simp [certP2, certP241469]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1939480013 : Nat.Prime 1939480013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 251, 1931753]
  · decide
  · simp [certP2, certP251, certP1931753]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14638140060996929 : Nat.Prime 14638140060996929 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 7, 17, 991, 1939480013]
  · decide
  · simp [certP2, certP7, certP17, certP991, certP1939480013]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row83 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (83*q^2) := by
  apply repeatCertificate 83 1 83 482254 82 83 1 [(2,4), (17,1), (61,1), (15889696061,1), (14638140060996929,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP61, certP15889696061, certP14638140060996929]
  · decide +kernel
private theorem certP2957 : Nat.Prime 2957 := by norm_num
private theorem certP133103 : Nat.Prime 133103 := by norm_num
private theorem certP198943 : Nat.Prime 198943 := by norm_num
private theorem certP385129 : Nat.Prime 385129 := by norm_num
private theorem certP326341801858292513 : Nat.Prime 326341801858292513 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 133103, 198943, 385129]
  · decide
  · simp [certP2, certP133103, certP198943, certP385129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row84 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (84*q^2) := by
  apply repeatCertificate 84 2 42 241127 24 870912 9 [(5,2), (37,1), (2957,1), (326341801858292513,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP37, certP2957, certP326341801858292513]
  · decide +kernel
private theorem certP1433 : Nat.Prime 1433 := by norm_num
private theorem certP3469 : Nat.Prime 3469 := by norm_num
private theorem certP337 : Nat.Prime 337 := by norm_num
private theorem certP5695301 : Nat.Prime 5695301 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 13, 13, 337]
  · decide
  · simp [certP2, certP5, certP13, certP337]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1231 : Nat.Prime 1231 := by norm_num
private theorem certP430121 : Nat.Prime 430121 := by norm_num
private theorem certP2555265417527 : Nat.Prime 2555265417527 := by
  apply prime_of_lucas_residues _ 5 [2, 19, 127, 1231, 430121]
  · decide
  · simp [certP2, certP19, certP127, certP1231, certP430121]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP112431678371189 : Nat.Prime 112431678371189 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 2555265417527]
  · decide
  · simp [certP2, certP11, certP2555265417527]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row85 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (85*q^2) := by
  apply repeatCertificate 85 1 85 482254 64 85 1 [(2,4), (37,1), (1433,1), (3469,1), (5695301,1), (112431678371189,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP1433, certP3469, certP5695301, certP112431678371189]
  · decide +kernel
private theorem certP744077 : Nat.Prime 744077 := by norm_num
private theorem certP101700444361 : Nat.Prime 101700444361 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 17, 67, 744077]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP67, certP744077]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2699 : Nat.Prime 2699 := by norm_num
private theorem certP178609 : Nat.Prime 178609 := by norm_num
private theorem certP170392987 : Nat.Prime 170392987 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 53, 178609]
  · decide
  · simp [certP2, certP3, certP53, certP178609]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2086064087797369 : Nat.Prime 2086064087797369 := by
  apply prime_of_lucas_residues _ 23 [2, 2, 2, 3, 3, 3, 3, 7, 2699, 170392987]
  · decide
  · simp [certP2, certP3, certP7, certP2699, certP170392987]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row86 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (86*q^2) := by
  apply repeatCertificate 86 2 43 241127 42 43 1 [(2,4), (13,1), (101700444361,1), (2086064087797369,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP101700444361, certP2086064087797369]
  · decide +kernel
private theorem certP1031 : Nat.Prime 1031 := by norm_num
private theorem certP72889 : Nat.Prime 72889 := by norm_num
private theorem certP1790639863853 : Nat.Prime 1790639863853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 23, 37, 1031, 72889]
  · decide
  · simp [certP2, certP7, certP23, certP37, certP1031, certP72889]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1151 : Nat.Prime 1151 := by norm_num
private theorem certP8863 : Nat.Prime 8863 := by norm_num
private theorem certP12855023 : Nat.Prime 12855023 := by
  apply prime_of_lucas_residues _ 5 [2, 23, 43, 67, 97]
  · decide
  · simp [certP2, certP23, certP43, certP67, certP97]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP47734273221252437 : Nat.Prime 47734273221252437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 13, 1151, 8863, 12855023]
  · decide
  · simp [certP2, certP7, certP13, certP1151, certP8863, certP12855023]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row87 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (87*q^2) := by
  apply repeatCertificate 87 1 87 482254 56 87 1 [(2,4), (1790639863853,1), (47734273221252437,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1790639863853, certP47734273221252437]
  · decide +kernel
private theorem certP188407 : Nat.Prime 188407 := by norm_num
private theorem certP13376520187 : Nat.Prime 13376520187 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 11833, 188407]
  · decide
  · simp [certP2, certP3, certP11833, certP188407]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP35569 : Nat.Prime 35569 := by norm_num
private theorem certP217229 : Nat.Prime 217229 := by norm_num
private theorem certP48214098198241 : Nat.Prime 48214098198241 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 5, 13, 35569, 217229]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP35569, certP217229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2579747431387084257564269 : Nat.Prime 2579747431387084257564269 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13376520187, 48214098198241]
  · decide
  · simp [certP2, certP13376520187, certP48214098198241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row88 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (88*q^2) := by
  apply repeatCertificate 88 2 44 241127 40 720896 8 [(2579747431387084257564269,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2579747431387084257564269]
  · decide +kernel
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP46477 : Nat.Prime 46477 := by norm_num
private theorem certP9481309 : Nat.Prime 9481309 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 17, 46477]
  · decide
  · simp [certP2, certP3, certP17, certP46477]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7529 : Nat.Prime 7529 := by norm_num
private theorem certP1641323 : Nat.Prime 1641323 := by
  apply prime_of_lucas_residues _ 2 [2, 109, 7529]
  · decide
  · simp [certP2, certP109, certP7529]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP499 : Nat.Prime 499 := by norm_num
private theorem certP1013 : Nat.Prime 1013 := by norm_num
private theorem certP110196167 : Nat.Prime 110196167 := by
  apply prime_of_lucas_residues _ 5 [2, 109, 499, 1013]
  · decide
  · simp [certP2, certP109, certP499, certP1013]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2633430849634180961 : Nat.Prime 2633430849634180961 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 5, 7, 13, 1641323, 110196167]
  · decide
  · simp [certP2, certP5, certP7, certP13, certP1641323, certP110196167]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row89 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (89*q^2) := by
  apply repeatCertificate 89 1 89 482254 88 89 1 [(2,4), (5,1), (13,1), (197,1), (9481309,1), (2633430849634180961,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP197, certP9481309, certP2633430849634180961]
  · decide +kernel
private theorem certP449 : Nat.Prime 449 := by norm_num
private theorem certP16763 : Nat.Prime 16763 := by norm_num
private theorem certP841569653 : Nat.Prime 841569653 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 11, 163, 16763]
  · decide
  · simp [certP2, certP7, certP11, certP163, certP16763]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19249 : Nat.Prime 19249 := by norm_num
private theorem certP1385929 : Nat.Prime 1385929 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 19249]
  · decide
  · simp [certP2, certP3, certP19249]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1696377097 : Nat.Prime 1696377097 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 17, 1385929]
  · decide
  · simp [certP2, certP3, certP17, certP1385929]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1262104560169 : Nat.Prime 1262104560169 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 31, 1696377097]
  · decide
  · simp [certP2, certP3, certP31, certP1696377097]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row90 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (90*q^2) := by
  apply repeatCertificate 90 2 45 241127 24 3645 3 [(2,4), (37,1), (449,1), (841569653,1), (1262104560169,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP449, certP841569653, certP1262104560169]
  · decide +kernel
private theorem certP1019 : Nat.Prime 1019 := by norm_num
private theorem certP9227 : Nat.Prime 9227 := by norm_num
private theorem certP410084789 : Nat.Prime 410084789 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 41, 271, 9227]
  · decide
  · simp [certP2, certP41, certP271, certP9227]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17443 : Nat.Prime 17443 := by norm_num
private theorem certP128437 : Nat.Prime 128437 := by norm_num
private theorem certP13441959547 : Nat.Prime 13441959547 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 17443, 128437]
  · decide
  · simp [certP2, certP3, certP17443, certP128437]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7772403833855023122031 : Nat.Prime 7772403833855023122031 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 47, 410084789, 13441959547]
  · decide
  · simp [certP2, certP3, certP5, certP47, certP410084789, certP13441959547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP177916666038469904962157167297 : Nat.Prime 177916666038469904962157167297 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 2, 3, 3, 3, 13, 1019, 7772403833855023122031]
  · decide
  · simp [certP2, certP3, certP13, certP1019, certP7772403833855023122031]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row91 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (91*q^2) := by
  apply repeatCertificate 91 1 91 482254 72 91 1 [(2,4), (177916666038469904962157167297,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP177916666038469904962157167297]
  · decide +kernel
private theorem certP40231 : Nat.Prime 40231 := by norm_num
private theorem certP57449869 : Nat.Prime 57449869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 17, 40231]
  · decide
  · simp [certP2, certP3, certP7, certP17, certP40231]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP89783 : Nat.Prime 89783 := by norm_num
private theorem certP11831 : Nat.Prime 11831 := by norm_num
private theorem certP3265357 : Nat.Prime 3265357 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 23, 11831]
  · decide
  · simp [certP2, certP3, certP23, certP11831]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13061429 : Nat.Prime 13061429 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3265357]
  · decide
  · simp [certP2, certP3265357]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1062461017595743 : Nat.Prime 1062461017595743 := by
  apply prime_of_lucas_residues _ 17 [2, 3, 151, 89783, 13061429]
  · decide
  · simp [certP2, certP3, certP151, certP89783, certP13061429]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP471732691812509893 : Nat.Prime 471732691812509893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 37, 1062461017595743]
  · decide
  · simp [certP2, certP3, certP37, certP1062461017595743]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row92 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (92*q^2) := by
  apply repeatCertificate 92 2 46 241127 44 94208 12 [(57449869,1), (471732691812509893,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP57449869, certP471732691812509893]
  · decide +kernel
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP3019 : Nat.Prime 3019 := by norm_num
private theorem certP90631 : Nat.Prime 90631 := by norm_num
private theorem certP116012755337 : Nat.Prime 116012755337 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 53, 3019, 90631]
  · decide
  · simp [certP2, certP53, certP3019, certP90631]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29123 : Nat.Prime 29123 := by norm_num
private theorem certP2795809 : Nat.Prime 2795809 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 2, 3, 29123]
  · decide
  · simp [certP2, certP3, certP29123]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11557874407 : Nat.Prime 11557874407 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 13, 53, 2795809]
  · decide
  · simp [certP2, certP3, certP13, certP53, certP2795809]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2126648890889 : Nat.Prime 2126648890889 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 23, 11557874407]
  · decide
  · simp [certP2, certP23, certP11557874407]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row93 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (93*q^2) := by
  apply repeatCertificate 93 1 93 482254 60 7533 5 [(2,4), (41,1), (137,1), (116012755337,1), (2126648890889,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP137, certP116012755337, certP2126648890889]
  · decide +kernel
private theorem certP409 : Nat.Prime 409 := by norm_num
private theorem certP6011 : Nat.Prime 6011 := by norm_num
private theorem certP4255789 : Nat.Prime 4255789 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 59, 6011]
  · decide
  · simp [certP2, certP3, certP59, certP6011]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7349 : Nat.Prime 7349 := by norm_num
private theorem certP31394929 : Nat.Prime 31394929 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 89, 7349]
  · decide
  · simp [certP2, certP3, certP89, certP7349]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1382291 : Nat.Prime 1382291 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 7, 7, 7, 13, 31]
  · decide
  · simp [certP2, certP5, certP7, certP13, certP31]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11058329 : Nat.Prime 11058329 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 1382291]
  · decide
  · simp [certP2, certP1382291]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14464294333 : Nat.Prime 14464294333 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 109, 11058329]
  · decide
  · simp [certP2, certP3, certP109, certP11058329]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row94 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (94*q^2) := by
  apply repeatCertificate 94 2 47 241127 46 47 1 [(2,4), (5,1), (409,1), (4255789,1), (31394929,1), (14464294333,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP409, certP4255789, certP31394929, certP14464294333]
  · decide +kernel
private theorem certP2647 : Nat.Prime 2647 := by norm_num
private theorem certP7845709 : Nat.Prime 7845709 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 13, 19, 2647]
  · decide
  · simp [certP2, certP3, certP13, certP19, certP2647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP701 : Nat.Prime 701 := by norm_num
private theorem certP1447 : Nat.Prime 1447 := by norm_num
private theorem certP5987 : Nat.Prime 5987 := by norm_num
private theorem certP4825523 : Nat.Prime 4825523 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 31, 5987]
  · decide
  · simp [certP2, certP13, certP31, certP5987]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4493384886645559 : Nat.Prime 4493384886645559 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 17, 701, 1447, 4825523]
  · decide
  · simp [certP2, certP3, certP17, certP701, certP1447, certP4825523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23854535606842583365909 : Nat.Prime 23854535606842583365909 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 31, 67, 71, 4493384886645559]
  · decide
  · simp [certP2, certP3, certP31, certP67, certP71, certP4493384886645559]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row95 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (95*q^2) := by
  apply repeatCertificate 95 1 95 482254 72 95 1 [(2,4), (7845709,1), (23854535606842583365909,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP7845709, certP23854535606842583365909]
  · decide +kernel
private theorem certP10046389 : Nat.Prime 10046389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 11, 11, 17, 37]
  · decide
  · simp [certP2, certP3, certP11, certP17, certP37]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11745091 : Nat.Prime 11745091 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 3, 5, 7, 103, 181]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP103, certP181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP68345718097009 : Nat.Prime 68345718097009 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 11, 103, 107, 11745091]
  · decide
  · simp [certP2, certP3, certP11, certP103, certP107, certP11745091]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row96 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (96*q^2) := by
  apply repeatCertificate 96 2 48 241127 32 201326592 7 [(13,1), (10046389,1), (68345718097009,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP10046389, certP68345718097009]
  · decide +kernel
private theorem certP1993 : Nat.Prime 1993 := by norm_num
private theorem certP289897 : Nat.Prime 289897 := by norm_num
private theorem certP1523 : Nat.Prime 1523 := by norm_num
private theorem certP419 : Nat.Prime 419 := by norm_num
private theorem certP158429 : Nat.Prime 158429 := by norm_num
private theorem certP17790309269 : Nat.Prime 17790309269 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 67, 419, 158429]
  · decide
  · simp [certP2, certP67, certP419, certP158429]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP146961332874510289 : Nat.Prime 146961332874510289 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 113, 1523, 17790309269]
  · decide
  · simp [certP2, certP3, certP113, certP1523, certP17790309269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row97 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (97*q^2) := by
  apply repeatCertificate 97 1 97 482254 96 97 1 [(2,4), (73,2), (1993,1), (289897,1), (146961332874510289,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP1993, certP289897, certP146961332874510289]
  · decide +kernel
private theorem certP1009 : Nat.Prime 1009 := by norm_num
private theorem certP10273 : Nat.Prime 10273 := by norm_num
private theorem certP10108633 : Nat.Prime 10108633 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 41, 10273]
  · decide
  · simp [certP2, certP3, certP41, certP10273]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP40434533 : Nat.Prime 40434533 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 10108633]
  · decide
  · simp [certP2, certP10108633]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP51169 : Nat.Prime 51169 := by norm_num
private theorem certP8801069 : Nat.Prime 8801069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 43, 51169]
  · decide
  · simp [certP2, certP43, certP51169]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37414682081489 : Nat.Prime 37414682081489 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 37, 43, 167, 8801069]
  · decide
  · simp [certP2, certP37, certP43, certP167, certP8801069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row98 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (98*q^2) := by
  apply repeatCertificate 98 2 49 241127 42 117649 3 [(2,4), (1009,1), (40434533,1), (37414682081489,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1009, certP40434533, certP37414682081489]
  · decide +kernel
private theorem certP389 : Nat.Prime 389 := by norm_num
private theorem certP31177 : Nat.Prime 31177 := by norm_num
private theorem certP1097 : Nat.Prime 1097 := by norm_num
private theorem certP78905017 : Nat.Prime 78905017 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 3, 3, 37, 1097]
  · decide
  · simp [certP2, certP3, certP37, certP1097]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP473430103 : Nat.Prime 473430103 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 78905017]
  · decide
  · simp [certP2, certP3, certP78905017]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP178361 : Nat.Prime 178361 := by norm_num
private theorem certP1426889 : Nat.Prime 1426889 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 178361]
  · decide
  · simp [certP2, certP178361]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1583846791 : Nat.Prime 1583846791 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 37, 1426889]
  · decide
  · simp [certP2, certP3, certP5, certP37, certP1426889]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP66521565223 : Nat.Prime 66521565223 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 1583846791]
  · decide
  · simp [certP2, certP3, certP7, certP1583846791]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP125973245900984431877 : Nat.Prime 125973245900984431877 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 473430103, 66521565223]
  · decide
  · simp [certP2, certP473430103, certP66521565223]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row99 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (99*q^2) := by
  apply repeatCertificate 99 1 99 482254 60 8019 3 [(2,4), (389,1), (31177,1), (125973245900984431877,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP389, certP31177, certP125973245900984431877]
  · decide +kernel
private theorem certP9631 : Nat.Prime 9631 := by norm_num
private theorem certP19207 : Nat.Prime 19207 := by norm_num
private theorem certP258733 : Nat.Prime 258733 := by norm_num
private theorem certP75550037 : Nat.Prime 75550037 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 73, 258733]
  · decide
  · simp [certP2, certP73, certP258733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26119612091863 : Nat.Prime 26119612091863 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 19207, 75550037]
  · decide
  · simp [certP2, certP3, certP19207, certP75550037]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP156717672551179 : Nat.Prime 156717672551179 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 26119612091863]
  · decide
  · simp [certP2, certP3, certP26119612091863]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1962152275642526433701 : Nat.Prime 1962152275642526433701 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 13, 9631, 156717672551179]
  · decide
  · simp [certP2, certP5, certP13, certP9631, certP156717672551179]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row100 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (100*q^2) := by
  apply repeatCertificate 100 2 50 241127 40 8000000 9 [(181,1), (1962152275642526433701,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP181, certP1962152275642526433701]
  · decide +kernel
private theorem certP509 : Nat.Prime 509 := by norm_num
private theorem certP1741 : Nat.Prime 1741 := by norm_num
private theorem certP1532081 : Nat.Prime 1532081 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 11, 1741]
  · decide
  · simp [certP2, certP5, certP11, certP1741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP467 : Nat.Prime 467 := by norm_num
private theorem certP67969049 : Nat.Prime 67969049 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 23, 113, 467]
  · decide
  · simp [certP2, certP7, certP23, certP113, certP467]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19361761 : Nat.Prime 19361761 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 2, 3, 5, 11, 19, 193]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP19, certP193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10047592253341 : Nat.Prime 10047592253341 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 3, 5, 31, 31, 19361761]
  · decide
  · simp [certP2, certP3, certP5, certP31, certP19361761]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row101 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (101*q^2) := by
  apply repeatCertificate 101 1 101 482254 100 101 1 [(2,4), (509,1), (1532081,1), (67969049,1), (10047592253341,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP509, certP1532081, certP67969049, certP10047592253341]
  · decide +kernel
private theorem certP658069 : Nat.Prime 658069 := by norm_num
private theorem certP2632277 : Nat.Prime 2632277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 658069]
  · decide
  · simp [certP2, certP658069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP221111269 : Nat.Prime 221111269 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 7, 2632277]
  · decide
  · simp [certP2, certP3, certP7, certP2632277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP373 : Nat.Prime 373 := by norm_num
private theorem certP1141381 : Nat.Prime 1141381 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 3, 5, 17, 373]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP258631 : Nat.Prime 258631 := by norm_num
private theorem certP261734573 : Nat.Prime 261734573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 23, 258631]
  · decide
  · simp [certP2, certP11, certP23, certP258631]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row102 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (102*q^2) := by
  apply repeatCertificate 102 2 51 241127 32 51 1 [(2,4), (13,1), (53,1), (61,1), (221111269,1), (1141381,1), (261734573,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP53, certP61, certP221111269, certP1141381, certP261734573]
  · decide +kernel
private theorem certP45233 : Nat.Prime 45233 := by norm_num
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP85607 : Nat.Prime 85607 := by norm_num
private theorem certP148100111 : Nat.Prime 148100111 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 173, 85607]
  · decide
  · simp [certP2, certP5, certP173, certP85607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5331603997 : Nat.Prime 5331603997 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 148100111]
  · decide
  · simp [certP2, certP3, certP148100111]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP120739 : Nat.Prime 120739 := by norm_num
private theorem certP4948638757 : Nat.Prime 4948638757 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 73, 337, 16763]
  · decide
  · simp [certP2, certP3, certP73, certP337, certP16763]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2389974779525693 : Nat.Prime 2389974779525693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 120739, 4948638757]
  · decide
  · simp [certP2, certP120739, certP4948638757]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row103 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (103*q^2) := by
  apply repeatCertificate 103 1 103 482254 102 103 1 [(2,4), (45233,1), (5331603997,1), (2389974779525693,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP45233, certP5331603997, certP2389974779525693]
  · decide +kernel
private theorem certP547 : Nat.Prime 547 := by norm_num
private theorem certP3772888741 : Nat.Prime 3772888741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 5, 53, 241, 547]
  · decide
  · simp [certP2, certP3, certP5, certP53, certP241, certP547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP234341 : Nat.Prime 234341 := by norm_num
private theorem certP23539 : Nat.Prime 23539 := by norm_num
private theorem certP20902633 : Nat.Prime 20902633 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 37, 23539]
  · decide
  · simp [certP2, certP3, certP37, certP23539]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1097229038047073 : Nat.Prime 1097229038047073 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 2, 7, 234341, 20902633]
  · decide
  · simp [certP2, certP7, certP234341, certP20902633]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row104 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (104*q^2) := by
  apply repeatCertificate 104 2 52 241127 48 212992 7 [(5,1), (3772888741,1), (1097229038047073,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP3772888741, certP1097229038047073]
  · decide +kernel
private theorem certP4721 : Nat.Prime 4721 := by norm_num
private theorem certP102317 : Nat.Prime 102317 := by norm_num
private theorem certP1432439 : Nat.Prime 1432439 := by
  apply prime_of_lucas_residues _ 7 [2, 7, 102317]
  · decide
  · simp [certP2, certP7, certP102317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7116356953 : Nat.Prime 7116356953 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 23, 1432439]
  · decide
  · simp [certP2, certP3, certP23, certP1432439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP35153 : Nat.Prime 35153 := by norm_num
private theorem certP32059537 : Nat.Prime 32059537 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 19, 35153]
  · decide
  · simp [certP2, certP3, certP19, certP35153]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP50012877721 : Nat.Prime 50012877721 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 3, 5, 13, 32059537]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP32059537]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4270913881312525729357 : Nat.Prime 4270913881312525729357 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7116356953, 50012877721]
  · decide
  · simp [certP2, certP3, certP7116356953, certP50012877721]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row105 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (105*q^2) := by
  apply repeatCertificate 105 1 105 482254 48 8505 5 [(2,4), (53,1), (4721,1), (4270913881312525729357,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP4721, certP4270913881312525729357]
  · decide +kernel
private theorem certP39937 : Nat.Prime 39937 := by norm_num
private theorem certP6163 : Nat.Prime 6163 := by norm_num
private theorem certP1627033 : Nat.Prime 1627033 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 11, 6163]
  · decide
  · simp [certP2, certP3, certP11, certP6163]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1069 : Nat.Prime 1069 := by norm_num
private theorem certP1931 : Nat.Prime 1931 := by norm_num
private theorem certP24061 : Nat.Prime 24061 := by norm_num
private theorem certP98823930986454617 : Nat.Prime 98823930986454617 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 31, 71, 113, 1069, 1931, 24061]
  · decide
  · simp [certP2, certP31, certP71, certP113, certP1069, certP1931, certP24061]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row106 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (106*q^2) := by
  apply repeatCertificate 106 2 53 241127 52 53 1 [(2,4), (39937,1), (1627033,1), (98823930986454617,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP39937, certP1627033, certP98823930986454617]
  · decide +kernel
private theorem certP11437 : Nat.Prime 11437 := by norm_num
private theorem certP693431 : Nat.Prime 693431 := by norm_num
private theorem certP22189793 : Nat.Prime 22189793 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 693431]
  · decide
  · simp [certP2, certP693431]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP105943 : Nat.Prime 105943 := by norm_num
private theorem certP1709 : Nat.Prime 1709 := by norm_num
private theorem certP334843 : Nat.Prime 334843 := by norm_num
private theorem certP59513655449 : Nat.Prime 59513655449 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 1709, 334843]
  · decide
  · simp [certP2, certP13, certP1709, certP334843]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2648123183678030941 : Nat.Prime 2648123183678030941 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 7, 105943, 59513655449]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP105943, certP59513655449]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row107 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (107*q^2) := by
  apply repeatCertificate 107 1 107 482254 106 107 1 [(2,4), (11437,1), (22189793,1), (2648123183678030941,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP11437, certP22189793, certP2648123183678030941]
  · decide +kernel
private theorem certP172709 : Nat.Prime 172709 := by norm_num
private theorem certP7019 : Nat.Prime 7019 := by norm_num
private theorem certP9311 : Nat.Prime 9311 := by norm_num
private theorem certP423630573528901 : Nat.Prime 423630573528901 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 17, 31, 41, 7019, 9311]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP31, certP41, certP7019, certP9311]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row108 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (108*q^2) := by
  apply repeatCertificate 108 2 54 241127 36 725594112 12 [(61,1), (172709,1), (423630573528901,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP61, certP172709, certP423630573528901]
  · decide +kernel
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP1269901 : Nat.Prime 1269901 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 5, 17, 83]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP83]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP548597233 : Nat.Prime 548597233 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 2, 2, 3, 3, 3, 1269901]
  · decide
  · simp [certP2, certP3, certP1269901]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3301 : Nat.Prime 3301 := by norm_num
private theorem certP6575593 : Nat.Prime 6575593 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 83, 3301]
  · decide
  · simp [certP2, certP3, certP83, certP3301]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP325813 : Nat.Prime 325813 := by norm_num
private theorem certP179 : Nat.Prime 179 := by norm_num
private theorem certP3187 : Nat.Prime 3187 := by norm_num
private theorem certP30805543 : Nat.Prime 30805543 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 179, 3187]
  · decide
  · simp [certP2, certP3, certP179, certP3187]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP263992867231988520749 : Nat.Prime 263992867231988520749 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 6575593, 325813, 30805543]
  · decide
  · simp [certP2, certP6575593, certP325813, certP30805543]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row109 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (109*q^2) := by
  apply repeatCertificate 109 1 109 482254 108 109 1 [(2,4), (5,1), (548597233,1), (263992867231988520749,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP548597233, certP263992867231988520749]
  · decide +kernel
private theorem certP11071 : Nat.Prime 11071 := by norm_num
private theorem certP1107101 : Nat.Prime 1107101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 11071]
  · decide
  · simp [certP2, certP5, certP11071]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10497841 : Nat.Prime 10497841 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 5, 17, 31, 83]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP31, certP83]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24847 : Nat.Prime 24847 := by norm_num
private theorem certP122741 : Nat.Prime 122741 := by norm_num
private theorem certP622148107909 : Nat.Prime 622148107909 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 17, 24847, 122741]
  · decide
  · simp [certP2, certP3, certP17, certP24847, certP122741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row110 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (110*q^2) := by
  apply repeatCertificate 110 2 55 241127 40 34375 5 [(2,4), (1107101,1), (10497841,1), (622148107909,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1107101, certP10497841, certP622148107909]
  · decide +kernel
private theorem certP1409 : Nat.Prime 1409 := by norm_num
private theorem certP79481 : Nat.Prime 79481 := by norm_num
private theorem certP38327 : Nat.Prime 38327 := by norm_num
private theorem certP59636813 : Nat.Prime 59636813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 389, 38327]
  · decide
  · simp [certP2, certP389, certP38327]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14429377 : Nat.Prime 14429377 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 2, 3, 3, 13, 41, 47]
  · decide
  · simp [certP2, certP3, certP13, certP41, certP47]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP51631323471330061 : Nat.Prime 51631323471330061 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 59636813, 14429377]
  · decide
  · simp [certP2, certP3, certP5, certP59636813, certP14429377]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row111 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (111*q^2) := by
  apply repeatCertificate 111 1 111 482254 72 8991 5 [(2,4), (17,1), (29,1), (1409,1), (79481,1), (51631323471330061,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP29, certP1409, certP79481, certP51631323471330061]
  · decide +kernel
private theorem certP2017 : Nat.Prime 2017 := by norm_num
private theorem certP311 : Nat.Prime 311 := by norm_num
private theorem certP8563 : Nat.Prime 8563 := by norm_num
private theorem certP222799 : Nat.Prime 222799 := by norm_num
private theorem certP7631311349 : Nat.Prime 7631311349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 8563, 222799]
  · decide
  · simp [certP2, certP8563, certP222799]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP152626226981 : Nat.Prime 152626226981 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7631311349]
  · decide
  · simp [certP2, certP5, certP7631311349]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP633704094425113 : Nat.Prime 633704094425113 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 173, 152626226981]
  · decide
  · simp [certP2, certP3, certP173, certP152626226981]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP189198694431561737281 : Nat.Prime 189198694431561737281 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 2, 3, 5, 311, 633704094425113]
  · decide
  · simp [certP2, certP3, certP5, certP311, certP633704094425113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row112 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (112*q^2) := by
  apply repeatCertificate 112 2 56 241127 48 14680064 7 [(2017,1), (189198694431561737281,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2017, certP189198694431561737281]
  · decide +kernel
private theorem certP10169 : Nat.Prime 10169 := by norm_num
private theorem certP47741 : Nat.Prime 47741 := by norm_num
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP32299 : Nat.Prime 32299 := by norm_num
private theorem certP12209023 : Nat.Prime 12209023 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 7, 32299]
  · decide
  · simp [certP2, certP3, certP7, certP32299]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP91691 : Nat.Prime 91691 := by norm_num
private theorem certP47312557 : Nat.Prime 47312557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 43, 91691]
  · decide
  · simp [certP2, certP3, certP43, certP91691]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7286133779 : Nat.Prime 7286133779 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 11, 47312557]
  · decide
  · simp [certP2, certP7, certP11, certP47312557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1724690073945758934797 : Nat.Prime 1724690073945758934797 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 37, 131, 12209023, 7286133779]
  · decide
  · simp [certP2, certP37, certP131, certP12209023, certP7286133779]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row113 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (113*q^2) := by
  apply repeatCertificate 113 1 113 482254 112 113 1 [(2,4), (10169,1), (47741,1), (1724690073945758934797,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP10169, certP47741, certP1724690073945758934797]
  · decide +kernel
private theorem certP3613 : Nat.Prime 3613 := by norm_num
private theorem certP7926923 : Nat.Prime 7926923 := by
  apply prime_of_lucas_residues _ 2 [2, 1097, 3613]
  · decide
  · simp [certP2, certP1097, certP3613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4582069 : Nat.Prime 4582069 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 271, 1409]
  · decide
  · simp [certP2, certP3, certP271, certP1409]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP61720469431 : Nat.Prime 61720469431 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 5, 449, 4582069]
  · decide
  · simp [certP2, certP3, certP5, certP449, certP4582069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP82088224343231 : Nat.Prime 82088224343231 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 7, 19, 61720469431]
  · decide
  · simp [certP2, certP5, certP7, certP19, certP61720469431]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23425453208718637495669 : Nat.Prime 23425453208718637495669 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 7926923, 82088224343231]
  · decide
  · simp [certP2, certP3, certP7926923, certP82088224343231]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10775708476010573248007741 : Nat.Prime 10775708476010573248007741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 23, 23425453208718637495669]
  · decide
  · simp [certP2, certP5, certP23, certP23425453208718637495669]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row114 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (114*q^2) := by
  apply repeatCertificate 114 2 57 241127 36 4617 5 [(2,4), (5,1), (10775708476010573248007741,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP10775708476010573248007741]
  · decide +kernel
private theorem certP266099 : Nat.Prime 266099 := by norm_num
private theorem certP3193189 : Nat.Prime 3193189 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 266099]
  · decide
  · simp [certP2, certP3, certP266099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP103813 : Nat.Prime 103813 := by norm_num
private theorem certP1129 : Nat.Prime 1129 := by norm_num
private theorem certP16273 : Nat.Prime 16273 := by norm_num
private theorem certP73488869 : Nat.Prime 73488869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1129, 16273]
  · decide
  · simp [certP2, certP1129, certP16273]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2197180787759137 : Nat.Prime 2197180787759137 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 3, 103813, 73488869]
  · decide
  · simp [certP2, certP3, certP103813, certP73488869]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row115 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (115*q^2) := by
  apply repeatCertificate 115 1 115 482254 88 115 1 [(2,4), (13,1), (17,1), (449,1), (593,1), (3193189,1), (2197180787759137,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP17, certP449, certP593, certP3193189, certP2197180787759137]
  · decide +kernel
private theorem certP1181 : Nat.Prime 1181 := by norm_num
private theorem certP118757 : Nat.Prime 118757 := by norm_num
private theorem certP5449 : Nat.Prime 5449 := by norm_num
private theorem certP44501 : Nat.Prime 44501 := by norm_num
private theorem certP2315255841053 : Nat.Prime 2315255841053 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 7, 11, 31, 5449, 44501]
  · decide
  · simp [certP2, certP7, certP11, certP31, certP5449, certP44501]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row116 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (116*q^2) := by
  apply repeatCertificate 116 2 58 241127 56 14848 9 [(5,4), (1181,1), (2749,1), (118757,1), (2315255841053,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP1181, certP2749, certP118757, certP2315255841053]
  · decide +kernel
private theorem certP5557 : Nat.Prime 5557 := by norm_num
private theorem certP32467 : Nat.Prime 32467 := by norm_num
private theorem certP1627 : Nat.Prime 1627 := by norm_num
private theorem certP15671 : Nat.Prime 15671 := by norm_num
private theorem certP8158949441 : Nat.Prime 8158949441 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 5, 1627, 15671]
  · decide
  · simp [certP2, certP5, certP1627, certP15671]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17664365641329149749 : Nat.Prime 17664365641329149749 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5557, 32467, 8158949441]
  · decide
  · simp [certP2, certP3, certP5557, certP32467, certP8158949441]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP337742671062213343200881 : Nat.Prime 337742671062213343200881 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 239, 17664365641329149749]
  · decide
  · simp [certP2, certP5, certP239, certP17664365641329149749]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row117 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (117*q^2) := by
  apply repeatCertificate 117 1 117 482254 72 767637 5 [(2,4), (113,1), (337742671062213343200881,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP337742671062213343200881]
  · decide +kernel
private theorem certP12289 : Nat.Prime 12289 := by norm_num
private theorem certP25633 : Nat.Prime 25633 := by norm_num
private theorem certP29389 : Nat.Prime 29389 := by norm_num
private theorem certP81359449597 : Nat.Prime 81359449597 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 25633, 29389]
  · decide
  · simp [certP2, certP3, certP25633, certP29389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP140869 : Nat.Prime 140869 := by norm_num
private theorem certP878567 : Nat.Prime 878567 := by norm_num
private theorem certP9901028377841 : Nat.Prime 9901028377841 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 5, 140869, 878567]
  · decide
  · simp [certP2, certP5, certP140869, certP878567]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row118 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (118*q^2) := by
  apply repeatCertificate 118 2 59 241127 58 59 1 [(2,4), (12289,1), (81359449597,1), (9901028377841,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP12289, certP81359449597, certP9901028377841]
  · decide +kernel
private theorem certP367 : Nat.Prime 367 := by norm_num
private theorem certP6389 : Nat.Prime 6389 := by norm_num
private theorem certP11078527 : Nat.Prime 11078527 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 17, 17, 6389]
  · decide
  · simp [certP2, certP3, certP17, certP6389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP443141081 : Nat.Prime 443141081 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 11078527]
  · decide
  · simp [certP2, certP5, certP11078527]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7741 : Nat.Prime 7741 := by norm_num
private theorem certP941999 : Nat.Prime 941999 := by norm_num
private theorem certP14584028519 : Nat.Prime 14584028519 := by
  apply prime_of_lucas_residues _ 7 [2, 7741, 941999]
  · decide
  · simp [certP2, certP7741, certP941999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11470223336712278080285669 : Nat.Prime 11470223336712278080285669 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 31, 367, 443141081, 14584028519]
  · decide
  · simp [certP2, certP3, certP13, certP31, certP367, certP443141081, certP14584028519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row119 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (119*q^2) := by
  apply repeatCertificate 119 1 119 482254 96 119 1 [(2,4), (5,1), (53,1), (181,1), (11470223336712278080285669,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP53, certP181, certP11470223336712278080285669]
  · decide +kernel
private theorem certP342299 : Nat.Prime 342299 := by norm_num
private theorem certP463734362437 : Nat.Prime 463734362437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 17, 29, 229, 342299]
  · decide
  · simp [certP2, certP3, certP17, certP29, certP229, certP342299]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22907 : Nat.Prime 22907 := by norm_num
private theorem certP4673029 : Nat.Prime 4673029 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 17, 22907]
  · decide
  · simp [certP2, certP3, certP17, certP22907]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2238250046189 : Nat.Prime 2238250046189 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 61, 151, 4673029]
  · decide
  · simp [certP2, certP13, certP61, certP151, certP4673029]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row120 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (120*q^2) := by
  apply repeatCertificate 120 2 60 241127 32 245760 7 [(17,1), (463734362437,1), (2238250046189,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP463734362437, certP2238250046189]
  · decide +kernel
private theorem certP196453 : Nat.Prime 196453 := by norm_num
private theorem certP12572993 : Nat.Prime 12572993 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 196453]
  · decide
  · simp [certP2, certP196453]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1303 : Nat.Prime 1303 := by norm_num
private theorem certP913579 : Nat.Prime 913579 := by norm_num
private theorem certP3654317 : Nat.Prime 3654317 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 913579]
  · decide
  · simp [certP2, certP913579]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP65777707 : Nat.Prime 65777707 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3654317]
  · decide
  · simp [certP2, certP3, certP3654317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP514250113327 : Nat.Prime 514250113327 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 1303, 65777707]
  · decide
  · simp [certP2, certP3, certP1303, certP65777707]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9310554828157791903841 : Nat.Prime 9310554828157791903841 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 2, 3, 3, 5, 12572993, 514250113327]
  · decide
  · simp [certP2, certP3, certP5, certP12572993, certP514250113327]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row121 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (121*q^2) := by
  apply repeatCertificate 121 1 121 482254 110 1771561 3 [(2,4), (61,1), (101,1), (9310554828157791903841,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP101, certP9310554828157791903841]
  · decide +kernel
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP33997 : Nat.Prime 33997 := by norm_num
private theorem certP32369 : Nat.Prime 32369 := by norm_num
private theorem certP309433 : Nat.Prime 309433 := by norm_num
private theorem certP105031 : Nat.Prime 105031 := by norm_num
private theorem certP144102533 : Nat.Prime 144102533 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 7, 7, 105031]
  · decide
  · simp [certP2, certP7, certP105031]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP624261107313047 : Nat.Prime 624261107313047 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 309433, 144102533]
  · decide
  · simp [certP2, certP7, certP309433, certP144102533]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP80826831130464073373 : Nat.Prime 80826831130464073373 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 32369, 624261107313047]
  · decide
  · simp [certP2, certP32369, certP624261107313047]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row122 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (122*q^2) := by
  apply repeatCertificate 122 2 61 241127 60 61 1 [(2,4), (13,1), (317,1), (33997,1), (80826831130464073373,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP317, certP33997, certP80826831130464073373]
  · decide +kernel
private theorem certP569 : Nat.Prime 569 := by norm_num
private theorem certP997 : Nat.Prime 997 := by norm_num
private theorem certP7841 : Nat.Prime 7841 := by norm_num
private theorem certP331 : Nat.Prime 331 := by norm_num
private theorem certP5752781 : Nat.Prime 5752781 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 11, 79, 331]
  · decide
  · simp [certP2, certP5, certP11, certP79, certP331]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP479 : Nat.Prime 479 := by norm_num
private theorem certP198647 : Nat.Prime 198647 := by norm_num
private theorem certP380607653 : Nat.Prime 380607653 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 479, 198647]
  · decide
  · simp [certP2, certP479, certP198647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row123 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (123*q^2) := by
  apply repeatCertificate 123 1 123 482254 80 123 1 [(2,4), (17,1), (29,1), (73,1), (569,1), (997,1), (7841,1), (5752781,1), (380607653,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP29, certP73, certP569, certP997, certP7841, certP5752781, certP380607653]
  · decide +kernel
private theorem certP8293 : Nat.Prime 8293 := by norm_num
private theorem certP2467 : Nat.Prime 2467 := by norm_num
private theorem certP5239909 : Nat.Prime 5239909 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 59, 2467]
  · decide
  · simp [certP2, certP3, certP59, certP2467]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3240619 : Nat.Prime 3240619 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 271, 1993]
  · decide
  · simp [certP2, certP3, certP271, certP1993]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP114264225941 : Nat.Prime 114264225941 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 41, 43, 3240619]
  · decide
  · simp [certP2, certP5, certP41, certP43, certP3240619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row124 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (124*q^2) := by
  apply repeatCertificate 124 2 62 241127 60 126976 12 [(13,2), (109,1), (8293,1), (5239909,1), (114264225941,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP109, certP8293, certP5239909, certP114264225941]
  · decide +kernel
private theorem certP29423 : Nat.Prime 29423 := by norm_num
private theorem certP1054439 : Nat.Prime 1054439 := by
  apply prime_of_lucas_residues _ 7 [2, 7, 11, 41, 167]
  · decide
  · simp [certP2, certP7, certP11, certP41, certP167]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5573 : Nat.Prime 5573 := by norm_num
private theorem certP3956831 : Nat.Prime 3956831 := by
  apply prime_of_lucas_residues _ 19 [2, 5, 71, 5573]
  · decide
  · simp [certP2, certP5, certP71, certP5573]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP245323523 : Nat.Prime 245323523 := by
  apply prime_of_lucas_residues _ 2 [2, 31, 3956831]
  · decide
  · simp [certP2, certP31, certP3956831]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1673833794581742662457521 : Nat.Prime 1673833794581742662457521 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 2749, 29423, 1054439, 245323523]
  · decide
  · simp [certP2, certP5, certP2749, certP29423, certP1054439, certP245323523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row125 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (125*q^2) := by
  apply repeatCertificate 125 1 125 482254 100 48828125 4 [(2,4), (1673833794581742662457521,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1673833794581742662457521]
  · decide +kernel
private theorem certP11657 : Nat.Prime 11657 := by norm_num
private theorem certP53857 : Nat.Prime 53857 := by norm_num
private theorem certP651029 : Nat.Prime 651029 := by norm_num
private theorem certP55711 : Nat.Prime 55711 := by norm_num
private theorem certP436774241 : Nat.Prime 436774241 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 7, 7, 55711]
  · decide
  · simp [certP2, certP5, certP7, certP55711]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row126 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (126*q^2) := by
  apply repeatCertificate 126 2 63 241127 36 413343 5 [(2,4), (5,1), (11657,1), (53857,1), (651029,1), (436774241,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP11657, certP53857, certP651029, certP436774241]
  · decide +kernel
private theorem certP1949 : Nat.Prime 1949 := by norm_num
private theorem certP1255157 : Nat.Prime 1255157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 23, 1949]
  · decide
  · simp [certP2, certP7, certP23, certP1949]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP573863 : Nat.Prime 573863 := by norm_num
private theorem certP36821 : Nat.Prime 36821 := by norm_num
private theorem certP13918339 : Nat.Prime 13918339 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 7, 36821]
  · decide
  · simp [certP2, certP3, certP7, certP36821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16061 : Nat.Prime 16061 := by norm_num
private theorem certP49146661 : Nat.Prime 49146661 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 3, 5, 17, 16061]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP16061]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP491466611 : Nat.Prime 491466611 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 49146661]
  · decide
  · simp [certP2, certP5, certP49146661]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15701807333688984821309 : Nat.Prime 15701807333688984821309 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 573863, 13918339, 491466611]
  · decide
  · simp [certP2, certP573863, certP13918339, certP491466611]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1067722898690850967849013 : Nat.Prime 1067722898690850967849013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 15701807333688984821309]
  · decide
  · simp [certP2, certP17, certP15701807333688984821309]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row127 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (127*q^2) := by
  apply repeatCertificate 127 1 127 482254 126 127 1 [(2,4), (1255157,1), (1067722898690850967849013,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1255157, certP1067722898690850967849013]
  · decide +kernel
private theorem certP1381 : Nat.Prime 1381 := by norm_num
private theorem certP6329 : Nat.Prime 6329 := by norm_num
private theorem certP8677 : Nat.Prime 8677 := by norm_num
private theorem certP48677 : Nat.Prime 48677 := by norm_num
private theorem certP215461 : Nat.Prime 215461 := by norm_num
private theorem row128 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (128*q^2) := by
  apply repeatCertificate 128 2 64 241127 64 1073741824 5 [(17,1), (1381,1), (6329,1), (8677,1), (48677,1), (215461,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP1381, certP6329, certP8677, certP48677, certP215461]
  · decide +kernel
theorem range65_128 (s : ℕ) (lo : 65 ≤ s) (hi : s ≤ 128) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row65
  · exact row66
  · exact row67
  · exact row68
  · exact row69
  · exact row70
  · exact row71
  · exact row72
  · exact row73
  · exact row74
  · exact row75
  · exact row76
  · exact row77
  · exact row78
  · exact row79
  · exact row80
  · exact row81
  · exact row82
  · exact row83
  · exact row84
  · exact row85
  · exact row86
  · exact row87
  · exact row88
  · exact row89
  · exact row90
  · exact row91
  · exact row92
  · exact row93
  · exact row94
  · exact row95
  · exact row96
  · exact row97
  · exact row98
  · exact row99
  · exact row100
  · exact row101
  · exact row102
  · exact row103
  · exact row104
  · exact row105
  · exact row106
  · exact row107
  · exact row108
  · exact row109
  · exact row110
  · exact row111
  · exact row112
  · exact row113
  · exact row114
  · exact row115
  · exact row116
  · exact row117
  · exact row118
  · exact row119
  · exact row120
  · exact row121
  · exact row122
  · exact row123
  · exact row124
  · exact row125
  · exact row126
  · exact row127
  · exact row128
end TotientCounterexample.RepeatedRange_65_128
#print axioms TotientCounterexample.RepeatedRange_65_128.range65_128
