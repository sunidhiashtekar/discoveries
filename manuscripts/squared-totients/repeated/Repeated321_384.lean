import Repeated
namespace TotientCounterexample.RepeatedRange_321_384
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
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP610721 : Nat.Prime 610721 := by norm_num
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP22453 : Nat.Prime 22453 := by norm_num
private theorem certP138759541 : Nat.Prime 138759541 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 103, 22453]
  · decide
  · simp [certP2, certP3, certP5, certP103, certP22453]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5647 : Nat.Prime 5647 := by norm_num
private theorem certP1801 : Nat.Prime 1801 := by norm_num
private theorem certP3761 : Nat.Prime 3761 := by norm_num
private theorem certP13547123 : Nat.Prime 13547123 := by
  apply prime_of_lucas_residues _ 2 [2, 1801, 3761]
  · decide
  · simp [certP2, certP1801, certP3761]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP459003621487 : Nat.Prime 459003621487 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5647, 13547123]
  · decide
  · simp [certP2, certP3, certP5647, certP13547123]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP285336270620234881452161 : Nat.Prime 285336270620234881452161 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 5, 7, 138759541, 459003621487]
  · decide
  · simp [certP2, certP5, certP7, certP138759541, certP459003621487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row321 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (321*q^2) := by
  apply repeatCertificate 321 1 321 482254 212 321 1 [(2,4), (97,1), (610721,1), (285336270620234881452161,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP97, certP610721, certP285336270620234881452161]
  · decide +kernel
private theorem certP29947 : Nat.Prime 29947 := by norm_num
private theorem certP1197881 : Nat.Prime 1197881 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 29947]
  · decide
  · simp [certP2, certP5, certP29947]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP129371149 : Nat.Prime 129371149 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 3, 1197881]
  · decide
  · simp [certP2, certP3, certP1197881]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP80369 : Nat.Prime 80369 := by norm_num
private theorem certP5786569 : Nat.Prime 5786569 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 80369]
  · decide
  · simp [certP2, certP3, certP80369]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP231462761 : Nat.Prime 231462761 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 5, 5786569]
  · decide
  · simp [certP2, certP5, certP5786569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP132667 : Nat.Prime 132667 := by norm_num
private theorem certP853 : Nat.Prime 853 := by norm_num
private theorem certP2270687 : Nat.Prime 2270687 := by
  apply prime_of_lucas_residues _ 5 [2, 11, 11, 11, 853]
  · decide
  · simp [certP2, certP11, certP853]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13254790218077 : Nat.Prime 13254790218077 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 132667, 2270687]
  · decide
  · simp [certP2, certP11, certP132667, certP2270687]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row322 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (322*q^2) := by
  apply repeatCertificate 322 2 161 241127 132 161 1 [(2,4), (129371149,1), (231462761,1), (13254790218077,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP129371149, certP231462761, certP13254790218077]
  · decide +kernel
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP8867 : Nat.Prime 8867 := by norm_num
private theorem certP20216761 : Nat.Prime 20216761 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 5, 19, 8867]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP8867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP167381 : Nat.Prime 167381 := by norm_num
private theorem certP631 : Nat.Prime 631 := by norm_num
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP2083 : Nat.Prime 2083 := by norm_num
private theorem certP5961547 : Nat.Prime 5961547 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 53, 2083]
  · decide
  · simp [certP2, certP3, certP53, certP2083]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6226525841057 : Nat.Prime 6226525841057 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 127, 257, 5961547]
  · decide
  · simp [certP2, certP127, certP257, certP5961547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP495046163519077843 : Nat.Prime 495046163519077843 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 7, 631, 6226525841057]
  · decide
  · simp [certP2, certP3, certP7, certP631, certP6226525841057]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1988671725503682442540393 : Nat.Prime 1988671725503682442540393 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 167381, 495046163519077843]
  · decide
  · simp [certP2, certP3, certP167381, certP495046163519077843]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row323 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (323*q^2) := by
  apply repeatCertificate 323 1 323 482254 288 323 1 [(2,4), (20216761,1), (1988671725503682442540393,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP20216761, certP1988671725503682442540393]
  · decide +kernel
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP16381 : Nat.Prime 16381 := by norm_num
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP433 : Nat.Prime 433 := by norm_num
private theorem certP1238381 : Nat.Prime 1238381 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 11, 13, 433]
  · decide
  · simp [certP2, certP5, certP11, certP13, certP433]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP14303 : Nat.Prime 14303 := by norm_num
private theorem certP435612169 : Nat.Prime 435612169 := by
  apply prime_of_lucas_residues _ 35 [2, 2, 2, 3, 3, 3, 3, 47, 14303]
  · decide
  · simp [certP2, certP3, certP47, certP14303]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row324 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (324*q^2) := by
  apply repeatCertificate 324 2 162 241127 108 176319369216 12 [(5,1), (101,1), (16381,1), (1238381,1), (435612169,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP101, certP16381, certP1238381, certP435612169]
  · decide +kernel
private theorem certP397 : Nat.Prime 397 := by norm_num
private theorem certP3089 : Nat.Prime 3089 := by norm_num
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP263 : Nat.Prime 263 := by norm_num
private theorem certP35582849 : Nat.Prime 35582849 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 7, 151, 263]
  · decide
  · simp [certP2, certP7, certP151, certP263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP246097 : Nat.Prime 246097 := by norm_num
private theorem certP337 : Nat.Prime 337 := by norm_num
private theorem certP6529 : Nat.Prime 6529 := by norm_num
private theorem certP35204369 : Nat.Prime 35204369 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 337, 6529]
  · decide
  · simp [certP2, certP337, certP6529]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row325 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (325*q^2) := by
  apply repeatCertificate 325 1 325 482254 240 203125 3 [(2,4), (101,1), (397,1), (3089,1), (35582849,1), (246097,1), (35204369,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP101, certP397, certP3089, certP35582849, certP246097, certP35204369]
  · decide +kernel
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP613 : Nat.Prime 613 := by norm_num
private theorem certP4494517 : Nat.Prime 4494517 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 13, 47, 613]
  · decide
  · simp [certP2, certP3, certP13, certP47, certP613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP5686843 : Nat.Prime 5686843 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 7, 7, 23, 29, 29]
  · decide
  · simp [certP2, certP3, certP7, certP23, certP29]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP68242117 : Nat.Prime 68242117 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5686843]
  · decide
  · simp [certP2, certP3, certP5686843]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP435343 : Nat.Prime 435343 := by norm_num
private theorem certP1177167473 : Nat.Prime 1177167473 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 13, 13, 435343]
  · decide
  · simp [certP2, certP13, certP435343]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5215083321474088759232889869 : Nat.Prime 5215083321474088759232889869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 157, 4494517, 68242117, 1177167473]
  · decide
  · simp [certP2, certP23, certP157, certP4494517, certP68242117, certP1177167473]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row326 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (326*q^2) := by
  apply repeatCertificate 326 2 163 241127 162 163 1 [(2,4), (113,1), (5215083321474088759232889869,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP5215083321474088759232889869]
  · decide +kernel
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP4493 : Nat.Prime 4493 := by norm_num
private theorem certP551021521 : Nat.Prime 551021521 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 3, 5, 7, 73, 4493]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP73, certP4493]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17401 : Nat.Prime 17401 := by norm_num
private theorem certP6498403451 : Nat.Prime 6498403451 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 5, 7, 11, 97, 17401]
  · decide
  · simp [certP2, certP5, certP7, certP11, certP97, certP17401]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1143719007377 : Nat.Prime 1143719007377 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 11, 6498403451]
  · decide
  · simp [certP2, certP11, certP6498403451]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP67132893450807122618660509 : Nat.Prime 67132893450807122618660509 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 3, 11, 269, 551021521, 1143719007377]
  · decide
  · simp [certP2, certP3, certP11, certP269, certP551021521, certP1143719007377]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row327 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (327*q^2) := by
  apply repeatCertificate 327 1 327 482254 216 26487 5 [(2,4), (17,1), (197,1), (67132893450807122618660509,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP197, certP67132893450807122618660509]
  · decide +kernel
private theorem certP3923 : Nat.Prime 3923 := by norm_num
private theorem certP21317 : Nat.Prime 21317 := by norm_num
private theorem certP847973632741 : Nat.Prime 847973632741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 13, 13, 3923, 21317]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP3923, certP21317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP42073 : Nat.Prime 42073 := by norm_num
private theorem certP96517 : Nat.Prime 96517 := by norm_num
private theorem certP1266957039193 : Nat.Prime 1266957039193 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 13, 42073, 96517]
  · decide
  · simp [certP2, certP3, certP13, certP42073, certP96517]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row328 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (328*q^2) := by
  apply repeatCertificate 328 2 164 241127 160 671744 7 [(29,1), (73,1), (847973632741,1), (1266957039193,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP29, certP73, certP847973632741, certP1266957039193]
  · decide +kernel
private theorem certP43177 : Nat.Prime 43177 := by norm_num
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP677 : Nat.Prime 677 := by norm_num
private theorem certP5711661292273 : Nat.Prime 5711661292273 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 13, 17, 23, 151, 229, 677]
  · decide
  · simp [certP2, certP3, certP13, certP17, certP23, certP151, certP229, certP677]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP457 : Nat.Prime 457 := by norm_num
private theorem certP2371 : Nat.Prime 2371 := by norm_num
private theorem certP168617 : Nat.Prime 168617 := by norm_num
private theorem certP1461635555993 : Nat.Prime 1461635555993 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 457, 2371, 168617]
  · decide
  · simp [certP2, certP457, certP2371, certP168617]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29232711119861 : Nat.Prime 29232711119861 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 1461635555993]
  · decide
  · simp [certP2, certP5, certP1461635555993]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row329 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (329*q^2) := by
  apply repeatCertificate 329 1 329 482254 276 329 1 [(2,4), (5,1), (43177,1), (5711661292273,1), (29232711119861,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP43177, certP5711661292273, certP29232711119861]
  · decide +kernel
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP509 : Nat.Prime 509 := by norm_num
private theorem certP877 : Nat.Prime 877 := by norm_num
private theorem certP199 : Nat.Prime 199 := by norm_num
private theorem certP4300789 : Nat.Prime 4300789 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 199, 1801]
  · decide
  · simp [certP2, certP3, certP199, certP1801]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP251 : Nat.Prime 251 := by norm_num
private theorem certP2477 : Nat.Prime 2477 := by norm_num
private theorem certP886582703 : Nat.Prime 886582703 := by
  apply prime_of_lucas_residues _ 5 [2, 23, 31, 251, 2477]
  · decide
  · simp [certP2, certP23, certP31, certP251, certP2477]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP145399563293 : Nat.Prime 145399563293 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 41, 886582703]
  · decide
  · simp [certP2, certP41, certP886582703]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row330 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (330*q^2) := by
  apply repeatCertificate 330 2 165 241127 80 103125 5 [(2,4), (37,2), (509,1), (877,1), (4300789,1), (145399563293,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP509, certP877, certP4300789, certP145399563293]
  · decide +kernel
private theorem certP3769 : Nat.Prime 3769 := by norm_num
private theorem certP419 : Nat.Prime 419 := by norm_num
private theorem certP34019 : Nat.Prime 34019 := by norm_num
private theorem certP256571299 : Nat.Prime 256571299 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 419, 34019]
  · decide
  · simp [certP2, certP3, certP419, certP34019]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10262851961 : Nat.Prime 10262851961 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 256571299]
  · decide
  · simp [certP2, certP5, certP256571299]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP644531 : Nat.Prime 644531 := by norm_num
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP2014219 : Nat.Prime 2014219 := by
  apply prime_of_lucas_residues _ 10 [2, 3, 3, 317, 353]
  · decide
  · simp [certP2, certP3, certP317, certP353]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1624434577079009609 : Nat.Prime 1624434577079009609 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 59, 241, 644531, 2014219]
  · decide
  · simp [certP2, certP11, certP59, certP241, certP644531, certP2014219]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row331 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (331*q^2) := by
  apply repeatCertificate 331 1 331 482254 330 331 1 [(2,4), (3769,1), (10262851961,1), (1624434577079009609,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP3769, certP10262851961, certP1624434577079009609]
  · decide +kernel
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP4813 : Nat.Prime 4813 := by norm_num
private theorem certP270311 : Nat.Prime 270311 := by norm_num
private theorem certP154617893 : Nat.Prime 154617893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 13, 270311]
  · decide
  · simp [certP2, certP11, certP13, certP270311]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP69763 : Nat.Prime 69763 := by norm_num
private theorem certP35002329517 : Nat.Prime 35002329517 := by
  apply prime_of_lucas_residues _ 29 [2, 2, 3, 3, 7, 11, 181, 69763]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP181, certP69763]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row332 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (332*q^2) := by
  apply repeatCertificate 332 2 166 241127 164 339968 12 [(13,1), (97,1), (149,1), (4813,1), (154617893,1), (35002329517,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP97, certP149, certP4813, certP154617893, certP35002329517]
  · decide +kernel
private theorem certP15017 : Nat.Prime 15017 := by norm_num
private theorem certP41201 : Nat.Prime 41201 := by norm_num
private theorem certP329969 : Nat.Prime 329969 := by norm_num
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP911 : Nat.Prime 911 := by norm_num
private theorem certP3851 : Nat.Prime 3851 := by norm_num
private theorem certP336793057 : Nat.Prime 336793057 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 911, 3851]
  · decide
  · simp [certP2, certP3, certP911, certP3851]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13964787315449 : Nat.Prime 13964787315449 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 71, 73, 336793057]
  · decide
  · simp [certP2, certP71, certP73, certP336793057]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row333 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (333*q^2) := by
  apply repeatCertificate 333 1 333 482254 216 2184813 5 [(2,4), (15017,1), (41201,1), (329969,1), (13964787315449,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP15017, certP41201, certP329969, certP13964787315449]
  · decide +kernel
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP351293 : Nat.Prime 351293 := by norm_num
private theorem certP421501 : Nat.Prime 421501 := by norm_num
private theorem certP4215011 : Nat.Prime 4215011 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 421501]
  · decide
  · simp [certP2, certP5, certP421501]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP202320529 : Nat.Prime 202320529 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 4215011]
  · decide
  · simp [certP2, certP3, certP4215011]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP117959 : Nat.Prime 117959 := by norm_num
private theorem certP791657 : Nat.Prime 791657 := by norm_num
private theorem certP7844177717293 : Nat.Prime 7844177717293 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 117959, 791657]
  · decide
  · simp [certP2, certP3, certP7, certP117959, certP791657]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row334 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (334*q^2) := by
  apply repeatCertificate 334 2 167 241127 166 167 1 [(2,4), (5,1), (233,1), (351293,1), (202320529,1), (7844177717293,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP233, certP351293, certP202320529, certP7844177717293]
  · decide +kernel
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP382553 : Nat.Prime 382553 := by norm_num
private theorem certP1692414473 : Nat.Prime 1692414473 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 79, 382553]
  · decide
  · simp [certP2, certP7, certP79, certP382553]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11503 : Nat.Prime 11503 := by norm_num
private theorem certP935243 : Nat.Prime 935243 := by norm_num
private theorem certP1183391025191 : Nat.Prime 1183391025191 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 11, 11503, 935243]
  · decide
  · simp [certP2, certP5, certP11, certP11503, certP935243]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2366782050383 : Nat.Prime 2366782050383 := by
  apply prime_of_lucas_residues _ 5 [2, 1183391025191]
  · decide
  · simp [certP2, certP1183391025191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP168979093151503520089 : Nat.Prime 168979093151503520089 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 7, 7, 7, 7, 7, 59, 2366782050383]
  · decide
  · simp [certP2, certP3, certP7, certP59, certP2366782050383]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row335 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (335*q^2) := by
  apply repeatCertificate 335 1 335 482254 264 335 1 [(2,4), (113,1), (1692414473,1), (168979093151503520089,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP1692414473, certP168979093151503520089]
  · decide +kernel
private theorem certP164051 : Nat.Prime 164051 := by norm_num
private theorem certP1968613 : Nat.Prime 1968613 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 164051]
  · decide
  · simp [certP2, certP3, certP164051]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP239 : Nat.Prime 239 := by norm_num
private theorem certP11317 : Nat.Prime 11317 := by norm_num
private theorem certP17977 : Nat.Prime 17977 := by norm_num
private theorem certP8544719779 : Nat.Prime 8544719779 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 11317, 17977]
  · decide
  · simp [certP2, certP3, certP7, certP11317, certP17977]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP85447197791 : Nat.Prime 85447197791 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 8544719779]
  · decide
  · simp [certP2, certP5, certP8544719779]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP490125126529177 : Nat.Prime 490125126529177 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 239, 85447197791]
  · decide
  · simp [certP2, certP3, certP239, certP85447197791]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row336 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (336*q^2) := by
  apply repeatCertificate 336 2 168 241127 96 891813888 7 [(5,2), (37,1), (1968613,1), (490125126529177,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP37, certP1968613, certP490125126529177]
  · decide +kernel
private theorem certP2969 : Nat.Prime 2969 := by norm_num
private theorem certP599 : Nat.Prime 599 := by norm_num
private theorem certP1808981 : Nat.Prime 1808981 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 151, 599]
  · decide
  · simp [certP2, certP5, certP151, certP599]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5166449737 : Nat.Prime 5166449737 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 7, 17, 1808981]
  · decide
  · simp [certP2, certP3, certP7, certP17, certP1808981]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2099 : Nat.Prime 2099 := by norm_num
private theorem certP5711 : Nat.Prime 5711 := by norm_num
private theorem certP3319 : Nat.Prime 3319 := by norm_num
private theorem certP16926901 : Nat.Prime 16926901 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 17, 3319]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP3319]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP38958594595485889 : Nat.Prime 38958594595485889 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 2, 2, 3, 2099, 5711, 16926901]
  · decide
  · simp [certP2, certP3, certP2099, certP5711, certP16926901]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row337 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (337*q^2) := by
  apply repeatCertificate 337 1 337 482254 336 337 1 [(2,4), (113,1), (2969,1), (5166449737,1), (38958594595485889,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP2969, certP5166449737, certP38958594595485889]
  · decide +kernel
private theorem certP523 : Nat.Prime 523 := by norm_num
private theorem certP2861 : Nat.Prime 2861 := by norm_num
private theorem certP54226020721 : Nat.Prime 54226020721 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 5, 151, 523, 2861]
  · decide
  · simp [certP2, certP3, certP5, certP151, certP523, certP2861]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP191 : Nat.Prime 191 := by norm_num
private theorem certP5569 : Nat.Prime 5569 := by norm_num
private theorem certP22452731992241 : Nat.Prime 22452731992241 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 11, 17, 17, 83, 191, 5569]
  · decide
  · simp [certP2, certP5, certP11, certP17, certP83, certP191, certP5569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row338 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (338*q^2) := by
  apply repeatCertificate 338 2 169 241127 156 4826809 3 [(2,4), (17,1), (54226020721,1), (22452731992241,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP54226020721, certP22452731992241]
  · decide +kernel
private theorem certP5801 : Nat.Prime 5801 := by norm_num
private theorem certP43597 : Nat.Prime 43597 := by norm_num
private theorem certP163 : Nat.Prime 163 := by norm_num
private theorem certP647147 : Nat.Prime 647147 := by norm_num
private theorem certP3164548831 : Nat.Prime 3164548831 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 163, 647147]
  · decide
  · simp [certP2, certP3, certP5, certP163, certP647147]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP199898220556609 : Nat.Prime 199898220556609 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 2, 2, 2, 3, 7, 47, 3164548831]
  · decide
  · simp [certP2, certP3, certP7, certP47, certP3164548831]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP25379078081867078641 : Nat.Prime 25379078081867078641 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 5, 23, 23, 199898220556609]
  · decide
  · simp [certP2, certP3, certP5, certP23, certP199898220556609]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP406065249309873258257 : Nat.Prime 406065249309873258257 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 25379078081867078641]
  · decide
  · simp [certP2, certP25379078081867078641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row339 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (339*q^2) := by
  apply repeatCertificate 339 1 339 482254 224 339 1 [(2,4), (5,1), (41,1), (5801,1), (43597,1), (406065249309873258257,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP41, certP5801, certP43597, certP406065249309873258257]
  · decide +kernel
private theorem certP3023 : Nat.Prime 3023 := by norm_num
private theorem certP1469179 : Nat.Prime 1469179 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 3, 3, 3023]
  · decide
  · simp [certP2, certP3, certP3023]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3019 : Nat.Prime 3019 := by norm_num
private theorem certP428770457 : Nat.Prime 428770457 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 41, 433, 3019]
  · decide
  · simp [certP2, certP41, certP433, certP3019]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP528511 : Nat.Prime 528511 := by norm_num
private theorem certP2504085119 : Nat.Prime 2504085119 := by
  apply prime_of_lucas_residues _ 7 [2, 23, 103, 528511]
  · decide
  · simp [certP2, certP23, certP103, certP528511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP44167893286349507314823597 : Nat.Prime 44167893286349507314823597 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 1469179, 428770457, 2504085119]
  · decide
  · simp [certP2, certP7, certP1469179, certP428770457, certP2504085119]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row340 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (340*q^2) := by
  apply repeatCertificate 340 2 170 241127 128 43520 9 [(613,1), (44167893286349507314823597,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP613, certP44167893286349507314823597]
  · decide +kernel
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP65677 : Nat.Prime 65677 := by norm_num
private theorem certP557 : Nat.Prime 557 := by norm_num
private theorem certP10037 : Nat.Prime 10037 := by norm_num
private theorem certP55906091 : Nat.Prime 55906091 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 557, 10037]
  · decide
  · simp [certP2, certP5, certP557, certP10037]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7379604013 : Nat.Prime 7379604013 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 11, 55906091]
  · decide
  · simp [certP2, certP3, certP11, certP55906091]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3613 : Nat.Prime 3613 := by norm_num
private theorem certP77543 : Nat.Prime 77543 := by norm_num
private theorem certP2791549 : Nat.Prime 2791549 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 77543]
  · decide
  · simp [certP2, certP3, certP77543]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1111704553174289 : Nat.Prime 1111704553174289 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 83, 83, 3613, 2791549]
  · decide
  · simp [certP2, certP83, certP3613, certP2791549]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row341 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (341*q^2) := by
  apply repeatCertificate 341 1 341 482254 300 341 1 [(2,4), (89,1), (65677,1), (7379604013,1), (1111704553174289,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP89, certP65677, certP7379604013, certP1111704553174289]
  · decide +kernel
private theorem certP8731 : Nat.Prime 8731 := by norm_num
private theorem certP1711277 : Nat.Prime 1711277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 7, 8731]
  · decide
  · simp [certP2, certP7, certP8731]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP947 : Nat.Prime 947 := by norm_num
private theorem certP11969 : Nat.Prime 11969 := by norm_num
private theorem certP62693623 : Nat.Prime 62693623 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 97, 11969]
  · decide
  · simp [certP2, certP3, certP97, certP11969]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP356225165887 : Nat.Prime 356225165887 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 947, 62693623]
  · decide
  · simp [certP2, certP3, certP947, certP62693623]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11191169811505993 : Nat.Prime 11191169811505993 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 7, 11, 17, 356225165887]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP17, certP356225165887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row342 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (342*q^2) := by
  apply repeatCertificate 342 2 171 241127 108 1121931 5 [(2,4), (29,1), (97,1), (1711277,1), (11191169811505993,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP97, certP1711277, certP11191169811505993]
  · decide +kernel
private theorem certP839 : Nat.Prime 839 := by norm_num
private theorem certP105527 : Nat.Prime 105527 := by norm_num
private theorem certP12041052809 : Nat.Prime 12041052809 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 839, 105527]
  · decide
  · simp [certP2, certP17, certP839, certP105527]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5717 : Nat.Prime 5717 := by norm_num
private theorem certP4483 : Nat.Prime 4483 := by norm_num
private theorem certP12642061 : Nat.Prime 12642061 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 47, 4483]
  · decide
  · simp [certP2, certP3, certP5, certP47, certP4483]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1734591905689 : Nat.Prime 1734591905689 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5717, 12642061]
  · decide
  · simp [certP2, certP3, certP5717, certP12642061]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row343 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (343*q^2) := by
  apply repeatCertificate 343 1 343 482254 294 1977326743 4 [(2,4), (13,1), (29,1), (12041052809,1), (1734591905689,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP29, certP12041052809, certP1734591905689]
  · decide +kernel
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP13033 : Nat.Prime 13033 := by norm_num
private theorem certP60161 : Nat.Prime 60161 := by norm_num
private theorem certP375833 : Nat.Prime 375833 := by norm_num
private theorem certP9181 : Nat.Prime 9181 := by norm_num
private theorem certP225411913 : Nat.Prime 225411913 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 11, 31, 9181]
  · decide
  · simp [certP2, certP3, certP11, certP31, certP9181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2704942957 : Nat.Prime 2704942957 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 225411913]
  · decide
  · simp [certP2, certP3, certP225411913]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row344 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (344*q^2) := by
  apply repeatCertificate 344 2 172 241127 168 2818048 8 [(5,1), (173,1), (13033,1), (60161,1), (375833,1), (2704942957,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP173, certP13033, certP60161, certP375833, certP2704942957]
  · decide +kernel
private theorem certP455473 : Nat.Prime 455473 := by norm_num
private theorem certP1869261193 : Nat.Prime 1869261193 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 3, 19, 455473]
  · decide
  · simp [certP2, certP3, certP19, certP455473]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1129 : Nat.Prime 1129 := by norm_num
private theorem certP541 : Nat.Prime 541 := by norm_num
private theorem certP1861 : Nat.Prime 1861 := by norm_num
private theorem certP6040807 : Nat.Prime 6040807 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 541, 1861]
  · decide
  · simp [certP2, certP3, certP541, certP1861]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP85073566938823 : Nat.Prime 85073566938823 := by
  apply prime_of_lucas_residues _ 26 [2, 3, 3, 3, 3, 7, 11, 1129, 6040807]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP1129, certP6040807]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9541483033729778339750341 : Nat.Prime 9541483033729778339750341 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 1869261193, 85073566938823]
  · decide
  · simp [certP2, certP3, certP5, certP1869261193, certP85073566938823]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12468810028478074334385745618801 : Nat.Prime 12468810028478074334385745618801 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 3, 3, 5, 5, 11, 11, 9541483033729778339750341]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP9541483033729778339750341]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row345 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (345*q^2) := by
  apply repeatCertificate 345 1 345 482254 176 345 1 [(2,4), (12468810028478074334385745618801,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP12468810028478074334385745618801]
  · decide +kernel
private theorem certP313 : Nat.Prime 313 := by norm_num
private theorem certP198553 : Nat.Prime 198553 := by norm_num
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP25253 : Nat.Prime 25253 := by norm_num
private theorem certP4141493 : Nat.Prime 4141493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 41, 25253]
  · decide
  · simp [certP2, certP41, certP25253]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8282987 : Nat.Prime 8282987 := by
  apply prime_of_lucas_residues _ 2 [2, 4141493]
  · decide
  · simp [certP2, certP4141493]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP496979221 : Nat.Prime 496979221 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 5, 8282987]
  · decide
  · simp [certP2, certP3, certP5, certP8282987]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1093 : Nat.Prime 1093 := by norm_num
private theorem certP127249 : Nat.Prime 127249 := by norm_num
private theorem certP1390831571 : Nat.Prime 1390831571 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 1093, 127249]
  · decide
  · simp [certP2, certP5, certP1093, certP127249]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP926227283535033495941 : Nat.Prime 926227283535033495941 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 67, 496979221, 1390831571]
  · decide
  · simp [certP2, certP5, certP67, certP496979221, certP1390831571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row346 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (346*q^2) := by
  apply repeatCertificate 346 2 173 241127 172 173 1 [(2,4), (13,1), (313,1), (198553,1), (926227283535033495941,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP313, certP198553, certP926227283535033495941]
  · decide +kernel
private theorem certP3268723 : Nat.Prime 3268723 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 19, 53, 541]
  · decide
  · simp [certP2, certP3, certP19, certP53, certP541]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP209198273 : Nat.Prime 209198273 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 3268723]
  · decide
  · simp [certP2, certP3268723]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP210619 : Nat.Prime 210619 := by norm_num
private theorem certP2106191 : Nat.Prime 2106191 := by
  apply prime_of_lucas_residues _ 17 [2, 5, 210619]
  · decide
  · simp [certP2, certP5, certP210619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24109 : Nat.Prime 24109 := by norm_num
private theorem certP10656179 : Nat.Prime 10656179 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 17, 24109]
  · decide
  · simp [certP2, certP13, certP17, certP24109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP85249433 : Nat.Prime 85249433 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 10656179]
  · decide
  · simp [certP2, certP10656179]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP595382040073 : Nat.Prime 595382040073 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 97, 85249433]
  · decide
  · simp [certP2, certP3, certP97, certP85249433]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1680344314446945203621 : Nat.Prime 1680344314446945203621 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 67, 2106191, 595382040073]
  · decide
  · simp [certP2, certP5, certP67, certP2106191, certP595382040073]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP362954371920540163982137 : Nat.Prime 362954371920540163982137 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 1680344314446945203621]
  · decide
  · simp [certP2, certP3, certP1680344314446945203621]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row347 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (347*q^2) := by
  apply repeatCertificate 347 1 347 482254 346 347 1 [(2,4), (209198273,1), (362954371920540163982137,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP209198273, certP362954371920540163982137]
  · decide +kernel
private theorem certP1433 : Nat.Prime 1433 := by norm_num
private theorem certP98897 : Nat.Prime 98897 := by norm_num
private theorem certP22548517 : Nat.Prime 22548517 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 19, 98897]
  · decide
  · simp [certP2, certP3, certP19, certP98897]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP127921 : Nat.Prime 127921 := by norm_num
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP307 : Nat.Prime 307 := by norm_num
private theorem certP41513 : Nat.Prime 41513 := by norm_num
private theorem certP2778299039 : Nat.Prime 2778299039 := by
  apply prime_of_lucas_residues _ 19 [2, 109, 307, 41513]
  · decide
  · simp [certP2, certP109, certP307, certP41513]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP749189084203573253 : Nat.Prime 749189084203573253 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 17, 31, 127921, 2778299039]
  · decide
  · simp [certP2, certP17, certP31, certP127921, certP2778299039]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row348 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (348*q^2) := by
  apply repeatCertificate 348 2 174 241127 112 44544 9 [(1433,1), (22548517,1), (749189084203573253,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP1433, certP22548517, certP749189084203573253]
  · decide +kernel
private theorem certP1847 : Nat.Prime 1847 := by norm_num
private theorem certP20771 : Nat.Prime 20771 := by norm_num
private theorem certP29429 : Nat.Prime 29429 := by norm_num
private theorem certP17115553253 : Nat.Prime 17115553253 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 20771, 29429]
  · decide
  · simp [certP2, certP7, certP20771, certP29429]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP62723 : Nat.Prime 62723 := by norm_num
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP179 : Nat.Prime 179 := by norm_num
private theorem certP2942761 : Nat.Prime 2942761 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 5, 137, 179]
  · decide
  · simp [certP2, certP3, certP5, certP137, certP179]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24364401362797 : Nat.Prime 24364401362797 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 11, 62723, 2942761]
  · decide
  · simp [certP2, certP3, certP11, certP62723, certP2942761]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12323485696439451609574398833 : Nat.Prime 12323485696439451609574398833 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 1847, 17115553253, 24364401362797]
  · decide
  · simp [certP2, certP1847, certP17115553253, certP24364401362797]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row349 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (349*q^2) := by
  apply repeatCertificate 349 1 349 482254 348 349 1 [(2,4), (5,1), (13,1), (97,1), (12323485696439451609574398833,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP97, certP12323485696439451609574398833]
  · decide +kernel
private theorem certP449 : Nat.Prime 449 := by norm_num
private theorem certP59557 : Nat.Prime 59557 := by norm_num
private theorem certP179437 : Nat.Prime 179437 := by norm_num
private theorem certP645527 : Nat.Prime 645527 := by norm_num
private theorem certP5164217 : Nat.Prime 5164217 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 645527]
  · decide
  · simp [certP2, certP645527]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31139 : Nat.Prime 31139 := by norm_num
private theorem certP27651433 : Nat.Prime 27651433 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 37, 31139]
  · decide
  · simp [certP2, certP3, certP37, certP31139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row350 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (350*q^2) := by
  apply repeatCertificate 350 2 175 241127 120 109375 3 [(2,4), (449,1), (59557,1), (179437,1), (5164217,1), (27651433,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP449, certP59557, certP179437, certP5164217, certP27651433]
  · decide +kernel
private theorem certP27689 : Nat.Prime 27689 := by norm_num
private theorem certP3614249 : Nat.Prime 3614249 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 67, 613]
  · decide
  · simp [certP2, certP11, certP67, certP613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP48479 : Nat.Prime 48479 := by norm_num
private theorem certP953 : Nat.Prime 953 := by norm_num
private theorem certP5043277 : Nat.Prime 5043277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 7, 7, 953]
  · decide
  · simp [certP2, certP3, certP7, certP953]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1466958154099 : Nat.Prime 1466958154099 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 48479, 5043277]
  · decide
  · simp [certP2, certP3, certP48479, certP5043277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP76281824013149 : Nat.Prime 76281824013149 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 1466958154099]
  · decide
  · simp [certP2, certP13, certP1466958154099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row351 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (351*q^2) := by
  apply repeatCertificate 351 1 351 482254 216 186535791 5 [(2,4), (5,1), (27689,1), (3614249,1), (76281824013149,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP27689, certP3614249, certP76281824013149]
  · decide +kernel
private theorem certP20749 : Nat.Prime 20749 := by norm_num
private theorem certP147341 : Nat.Prime 147341 := by norm_num
private theorem certP187417753 : Nat.Prime 187417753 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 53, 147341]
  · decide
  · simp [certP2, certP3, certP53, certP147341]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8761 : Nat.Prime 8761 := by norm_num
private theorem certP35851 : Nat.Prime 35851 := by norm_num
private theorem certP18929329 : Nat.Prime 18929329 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 11, 35851]
  · decide
  · simp [certP2, certP3, certP11, certP35851]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP663359405477 : Nat.Prime 663359405477 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 8761, 18929329]
  · decide
  · simp [certP2, certP8761, certP18929329]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row352 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (352*q^2) := by
  apply repeatCertificate 352 2 176 241127 160 738197504 7 [(20749,1), (187417753,1), (663359405477,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP20749, certP187417753, certP663359405477]
  · decide +kernel
private theorem certP21187 : Nat.Prime 21187 := by norm_num
private theorem certP769681337 : Nat.Prime 769681337 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 19, 239, 21187]
  · decide
  · simp [certP2, certP19, certP239, certP21187]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15641 : Nat.Prime 15641 := by norm_num
private theorem certP17929 : Nat.Prime 17929 := by norm_num
private theorem certP1394401 : Nat.Prime 1394401 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 5, 5, 7, 83]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP83]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP58564843 : Nat.Prime 58564843 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 1394401]
  · decide
  · simp [certP2, certP3, certP7, certP1394401]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP111349240852627359061 : Nat.Prime 111349240852627359061 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 113, 15641, 17929, 58564843]
  · decide
  · simp [certP2, certP3, certP5, certP113, certP15641, certP17929, certP58564843]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row353 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (353*q^2) := by
  apply repeatCertificate 353 1 353 482254 352 353 1 [(2,4), (13,1), (73,1), (769681337,1), (111349240852627359061,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP73, certP769681337, certP111349240852627359061]
  · decide +kernel
private theorem certP1709 : Nat.Prime 1709 := by norm_num
private theorem certP1873 : Nat.Prime 1873 := by norm_num
private theorem certP5197 : Nat.Prime 5197 := by norm_num
private theorem certP26687 : Nat.Prime 26687 := by norm_num
private theorem certP34157 : Nat.Prime 34157 := by norm_num
private theorem certP130259 : Nat.Prime 130259 := by norm_num
private theorem certP5093830709059134901 : Nat.Prime 5093830709059134901 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 5, 5, 11, 13, 26687, 34157, 130259]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP13, certP26687, certP34157, certP130259]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row354 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (354*q^2) := by
  apply repeatCertificate 354 2 177 241127 116 177 1 [(2,4), (5,1), (1709,1), (1873,1), (5197,1), (5093830709059134901,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP1709, certP1873, certP5197, certP5093830709059134901]
  · decide +kernel
private theorem certP94169 : Nat.Prime 94169 := by norm_num
private theorem certP8221 : Nat.Prime 8221 := by norm_num
private theorem certP491 : Nat.Prime 491 := by norm_num
private theorem certP10321 : Nat.Prime 10321 := by norm_num
private theorem certP608113321 : Nat.Prime 608113321 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 5, 491, 10321]
  · decide
  · simp [certP2, certP3, certP5, certP491, certP10321]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1681974360040653923 : Nat.Prime 1681974360040653923 := by
  apply prime_of_lucas_residues _ 2 [2, 149, 1129, 8221, 608113321]
  · decide
  · simp [certP2, certP149, certP1129, certP8221, certP608113321]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP694117178901577060943641 : Nat.Prime 694117178901577060943641 := by
  apply prime_of_lucas_residues _ 21 [2, 2, 2, 3, 5, 19, 181, 1681974360040653923]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP181, certP1681974360040653923]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row355 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (355*q^2) := by
  apply repeatCertificate 355 1 355 482254 280 221875 5 [(2,4), (94169,1), (694117178901577060943641,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP94169, certP694117178901577060943641]
  · decide +kernel
private theorem certP77773 : Nat.Prime 77773 := by norm_num
private theorem certP1151 : Nat.Prime 1151 := by norm_num
private theorem certP124249 : Nat.Prime 124249 := by norm_num
private theorem certP401 : Nat.Prime 401 := by norm_num
private theorem certP212297 : Nat.Prime 212297 := by norm_num
private theorem certP10215731641 : Nat.Prime 10215731641 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 401, 212297]
  · decide
  · simp [certP2, certP3, certP5, certP401, certP212297]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10255924466442693972181 : Nat.Prime 10255924466442693972181 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 3, 5, 13, 1151, 124249, 10215731641]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP1151, certP124249, certP10215731641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row356 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (356*q^2) := by
  apply repeatCertificate 356 2 178 241127 176 45568 9 [(5,1), (13,1), (77773,1), (10255924466442693972181,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP13, certP77773, certP10255924466442693972181]
  · decide +kernel
private theorem certP29921 : Nat.Prime 29921 := by norm_num
private theorem certP25013957 : Nat.Prime 25013957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 19, 29921]
  · decide
  · simp [certP2, certP11, certP19, certP29921]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP843103 : Nat.Prime 843103 := by norm_num
private theorem certP505861801 : Nat.Prime 505861801 := by
  apply prime_of_lucas_residues _ 29 [2, 2, 2, 3, 5, 5, 843103]
  · decide
  · simp [certP2, certP3, certP5, certP843103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP2663 : Nat.Prime 2663 := by norm_num
private theorem certP497427097 : Nat.Prime 497427097 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 43, 181, 2663]
  · decide
  · simp [certP2, certP3, certP43, certP181, certP2663]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP537221264761 : Nat.Prime 537221264761 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 3, 5, 497427097]
  · decide
  · simp [certP2, certP3, certP5, certP497427097]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row357 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (357*q^2) := by
  apply repeatCertificate 357 1 357 482254 192 28917 5 [(2,4), (29,1), (25013957,1), (505861801,1), (537221264761,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP25013957, certP505861801, certP537221264761]
  · decide +kernel
private theorem certP194683 : Nat.Prime 194683 := by norm_num
private theorem certP95784037 : Nat.Prime 95784037 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 41, 194683]
  · decide
  · simp [certP2, certP3, certP41, certP194683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8467 : Nat.Prime 8467 := by norm_num
private theorem certP209147 : Nat.Prime 209147 := by norm_num
private theorem certP74101 : Nat.Prime 74101 := by norm_num
private theorem certP2361988469493883 : Nat.Prime 2361988469493883 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 8467, 209147, 74101]
  · decide
  · simp [certP2, certP3, certP8467, certP209147, certP74101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP218474485474306201969 : Nat.Prime 218474485474306201969 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 41, 47, 2361988469493883]
  · decide
  · simp [certP2, certP3, certP41, certP47, certP2361988469493883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row358 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (358*q^2) := by
  apply repeatCertificate 358 2 179 241127 178 179 1 [(2,4), (41,1), (95784037,1), (218474485474306201969,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP95784037, certP218474485474306201969]
  · decide +kernel
private theorem certP28771 : Nat.Prime 28771 := by norm_num
private theorem certP125326477 : Nat.Prime 125326477 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 11, 11, 28771]
  · decide
  · simp [certP2, certP3, certP11, certP28771]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP154937 : Nat.Prime 154937 := by norm_num
private theorem certP4069885117 : Nat.Prime 4069885117 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 199, 154937]
  · decide
  · simp [certP2, certP3, certP11, certP199, certP154937]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP36767 : Nat.Prime 36767 := by norm_num
private theorem certP8382877 : Nat.Prime 8382877 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 19, 36767]
  · decide
  · simp [certP2, certP3, certP19, certP36767]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP25986918701 : Nat.Prime 25986918701 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 5, 31, 8382877]
  · decide
  · simp [certP2, certP5, certP31, certP8382877]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row359 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (359*q^2) := by
  apply repeatCertificate 359 1 359 482254 358 359 1 [(2,4), (5,1), (13,1), (101,1), (125326477,1), (4069885117,1), (25986918701,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP101, certP125326477, certP4069885117, certP25986918701]
  · decide +kernel
private theorem certP311 : Nat.Prime 311 := by norm_num
private theorem certP137219 : Nat.Prime 137219 := by norm_num
private theorem certP61010311781 : Nat.Prime 61010311781 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 11, 43, 47, 137219]
  · decide
  · simp [certP2, certP5, certP11, certP43, certP47, certP137219]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10246071760501141 : Nat.Prime 10246071760501141 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 3, 5, 311, 61010311781]
  · decide
  · simp [certP2, certP3, certP5, certP311, certP61010311781]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP61476430563006847 : Nat.Prime 61476430563006847 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 10246071760501141]
  · decide
  · simp [certP2, certP3, certP10246071760501141]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP73033999508852134237 : Nat.Prime 73033999508852134237 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 3, 11, 61476430563006847]
  · decide
  · simp [certP2, certP3, certP11, certP61476430563006847]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row360 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (360*q^2) := by
  apply repeatCertificate 360 2 180 241127 96 59719680 7 [(37,1), (6529,1), (73033999508852134237,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP37, certP6529, certP73033999508852134237]
  · decide +kernel
private theorem certP1553 : Nat.Prime 1553 := by norm_num
private theorem certP2377 : Nat.Prime 2377 := by norm_num
private theorem certP4231 : Nat.Prime 4231 := by norm_num
private theorem certP586979 : Nat.Prime 586979 := by norm_num
private theorem certP177267659 : Nat.Prime 177267659 := by
  apply prime_of_lucas_residues _ 2 [2, 151, 586979]
  · decide
  · simp [certP2, certP151, certP586979]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP249591477638906621 : Nat.Prime 249591477638906621 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 2377, 4231, 177267659]
  · decide
  · simp [certP2, certP5, certP7, certP2377, certP4231, certP177267659]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row361 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (361*q^2) := by
  apply repeatCertificate 361 1 361 482254 342 47045881 3 [(2,4), (29,1), (113,1), (457,1), (1553,1), (249591477638906621,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP113, certP457, certP1553, certP249591477638906621]
  · decide +kernel
private theorem certP538487 : Nat.Prime 538487 := by norm_num
private theorem certP120621089 : Nat.Prime 120621089 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 2, 7, 538487]
  · decide
  · simp [certP2, certP7, certP538487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26111 : Nat.Prime 26111 := by norm_num
private theorem certP56473 : Nat.Prime 56473 := by norm_num
private theorem certP8847399019 : Nat.Prime 8847399019 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 26111, 56473]
  · decide
  · simp [certP2, certP3, certP26111, certP56473]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP105319437922177 : Nat.Prime 105319437922177 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 2, 2, 3, 31, 8847399019]
  · decide
  · simp [certP2, certP3, certP31, certP8847399019]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP93906085220942236635646177 : Nat.Prime 93906085220942236635646177 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 7, 11, 120621089, 105319437922177]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP120621089, certP105319437922177]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row362 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (362*q^2) := by
  apply repeatCertificate 362 2 181 241127 180 181 1 [(2,4), (41,1), (233,1), (93906085220942236635646177,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP233, certP93906085220942236635646177]
  · decide +kernel
private theorem certP4793 : Nat.Prime 4793 := by norm_num
private theorem certP183317 : Nat.Prime 183317 := by norm_num
private theorem certP1038307489 : Nat.Prime 1038307489 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 59, 183317]
  · decide
  · simp [certP2, certP3, certP59, certP183317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5051 : Nat.Prime 5051 := by norm_num
private theorem certP54623 : Nat.Prime 54623 := by norm_num
private theorem certP2949643 : Nat.Prime 2949643 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 54623]
  · decide
  · simp [certP2, certP3, certP54623]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP38378914138769 : Nat.Prime 38378914138769 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 23, 5051, 2949643]
  · decide
  · simp [certP2, certP7, certP23, certP5051, certP2949643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP307031313110153 : Nat.Prime 307031313110153 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 38378914138769]
  · decide
  · simp [certP2, certP38378914138769]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row363 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (363*q^2) := by
  apply repeatCertificate 363 1 363 482254 220 5314683 3 [(2,4), (4793,1), (1038307489,1), (307031313110153,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP4793, certP1038307489, certP307031313110153]
  · decide +kernel
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP54484673 : Nat.Prime 54484673 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 11, 193, 401]
  · decide
  · simp [certP2, certP11, certP193, certP401]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1117 : Nat.Prime 1117 := by norm_num
private theorem certP9284129 : Nat.Prime 9284129 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 7, 7, 31, 191]
  · decide
  · simp [certP2, certP7, certP31, certP191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7882183 : Nat.Prime 7882183 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 7, 11, 11, 11, 47]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP47]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28118962691600942537 : Nat.Prime 28118962691600942537 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 43, 1117, 9284129, 7882183]
  · decide
  · simp [certP2, certP43, certP1117, certP9284129, certP7882183]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row364 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (364*q^2) := by
  apply repeatCertificate 364 2 182 241127 144 46592 9 [(5,2), (54484673,1), (28118962691600942537,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP54484673, certP28118962691600942537]
  · decide +kernel
private theorem certP12211 : Nat.Prime 12211 := by norm_num
private theorem certP1611853 : Nat.Prime 1611853 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 11, 12211]
  · decide
  · simp [certP2, certP3, certP11, certP12211]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP132171947 : Nat.Prime 132171947 := by
  apply prime_of_lucas_residues _ 2 [2, 41, 1611853]
  · decide
  · simp [certP2, certP41, certP1611853]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3172126729 : Nat.Prime 3172126729 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 132171947]
  · decide
  · simp [certP2, certP3, certP132171947]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP691 : Nat.Prime 691 := by norm_num
private theorem certP7823 : Nat.Prime 7823 := by norm_num
private theorem certP21929 : Nat.Prime 21929 := by norm_num
private theorem certP272796761 : Nat.Prime 272796761 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 311, 21929]
  · decide
  · simp [certP2, certP5, certP311, certP21929]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12804534367819 : Nat.Prime 12804534367819 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7823, 272796761]
  · decide
  · simp [certP2, certP3, certP7823, certP272796761]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP132188122727554159261 : Nat.Prime 132188122727554159261 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 83, 691, 12804534367819]
  · decide
  · simp [certP2, certP3, certP5, certP83, certP691, certP12804534367819]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row365 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (365*q^2) := by
  apply repeatCertificate 365 1 365 482254 288 365 1 [(2,4), (109,1), (3172126729,1), (132188122727554159261,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP109, certP3172126729, certP132188122727554159261]
  · decide +kernel
private theorem certP54049 : Nat.Prime 54049 := by norm_num
private theorem certP821 : Nat.Prime 821 := by norm_num
private theorem certP1933 : Nat.Prime 1933 := by norm_num
private theorem certP275952184486860160049 : Nat.Prime 275952184486860160049 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 7, 7, 11, 19, 29, 59, 251, 353, 821, 1933]
  · decide
  · simp [certP2, certP7, certP11, certP19, certP29, certP59, certP251, certP353, certP821, certP1933]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row366 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (366*q^2) := by
  apply repeatCertificate 366 2 183 241127 120 14823 5 [(2,4), (401,1), (54049,1), (275952184486860160049,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP401, certP54049, certP275952184486860160049]
  · decide +kernel
private theorem certP20549 : Nat.Prime 20549 := by norm_num
private theorem certP82307 : Nat.Prime 82307 := by norm_num
private theorem certP191610697 : Nat.Prime 191610697 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 97, 82307]
  · decide
  · simp [certP2, certP3, certP97, certP82307]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP59471 : Nat.Prime 59471 := by norm_num
private theorem certP1051 : Nat.Prime 1051 := by norm_num
private theorem certP18783473 : Nat.Prime 18783473 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 1051, 1117]
  · decide
  · simp [certP2, certP1051, certP1117]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24142484580187648637 : Nat.Prime 24142484580187648637 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 37, 47, 239, 59471, 18783473]
  · decide
  · simp [certP2, certP13, certP37, certP47, certP239, certP59471, certP18783473]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row367 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (367*q^2) := by
  apply repeatCertificate 367 1 367 482254 366 367 1 [(2,4), (20549,1), (191610697,1), (24142484580187648637,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP20549, certP191610697, certP24142484580187648637]
  · decide +kernel
private theorem certP30671 : Nat.Prime 30671 := by norm_num
private theorem certP1104157 : Nat.Prime 1104157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 30671]
  · decide
  · simp [certP2, certP3, certP30671]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP211 : Nat.Prime 211 := by norm_num
private theorem certP293 : Nat.Prime 293 := by norm_num
private theorem certP30416917 : Nat.Prime 30416917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 41, 211, 293]
  · decide
  · simp [certP2, certP3, certP41, certP211, certP293]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1307 : Nat.Prime 1307 := by norm_num
private theorem certP2423 : Nat.Prime 2423 := by norm_num
private theorem certP5936351 : Nat.Prime 5936351 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 5, 7, 7, 2423]
  · decide
  · simp [certP2, certP5, certP7, certP2423]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1613832637457 : Nat.Prime 1613832637457 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 13, 1307, 5936351]
  · decide
  · simp [certP2, certP13, certP1307, certP5936351]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row368 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (368*q^2) := by
  apply repeatCertificate 368 2 184 241127 176 48234496 7 [(1104157,1), (30416917,1), (1613832637457,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP1104157, certP30416917, certP1613832637457]
  · decide +kernel
private theorem certP681061 : Nat.Prime 681061 := by norm_num
private theorem certP310563817 : Nat.Prime 310563817 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 19, 681061]
  · decide
  · simp [certP2, certP3, certP19, certP681061]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6421 : Nat.Prime 6421 := by norm_num
private theorem certP102001 : Nat.Prime 102001 := by norm_num
private theorem certP101537 : Nat.Prime 101537 := by norm_num
private theorem certP37107835785276967 : Nat.Prime 37107835785276967 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 31, 6421, 102001, 101537]
  · decide
  · simp [certP2, certP3, certP31, certP6421, certP102001, certP101537]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP86832335737548102781 : Nat.Prime 86832335737548102781 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 13, 37107835785276967]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP37107835785276967]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row369 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (369*q^2) := by
  apply repeatCertificate 369 1 369 482254 240 29889 3 [(2,4), (13,1), (310563817,1), (86832335737548102781,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP310563817, certP86832335737548102781]
  · decide +kernel
private theorem certP1949 : Nat.Prime 1949 := by norm_num
private theorem certP17333 : Nat.Prime 17333 := by norm_num
private theorem certP16639681 : Nat.Prime 16639681 := by
  apply prime_of_lucas_residues _ 57 [2, 2, 2, 2, 2, 2, 3, 5, 17333]
  · decide
  · simp [certP2, certP3, certP5, certP17333]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP58601 : Nat.Prime 58601 := by norm_num
private theorem certP1069 : Nat.Prime 1069 := by norm_num
private theorem certP4409 : Nat.Prime 4409 := by norm_num
private theorem certP433616333 : Nat.Prime 433616333 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 1069, 4409]
  · decide
  · simp [certP2, certP23, certP1069, certP4409]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row370 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (370*q^2) := by
  apply repeatCertificate 370 2 185 241127 144 185 1 [(2,4), (149,1), (1949,1), (5197,1), (16639681,1), (58601,1), (433616333,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP149, certP1949, certP5197, certP16639681, certP58601, certP433616333]
  · decide +kernel
private theorem certP2281 : Nat.Prime 2281 := by norm_num
private theorem certP2089397 : Nat.Prime 2089397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 229, 2281]
  · decide
  · simp [certP2, certP229, certP2281]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP35747 : Nat.Prime 35747 := by norm_num
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP283 : Nat.Prime 283 := by norm_num
private theorem certP4833641 : Nat.Prime 4833641 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 7, 61, 283]
  · decide
  · simp [certP2, certP5, certP7, certP61, certP283]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP38669129 : Nat.Prime 38669129 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 4833641]
  · decide
  · simp [certP2, certP4833641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3743094348943 : Nat.Prime 3743094348943 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 13, 17, 73, 38669129]
  · decide
  · simp [certP2, certP3, certP13, certP17, certP73, certP38669129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2148536156293283 : Nat.Prime 2148536156293283 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 41, 3743094348943]
  · decide
  · simp [certP2, certP7, certP41, certP3743094348943]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP289703639304848304476573 : Nat.Prime 289703639304848304476573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 41, 35747, 2148536156293283]
  · decide
  · simp [certP2, certP23, certP41, certP35747, certP2148536156293283]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row371 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (371*q^2) := by
  apply repeatCertificate 371 1 371 482254 312 371 1 [(2,4), (97,1), (2089397,1), (289703639304848304476573,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP97, certP2089397, certP289703639304848304476573]
  · decide +kernel
private theorem certP1877 : Nat.Prime 1877 := by norm_num
private theorem certP9649 : Nat.Prime 9649 := by norm_num
private theorem certP70481 : Nat.Prime 70481 := by norm_num
private theorem certP5851 : Nat.Prime 5851 := by norm_num
private theorem certP59609989 : Nat.Prime 59609989 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 283, 5851]
  · decide
  · simp [certP2, certP3, certP283, certP5851]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP40654012499 : Nat.Prime 40654012499 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 31, 59609989]
  · decide
  · simp [certP2, certP11, certP31, certP59609989]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP813080249981 : Nat.Prime 813080249981 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 40654012499]
  · decide
  · simp [certP2, certP5, certP40654012499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row372 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (372*q^2) := by
  apply repeatCertificate 372 2 186 241127 120 3856896 9 [(13,1), (29,1), (1877,1), (9649,1), (70481,1), (813080249981,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP29, certP1877, certP9649, certP70481, certP813080249981]
  · decide +kernel
private theorem certP189433 : Nat.Prime 189433 := by norm_num
private theorem certP124753 : Nat.Prime 124753 := by norm_num
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP359 : Nat.Prime 359 := by norm_num
private theorem certP7193 : Nat.Prime 7193 := by norm_num
private theorem certP862483859 : Nat.Prime 862483859 := by
  apply prime_of_lucas_residues _ 2 [2, 167, 359, 7193]
  · decide
  · simp [certP2, certP167, certP359, certP7193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP329391182991206513 : Nat.Prime 329391182991206513 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 11, 47, 137, 337, 862483859]
  · decide
  · simp [certP2, certP11, certP47, certP137, certP337, certP862483859]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4292625896741403277417 : Nat.Prime 4292625896741403277417 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 3, 181, 329391182991206513]
  · decide
  · simp [certP2, certP3, certP181, certP329391182991206513]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row373 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (373*q^2) := by
  apply repeatCertificate 373 1 373 482254 372 373 1 [(2,4), (189433,1), (124753,1), (4292625896741403277417,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP189433, certP124753, certP4292625896741403277417]
  · decide +kernel
private theorem certP7681 : Nat.Prime 7681 := by norm_num
private theorem certP75013 : Nat.Prime 75013 := by norm_num
private theorem certP10801873 : Nat.Prime 10801873 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 3, 75013]
  · decide
  · simp [certP2, certP3, certP75013]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP97778554397 : Nat.Prime 97778554397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 31, 73, 10801873]
  · decide
  · simp [certP2, certP31, certP73, certP10801873]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP569 : Nat.Prime 569 := by norm_num
private theorem certP168887 : Nat.Prime 168887 := by norm_num
private theorem certP3377741 : Nat.Prime 3377741 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 5, 168887]
  · decide
  · simp [certP2, certP5, certP168887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP635015309 : Nat.Prime 635015309 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 47, 3377741]
  · decide
  · simp [certP2, certP47, certP3377741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8890214327 : Nat.Prime 8890214327 := by
  apply prime_of_lucas_residues _ 7 [2, 7, 635015309]
  · decide
  · simp [certP2, certP7, certP635015309]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1031940518220853 : Nat.Prime 1031940518220853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 17, 569, 8890214327]
  · decide
  · simp [certP2, certP3, certP17, certP569, certP8890214327]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row374 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (374*q^2) := by
  apply repeatCertificate 374 2 187 241127 160 187 1 [(2,4), (7681,1), (97778554397,1), (1031940518220853,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP7681, certP97778554397, certP1031940518220853]
  · decide +kernel
private theorem certP62633 : Nat.Prime 62633 := by norm_num
private theorem certP26177 : Nat.Prime 26177 := by norm_num
private theorem certP499033 : Nat.Prime 499033 := by norm_num
private theorem certP415670605280621 : Nat.Prime 415670605280621 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 37, 43, 26177, 499033]
  · decide
  · simp [certP2, certP5, certP37, certP43, certP26177, certP499033]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row375 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (375*q^2) := by
  apply repeatCertificate 375 1 375 482254 200 146484375 4 [(2,4), (41,2), (1117,1), (62633,1), (415670605280621,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP1117, certP62633, certP415670605280621]
  · decide +kernel
private theorem certP5009 : Nat.Prime 5009 := by norm_num
private theorem certP315617 : Nat.Prime 315617 := by norm_num
private theorem certP25249361 : Nat.Prime 25249361 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 315617]
  · decide
  · simp [certP2, certP5, certP315617]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP505896196997 : Nat.Prime 505896196997 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5009, 25249361]
  · decide
  · simp [certP2, certP5009, certP25249361]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP601 : Nat.Prime 601 := by norm_num
private theorem certP1831 : Nat.Prime 1831 := by norm_num
private theorem certP745319537 : Nat.Prime 745319537 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 13, 19, 103, 1831]
  · decide
  · simp [certP2, certP13, certP19, certP103, certP1831]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3583496333897 : Nat.Prime 3583496333897 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 601, 745319537]
  · decide
  · simp [certP2, certP601, certP745319537]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row376 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (376*q^2) := by
  apply repeatCertificate 376 2 188 241127 184 3080192 8 [(5,1), (109,1), (505896196997,1), (3583496333897,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP109, certP505896196997, certP3583496333897]
  · decide +kernel
private theorem certP593 : Nat.Prime 593 := by norm_num
private theorem certP291209 : Nat.Prime 291209 := by norm_num
private theorem certP13978033 : Nat.Prime 13978033 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 291209]
  · decide
  · simp [certP2, certP3, certP291209]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18797 : Nat.Prime 18797 := by norm_num
private theorem certP126879751 : Nat.Prime 126879751 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 5, 5, 5, 18797]
  · decide
  · simp [certP2, certP3, certP5, certP18797]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12687975101 : Nat.Prime 12687975101 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 5, 126879751]
  · decide
  · simp [certP2, certP5, certP126879751]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP402403 : Nat.Prime 402403 := by norm_num
private theorem certP185105381 : Nat.Prime 185105381 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 23, 402403]
  · decide
  · simp [certP2, certP5, certP23, certP402403]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP708583398469 : Nat.Prime 708583398469 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 11, 29, 185105381]
  · decide
  · simp [certP2, certP3, certP11, certP29, certP185105381]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row377 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (377*q^2) := by
  apply repeatCertificate 377 1 377 482254 336 377 1 [(2,4), (593,1), (13978033,1), (12687975101,1), (708583398469,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP593, certP13978033, certP12687975101, certP708583398469]
  · decide +kernel
private theorem certP3251 : Nat.Prime 3251 := by norm_num
private theorem certP3673 : Nat.Prime 3673 := by norm_num
private theorem certP571 : Nat.Prime 571 := by norm_num
private theorem certP2402953992973 : Nat.Prime 2402953992973 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 13, 19, 19, 19, 19, 23, 571]
  · decide
  · simp [certP2, certP3, certP13, certP19, certP23, certP571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP35304200064759317 : Nat.Prime 35304200064759317 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3673, 2402953992973]
  · decide
  · simp [certP2, certP3673, certP2402953992973]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP892482269496301027672993 : Nat.Prime 892482269496301027672993 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3251, 35304200064759317]
  · decide
  · simp [certP2, certP3, certP3251, certP35304200064759317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row378 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (378*q^2) := by
  apply repeatCertificate 378 2 189 241127 108 100442349 5 [(2,4), (892482269496301027672993,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP892482269496301027672993]
  · decide +kernel
private theorem certP33911 : Nat.Prime 33911 := by norm_num
private theorem certP1899017 : Nat.Prime 1899017 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 33911]
  · decide
  · simp [certP2, certP7, certP33911]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15192137 : Nat.Prime 15192137 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 1899017]
  · decide
  · simp [certP2, certP1899017]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2551 : Nat.Prime 2551 := by norm_num
private theorem certP22066151 : Nat.Prime 22066151 := by
  apply prime_of_lucas_residues _ 14 [2, 5, 5, 173, 2551]
  · decide
  · simp [certP2, certP5, certP173, certP2551]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP44132303 : Nat.Prime 44132303 := by
  apply prime_of_lucas_residues _ 5 [2, 22066151]
  · decide
  · simp [certP2, certP22066151]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3707113453 : Nat.Prime 3707113453 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 44132303]
  · decide
  · simp [certP2, certP3, certP7, certP44132303]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP35107 : Nat.Prime 35107 := by norm_num
private theorem certP1999 : Nat.Prime 1999 := by norm_num
private theorem certP42074953 : Nat.Prime 42074953 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 877, 1999]
  · decide
  · simp [certP2, certP3, certP877, certP1999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21903485397290654339453 : Nat.Prime 21903485397290654339453 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3707113453, 35107, 42074953]
  · decide
  · simp [certP2, certP3707113453, certP35107, certP42074953]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row379 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (379*q^2) := by
  apply repeatCertificate 379 1 379 482254 378 379 1 [(2,4), (5,2), (13,1), (15192137,1), (21903485397290654339453,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP15192137, certP21903485397290654339453]
  · decide +kernel
private theorem certP997081 : Nat.Prime 997081 := by norm_num
private theorem certP547 : Nat.Prime 547 := by norm_num
private theorem certP24910381 : Nat.Prime 24910381 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 11, 23, 547]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP23, certP547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3467 : Nat.Prime 3467 := by norm_num
private theorem certP1521818849 : Nat.Prime 1521818849 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 11, 29, 43, 3467]
  · decide
  · simp [certP2, certP11, certP29, certP43, certP3467]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP44884359412420619297 : Nat.Prime 44884359412420619297 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 37, 24910381, 1521818849]
  · decide
  · simp [certP2, certP37, certP24910381, certP1521818849]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row380 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (380*q^2) := by
  apply repeatCertificate 380 2 190 241127 144 48640 9 [(953,1), (997081,1), (44884359412420619297,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP953, certP997081, certP44884359412420619297]
  · decide +kernel
private theorem certP3739 : Nat.Prime 3739 := by norm_num
private theorem certP26161 : Nat.Prime 26161 := by norm_num
private theorem certP440399 : Nat.Prime 440399 := by norm_num
private theorem certP18484993 : Nat.Prime 18484993 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 71, 113]
  · decide
  · simp [certP2, certP3, certP71, certP113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP415743957853435488266545133377 : Nat.Prime 415743957853435488266545133377 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 59, 569, 3739, 26161, 440399, 18484993]
  · decide
  · simp [certP2, certP3, certP59, certP569, certP3739, certP26161, certP440399, certP18484993]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row381 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (381*q^2) := by
  apply repeatCertificate 381 1 381 482254 252 30861 5 [(2,4), (415743957853435488266545133377,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP415743957853435488266545133377]
  · decide +kernel
private theorem certP2341 : Nat.Prime 2341 := by norm_num
private theorem certP227629 : Nat.Prime 227629 := by norm_num
private theorem certP3169 : Nat.Prime 3169 := by norm_num
private theorem certP84211 : Nat.Prime 84211 := by norm_num
private theorem certP117833 : Nat.Prime 117833 := by norm_num
private theorem certP2356661 : Nat.Prime 2356661 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 117833]
  · decide
  · simp [certP2, certP5, certP117833]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4713323 : Nat.Prime 4713323 := by
  apply prime_of_lucas_residues _ 2 [2, 2356661]
  · decide
  · simp [certP2, certP2356661]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP160668810594957605753 : Nat.Prime 160668810594957605753 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 2281, 3169, 84211, 4713323]
  · decide
  · simp [certP2, certP7, certP2281, certP3169, certP84211, certP4713323]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row382 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (382*q^2) := by
  apply repeatCertificate 382 2 191 241127 190 191 1 [(2,4), (13,1), (2341,1), (227629,1), (160668810594957605753,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP2341, certP227629, certP160668810594957605753]
  · decide +kernel
private theorem certP3709 : Nat.Prime 3709 := by norm_num
private theorem certP26437 : Nat.Prime 26437 := by norm_num
private theorem certP240997 : Nat.Prime 240997 := by norm_num
private theorem certP46723 : Nat.Prime 46723 := by norm_num
private theorem certP361451 : Nat.Prime 361451 := by norm_num
private theorem certP82163 : Nat.Prime 82163 := by norm_num
private theorem certP70660181 : Nat.Prime 70660181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 43, 82163]
  · decide
  · simp [certP2, certP5, certP43, certP82163]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4773257765599072853 : Nat.Prime 4773257765599072853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 46723, 361451, 70660181]
  · decide
  · simp [certP2, certP46723, certP361451, certP70660181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row383 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (383*q^2) := by
  apply repeatCertificate 383 1 383 482254 382 383 1 [(2,4), (3709,1), (26437,1), (240997,1), (4773257765599072853,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP3709, certP26437, certP240997, certP4773257765599072853]
  · decide +kernel
private theorem certP14897 : Nat.Prime 14897 := by norm_num
private theorem certP1877023 : Nat.Prime 1877023 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 7, 14897]
  · decide
  · simp [certP2, certP3, certP7, certP14897]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP120129473 : Nat.Prime 120129473 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 1877023]
  · decide
  · simp [certP2, certP1877023]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP348221 : Nat.Prime 348221 := by norm_num
private theorem certP2971759800521 : Nat.Prime 2971759800521 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 7, 29, 1051, 348221]
  · decide
  · simp [certP2, certP5, certP7, certP29, certP1051, certP348221]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row384 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (384*q^2) := by
  apply repeatCertificate 384 2 192 241127 128 206158430208 6 [(5,2), (120129473,1), (2971759800521,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP120129473, certP2971759800521]
  · decide +kernel
theorem range321_384 (s : ℕ) (lo : 321 ≤ s) (hi : s ≤ 384) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row321
  · exact row322
  · exact row323
  · exact row324
  · exact row325
  · exact row326
  · exact row327
  · exact row328
  · exact row329
  · exact row330
  · exact row331
  · exact row332
  · exact row333
  · exact row334
  · exact row335
  · exact row336
  · exact row337
  · exact row338
  · exact row339
  · exact row340
  · exact row341
  · exact row342
  · exact row343
  · exact row344
  · exact row345
  · exact row346
  · exact row347
  · exact row348
  · exact row349
  · exact row350
  · exact row351
  · exact row352
  · exact row353
  · exact row354
  · exact row355
  · exact row356
  · exact row357
  · exact row358
  · exact row359
  · exact row360
  · exact row361
  · exact row362
  · exact row363
  · exact row364
  · exact row365
  · exact row366
  · exact row367
  · exact row368
  · exact row369
  · exact row370
  · exact row371
  · exact row372
  · exact row373
  · exact row374
  · exact row375
  · exact row376
  · exact row377
  · exact row378
  · exact row379
  · exact row380
  · exact row381
  · exact row382
  · exact row383
  · exact row384
end TotientCounterexample.RepeatedRange_321_384
#print axioms TotientCounterexample.RepeatedRange_321_384.range321_384
