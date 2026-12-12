import Repeated
namespace TotientCounterexample.RepeatedRange_257_320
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
private theorem certP283861 : Nat.Prime 283861 := by norm_num
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP337 : Nat.Prime 337 := by norm_num
private theorem certP3037 : Nat.Prime 3037 := by norm_num
private theorem certP90065273 : Nat.Prime 90065273 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 337, 3037]
  · decide
  · simp [certP2, certP11, certP337, certP3037]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP540391639 : Nat.Prime 540391639 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 90065273]
  · decide
  · simp [certP2, certP3, certP90065273]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15130965893 : Nat.Prime 15130965893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 540391639]
  · decide
  · simp [certP2, certP7, certP540391639]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6967 : Nat.Prime 6967 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP1277 : Nat.Prime 1277 := by norm_num
private theorem certP65234269 : Nat.Prime 65234269 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 11, 43, 1277]
  · decide
  · simp [certP2, certP3, certP11, certP43, certP1277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10567951579 : Nat.Prime 10567951579 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 3, 65234269]
  · decide
  · simp [certP2, certP3, certP65234269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5301138142864297 : Nat.Prime 5301138142864297 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 6967, 10567951579]
  · decide
  · simp [certP2, certP3, certP6967, certP10567951579]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row257 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (257*q^2) := by
  apply repeatCertificate 257 1 257 482254 256 257 1 [(2,4), (283861,1), (15130965893,1), (5301138142864297,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP283861, certP15130965893, certP5301138142864297]
  · decide +kernel
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP907 : Nat.Prime 907 := by norm_num
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP211 : Nat.Prime 211 := by norm_num
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP3389927 : Nat.Prime 3389927 := by
  apply prime_of_lucas_residues _ 5 [2, 29, 211, 277]
  · decide
  · simp [certP2, certP29, certP211, certP277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP499 : Nat.Prime 499 := by norm_num
private theorem certP89235173 : Nat.Prime 89235173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 19, 181, 499]
  · decide
  · simp [certP2, certP13, certP19, certP181, certP499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP435824584933 : Nat.Prime 435824584933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 37, 89235173]
  · decide
  · simp [certP2, certP3, certP11, certP37, certP89235173]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8040084417896700546823 : Nat.Prime 8040084417896700546823 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 907, 3389927, 435824584933]
  · decide
  · simp [certP2, certP3, certP907, certP3389927, certP435824584933]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP996970467819190867806053 : Nat.Prime 996970467819190867806053 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 31, 8040084417896700546823]
  · decide
  · simp [certP2, certP31, certP8040084417896700546823]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row258 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (258*q^2) := by
  apply repeatCertificate 258 2 129 241127 84 10449 5 [(2,4), (13,1), (113,1), (996970467819190867806053,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP113, certP996970467819190867806053]
  · decide +kernel
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP829 : Nat.Prime 829 := by norm_num
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP3019 : Nat.Prime 3019 := by norm_num
private theorem certP84990889 : Nat.Prime 84990889 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 3, 3, 17, 23, 3019]
  · decide
  · simp [certP2, certP3, certP17, certP23, certP3019]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2379744893 : Nat.Prime 2379744893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 84990889]
  · decide
  · simp [certP2, certP7, certP84990889]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP677 : Nat.Prime 677 := by norm_num
private theorem certP190543 : Nat.Prime 190543 := by norm_num
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP14401 : Nat.Prime 14401 := by norm_num
private theorem certP157230119 : Nat.Prime 157230119 := by
  apply prime_of_lucas_residues _ 7 [2, 53, 103, 14401]
  · decide
  · simp [certP2, certP53, certP103, certP14401]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP81129238912982837 : Nat.Prime 81129238912982837 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 677, 190543, 157230119]
  · decide
  · simp [certP2, certP677, certP190543, certP157230119]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row259 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (259*q^2) := by
  apply repeatCertificate 259 1 259 482254 216 259 1 [(2,4), (5,1), (17,1), (829,1), (2379744893,1), (81129238912982837,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP17, certP829, certP2379744893, certP81129238912982837]
  · decide +kernel
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP1249 : Nat.Prime 1249 := by norm_num
private theorem certP16633 : Nat.Prime 16633 := by norm_num
private theorem certP139688524709 : Nat.Prime 139688524709 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 41, 41, 1249, 16633]
  · decide
  · simp [certP2, certP41, certP1249, certP16633]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP139 : Nat.Prime 139 := by norm_num
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP2476703 : Nat.Prime 2476703 := by
  apply prime_of_lucas_residues _ 5 [2, 59, 139, 151]
  · decide
  · simp [certP2, certP59, certP139, certP151]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP49757 : Nat.Prime 49757 := by norm_num
private theorem certP6507419489 : Nat.Prime 6507419489 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 61, 67, 49757]
  · decide
  · simp [certP2, certP61, certP67, certP49757]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP64467781482659069 : Nat.Prime 64467781482659069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2476703, 6507419489]
  · decide
  · simp [certP2, certP2476703, certP6507419489]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row260 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (260*q^2) := by
  apply repeatCertificate 260 2 130 241127 96 33280 9 [(139688524709,1), (64467781482659069,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP139688524709, certP64467781482659069]
  · decide +kernel
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP10627 : Nat.Prime 10627 := by norm_num
private theorem certP26950073 : Nat.Prime 26950073 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 317, 10627]
  · decide
  · simp [certP2, certP317, certP10627]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP36373 : Nat.Prime 36373 := by norm_num
private theorem certP709 : Nat.Prime 709 := by norm_num
private theorem certP54049 : Nat.Prime 54049 := by norm_num
private theorem certP18809053 : Nat.Prime 18809053 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 29, 54049]
  · decide
  · simp [certP2, certP3, certP29, certP54049]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1413575569163 : Nat.Prime 1413575569163 := by
  apply prime_of_lucas_residues _ 2 [2, 53, 709, 18809053]
  · decide
  · simp [certP2, certP53, certP709, certP18809053]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP616991810125989589 : Nat.Prime 616991810125989589 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 36373, 1413575569163]
  · decide
  · simp [certP2, certP3, certP36373, certP1413575569163]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row261 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (261*q^2) := by
  apply repeatCertificate 261 1 261 482254 168 21141 3 [(2,4), (53,1), (97,1), (26950073,1), (616991810125989589,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP97, certP26950073, certP616991810125989589]
  · decide +kernel
private theorem certP19237 : Nat.Prime 19237 := by norm_num
private theorem certP24029 : Nat.Prime 24029 := by norm_num
private theorem certP525913 : Nat.Prime 525913 := by norm_num
private theorem certP2103653 : Nat.Prime 2103653 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 525913]
  · decide
  · simp [certP2, certP525913]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8369 : Nat.Prime 8369 := by norm_num
private theorem certP9908897 : Nat.Prime 9908897 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 37, 8369]
  · decide
  · simp [certP2, certP37, certP8369]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP687541 : Nat.Prime 687541 := by norm_num
private theorem row262 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (262*q^2) := by
  apply repeatCertificate 262 2 131 241127 130 131 1 [(2,4), (37,1), (19237,1), (24029,1), (2103653,1), (9908897,1), (687541,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP19237, certP24029, certP2103653, certP9908897, certP687541]
  · decide +kernel
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP157037 : Nat.Prime 157037 := by norm_num
private theorem certP57533331617 : Nat.Prime 57533331617 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 107, 107, 157037]
  · decide
  · simp [certP2, certP107, certP157037]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP409 : Nat.Prime 409 := by norm_num
private theorem certP617 : Nat.Prime 617 := by norm_num
private theorem certP1279 : Nat.Prime 1279 := by norm_num
private theorem certP152623 : Nat.Prime 152623 := by norm_num
private theorem certP23809189 : Nat.Prime 23809189 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 152623]
  · decide
  · simp [certP2, certP3, certP13, certP152623]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP54268939173588915667 : Nat.Prime 54268939173588915667 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 11, 107, 409, 617, 1279, 23809189]
  · decide
  · simp [certP2, certP3, certP11, certP107, certP409, certP617, certP1279, certP23809189]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24978182991815144104839661948313 : Nat.Prime 24978182991815144104839661948313 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 57533331617, 54268939173588915667]
  · decide
  · simp [certP2, certP57533331617, certP54268939173588915667]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row263 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (263*q^2) := by
  apply repeatCertificate 263 1 263 482254 262 263 1 [(2,4), (24978182991815144104839661948313,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP24978182991815144104839661948313]
  · decide +kernel
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP21893 : Nat.Prime 21893 := by norm_num
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP20939 : Nat.Prime 20939 := by norm_num
private theorem certP3691 : Nat.Prime 3691 := by norm_num
private theorem certP8607413 : Nat.Prime 8607413 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 53, 3691]
  · decide
  · simp [certP2, certP11, certP53, certP3691]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP206577913 : Nat.Prime 206577913 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 8607413]
  · decide
  · simp [certP2, certP3, certP8607413]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP662749809419597927 : Nat.Prime 662749809419597927 := by
  apply prime_of_lucas_residues _ 5 [2, 13, 71, 83, 20939, 206577913]
  · decide
  · simp [certP2, certP13, certP71, certP83, certP20939, certP206577913]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP468369293325678749382379081 : Nat.Prime 468369293325678749382379081 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 269, 21893, 662749809419597927]
  · decide
  · simp [certP2, certP3, certP5, certP269, certP21893, certP662749809419597927]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row264 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (264*q^2) := by
  apply repeatCertificate 264 2 132 241127 80 540672 7 [(468369293325678749382379081,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP468369293325678749382379081]
  · decide +kernel
private theorem certP115763 : Nat.Prime 115763 := by norm_num
private theorem certP79413419 : Nat.Prime 79413419 := by
  apply prime_of_lucas_residues _ 6 [2, 7, 7, 7, 115763]
  · decide
  · simp [certP2, certP7, certP115763]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4049 : Nat.Prime 4049 := by norm_num
private theorem certP4241 : Nat.Prime 4241 := by norm_num
private theorem certP11939 : Nat.Prime 11939 := by norm_num
private theorem certP2292289 : Nat.Prime 2292289 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 2, 3, 11939]
  · decide
  · simp [certP2, certP3, certP11939]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3463921901510489 : Nat.Prime 3463921901510489 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 4049, 4241, 2292289]
  · decide
  · simp [certP2, certP11, certP4049, certP4241, certP2292289]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP244272710636961125916479209 : Nat.Prime 244272710636961125916479209 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 37, 79413419, 3463921901510489]
  · decide
  · simp [certP2, certP3, certP37, certP79413419, certP3463921901510489]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row265 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (265*q^2) := by
  apply repeatCertificate 265 1 265 482254 208 265 1 [(2,4), (41,1), (1249,1), (244272710636961125916479209,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP1249, certP244272710636961125916479209]
  · decide +kernel
private theorem certP2273 : Nat.Prime 2273 := by norm_num
private theorem certP271 : Nat.Prime 271 := by norm_num
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP1669 : Nat.Prime 1669 := by norm_num
private theorem certP2473 : Nat.Prime 2473 := by norm_num
private theorem certP9726594211091 : Nat.Prime 9726594211091 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 19, 79, 157, 1669, 2473]
  · decide
  · simp [certP2, certP5, certP19, certP79, certP157, certP1669, certP2473]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP123897357060877159 : Nat.Prime 123897357060877159 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 11, 193, 9726594211091]
  · decide
  · simp [certP2, certP3, certP11, certP193, certP9726594211091]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4212510140069823407 : Nat.Prime 4212510140069823407 := by
  apply prime_of_lucas_residues _ 5 [2, 17, 123897357060877159]
  · decide
  · simp [certP2, certP17, certP123897357060877159]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6160020977986343885230613 : Nat.Prime 6160020977986343885230613 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 19, 71, 271, 4212510140069823407]
  · decide
  · simp [certP2, certP19, certP71, certP271, certP4212510140069823407]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row266 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (266*q^2) := by
  apply repeatCertificate 266 2 133 241127 108 133 1 [(2,4), (13,1), (2273,1), (6160020977986343885230613,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP2273, certP6160020977986343885230613]
  · decide +kernel
private theorem certP6101 : Nat.Prime 6101 := by norm_num
private theorem certP4978417 : Nat.Prime 4978417 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 17, 6101]
  · decide
  · simp [certP2, certP3, certP17, certP6101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP5904221 : Nat.Prime 5904221 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 7, 181, 233]
  · decide
  · simp [certP2, certP5, certP7, certP181, certP233]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP147936161377 : Nat.Prime 147936161377 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 3, 3, 29, 5904221]
  · decide
  · simp [certP2, certP3, certP29, certP5904221]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1097 : Nat.Prime 1097 := by norm_num
private theorem certP2083 : Nat.Prime 2083 := by norm_num
private theorem certP10932159274609 : Nat.Prime 10932159274609 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 11, 13, 17, 41, 1097, 2083]
  · decide
  · simp [certP2, certP3, certP11, certP13, certP17, certP41, certP1097, certP2083]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row267 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (267*q^2) := by
  apply repeatCertificate 267 1 267 482254 176 267 1 [(2,4), (4978417,1), (147936161377,1), (10932159274609,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP4978417, certP147936161377, certP10932159274609]
  · decide +kernel
private theorem certP859 : Nat.Prime 859 := by norm_num
private theorem certP721709 : Nat.Prime 721709 := by norm_num
private theorem certP12398960621 : Nat.Prime 12398960621 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 859, 721709]
  · decide
  · simp [certP2, certP5, certP859, certP721709]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP148787527453 : Nat.Prime 148787527453 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 12398960621]
  · decide
  · simp [certP2, certP3, certP12398960621]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP283 : Nat.Prime 283 := by norm_num
private theorem certP631 : Nat.Prime 631 := by norm_num
private theorem certP2789 : Nat.Prime 2789 := by norm_num
private theorem certP24638027 : Nat.Prime 24638027 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 631, 2789]
  · decide
  · simp [certP2, certP7, certP631, certP2789]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4936573641829 : Nat.Prime 4936573641829 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 59, 283, 24638027]
  · decide
  · simp [certP2, certP3, certP59, certP283, certP24638027]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row268 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (268*q^2) := by
  apply repeatCertificate 268 2 134 241127 132 274432 12 [(29,1), (97,1), (148787527453,1), (4936573641829,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP29, certP97, certP148787527453, certP4936573641829]
  · decide +kernel
private theorem certP255469 : Nat.Prime 255469 := by norm_num
private theorem certP373 : Nat.Prime 373 := by norm_num
private theorem certP9631 : Nat.Prime 9631 := by norm_num
private theorem certP1540961 : Nat.Prime 1540961 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 9631]
  · decide
  · simp [certP2, certP5, certP9631]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP34031 : Nat.Prime 34031 := by norm_num
private theorem certP401 : Nat.Prime 401 := by norm_num
private theorem certP641 : Nat.Prime 641 := by norm_num
private theorem certP10795723 : Nat.Prime 10795723 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 7, 401, 641]
  · decide
  · simp [certP2, certP3, certP7, certP401, certP641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2072778817 : Nat.Prime 2072778817 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 3, 10795723]
  · decide
  · simp [certP2, certP3, certP10795723]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21407308828982135541045169 : Nat.Prime 21407308828982135541045169 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 11, 373, 1540961, 34031, 2072778817]
  · decide
  · simp [certP2, certP3, certP11, certP373, certP1540961, certP34031, certP2072778817]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row269 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (269*q^2) := by
  apply repeatCertificate 269 1 269 482254 268 269 1 [(2,4), (5,1), (255469,1), (21407308828982135541045169,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP255469, certP21407308828982135541045169]
  · decide +kernel
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP25541 : Nat.Prime 25541 := by norm_num
private theorem certP22669 : Nat.Prime 22669 := by norm_num
private theorem certP991 : Nat.Prime 991 := by norm_num
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP42697 : Nat.Prime 42697 := by norm_num
private theorem certP4013519 : Nat.Prime 4013519 := by
  apply prime_of_lucas_residues _ 11 [2, 47, 42697]
  · decide
  · simp [certP2, certP47, certP42697]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4088764454213 : Nat.Prime 4088764454213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 257, 991, 4013519]
  · decide
  · simp [certP2, certP257, certP991, certP4013519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row270 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (270*q^2) := by
  apply repeatCertificate 270 2 135 241127 72 885735 4 [(2,4), (29,1), (257,1), (25541,1), (22669,1), (4088764454213,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP257, certP25541, certP22669, certP4088764454213]
  · decide +kernel
private theorem certP1493 : Nat.Prime 1493 := by norm_num
private theorem certP150533 : Nat.Prime 150533 := by norm_num
private theorem certP366677 : Nat.Prime 366677 := by norm_num
private theorem certP12491 : Nat.Prime 12491 := by norm_num
private theorem certP127867 : Nat.Prime 127867 := by norm_num
private theorem certP1278671 : Nat.Prime 1278671 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 127867]
  · decide
  · simp [certP2, certP5, certP127867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1629131705023 : Nat.Prime 1629131705023 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 17, 12491, 1278671]
  · decide
  · simp [certP2, certP3, certP17, certP12491, certP1278671]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP97747902301381 : Nat.Prime 97747902301381 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 1629131705023]
  · decide
  · simp [certP2, certP3, certP5, certP1629131705023]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row271 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (271*q^2) := by
  apply repeatCertificate 271 1 271 482254 270 271 1 [(2,4), (13,1), (269,1), (1493,1), (150533,1), (366677,1), (97747902301381,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP269, certP1493, certP150533, certP366677, certP97747902301381]
  · decide +kernel
private theorem certP37993 : Nat.Prime 37993 := by norm_num
private theorem certP743 : Nat.Prime 743 := by norm_num
private theorem certP739 : Nat.Prime 739 := by norm_num
private theorem certP166947491 : Nat.Prime 166947491 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 19, 29, 41, 739]
  · decide
  · simp [certP2, certP5, certP19, certP29, certP41, certP739]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP10639 : Nat.Prime 10639 := by norm_num
private theorem certP47556331 : Nat.Prime 47556331 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 149, 10639]
  · decide
  · simp [certP2, certP3, certP5, certP149, certP10639]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1651714885861692988841 : Nat.Prime 1651714885861692988841 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 7, 743, 166947491, 47556331]
  · decide
  · simp [certP2, certP5, certP7, certP743, certP166947491, certP47556331]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row272 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (272*q^2) := by
  apply repeatCertificate 272 2 136 241127 128 8912896 7 [(37993,1), (1651714885861692988841,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP37993, certP1651714885861692988841]
  · decide +kernel
private theorem certP281 : Nat.Prime 281 := by norm_num
private theorem certP67601 : Nat.Prime 67601 := by norm_num
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP4625849 : Nat.Prime 4625849 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 29, 127, 157]
  · decide
  · simp [certP2, certP29, certP127, certP157]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9251699 : Nat.Prime 9251699 := by
  apply prime_of_lucas_residues _ 2 [2, 4625849]
  · decide
  · simp [certP2, certP4625849]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP74013593 : Nat.Prime 74013593 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 9251699]
  · decide
  · simp [certP2, certP9251699]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1583 : Nat.Prime 1583 := by norm_num
private theorem certP235051 : Nat.Prime 235051 := by norm_num
private theorem certP15627600787 : Nat.Prime 15627600787 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 7, 1583, 235051]
  · decide
  · simp [certP2, certP3, certP7, certP1583, certP235051]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP46007656716929 : Nat.Prime 46007656716929 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 23, 15627600787]
  · decide
  · simp [certP2, certP23, certP15627600787]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row273 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (273*q^2) := by
  apply repeatCertificate 273 1 273 482254 144 22113 5 [(2,4), (281,1), (67601,1), (74013593,1), (46007656716929,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP281, certP67601, certP74013593, certP46007656716929]
  · decide +kernel
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP8147 : Nat.Prime 8147 := by norm_num
private theorem certP4806731 : Nat.Prime 4806731 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 59, 8147]
  · decide
  · simp [certP2, certP5, certP59, certP8147]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP118803163397 : Nat.Prime 118803163397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 37, 167, 4806731]
  · decide
  · simp [certP2, certP37, certP167, certP4806731]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP419 : Nat.Prime 419 := by norm_num
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP3779 : Nat.Prime 3779 := by norm_num
private theorem certP4346560453 : Nat.Prime 4346560453 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 3, 13, 73, 101, 3779]
  · decide
  · simp [certP2, certP3, certP13, certP73, certP101, certP3779]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP493926404314296857 : Nat.Prime 493926404314296857 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 7, 29, 167, 419, 4346560453]
  · decide
  · simp [certP2, certP7, certP29, certP167, certP419, certP4346560453]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row274 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (274*q^2) := by
  apply repeatCertificate 274 2 137 241127 136 137 1 [(2,4), (5,1), (118803163397,1), (493926404314296857,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP118803163397, certP493926404314296857]
  · decide +kernel
private theorem certP11701 : Nat.Prime 11701 := by norm_num
private theorem certP9833 : Nat.Prime 9833 := by norm_num
private theorem certP108929 : Nat.Prime 108929 := by norm_num
private theorem certP5077 : Nat.Prime 5077 := by norm_num
private theorem certP128854261 : Nat.Prime 128854261 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 5, 47, 5077]
  · decide
  · simp [certP2, certP3, certP5, certP47, certP5077]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP773125567 : Nat.Prime 773125567 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 128854261]
  · decide
  · simp [certP2, certP3, certP128854261]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP102683644980265937957 : Nat.Prime 102683644980265937957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 31, 9833, 108929, 773125567]
  · decide
  · simp [certP2, certP31, certP9833, certP108929, certP773125567]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row275 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (275*q^2) := by
  apply repeatCertificate 275 1 275 482254 200 2685546875 6 [(2,4), (11701,1), (102683644980265937957,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP11701, certP102683644980265937957]
  · decide +kernel
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP2113 : Nat.Prime 2113 := by norm_num
private theorem certP191 : Nat.Prime 191 := by norm_num
private theorem certP3533 : Nat.Prime 3533 := by norm_num
private theorem certP899893 : Nat.Prime 899893 := by norm_num
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP2674241 : Nat.Prime 2674241 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 5, 61, 137]
  · decide
  · simp [certP2, certP5, certP61, certP137]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21393929 : Nat.Prime 21393929 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2674241]
  · decide
  · simp [certP2, certP2674241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP77948843989973426347 : Nat.Prime 77948843989973426347 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 191, 3533, 899893, 21393929]
  · decide
  · simp [certP2, certP3, certP191, certP3533, certP899893, certP21393929]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP311795375959893705389 : Nat.Prime 311795375959893705389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 77948843989973426347]
  · decide
  · simp [certP2, certP77948843989973426347]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row276 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (276*q^2) := by
  apply repeatCertificate 276 2 138 241127 88 35328 9 [(73,1), (197,1), (2113,1), (311795375959893705389,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP73, certP197, certP2113, certP311795375959893705389]
  · decide +kernel
private theorem certP163 : Nat.Prime 163 := by norm_num
private theorem certP210857 : Nat.Prime 210857 := by norm_num
private theorem certP1443527023 : Nat.Prime 1443527023 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 163, 210857]
  · decide
  · simp [certP2, certP3, certP7, certP163, certP210857]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP607 : Nat.Prime 607 := by norm_num
private theorem certP303997 : Nat.Prime 303997 := by norm_num
private theorem certP865327 : Nat.Prime 865327 := by norm_num
private theorem certP3512860667701727 : Nat.Prime 3512860667701727 := by
  apply prime_of_lucas_residues _ 5 [2, 11, 607, 303997, 865327]
  · decide
  · simp [certP2, certP11, certP607, certP303997, certP865327]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21077164006210363 : Nat.Prime 21077164006210363 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3512860667701727]
  · decide
  · simp [certP2, certP3, certP3512860667701727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9857847682818302015457149077 : Nat.Prime 9857847682818302015457149077 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 1443527023, 21077164006210363]
  · decide
  · simp [certP2, certP3, certP1443527023, certP21077164006210363]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30756484770393102288226305120241 : Nat.Prime 30756484770393102288226305120241 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 3, 5, 13, 9857847682818302015457149077]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP9857847682818302015457149077]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row277 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (277*q^2) := by
  apply repeatCertificate 277 1 277 482254 276 277 1 [(2,4), (30756484770393102288226305120241,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP30756484770393102288226305120241]
  · decide +kernel
private theorem certP2237 : Nat.Prime 2237 := by norm_num
private theorem certP2741 : Nat.Prime 2741 := by norm_num
private theorem certP11040749 : Nat.Prime 11040749 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 19, 53, 2741]
  · decide
  · simp [certP2, certP19, certP53, certP2741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP220814981 : Nat.Prime 220814981 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 11040749]
  · decide
  · simp [certP2, certP5, certP11040749]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1324889887 : Nat.Prime 1324889887 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 220814981]
  · decide
  · simp [certP2, certP3, certP220814981]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP379 : Nat.Prime 379 := by norm_num
private theorem certP533543 : Nat.Prime 533543 := by norm_num
private theorem certP7279660693 : Nat.Prime 7279660693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 379, 533543]
  · decide
  · simp [certP2, certP3, certP379, certP533543]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16539389094497 : Nat.Prime 16539389094497 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 71, 7279660693]
  · decide
  · simp [certP2, certP71, certP7279660693]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP175302954787657301214713 : Nat.Prime 175302954787657301214713 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 1324889887, 16539389094497]
  · decide
  · simp [certP2, certP1324889887, certP16539389094497]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row278 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (278*q^2) := by
  apply repeatCertificate 278 2 139 241127 138 139 1 [(2,4), (13,1), (61,1), (2237,1), (175302954787657301214713,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP61, certP2237, certP175302954787657301214713]
  · decide +kernel
private theorem certP577 : Nat.Prime 577 := by norm_num
private theorem certP223 : Nat.Prime 223 := by norm_num
private theorem certP5569 : Nat.Prime 5569 := by norm_num
private theorem certP673 : Nat.Prime 673 := by norm_num
private theorem certP318569 : Nat.Prime 318569 := by norm_num
private theorem certP1401298380233 : Nat.Prime 1401298380233 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 19, 43, 673, 318569]
  · decide
  · simp [certP2, certP19, certP43, certP673, certP318569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19618177323263 : Nat.Prime 19618177323263 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 1401298380233]
  · decide
  · simp [certP2, certP7, certP1401298380233]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2402052046536422922968353 : Nat.Prime 2402052046536422922968353 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 13, 79, 223, 5569, 19618177323263]
  · decide
  · simp [certP2, certP3, certP13, certP79, certP223, certP5569, certP19618177323263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row279 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (279*q^2) := by
  apply repeatCertificate 279 1 279 482254 180 1830519 5 [(2,4), (577,1), (2402052046536422922968353,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP577, certP2402052046536422922968353]
  · decide +kernel
private theorem certP9241 : Nat.Prime 9241 := by norm_num
private theorem certP284831 : Nat.Prime 284831 := by norm_num
private theorem certP11489 : Nat.Prime 11489 := by norm_num
private theorem certP2918207 : Nat.Prime 2918207 := by
  apply prime_of_lucas_residues _ 5 [2, 127, 11489]
  · decide
  · simp [certP2, certP127, certP11489]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18281460462363324857 : Nat.Prime 18281460462363324857 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 97, 4049, 284831, 2918207]
  · decide
  · simp [certP2, certP7, certP97, certP4049, certP284831, certP2918207]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4054535427184787640084889 : Nat.Prime 4054535427184787640084889 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 9241, 18281460462363324857]
  · decide
  · simp [certP2, certP3, certP9241, certP18281460462363324857]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row280 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (280*q^2) := by
  apply repeatCertificate 280 2 140 241127 96 573440 7 [(13,2), (4054535427184787640084889,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP4054535427184787640084889]
  · decide +kernel
private theorem certP821 : Nat.Prime 821 := by norm_num
private theorem certP2029 : Nat.Prime 2029 := by norm_num
private theorem certP587 : Nat.Prime 587 := by norm_num
private theorem certP3821 : Nat.Prime 3821 := by norm_num
private theorem certP40372687 : Nat.Prime 40372687 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 587, 3821]
  · decide
  · simp [certP2, certP3, certP587, certP3821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP94597 : Nat.Prime 94597 := by norm_num
private theorem certP467687569 : Nat.Prime 467687569 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 103, 94597]
  · decide
  · simp [certP2, certP3, certP103, certP94597]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP92602138663 : Nat.Prime 92602138663 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 11, 467687569]
  · decide
  · simp [certP2, certP3, certP11, certP467687569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24811510563751899647373681937 : Nat.Prime 24811510563751899647373681937 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 3, 83, 821, 2029, 40372687, 92602138663]
  · decide
  · simp [certP2, certP3, certP83, certP821, certP2029, certP40372687, certP92602138663]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row281 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (281*q^2) := by
  apply repeatCertificate 281 1 281 482254 280 281 1 [(2,4), (13,1), (101,1), (24811510563751899647373681937,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP101, certP24811510563751899647373681937]
  · decide +kernel
private theorem certP32119 : Nat.Prime 32119 := by norm_num
private theorem certP9250273 : Nat.Prime 9250273 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 3, 32119]
  · decide
  · simp [certP2, certP3, certP32119]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP203506007 : Nat.Prime 203506007 := by
  apply prime_of_lucas_residues _ 10 [2, 11, 9250273]
  · decide
  · simp [certP2, certP11, certP9250273]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP47620405639 : Nat.Prime 47620405639 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 13, 203506007]
  · decide
  · simp [certP2, certP3, certP13, certP203506007]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP140003992578661 : Nat.Prime 140003992578661 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 7, 7, 47620405639]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP47620405639]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2503 : Nat.Prime 2503 := by norm_num
private theorem certP27017 : Nat.Prime 27017 := by norm_num
private theorem certP497977 : Nat.Prime 497977 := by norm_num
private theorem certP1212299030027773 : Nat.Prime 1212299030027773 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 2503, 27017, 497977]
  · decide
  · simp [certP2, certP3, certP2503, certP27017, certP497977]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row282 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (282*q^2) := by
  apply repeatCertificate 282 2 141 241127 92 141 1 [(2,4), (140003992578661,1), (1212299030027773,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP140003992578661, certP1212299030027773]
  · decide +kernel
private theorem certP57991 : Nat.Prime 57991 := by norm_num
private theorem certP4059371 : Nat.Prime 4059371 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 7, 57991]
  · decide
  · simp [certP2, certP5, certP7, certP57991]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31397347 : Nat.Prime 31397347 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 23, 181, 419]
  · decide
  · simp [certP2, certP3, certP23, certP181, certP419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP125589389 : Nat.Prime 125589389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 31397347]
  · decide
  · simp [certP2, certP31397347]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP983 : Nat.Prime 983 := by norm_num
private theorem certP1725430411 : Nat.Prime 1725430411 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 3, 5, 11, 197, 983]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP197, certP983]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1055578137306452445186130801 : Nat.Prime 1055578137306452445186130801 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 5, 5, 4059371, 125589389, 1725430411]
  · decide
  · simp [certP2, certP3, certP5, certP4059371, certP125589389, certP1725430411]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row283 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (283*q^2) := by
  apply repeatCertificate 283 1 283 482254 282 283 1 [(2,4), (113,1), (281,1), (1055578137306452445186130801,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP281, certP1055578137306452445186130801]
  · decide +kernel
private theorem certP4037951 : Nat.Prime 4037951 := by
  apply prime_of_lucas_residues _ 13 [2, 5, 5, 7, 83, 139]
  · decide
  · simp [certP2, certP5, certP7, certP83, certP139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP10631 : Nat.Prime 10631 := by norm_num
private theorem certP7292867 : Nat.Prime 7292867 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 7, 7, 10631]
  · decide
  · simp [certP2, certP7, certP10631]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2131952981579 : Nat.Prime 2131952981579 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 7, 19, 157, 7292867]
  · decide
  · simp [certP2, certP7, certP19, certP157, certP7292867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP78174451928538773 : Nat.Prime 78174451928538773 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 89, 103, 2131952981579]
  · decide
  · simp [certP2, certP89, certP103, certP2131952981579]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP200762689631791662595542229 : Nat.Prime 200762689631791662595542229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 53, 4037951, 78174451928538773]
  · decide
  · simp [certP2, certP3, certP53, certP4037951, certP78174451928538773]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row284 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (284*q^2) := by
  apply repeatCertificate 284 2 142 241127 140 290816 12 [(13,1), (200762689631791662595542229,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP200762689631791662595542229]
  · decide +kernel
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP30109 : Nat.Prime 30109 := by norm_num
private theorem certP14419 : Nat.Prime 14419 := by norm_num
private theorem certP25665821 : Nat.Prime 25665821 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 89, 14419]
  · decide
  · simp [certP2, certP5, certP89, certP14419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP300683 : Nat.Prime 300683 := by norm_num
private theorem certP922928427521 : Nat.Prime 922928427521 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 11, 109, 300683]
  · decide
  · simp [certP2, certP5, certP11, certP109, certP300683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row285 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (285*q^2) := by
  apply repeatCertificate 285 1 285 482254 144 23085 5 [(2,4), (241,1), (409,1), (30109,1), (25665821,1), (922928427521,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP241, certP409, certP30109, certP25665821, certP922928427521]
  · decide +kernel
private theorem certP1553 : Nat.Prime 1553 := by norm_num
private theorem certP2711 : Nat.Prime 2711 := by norm_num
private theorem certP47501 : Nat.Prime 47501 := by norm_num
private theorem certP398438389 : Nat.Prime 398438389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 233, 47501]
  · decide
  · simp [certP2, certP3, certP233, certP47501]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2267 : Nat.Prime 2267 := by norm_num
private theorem certP1147103 : Nat.Prime 1147103 := by
  apply prime_of_lucas_residues _ 10 [2, 11, 23, 2267]
  · decide
  · simp [certP2, certP11, certP23, certP2267]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29824679 : Nat.Prime 29824679 := by
  apply prime_of_lucas_residues _ 11 [2, 13, 1147103]
  · decide
  · simp [certP2, certP13, certP1147103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP44650846979366134317427 : Nat.Prime 44650846979366134317427 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 7, 11, 2711, 398438389, 29824679]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP2711, certP398438389, certP29824679]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4465084697936613431742701 : Nat.Prime 4465084697936613431742701 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 5, 44650846979366134317427]
  · decide
  · simp [certP2, certP5, certP44650846979366134317427]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row286 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (286*q^2) := by
  apply repeatCertificate 286 2 143 241127 120 143 1 [(2,4), (37,1), (1553,1), (4465084697936613431742701,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP1553, certP4465084697936613431742701]
  · decide +kernel
private theorem certP1889 : Nat.Prime 1889 := by norm_num
private theorem certP66569 : Nat.Prime 66569 := by norm_num
private theorem certP21017 : Nat.Prime 21017 := by norm_num
private theorem certP4831 : Nat.Prime 4831 := by norm_num
private theorem certP1103 : Nat.Prime 1103 := by norm_num
private theorem certP449569 : Nat.Prime 449569 := by norm_num
private theorem certP2975247643 : Nat.Prime 2975247643 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 1103, 449569]
  · decide
  · simp [certP2, certP3, certP1103, certP449569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17851485859 : Nat.Prime 17851485859 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 2975247643]
  · decide
  · simp [certP2, certP3, certP2975247643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP321326745463 : Nat.Prime 321326745463 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 17851485859]
  · decide
  · simp [certP2, certP3, certP17851485859]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP65197839307933627 : Nat.Prime 65197839307933627 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 4831, 321326745463]
  · decide
  · simp [certP2, certP3, certP7, certP4831, certP321326745463]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP164431558648180924639081 : Nat.Prime 164431558648180924639081 := by
  apply prime_of_lucas_residues _ 29 [2, 2, 2, 3, 5, 21017, 65197839307933627]
  · decide
  · simp [certP2, certP3, certP5, certP21017, certP65197839307933627]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row287 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (287*q^2) := by
  apply repeatCertificate 287 1 287 482254 240 287 1 [(2,4), (1889,1), (66569,1), (164431558648180924639081,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1889, certP66569, certP164431558648180924639081]
  · decide +kernel
private theorem certP1307 : Nat.Prime 1307 := by norm_num
private theorem certP8543 : Nat.Prime 8543 := by norm_num
private theorem certP941 : Nat.Prime 941 := by norm_num
private theorem certP3671330321 : Nat.Prime 3671330321 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 7, 941, 6967]
  · decide
  · simp [certP2, certP5, certP7, certP941, certP6967]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5165115056201522647 : Nat.Prime 5165115056201522647 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 7, 1307, 8543, 3671330321]
  · decide
  · simp [certP2, certP3, certP7, certP1307, certP8543, certP3671330321]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP92972071011627407647 : Nat.Prime 92972071011627407647 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 5165115056201522647]
  · decide
  · simp [certP2, certP3, certP5165115056201522647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8925318817116231134113 : Nat.Prime 8925318817116231134113 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 92972071011627407647]
  · decide
  · simp [certP2, certP3, certP92972071011627407647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row288 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (288*q^2) := by
  apply repeatCertificate 288 2 144 241127 96 48922361856 7 [(8925318817116231134113,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP8925318817116231134113]
  · decide +kernel
private theorem certP710261 : Nat.Prime 710261 := by norm_num
private theorem certP80191 : Nat.Prime 80191 := by norm_num
private theorem certP802816158301 : Nat.Prime 802816158301 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 5, 13, 17, 151, 80191]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP17, certP151, certP80191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row289 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (289*q^2) := by
  apply repeatCertificate 289 1 289 482254 272 24137569 3 [(2,4), (5,2), (29,1), (53,1), (710261,1), (16633,1), (802816158301,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP29, certP53, certP710261, certP16633, certP802816158301]
  · decide +kernel
private theorem certP465989 : Nat.Prime 465989 := by norm_num
private theorem certP9319781 : Nat.Prime 9319781 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 465989]
  · decide
  · simp [certP2, certP5, certP465989]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP293 : Nat.Prime 293 := by norm_num
private theorem certP9133 : Nat.Prime 9133 := by norm_num
private theorem certP1479547 : Nat.Prime 1479547 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 3, 3, 9133]
  · decide
  · simp [certP2, certP3, certP9133]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13829748959443 : Nat.Prime 13829748959443 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 13, 293, 409, 1479547]
  · decide
  · simp [certP2, certP3, certP13, certP293, certP409, certP1479547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP257780463173973283967 : Nat.Prime 257780463173973283967 := by
  apply prime_of_lucas_residues _ 5 [2, 9319781, 13829748959443]
  · decide
  · simp [certP2, certP9319781, certP13829748959443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP109553603483380558006567397 : Nat.Prime 109553603483380558006567397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 181, 587, 257780463173973283967]
  · decide
  · simp [certP2, certP181, certP587, certP257780463173973283967]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row290 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (290*q^2) := by
  apply repeatCertificate 290 2 145 241127 112 145 1 [(2,4), (41,1), (53,1), (109553603483380558006567397,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP53, certP109553603483380558006567397]
  · decide +kernel
private theorem certP1153 : Nat.Prime 1153 := by norm_num
private theorem certP383 : Nat.Prime 383 := by norm_num
private theorem certP701 : Nat.Prime 701 := by norm_num
private theorem certP16073 : Nat.Prime 16073 := by norm_num
private theorem certP310703562649 : Nat.Prime 310703562649 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 383, 701, 16073]
  · decide
  · simp [certP2, certP3, certP383, certP701, certP16073]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP359 : Nat.Prime 359 := by norm_num
private theorem certP2861 : Nat.Prime 2861 := by norm_num
private theorem certP3499 : Nat.Prime 3499 := by norm_num
private theorem certP3184091 : Nat.Prime 3184091 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 7, 13, 3499]
  · decide
  · simp [certP2, certP5, certP7, certP13, certP3499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP392445201841081 : Nat.Prime 392445201841081 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 3, 5, 359, 2861, 3184091]
  · decide
  · simp [certP2, certP3, certP5, certP359, certP2861, certP3184091]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row291 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (291*q^2) := by
  apply repeatCertificate 291 1 291 482254 192 23571 5 [(2,4), (1153,1), (310703562649,1), (392445201841081,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1153, certP310703562649, certP392445201841081]
  · decide +kernel
private theorem certP2003 : Nat.Prime 2003 := by norm_num
private theorem certP6551 : Nat.Prime 6551 := by norm_num
private theorem certP12619 : Nat.Prime 12619 := by norm_num
private theorem certP24455623 : Nat.Prime 24455623 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 17, 19, 12619]
  · decide
  · simp [certP2, certP3, certP17, certP19, certP12619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP56836309853354573 : Nat.Prime 56836309853354573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 31, 2861, 6551, 24455623]
  · decide
  · simp [certP2, certP31, certP2861, certP6551, certP24455623]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP170446842939251350944964553 : Nat.Prime 170446842939251350944964553 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 23, 79, 103, 2003, 56836309853354573]
  · decide
  · simp [certP2, certP23, certP79, certP103, certP2003, certP56836309853354573]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row292 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (292*q^2) := by
  apply repeatCertificate 292 2 146 241127 144 37376 9 [(137,1), (170446842939251350944964553,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP137, certP170446842939251350944964553]
  · decide +kernel
private theorem certP421 : Nat.Prime 421 := by norm_num
private theorem certP6660221 : Nat.Prime 6660221 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 113, 421]
  · decide
  · simp [certP2, certP5, certP7, certP113, certP421]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2659 : Nat.Prime 2659 := by norm_num
private theorem certP307 : Nat.Prime 307 := by norm_num
private theorem certP36305821 : Nat.Prime 36305821 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 3, 3, 5, 73, 307]
  · decide
  · simp [certP2, certP3, certP5, certP73, certP307]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP99149 : Nat.Prime 99149 := by norm_num
private theorem certP733702601 : Nat.Prime 733702601 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 37, 99149]
  · decide
  · simp [certP2, certP5, certP37, certP99149]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP35273130152966360960623 : Nat.Prime 35273130152966360960623 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 83, 2659, 36305821, 733702601]
  · decide
  · simp [certP2, certP3, certP83, certP2659, certP36305821, certP733702601]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP141092520611865443842493 : Nat.Prime 141092520611865443842493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 35273130152966360960623]
  · decide
  · simp [certP2, certP35273130152966360960623]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row293 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (293*q^2) := by
  apply repeatCertificate 293 1 293 482254 292 293 1 [(2,4), (41,1), (6660221,1), (141092520611865443842493,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP6660221, certP141092520611865443842493]
  · decide +kernel
private theorem certP881 : Nat.Prime 881 := by norm_num
private theorem certP3041 : Nat.Prime 3041 := by norm_num
private theorem certP1601 : Nat.Prime 1601 := by norm_num
private theorem certP727 : Nat.Prime 727 := by norm_num
private theorem certP5481616351 : Nat.Prime 5481616351 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 5, 7, 43, 167, 727]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP43, certP167, certP727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP70208542223609 : Nat.Prime 70208542223609 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 1601, 5481616351]
  · decide
  · simp [certP2, certP1601, certP5481616351]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row294 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (294*q^2) := by
  apply repeatCertificate 294 2 147 241127 84 28588707 5 [(2,4), (5,1), (13,1), (73,1), (881,1), (3041,1), (70208542223609,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP73, certP881, certP3041, certP70208542223609]
  · decide +kernel
private theorem certP4363 : Nat.Prime 4363 := by norm_num
private theorem certP14572421 : Nat.Prime 14572421 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 167, 4363]
  · decide
  · simp [certP2, certP5, certP167, certP4363]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP659 : Nat.Prime 659 := by norm_num
private theorem certP1907462321 : Nat.Prime 1907462321 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 97, 373, 659]
  · decide
  · simp [certP2, certP5, certP97, certP373, certP659]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP38377 : Nat.Prime 38377 := by norm_num
private theorem certP241775101 : Nat.Prime 241775101 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 5, 7, 38377]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP38377]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP588964146037 : Nat.Prime 588964146037 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 29, 241775101]
  · decide
  · simp [certP2, certP3, certP7, certP29, certP241775101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP694977692323661 : Nat.Prime 694977692323661 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 59, 588964146037]
  · decide
  · simp [certP2, certP5, certP59, certP588964146037]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row295 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (295*q^2) := by
  apply repeatCertificate 295 1 295 482254 232 295 1 [(2,4), (14572421,1), (1907462321,1), (694977692323661,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP14572421, certP1907462321, certP694977692323661]
  · decide +kernel
private theorem certP877 : Nat.Prime 877 := by norm_num
private theorem certP25169 : Nat.Prime 25169 := by norm_num
private theorem certP1019 : Nat.Prime 1019 := by norm_num
private theorem certP12973 : Nat.Prime 12973 := by norm_num
private theorem certP563936311 : Nat.Prime 563936311 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 5, 7, 23, 12973]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP23, certP12973]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP145961379630887 : Nat.Prime 145961379630887 := by
  apply prime_of_lucas_residues _ 5 [2, 127, 1019, 563936311]
  · decide
  · simp [certP2, certP127, certP1019, certP563936311]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6422300703759029 : Nat.Prime 6422300703759029 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 145961379630887]
  · decide
  · simp [certP2, certP11, certP145961379630887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row296 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (296*q^2) := by
  apply repeatCertificate 296 2 148 241127 144 606208 7 [(5,1), (29,1), (73,1), (877,1), (25169,1), (6422300703759029,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP29, certP73, certP877, certP25169, certP6422300703759029]
  · decide +kernel
private theorem certP27743 : Nat.Prime 27743 := by norm_num
private theorem certP12650809 : Nat.Prime 12650809 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 19, 27743]
  · decide
  · simp [certP2, certP3, certP19, certP27743]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP770586077809 : Nat.Prime 770586077809 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 3, 3, 3, 47, 12650809]
  · decide
  · simp [certP2, certP3, certP47, certP12650809]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP42239 : Nat.Prime 42239 := by norm_num
private theorem certP724961 : Nat.Prime 724961 := by norm_num
private theorem certP1982811635470609 : Nat.Prime 1982811635470609 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 19, 71, 42239, 724961]
  · decide
  · simp [certP2, certP3, certP19, certP71, certP42239, certP724961]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row297 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (297*q^2) := by
  apply repeatCertificate 297 1 297 482254 180 1948617 4 [(2,4), (770586077809,1), (1982811635470609,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP770586077809, certP1982811635470609]
  · decide +kernel
private theorem certP103567 : Nat.Prime 103567 := by norm_num
private theorem certP467 : Nat.Prime 467 := by norm_num
private theorem certP3267133 : Nat.Prime 3267133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 53, 467]
  · decide
  · simp [certP2, certP3, certP11, certP53, certP467]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP449 : Nat.Prime 449 := by norm_num
private theorem certP1540969 : Nat.Prime 1540969 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 11, 13, 449]
  · decide
  · simp [certP2, certP3, certP11, certP13, certP449]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11471092807554275699 : Nat.Prime 11471092807554275699 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 103567, 3267133, 1540969]
  · decide
  · simp [certP2, certP11, certP103567, certP3267133, certP1540969]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4014882482643996494651 : Nat.Prime 4014882482643996494651 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 5, 7, 11471092807554275699]
  · decide
  · simp [certP2, certP5, certP7, certP11471092807554275699]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP409518013229687642454403 : Nat.Prime 409518013229687642454403 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 17, 4014882482643996494651]
  · decide
  · simp [certP2, certP3, certP17, certP4014882482643996494651]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2129493668794375740762895601 : Nat.Prime 2129493668794375740762895601 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 5, 13, 409518013229687642454403]
  · decide
  · simp [certP2, certP5, certP13, certP409518013229687642454403]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row298 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (298*q^2) := by
  apply repeatCertificate 298 2 149 241127 148 149 1 [(2,4), (193,1), (2129493668794375740762895601,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP193, certP2129493668794375740762895601]
  · decide +kernel
private theorem certP16061 : Nat.Prime 16061 := by norm_num
private theorem certP15401 : Nat.Prime 15401 := by norm_num
private theorem certP24487591 : Nat.Prime 24487591 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 53, 15401]
  · decide
  · simp [certP2, certP3, certP5, certP53, certP15401]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP685652549 : Nat.Prime 685652549 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 24487591]
  · decide
  · simp [certP2, certP7, certP24487591]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12953 : Nat.Prime 12953 := by norm_num
private theorem certP34171 : Nat.Prime 34171 := by norm_num
private theorem certP200162898709639 : Nat.Prime 200162898709639 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 23, 29, 113, 12953, 34171]
  · decide
  · simp [certP2, certP3, certP23, certP29, certP113, certP12953, certP34171]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2001628987096391 : Nat.Prime 2001628987096391 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 200162898709639]
  · decide
  · simp [certP2, certP5, certP200162898709639]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP520423536645061661 : Nat.Prime 520423536645061661 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 13, 2001628987096391]
  · decide
  · simp [certP2, certP5, certP13, certP2001628987096391]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row299 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (299*q^2) := by
  apply repeatCertificate 299 1 299 482254 264 299 1 [(2,4), (5,1), (16061,1), (685652549,1), (520423536645061661,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP16061, certP685652549, certP520423536645061661]
  · decide +kernel
private theorem certP215981 : Nat.Prime 215981 := by norm_num
private theorem certP308117 : Nat.Prime 308117 := by norm_num
private theorem certP59083 : Nat.Prime 59083 := by norm_num
private theorem certP3781313 : Nat.Prime 3781313 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 59083]
  · decide
  · simp [certP2, certP59083]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP272254537 : Nat.Prime 272254537 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3781313]
  · decide
  · simp [certP2, certP3, certP3781313]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP690437505833 : Nat.Prime 690437505833 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 317, 272254537]
  · decide
  · simp [certP2, certP317, certP272254537]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP265128002239873 : Nat.Prime 265128002239873 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 2, 2, 3, 690437505833]
  · decide
  · simp [certP2, certP3, certP690437505833]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row300 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (300*q^2) := by
  apply repeatCertificate 300 2 150 241127 80 24000000 9 [(215981,1), (308117,1), (265128002239873,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP215981, certP308117, certP265128002239873]
  · decide +kernel
private theorem certP1321 : Nat.Prime 1321 := by norm_num
private theorem certP23417 : Nat.Prime 23417 := by norm_num
private theorem certP3917 : Nat.Prime 3917 := by norm_num
private theorem certP457 : Nat.Prime 457 := by norm_num
private theorem certP3541 : Nat.Prime 3541 := by norm_num
private theorem certP7151 : Nat.Prime 7151 := by norm_num
private theorem certP3888196296433 : Nat.Prime 3888196296433 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 7, 457, 3541, 7151]
  · decide
  · simp [certP2, certP3, certP7, certP457, certP3541, certP7151]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30460129786256123 : Nat.Prime 30460129786256123 := by
  apply prime_of_lucas_residues _ 2 [2, 3917, 3888196296433]
  · decide
  · simp [certP2, certP3917, certP3888196296433]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4629939727510930697 : Nat.Prime 4629939727510930697 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 19, 30460129786256123]
  · decide
  · simp [certP2, certP19, certP30460129786256123]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row301 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (301*q^2) := by
  apply repeatCertificate 301 1 301 482254 252 722701 5 [(2,4), (73,1), (1321,1), (23417,1), (4629939727510930697,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP1321, certP23417, certP4629939727510930697]
  · decide +kernel
private theorem certP305717 : Nat.Prime 305717 := by norm_num
private theorem certP507361 : Nat.Prime 507361 := by norm_num
private theorem certP3079 : Nat.Prime 3079 := by norm_num
private theorem certP57651197 : Nat.Prime 57651197 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 31, 151, 3079]
  · decide
  · simp [certP2, certP31, certP151, certP3079]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26689275743969 : Nat.Prime 26689275743969 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 17, 23, 37, 57651197]
  · decide
  · simp [certP2, certP17, certP23, certP37, certP57651197]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row302 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (302*q^2) := by
  apply repeatCertificate 302 2 151 241127 150 151 1 [(2,4), (17,1), (61,1), (101,1), (305717,1), (507361,1), (26689275743969,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP61, certP101, certP305717, certP507361, certP26689275743969]
  · decide +kernel
private theorem certP422537 : Nat.Prime 422537 := by norm_num
private theorem certP388247277377 : Nat.Prime 388247277377 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 7, 7, 293, 422537]
  · decide
  · simp [certP2, certP7, certP293, certP422537]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3643 : Nat.Prime 3643 := by norm_num
private theorem certP10739 : Nat.Prime 10739 := by norm_num
private theorem certP1439027 : Nat.Prime 1439027 := by
  apply prime_of_lucas_residues _ 2 [2, 67, 10739]
  · decide
  · simp [certP2, certP67, certP10739]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37414703 : Nat.Prime 37414703 := by
  apply prime_of_lucas_residues _ 5 [2, 13, 1439027]
  · decide
  · simp [certP2, certP13, certP1439027]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP224488219 : Nat.Prime 224488219 := by
  apply prime_of_lucas_residues _ 17 [2, 3, 37414703]
  · decide
  · simp [certP2, certP3, certP37414703]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2252250342324019 : Nat.Prime 2252250342324019 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 3, 17, 3643, 224488219]
  · decide
  · simp [certP2, certP3, certP17, certP3643, certP224488219]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27027004107888229 : Nat.Prime 27027004107888229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 2252250342324019]
  · decide
  · simp [certP2, certP3, certP2252250342324019]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row303 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (303*q^2) := by
  apply repeatCertificate 303 1 303 482254 200 303 1 [(2,4), (1277,1), (388247277377,1), (27027004107888229,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1277, certP388247277377, certP27027004107888229]
  · decide +kernel
private theorem certP23201 : Nat.Prime 23201 := by norm_num
private theorem certP4083377 : Nat.Prime 4083377 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 11, 23201]
  · decide
  · simp [certP2, certP11, certP23201]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP147001573 : Nat.Prime 147001573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 4083377]
  · decide
  · simp [certP2, certP3, certP4083377]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3528037753 : Nat.Prime 3528037753 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 147001573]
  · decide
  · simp [certP2, certP3, certP147001573]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP349 : Nat.Prime 349 := by norm_num
private theorem certP72073 : Nat.Prime 72073 := by norm_num
private theorem certP5684685803 : Nat.Prime 5684685803 := by
  apply prime_of_lucas_residues _ 2 [2, 113, 349, 72073]
  · decide
  · simp [certP2, certP113, certP349, certP72073]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP250126175333 : Nat.Prime 250126175333 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 5684685803]
  · decide
  · simp [certP2, certP11, certP5684685803]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row304 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (304*q^2) := by
  apply repeatCertificate 304 2 152 241127 144 39845888 7 [(5,1), (41,1), (137,1), (3528037753,1), (250126175333,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP41, certP137, certP3528037753, certP250126175333]
  · decide +kernel
private theorem certP851087 : Nat.Prime 851087 := by norm_num
private theorem certP313 : Nat.Prime 313 := by norm_num
private theorem certP8807 : Nat.Prime 8807 := by norm_num
private theorem certP16539547 : Nat.Prime 16539547 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 313, 8807]
  · decide
  · simp [certP2, certP3, certP313, certP8807]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1925677982262175201 : Nat.Prime 1925677982262175201 := by
  apply prime_of_lucas_residues _ 47 [2, 2, 2, 2, 2, 3, 3, 5, 5, 19, 851087, 16539547]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP851087, certP16539547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP395515000776828164533391 : Nat.Prime 395515000776828164533391 := by
  apply prime_of_lucas_residues _ 19 [2, 5, 19, 23, 47, 1925677982262175201]
  · decide
  · simp [certP2, certP5, certP19, certP23, certP47, certP1925677982262175201]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP544228641068915554397946017 : Nat.Prime 544228641068915554397946017 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 43, 395515000776828164533391]
  · decide
  · simp [certP2, certP43, certP395515000776828164533391]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row305 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (305*q^2) := by
  apply repeatCertificate 305 1 305 482254 240 953125 6 [(2,4), (13,1), (544228641068915554397946017,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP544228641068915554397946017]
  · decide +kernel
private theorem certP5153 : Nat.Prime 5153 := by norm_num
private theorem certP114197 : Nat.Prime 114197 := by norm_num
private theorem certP43851649 : Nat.Prime 43851649 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 2, 2, 3, 114197]
  · decide
  · simp [certP2, certP3, certP114197]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP175406597 : Nat.Prime 175406597 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 43851649]
  · decide
  · simp [certP2, certP43851649]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14387 : Nat.Prime 14387 := by norm_num
private theorem certP12365453857 : Nat.Prime 12365453857 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 7, 1279, 14387]
  · decide
  · simp [certP2, certP3, certP7, certP1279, certP14387]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row306 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (306*q^2) := by
  apply repeatCertificate 306 2 153 241127 96 12393 3 [(2,4), (5,1), (13,1), (3821,1), (5153,1), (175406597,1), (12365453857,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP3821, certP5153, certP175406597, certP12365453857]
  · decide +kernel
private theorem certP83791 : Nat.Prime 83791 := by norm_num
private theorem certP243664229 : Nat.Prime 243664229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 727, 83791]
  · decide
  · simp [certP2, certP727, certP83791]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP91961 : Nat.Prime 91961 := by norm_num
private theorem certP5903 : Nat.Prime 5903 := by norm_num
private theorem certP2195917 : Nat.Prime 2195917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 31, 5903]
  · decide
  · simp [certP2, certP3, certP31, certP5903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8783669 : Nat.Prime 8783669 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2195917]
  · decide
  · simp [certP2, certP2195917]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP527020141 : Nat.Prime 527020141 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 8783669]
  · decide
  · simp [certP2, certP3, certP5, certP8783669]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP201321693863 : Nat.Prime 201321693863 := by
  apply prime_of_lucas_residues _ 5 [2, 191, 527020141]
  · decide
  · simp [certP2, certP191, certP527020141]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP74054977157341373 : Nat.Prime 74054977157341373 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 91961, 201321693863]
  · decide
  · simp [certP2, certP91961, certP201321693863]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row307 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (307*q^2) := by
  apply repeatCertificate 307 1 307 482254 306 307 1 [(2,4), (13,1), (37,1), (53,1), (101,1), (243664229,1), (74054977157341373,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP37, certP53, certP101, certP243664229, certP74054977157341373]
  · decide +kernel
private theorem certP1499 : Nat.Prime 1499 := by norm_num
private theorem certP220057 : Nat.Prime 220057 := by norm_num
private theorem certP1979192659 : Nat.Prime 1979192659 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 1499, 220057]
  · decide
  · simp [certP2, certP3, certP1499, certP220057]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP47441 : Nat.Prime 47441 := by norm_num
private theorem certP478039 : Nat.Prime 478039 := by norm_num
private theorem certP271526153 : Nat.Prime 271526153 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 71, 478039]
  · decide
  · simp [certP2, certP71, certP478039]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1468487833589923 : Nat.Prime 1468487833589923 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 19, 47441, 271526153]
  · decide
  · simp [certP2, certP3, certP19, certP47441, certP271526153]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19182374244475128838636696201 : Nat.Prime 19182374244475128838636696201 := by
  apply prime_of_lucas_residues _ 31 [2, 2, 2, 3, 5, 5, 11, 1979192659, 1468487833589923]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP1979192659, certP1468487833589923]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row308 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (308*q^2) := by
  apply repeatCertificate 308 2 154 241127 120 39424 9 [(19182374244475128838636696201,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP19182374244475128838636696201]
  · decide +kernel
private theorem certP64453 : Nat.Prime 64453 := by norm_num
private theorem certP1163 : Nat.Prime 1163 := by norm_num
private theorem certP57719 : Nat.Prime 57719 := by norm_num
private theorem certP3797 : Nat.Prime 3797 := by norm_num
private theorem certP286777 : Nat.Prime 286777 := by norm_num
private theorem certP119778149591 : Nat.Prime 119778149591 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 11, 3797, 286777]
  · decide
  · simp [certP2, certP5, certP11, certP3797, certP286777]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1034404099867877 : Nat.Prime 1034404099867877 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 127, 119778149591]
  · decide
  · simp [certP2, certP17, certP127, certP119778149591]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP555493182315509226806153 : Nat.Prime 555493182315509226806153 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 1163, 57719, 1034404099867877]
  · decide
  · simp [certP2, certP1163, certP57719, certP1034404099867877]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row309 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (309*q^2) := by
  apply repeatCertificate 309 1 309 482254 204 25029 5 [(2,4), (5,1), (64453,1), (555493182315509226806153,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP64453, certP555493182315509226806153]
  · decide +kernel
private theorem certP761 : Nat.Prime 761 := by norm_num
private theorem certP347 : Nat.Prime 347 := by norm_num
private theorem certP80863 : Nat.Prime 80863 := by norm_num
private theorem certP2749343 : Nat.Prime 2749343 := by
  apply prime_of_lucas_residues _ 5 [2, 17, 80863]
  · decide
  · simp [certP2, certP17, certP80863]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP64627 : Nat.Prime 64627 := by norm_num
private theorem certP1551049 : Nat.Prime 1551049 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 64627]
  · decide
  · simp [certP2, certP3, certP64627]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP34123079 : Nat.Prime 34123079 := by
  apply prime_of_lucas_residues _ 7 [2, 11, 1551049]
  · decide
  · simp [certP2, certP11, certP1551049]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP272984633 : Nat.Prime 272984633 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 34123079]
  · decide
  · simp [certP2, certP34123079]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP67712671331916856181 : Nat.Prime 67712671331916856181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 13, 347, 2749343, 272984633]
  · decide
  · simp [certP2, certP5, certP13, certP347, certP2749343, certP272984633]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row310 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (310*q^2) := by
  apply repeatCertificate 310 2 155 241127 120 484375 6 [(2,4), (13,1), (149,1), (761,1), (67712671331916856181,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP149, certP761, certP67712671331916856181]
  · decide +kernel
private theorem certP1063 : Nat.Prime 1063 := by norm_num
private theorem certP455044789 : Nat.Prime 455044789 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 11, 23, 47, 1063]
  · decide
  · simp [certP2, certP3, certP11, certP23, certP47, certP1063]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16874880955277 : Nat.Prime 16874880955277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 73, 127, 455044789]
  · decide
  · simp [certP2, certP73, certP127, certP455044789]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP42359 : Nat.Prime 42359 := by norm_num
private theorem certP2626259 : Nat.Prime 2626259 := by
  apply prime_of_lucas_residues _ 2 [2, 31, 42359]
  · decide
  · simp [certP2, certP31, certP42359]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP36637 : Nat.Prime 36637 := by norm_num
private theorem certP150358249 : Nat.Prime 150358249 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 3, 19, 36637]
  · decide
  · simp [certP2, certP3, certP19, certP36637]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26851819916913389 : Nat.Prime 26851819916913389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 2626259, 150358249]
  · decide
  · simp [certP2, certP17, certP2626259, certP150358249]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2899996551026646013 : Nat.Prime 2899996551026646013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 26851819916913389]
  · decide
  · simp [certP2, certP3, certP26851819916913389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row311 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (311*q^2) := by
  apply repeatCertificate 311 1 311 482254 310 311 1 [(2,4), (16874880955277,1), (2899996551026646013,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP16874880955277, certP2899996551026646013]
  · decide +kernel
private theorem certP461 : Nat.Prime 461 := by norm_num
private theorem certP40709 : Nat.Prime 40709 := by norm_num
private theorem certP6701 : Nat.Prime 6701 := by norm_num
private theorem certP967 : Nat.Prime 967 := by norm_num
private theorem certP4027 : Nat.Prime 4027 := by norm_num
private theorem certP30493 : Nat.Prime 30493 := by norm_num
private theorem certP474972262949 : Nat.Prime 474972262949 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 967, 4027, 30493]
  · decide
  · simp [certP2, certP967, certP4027, certP30493]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP611095513732079809 : Nat.Prime 611095513732079809 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 2, 2, 3, 6701, 474972262949]
  · decide
  · simp [certP2, certP3, certP6701, certP474972262949]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row312 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (312*q^2) := by
  apply repeatCertificate 312 2 156 241127 96 51757056 7 [(461,1), (40709,1), (611095513732079809,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP461, certP40709, certP611095513732079809]
  · decide +kernel
private theorem certP92753 : Nat.Prime 92753 := by norm_num
private theorem certP144694681 : Nat.Prime 144694681 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 13, 92753]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP92753]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7946641 : Nat.Prime 7946641 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 3, 3, 5, 13, 283]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP283]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP521 : Nat.Prime 521 := by norm_num
private theorem certP19793 : Nat.Prime 19793 := by norm_num
private theorem certP164994449 : Nat.Prime 164994449 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 521, 19793]
  · decide
  · simp [certP2, certP521, certP19793]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP329988899 : Nat.Prime 329988899 := by
  apply prime_of_lucas_residues _ 2 [2, 164994449]
  · decide
  · simp [certP2, certP164994449]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP865381072158140176073 : Nat.Prime 865381072158140176073 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 71, 83, 7946641, 329988899]
  · decide
  · simp [certP2, certP7, certP71, certP83, certP7946641, certP329988899]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row313 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (313*q^2) := by
  apply repeatCertificate 313 1 313 482254 312 313 1 [(2,4), (401,1), (144694681,1), (865381072158140176073,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP401, certP144694681, certP865381072158140176073]
  · decide +kernel
private theorem certP3877 : Nat.Prime 3877 := by norm_num
private theorem certP10657 : Nat.Prime 10657 := by norm_num
private theorem certP16339 : Nat.Prime 16339 := by norm_num
private theorem certP479 : Nat.Prime 479 := by norm_num
private theorem certP14767 : Nat.Prime 14767 := by norm_num
private theorem certP14146787 : Nat.Prime 14146787 := by
  apply prime_of_lucas_residues _ 2 [2, 479, 14767]
  · decide
  · simp [certP2, certP479, certP14767]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP354235546481 : Nat.Prime 354235546481 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 313, 14146787]
  · decide
  · simp [certP2, certP5, certP313, certP14146787]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11575709187906119 : Nat.Prime 11575709187906119 := by
  apply prime_of_lucas_residues _ 7 [2, 16339, 354235546481]
  · decide
  · simp [certP2, certP16339, certP354235546481]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP98162013913443889121 : Nat.Prime 98162013913443889121 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 53, 11575709187906119]
  · decide
  · simp [certP2, certP5, certP53, certP11575709187906119]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row314 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (314*q^2) := by
  apply repeatCertificate 314 2 157 241127 156 157 1 [(2,4), (5,3), (3877,1), (10657,1), (98162013913443889121,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP3877, certP10657, certP98162013913443889121]
  · decide +kernel
private theorem certP1433 : Nat.Prime 1433 := by norm_num
private theorem certP172097 : Nat.Prime 172097 := by norm_num
private theorem certP4474523 : Nat.Prime 4474523 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 172097]
  · decide
  · simp [certP2, certP13, certP172097]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9187 : Nat.Prime 9187 := by norm_num
private theorem certP12393473 : Nat.Prime 12393473 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 7, 13, 19]
  · decide
  · simp [certP2, certP7, certP13, certP19]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24786947 : Nat.Prime 24786947 := by
  apply prime_of_lucas_residues _ 2 [2, 12393473]
  · decide
  · simp [certP2, certP12393473]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP107938181310187 : Nat.Prime 107938181310187 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 79, 9187, 24786947]
  · decide
  · simp [certP2, certP3, certP79, certP9187, certP24786947]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3863774998804814926409 : Nat.Prime 3863774998804814926409 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 4474523, 107938181310187]
  · decide
  · simp [certP2, certP4474523, certP107938181310187]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row315 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (315*q^2) := by
  apply repeatCertificate 315 1 315 482254 144 2066715 5 [(2,4), (193,1), (1433,1), (3863774998804814926409,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP193, certP1433, certP3863774998804814926409]
  · decide +kernel
private theorem certP199267 : Nat.Prime 199267 := by norm_num
private theorem certP5506942813 : Nat.Prime 5506942813 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 7, 7, 47, 199267]
  · decide
  · simp [certP2, certP3, certP7, certP47, certP199267]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP38569 : Nat.Prime 38569 := by norm_num
private theorem certP19705750619 : Nat.Prime 19705750619 := by
  apply prime_of_lucas_residues _ 2 [2, 23, 29, 383, 38569]
  · decide
  · simp [certP2, certP23, certP29, certP383, certP38569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP86468833716173 : Nat.Prime 86468833716173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1097, 19705750619]
  · decide
  · simp [certP2, certP1097, certP19705750619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row316 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (316*q^2) := by
  apply repeatCertificate 316 2 158 241127 156 323584 12 [(5,2), (337,1), (5506942813,1), (86468833716173,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP337, certP5506942813, certP86468833716173]
  · decide +kernel
private theorem certP11057 : Nat.Prime 11057 := by norm_num
private theorem certP5408213 : Nat.Prime 5408213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 71, 137, 139]
  · decide
  · simp [certP2, certP71, certP137, certP139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1531 : Nat.Prime 1531 := by norm_num
private theorem certP12659 : Nat.Prime 12659 := by norm_num
private theorem certP941879 : Nat.Prime 941879 := by norm_num
private theorem certP1883759 : Nat.Prime 1883759 := by
  apply prime_of_lucas_residues _ 11 [2, 941879]
  · decide
  · simp [certP2, certP941879]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP381544082897 : Nat.Prime 381544082897 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 12659, 1883759]
  · decide
  · simp [certP2, certP12659, certP1883759]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP327120634912571921 : Nat.Prime 327120634912571921 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 7, 1531, 381544082897]
  · decide
  · simp [certP2, certP5, certP7, certP1531, certP381544082897]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row317 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (317*q^2) := by
  apply repeatCertificate 317 1 317 482254 316 317 1 [(2,4), (37,1), (73,1), (11057,1), (5408213,1), (327120634912571921,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP73, certP11057, certP5408213, certP327120634912571921]
  · decide +kernel
private theorem certP601 : Nat.Prime 601 := by norm_num
private theorem certP1061 : Nat.Prime 1061 := by norm_num
private theorem certP10499 : Nat.Prime 10499 := by norm_num
private theorem certP1439 : Nat.Prime 1439 := by norm_num
private theorem certP117223 : Nat.Prime 117223 := by norm_num
private theorem certP10121033821 : Nat.Prime 10121033821 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 1439, 117223]
  · decide
  · simp [certP2, certP3, certP5, certP1439, certP117223]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4904782963972929283 : Nat.Prime 4904782963972929283 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 7, 157, 10499, 10121033821]
  · decide
  · simp [certP2, certP3, certP7, certP157, certP10499, certP10121033821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2373012474497526753983929 : Nat.Prime 2373012474497526753983929 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 19, 1061, 4904782963972929283]
  · decide
  · simp [certP2, certP3, certP19, certP1061, certP4904782963972929283]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row318 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (318*q^2) := by
  apply repeatCertificate 318 2 159 241127 104 159 1 [(2,4), (193,1), (601,1), (2373012474497526753983929,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP193, certP601, certP2373012474497526753983929]
  · decide +kernel
private theorem certP63149 : Nat.Prime 63149 := by norm_num
private theorem certP1129 : Nat.Prime 1129 := by norm_num
private theorem certP588191 : Nat.Prime 588191 := by norm_num
private theorem certP308509 : Nat.Prime 308509 := by norm_num
private theorem certP887 : Nat.Prime 887 := by norm_num
private theorem certP1176163 : Nat.Prime 1176163 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 13, 17, 887]
  · decide
  · simp [certP2, certP3, certP13, certP17, certP887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP134082583 : Nat.Prime 134082583 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 19, 1176163]
  · decide
  · simp [certP2, certP3, certP19, certP1176163]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP583942147239134320249 : Nat.Prime 583942147239134320249 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 588191, 308509, 134082583]
  · decide
  · simp [certP2, certP3, certP588191, certP308509, certP134082583]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7911248210795791770733453 : Nat.Prime 7911248210795791770733453 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1129, 583942147239134320249]
  · decide
  · simp [certP2, certP3, certP1129, certP583942147239134320249]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row319 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (319*q^2) := by
  apply repeatCertificate 319 1 319 482254 280 319 1 [(2,4), (73,1), (63149,1), (7911248210795791770733453,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP63149, certP7911248210795791770733453]
  · decide +kernel
private theorem certP7673 : Nat.Prime 7673 := by norm_num
private theorem certP19381 : Nat.Prime 19381 := by norm_num
private theorem certP31526607557 : Nat.Prime 31526607557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 53, 7673, 19381]
  · decide
  · simp [certP2, certP53, certP7673, certP19381]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14323 : Nat.Prime 14323 := by norm_num
private theorem certP1346363 : Nat.Prime 1346363 := by
  apply prime_of_lucas_residues _ 2 [2, 47, 14323]
  · decide
  · simp [certP2, certP47, certP14323]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2692727 : Nat.Prime 2692727 := by
  apply prime_of_lucas_residues _ 5 [2, 1346363]
  · decide
  · simp [certP2, certP1346363]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP388420484297 : Nat.Prime 388420484297 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 19, 73, 2692727]
  · decide
  · simp [certP2, certP13, certP19, certP73, certP2692727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row320 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (320*q^2) := by
  apply repeatCertificate 320 2 160 241127 128 2684354560 6 [(29,1), (31526607557,1), (388420484297,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP29, certP31526607557, certP388420484297]
  · decide +kernel
theorem range257_320 (s : ℕ) (lo : 257 ≤ s) (hi : s ≤ 320) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row257
  · exact row258
  · exact row259
  · exact row260
  · exact row261
  · exact row262
  · exact row263
  · exact row264
  · exact row265
  · exact row266
  · exact row267
  · exact row268
  · exact row269
  · exact row270
  · exact row271
  · exact row272
  · exact row273
  · exact row274
  · exact row275
  · exact row276
  · exact row277
  · exact row278
  · exact row279
  · exact row280
  · exact row281
  · exact row282
  · exact row283
  · exact row284
  · exact row285
  · exact row286
  · exact row287
  · exact row288
  · exact row289
  · exact row290
  · exact row291
  · exact row292
  · exact row293
  · exact row294
  · exact row295
  · exact row296
  · exact row297
  · exact row298
  · exact row299
  · exact row300
  · exact row301
  · exact row302
  · exact row303
  · exact row304
  · exact row305
  · exact row306
  · exact row307
  · exact row308
  · exact row309
  · exact row310
  · exact row311
  · exact row312
  · exact row313
  · exact row314
  · exact row315
  · exact row316
  · exact row317
  · exact row318
  · exact row319
  · exact row320
end TotientCounterexample.RepeatedRange_257_320
#print axioms TotientCounterexample.RepeatedRange_257_320.range257_320
