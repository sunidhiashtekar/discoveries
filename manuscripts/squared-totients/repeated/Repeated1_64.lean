import Repeated
namespace TotientCounterexample.RepeatedRange_1_64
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
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP281 : Nat.Prime 281 := by norm_num
private theorem certP970817 : Nat.Prime 970817 := by norm_num
private theorem certP109849 : Nat.Prime 109849 := by norm_num
private theorem row1 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1*q^2) := by
  apply repeatCertificate 1 1 1 482254 1 1 0 [(2,2), (5,2), (17,1), (53,1), (113,1), (277,1), (281,1), (970817,1), (109849,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP17, certP53, certP113, certP277, certP281, certP970817, certP109849]
  · decide +kernel
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP24407 : Nat.Prime 24407 := by norm_num
private theorem certP33083 : Nat.Prime 33083 := by norm_num
private theorem certP8074567811 : Nat.Prime 8074567811 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 24407, 33083]
  · decide
  · simp [certP2, certP5, certP24407, certP33083]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP48447406867 : Nat.Prime 48447406867 := by
  apply prime_of_lucas_residues _ 13 [2, 3, 8074567811]
  · decide
  · simp [certP2, certP3, certP8074567811]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1356527392277 : Nat.Prime 1356527392277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 48447406867]
  · decide
  · simp [certP2, certP7, certP48447406867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2*q^2) := by
  apply repeatCertificate 2 2 1 241127 1 1 0 [(2,5), (13,1), (269,1), (281,1), (317,1), (1356527392277,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP269, certP281, certP317, certP1356527392277]
  · decide +kernel
private theorem certP2713 : Nat.Prime 2713 := by norm_num
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP53113 : Nat.Prime 53113 := by norm_num
private theorem certP542389957 : Nat.Prime 542389957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 23, 37, 53113]
  · decide
  · simp [certP2, certP3, certP23, certP37, certP53113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP61603 : Nat.Prime 61603 := by norm_num
private theorem certP25010819 : Nat.Prime 25010819 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 29, 61603]
  · decide
  · simp [certP2, certP7, certP29, certP61603]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP89738818573 : Nat.Prime 89738818573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 23, 25010819]
  · decide
  · simp [certP2, certP3, certP13, certP23, certP25010819]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row3 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (3*q^2) := by
  apply repeatCertificate 3 1 3 482254 2 3 1 [(2,4), (2713,1), (542389957,1), (89738818573,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2713, certP542389957, certP89738818573]
  · decide +kernel
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP1423 : Nat.Prime 1423 := by norm_num
private theorem certP645083 : Nat.Prime 645083 := by norm_num
private theorem certP12075953761 : Nat.Prime 12075953761 := by
  apply prime_of_lucas_residues _ 23 [2, 2, 2, 2, 2, 3, 3, 5, 13, 645083]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP645083]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37046475455794601581 : Nat.Prime 37046475455794601581 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 7, 29, 59, 1423, 12075953761]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP29, certP59, certP1423, certP12075953761]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row4 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (4*q^2) := by
  apply repeatCertificate 4 2 2 241127 2 32 5 [(5,1), (73,1), (37046475455794601581,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP73, certP37046475455794601581]
  · decide +kernel
private theorem certP2927 : Nat.Prime 2927 := by norm_num
private theorem certP12659 : Nat.Prime 12659 := by norm_num
private theorem certP500891 : Nat.Prime 500891 := by norm_num
private theorem certP1001783 : Nat.Prime 1001783 := by
  apply prime_of_lucas_residues _ 5 [2, 500891]
  · decide
  · simp [certP2, certP500891]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP941 : Nat.Prime 941 := by norm_num
private theorem certP46965311 : Nat.Prime 46965311 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 7, 23, 31, 941]
  · decide
  · simp [certP2, certP5, certP7, certP23, certP31, certP941]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP563583733 : Nat.Prime 563583733 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 46965311]
  · decide
  · simp [certP2, certP3, certP46965311]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1673571287073394288122161 : Nat.Prime 1673571287073394288122161 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 2927, 12659, 1001783, 563583733]
  · decide
  · simp [certP2, certP5, certP2927, certP12659, certP1001783, certP563583733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row5 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (5*q^2) := by
  apply repeatCertificate 5 1 5 482254 4 5 1 [(2,4), (1673571287073394288122161,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1673571287073394288122161]
  · decide +kernel
private theorem certP4157 : Nat.Prime 4157 := by norm_num
private theorem certP4327 : Nat.Prime 4327 := by norm_num
private theorem certP431696137 : Nat.Prime 431696137 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 4157, 4327]
  · decide
  · simp [certP2, certP3, certP4157, certP4327]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP163 : Nat.Prime 163 := by norm_num
private theorem certP120607 : Nat.Prime 120607 := by norm_num
private theorem certP1140218579 : Nat.Prime 1140218579 := by
  apply prime_of_lucas_residues _ 2 [2, 29, 163, 120607]
  · decide
  · simp [certP2, certP29, certP163, certP120607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP82711455720661 : Nat.Prime 82711455720661 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 13, 31, 1140218579]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP31, certP1140218579]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row6 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (6*q^2) := by
  apply repeatCertificate 6 2 3 241127 2 3 1 [(2,4), (431696137,1), (82711455720661,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP431696137, certP82711455720661]
  · decide +kernel
private theorem certP599117 : Nat.Prime 599117 := by norm_num
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP1447 : Nat.Prime 1447 := by norm_num
private theorem certP67043 : Nat.Prime 67043 := by norm_num
private theorem certP368111 : Nat.Prime 368111 := by norm_num
private theorem certP3284045562657057823 : Nat.Prime 3284045562657057823 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 13, 131, 1447, 67043, 368111]
  · decide
  · simp [certP2, certP3, certP13, certP131, certP1447, certP67043, certP368111]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13136182250628231293 : Nat.Prime 13136182250628231293 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3284045562657057823]
  · decide
  · simp [certP2, certP3284045562657057823]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row7 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (7*q^2) := by
  apply repeatCertificate 7 1 7 482254 6 7 1 [(2,4), (599117,1), (13136182250628231293,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP599117, certP13136182250628231293]
  · decide +kernel
private theorem certP241127 : Nat.Prime 241127 := by norm_num
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP227 : Nat.Prime 227 := by norm_num
private theorem certP1061453 : Nat.Prime 1061453 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 167, 227]
  · decide
  · simp [certP2, certP7, certP167, certP227]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP60343 : Nat.Prime 60343 := by norm_num
private theorem certP2413721 : Nat.Prime 2413721 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 60343]
  · decide
  · simp [certP2, certP5, certP60343]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP292073859213883 : Nat.Prime 292073859213883 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 19, 1061453, 2413721]
  · decide
  · simp [certP2, certP3, certP19, certP1061453, certP2413721]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1752443155283299 : Nat.Prime 1752443155283299 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 292073859213883]
  · decide
  · simp [certP2, certP3, certP292073859213883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13521963542527873215137 : Nat.Prime 13521963542527873215137 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 241127, 1752443155283299]
  · decide
  · simp [certP2, certP241127, certP1752443155283299]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row8 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (8*q^2) := by
  apply repeatCertificate 8 2 4 241127 4 1024 5 [(13521963542527873215137,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13521963542527873215137]
  · decide +kernel
private theorem certP463 : Nat.Prime 463 := by norm_num
private theorem certP9319 : Nat.Prime 9319 := by norm_num
private theorem certP17258789 : Nat.Prime 17258789 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 463, 9319]
  · decide
  · simp [certP2, certP463, certP9319]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP43579 : Nat.Prime 43579 := by norm_num
private theorem certP2789057 : Nat.Prime 2789057 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 43579]
  · decide
  · simp [certP2, certP43579]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP39023 : Nat.Prime 39023 := by norm_num
private theorem certP14828741 : Nat.Prime 14828741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 19, 39023]
  · decide
  · simp [certP2, certP5, certP19, certP39023]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row9 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (9*q^2) := by
  apply repeatCertificate 9 1 9 482254 6 729 3 [(2,4), (5,1), (37,1), (17258789,1), (2789057,1), (14828741,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP37, certP17258789, certP2789057, certP14828741]
  · decide +kernel
private theorem certP22573 : Nat.Prime 22573 := by norm_num
private theorem certP659 : Nat.Prime 659 := by norm_num
private theorem certP100361 : Nat.Prime 100361 := by norm_num
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP1049 : Nat.Prime 1049 := by norm_num
private theorem certP10271809 : Nat.Prime 10271809 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 2, 3, 3, 17, 1049]
  · decide
  · simp [certP2, certP3, certP17, certP1049]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP59473774111 : Nat.Prime 59473774111 := by
  apply prime_of_lucas_residues _ 12 [2, 3, 5, 193, 10271809]
  · decide
  · simp [certP2, certP3, certP5, certP193, certP10271809]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15733881861208531157 : Nat.Prime 15733881861208531157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 659, 100361, 59473774111]
  · decide
  · simp [certP2, certP659, certP100361, certP59473774111]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row10 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (10*q^2) := by
  apply repeatCertificate 10 2 5 241127 4 5 1 [(2,4), (22573,1), (15733881861208531157,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP22573, certP15733881861208531157]
  · decide +kernel
private theorem certP70753 : Nat.Prime 70753 := by norm_num
private theorem certP787 : Nat.Prime 787 := by norm_num
private theorem certP419491 : Nat.Prime 419491 := by norm_num
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP1882211 : Nat.Prime 1882211 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 11, 71, 241]
  · decide
  · simp [certP2, certP5, certP11, certP71, certP241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14913409013063689 : Nat.Prime 14913409013063689 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 787, 419491, 1882211]
  · decide
  · simp [certP2, certP3, certP787, certP419491, certP1882211]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row11 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (11*q^2) := by
  apply repeatCertificate 11 1 11 482254 10 11 1 [(2,4), (13,1), (37,1), (113,1), (70753,1), (14913409013063689,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP37, certP113, certP70753, certP14913409013063689]
  · decide +kernel
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP1997 : Nat.Prime 1997 := by norm_num
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP191 : Nat.Prime 191 := by norm_num
private theorem certP1327 : Nat.Prime 1327 := by norm_num
private theorem certP6589883 : Nat.Prime 6589883 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 191, 1327]
  · decide
  · simp [certP2, certP13, certP191, certP1327]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13179767 : Nat.Prime 13179767 := by
  apply prime_of_lucas_residues _ 5 [2, 6589883]
  · decide
  · simp [certP2, certP6589883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2477796197 : Nat.Prime 2477796197 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 47, 13179767]
  · decide
  · simp [certP2, certP47, certP13179767]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15285150160930714723 : Nat.Prime 15285150160930714723 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 7, 7, 19, 79, 1997, 2477796197]
  · decide
  · simp [certP2, certP3, certP7, certP19, certP79, certP1997, certP2477796197]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4463263846991768699117 : Nat.Prime 4463263846991768699117 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 73, 15285150160930714723]
  · decide
  · simp [certP2, certP73, certP15285150160930714723]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row12 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (12*q^2) := by
  apply repeatCertificate 12 2 6 241127 4 12288 12 [(4463263846991768699117,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP4463263846991768699117]
  · decide +kernel
private theorem certP907 : Nat.Prime 907 := by norm_num
private theorem certP1973 : Nat.Prime 1973 := by norm_num
private theorem certP311 : Nat.Prime 311 := by norm_num
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP171261481 : Nat.Prime 171261481 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 13, 311, 353]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP311, certP353]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP591012410196217 : Nat.Prime 591012410196217 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 53, 2713, 171261481]
  · decide
  · simp [certP2, certP3, certP53, certP2713, certP171261481]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP384802270154654926531 : Nat.Prime 384802270154654926531 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 5, 11, 1973, 591012410196217]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP1973, certP591012410196217]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP117269261434171398170175313 : Nat.Prime 117269261434171398170175313 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 7, 907, 384802270154654926531]
  · decide
  · simp [certP2, certP3, certP7, certP907, certP384802270154654926531]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row13 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (13*q^2) := by
  apply repeatCertificate 13 1 13 482254 12 13 1 [(2,4), (117269261434171398170175313,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP117269261434171398170175313]
  · decide +kernel
private theorem certP2083 : Nat.Prime 2083 := by norm_num
private theorem certP199399 : Nat.Prime 199399 := by norm_num
private theorem certP421 : Nat.Prime 421 := by norm_num
private theorem certP499 : Nat.Prime 499 := by norm_num
private theorem certP215981 : Nat.Prime 215981 := by norm_num
private theorem certP90746144999 : Nat.Prime 90746144999 := by
  apply prime_of_lucas_residues _ 11 [2, 421, 499, 215981]
  · decide
  · simp [certP2, certP421, certP499, certP215981]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP61059809529556659350461 : Nat.Prime 61059809529556659350461 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 5, 2083, 199399, 90746144999]
  · decide
  · simp [certP2, certP3, certP5, certP2083, certP199399, certP90746144999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row14 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (14*q^2) := by
  apply repeatCertificate 14 2 7 241127 6 7 1 [(2,4), (5,2), (61059809529556659350461,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP61059809529556659350461]
  · decide +kernel
private theorem certP6551 : Nat.Prime 6551 := by norm_num
private theorem certP3983009 : Nat.Prime 3983009 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 19, 6551]
  · decide
  · simp [certP2, certP19, certP6551]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP4523 : Nat.Prime 4523 := by norm_num
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP1109 : Nat.Prime 1109 := by norm_num
private theorem certP5004493363 : Nat.Prime 5004493363 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 11, 71, 107, 1109]
  · decide
  · simp [certP2, certP3, certP11, certP71, certP107, certP1109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12272691308728481009 : Nat.Prime 12272691308728481009 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 47, 103, 4523, 5004493363]
  · decide
  · simp [certP2, certP7, certP47, certP103, certP4523, certP5004493363]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row15 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (15*q^2) := by
  apply repeatCertificate 15 1 15 482254 8 15 1 [(2,4), (3983009,1), (12272691308728481009,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP3983009, certP12272691308728481009]
  · decide +kernel
private theorem certP199 : Nat.Prime 199 := by norm_num
private theorem certP379 : Nat.Prime 379 := by norm_num
private theorem certP4603 : Nat.Prime 4603 := by norm_num
private theorem certP59387 : Nat.Prime 59387 := by norm_num
private theorem certP1187741 : Nat.Prime 1187741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 59387]
  · decide
  · simp [certP2, certP5, certP59387]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13521963546248974014377 : Nat.Prime 13521963546248974014377 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 17, 199, 379, 4603, 241127, 1187741]
  · decide
  · simp [certP2, certP17, certP199, certP379, certP4603, certP241127, certP1187741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row16 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (16*q^2) := by
  apply repeatCertificate 16 2 8 241127 8 32768 5 [(13521963546248974014377,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13521963546248974014377]
  · decide +kernel
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP5297 : Nat.Prime 5297 := by norm_num
private theorem certP5593633 : Nat.Prime 5593633 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 11, 5297]
  · decide
  · simp [certP2, certP3, certP11, certP5297]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP76157 : Nat.Prime 76157 := by norm_num
private theorem certP11880493 : Nat.Prime 11880493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 76157]
  · decide
  · simp [certP2, certP3, certP13, certP76157]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4621 : Nat.Prime 4621 := by norm_num
private theorem certP142841 : Nat.Prime 142841 := by norm_num
private theorem certP1320136523 : Nat.Prime 1320136523 := by
  apply prime_of_lucas_residues _ 2 [2, 4621, 142841]
  · decide
  · simp [certP2, certP4621, certP142841]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31683276553 : Nat.Prime 31683276553 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 1320136523]
  · decide
  · simp [certP2, certP3, certP1320136523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row17 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (17*q^2) := by
  apply repeatCertificate 17 1 17 482254 16 17 1 [(2,4), (173,1), (5593633,1), (11880493,1), (31683276553,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP173, certP5593633, certP11880493, certP31683276553]
  · decide +kernel
private theorem certP177917 : Nat.Prime 177917 := by norm_num
private theorem certP156253 : Nat.Prime 156253 := by norm_num
private theorem certP769 : Nat.Prime 769 := by norm_num
private theorem certP443 : Nat.Prime 443 := by norm_num
private theorem certP5353213 : Nat.Prime 5353213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 19, 53, 443]
  · decide
  · simp [certP2, certP3, certP19, certP53, certP443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24699724783 : Nat.Prime 24699724783 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 769, 5353213]
  · decide
  · simp [certP2, certP3, certP769, certP5353213]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15437624386072397 : Nat.Prime 15437624386072397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 156253, 24699724783]
  · decide
  · simp [certP2, certP156253, certP24699724783]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row18 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (18*q^2) := by
  apply repeatCertificate 18 2 9 241127 6 729 3 [(2,4), (13,1), (177917,1), (15437624386072397,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP177917, certP15437624386072397]
  · decide +kernel
private theorem certP665557 : Nat.Prime 665557 := by norm_num
private theorem certP16447 : Nat.Prime 16447 := by norm_num
private theorem certP25889 : Nat.Prime 25889 := by norm_num
private theorem certP30631 : Nat.Prime 30631 := by norm_num
private theorem certP835379 : Nat.Prime 835379 := by norm_num
private theorem certP174327812080973809073 : Nat.Prime 174327812080973809073 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 16447, 25889, 30631, 835379]
  · decide
  · simp [certP2, certP16447, certP25889, certP30631, certP835379]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row19 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (19*q^2) := by
  apply repeatCertificate 19 1 19 482254 18 19 1 [(2,4), (5,1), (665557,1), (174327812080973809073,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP665557, certP174327812080973809073]
  · decide +kernel
private theorem certP4733 : Nat.Prime 4733 := by norm_num
private theorem certP155009 : Nat.Prime 155009 := by norm_num
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP587 : Nat.Prime 587 := by norm_num
private theorem certP641 : Nat.Prime 641 := by norm_num
private theorem certP13453050319 : Nat.Prime 13453050319 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 59, 101, 587, 641]
  · decide
  · simp [certP2, certP3, certP59, certP101, certP587, certP641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53812201277 : Nat.Prime 53812201277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13453050319]
  · decide
  · simp [certP2, certP13453050319]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33365502030985973 : Nat.Prime 33365502030985973 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 155009, 53812201277]
  · decide
  · simp [certP2, certP155009, certP53812201277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row20 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (20*q^2) := by
  apply repeatCertificate 20 2 10 241127 8 2560 9 [(13,1), (173,1), (4733,1), (33365502030985973,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP173, certP4733, certP33365502030985973]
  · decide +kernel
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP22993 : Nat.Prime 22993 := by norm_num
private theorem certP246173 : Nat.Prime 246173 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP1627 : Nat.Prime 1627 := by norm_num
private theorem certP1259299 : Nat.Prime 1259299 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 43, 1627]
  · decide
  · simp [certP2, certP3, certP43, certP1627]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2908205417571419689 : Nat.Prime 2908205417571419689 := by
  apply prime_of_lucas_residues _ 23 [2, 2, 2, 3, 17, 22993, 246173, 1259299]
  · decide
  · simp [certP2, certP3, certP17, certP22993, certP246173, certP1259299]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row21 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (21*q^2) := by
  apply repeatCertificate 21 1 21 482254 12 1701 5 [(2,4), (17,1), (197,1), (277,1), (2908205417571419689,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP197, certP277, certP2908205417571419689]
  · decide +kernel
private theorem certP6317 : Nat.Prime 6317 := by norm_num
private theorem certP66853 : Nat.Prime 66853 := by norm_num
private theorem certP409 : Nat.Prime 409 := by norm_num
private theorem certP719 : Nat.Prime 719 := by norm_num
private theorem certP3528853 : Nat.Prime 3528853 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 409, 719]
  · decide
  · simp [certP2, certP3, certP409, certP719]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP215953 : Nat.Prime 215953 := by norm_num
private theorem certP288513209 : Nat.Prime 288513209 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 167, 215953]
  · decide
  · simp [certP2, certP167, certP215953]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6924317017 : Nat.Prime 6924317017 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 288513209]
  · decide
  · simp [certP2, certP3, certP288513209]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row22 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (22*q^2) := by
  apply repeatCertificate 22 2 11 241127 10 11 1 [(2,4), (6317,1), (66853,1), (3528853,1), (6924317017,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP6317, certP66853, certP3528853, certP6924317017]
  · decide +kernel
private theorem certP9929 : Nat.Prime 9929 := by norm_num
private theorem certP25693 : Nat.Prime 25693 := by norm_num
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP811 : Nat.Prime 811 := by norm_num
private theorem certP6301 : Nat.Prime 6301 := by norm_num
private theorem certP58145629 : Nat.Prime 58145629 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 769, 6301]
  · decide
  · simp [certP2, certP3, certP769, certP6301]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1777046713499 : Nat.Prime 1777046713499 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 37, 59, 58145629]
  · decide
  · simp [certP2, certP7, certP37, certP59, certP58145629]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5032617617189729989 : Nat.Prime 5032617617189729989 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 97, 811, 1777046713499]
  · decide
  · simp [certP2, certP3, certP97, certP811, certP1777046713499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row23 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (23*q^2) := by
  apply repeatCertificate 23 1 23 482254 22 23 1 [(2,4), (9929,1), (25693,1), (5032617617189729989,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP9929, certP25693, certP5032617617189729989]
  · decide +kernel
private theorem certP942257 : Nat.Prime 942257 := by norm_num
private theorem certP593 : Nat.Prime 593 := by norm_num
private theorem certP4457 : Nat.Prime 4457 := by norm_num
private theorem certP292841 : Nat.Prime 292841 := by norm_num
private theorem certP1894700728698769 : Nat.Prime 1894700728698769 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 3, 3, 17, 593, 4457, 292841]
  · decide
  · simp [certP2, certP3, certP17, certP593, certP4457, certP292841]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row24 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (24*q^2) := by
  apply repeatCertificate 24 2 12 241127 8 196608 8 [(5,1), (942257,1), (1894700728698769,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP942257, certP1894700728698769]
  · decide +kernel
private theorem certP1597 : Nat.Prime 1597 := by norm_num
private theorem certP5623 : Nat.Prime 5623 := by norm_num
private theorem certP11273 : Nat.Prime 11273 := by norm_num
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP3057077 : Nat.Prime 3057077 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 17, 61, 67]
  · decide
  · simp [certP2, certP11, certP17, certP61, certP67]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1033292027 : Nat.Prime 1033292027 := by
  apply prime_of_lucas_residues _ 5 [2, 13, 13, 3057077]
  · decide
  · simp [certP2, certP13, certP3057077]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1164830102037101 : Nat.Prime 1164830102037101 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 5, 11273, 1033292027]
  · decide
  · simp [certP2, certP5, certP11273, certP1033292027]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13099679327509237847 : Nat.Prime 13099679327509237847 := by
  apply prime_of_lucas_residues _ 5 [2, 5623, 1164830102037101]
  · decide
  · simp [certP2, certP5623, certP1164830102037101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1673615030882580227332721 : Nat.Prime 1673615030882580227332721 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 1597, 13099679327509237847]
  · decide
  · simp [certP2, certP5, certP1597, certP13099679327509237847]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row25 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (25*q^2) := by
  apply repeatCertificate 25 1 25 482254 20 15625 3 [(2,4), (1673615030882580227332721,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1673615030882580227332721]
  · decide +kernel
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP2693 : Nat.Prime 2693 := by norm_num
private theorem certP27581 : Nat.Prime 27581 := by norm_num
private theorem certP77069 : Nat.Prime 77069 := by norm_num
private theorem certP332989 : Nat.Prime 332989 := by norm_num
private theorem certP55942153 : Nat.Prime 55942153 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 7, 332989]
  · decide
  · simp [certP2, certP3, certP7, certP332989]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row26 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (26*q^2) := by
  apply repeatCertificate 26 2 13 241127 12 13 1 [(2,4), (109,1), (593,1), (2693,1), (27581,1), (77069,1), (55942153,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP109, certP593, certP2693, certP27581, certP77069, certP55942153]
  · decide +kernel
private theorem certP2081 : Nat.Prime 2081 := by norm_num
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP211 : Nat.Prime 211 := by norm_num
private theorem certP25321 : Nat.Prime 25321 := by norm_num
private theorem certP475832233 : Nat.Prime 475832233 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 3, 3, 3, 29, 25321]
  · decide
  · simp [certP2, certP3, certP29, certP25321]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP916898259728089 : Nat.Prime 916898259728089 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 3, 3, 11, 811, 475832233]
  · decide
  · simp [certP2, certP3, certP11, certP811, certP475832233]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP63456694759261583513 : Nat.Prime 63456694759261583513 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 41, 211, 916898259728089]
  · decide
  · simp [certP2, certP41, certP211, certP916898259728089]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row27 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (27*q^2) := by
  apply repeatCertificate 27 1 27 482254 18 177147 4 [(2,4), (2081,1), (63456694759261583513,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2081, certP63456694759261583513]
  · decide +kernel
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP118913 : Nat.Prime 118913 := by norm_num
private theorem certP1303 : Nat.Prime 1303 := by norm_num
private theorem certP405947 : Nat.Prime 405947 := by norm_num
private theorem certP4685429719379 : Nat.Prime 4685429719379 := by
  apply prime_of_lucas_residues _ 2 [2, 43, 103, 1303, 405947]
  · decide
  · simp [certP2, certP43, certP103, certP1303, certP405947]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37483437755033 : Nat.Prime 37483437755033 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 4685429719379]
  · decide
  · simp [certP2, certP4685429719379]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row28 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (28*q^2) := by
  apply repeatCertificate 28 2 14 241127 12 28672 12 [(13,1), (37,1), (89,1), (118913,1), (37483437755033,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP37, certP89, certP118913, certP37483437755033]
  · decide +kernel
private theorem certP127817 : Nat.Prime 127817 := by norm_num
private theorem certP13804237 : Nat.Prime 13804237 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 3, 127817]
  · decide
  · simp [certP2, certP3, certP127817]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8087 : Nat.Prime 8087 := by norm_num
private theorem certP5231 : Nat.Prime 5231 := by norm_num
private theorem certP6761 : Nat.Prime 6761 := by norm_num
private theorem certP9978740080651 : Nat.Prime 9978740080651 := by
  apply prime_of_lucas_residues _ 10 [2, 3, 3, 3, 5, 5, 11, 19, 5231, 6761]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP19, certP5231, certP6761]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1936753704773391289 : Nat.Prime 1936753704773391289 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 8087, 9978740080651]
  · decide
  · simp [certP2, certP3, certP8087, certP9978740080651]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row29 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (29*q^2) := by
  apply repeatCertificate 29 1 29 482254 28 29 1 [(2,4), (5,3), (13804237,1), (1936753704773391289,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13804237, certP1936753704773391289]
  · decide +kernel
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP9281 : Nat.Prime 9281 := by norm_num
private theorem certP1381 : Nat.Prime 1381 := by norm_num
private theorem certP521491 : Nat.Prime 521491 := by norm_num
private theorem certP572597119 : Nat.Prime 572597119 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 61, 521491]
  · decide
  · simp [certP2, certP3, certP61, certP521491]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22141185397493 : Nat.Prime 22141185397493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 1381, 572597119]
  · decide
  · simp [certP2, certP7, certP1381, certP572597119]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row30 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (30*q^2) := by
  apply repeatCertificate 30 2 15 241127 8 15 1 [(2,4), (41,1), (89,1), (101,1), (233,1), (9281,1), (22141185397493,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP89, certP101, certP233, certP9281, certP22141185397493]
  · decide +kernel
private theorem certP653 : Nat.Prime 653 := by norm_num
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP643 : Nat.Prime 643 := by norm_num
private theorem certP2221 : Nat.Prime 2221 := by norm_num
private theorem certP311235055409 : Nat.Prime 311235055409 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 53, 257, 643, 2221]
  · decide
  · simp [certP2, certP53, certP257, certP643, certP2221]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP64937 : Nat.Prime 64937 := by norm_num
private theorem certP566417 : Nat.Prime 566417 := by norm_num
private theorem certP21627475388653 : Nat.Prime 21627475388653 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 7, 7, 64937, 566417]
  · decide
  · simp [certP2, certP3, certP7, certP64937, certP566417]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row31 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (31*q^2) := by
  apply repeatCertificate 31 1 31 482254 30 31 1 [(2,4), (653,1), (311235055409,1), (21627475388653,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP653, certP311235055409, certP21627475388653]
  · decide +kernel
private theorem certP32089 : Nat.Prime 32089 := by norm_num
private theorem certP20771 : Nat.Prime 20771 := by norm_num
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP9931 : Nat.Prime 9931 := by norm_num
private theorem certP8997487 : Nat.Prime 8997487 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 151, 9931]
  · decide
  · simp [certP2, certP3, certP151, certP9931]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP421389372036299969 : Nat.Prime 421389372036299969 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 7, 7, 719, 20771, 8997487]
  · decide
  · simp [certP2, certP7, certP719, certP20771, certP8997487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row32 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (32*q^2) := by
  apply repeatCertificate 32 2 16 241127 16 1048576 5 [(32089,1), (421389372036299969,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP32089, certP421389372036299969]
  · decide +kernel
private theorem certP34549 : Nat.Prime 34549 := by norm_num
private theorem certP165701 : Nat.Prime 165701 := by norm_num
private theorem certP530389 : Nat.Prime 530389 := by norm_num
private theorem certP839 : Nat.Prime 839 := by norm_num
private theorem certP22613 : Nat.Prime 22613 := by norm_num
private theorem certP29984839 : Nat.Prime 29984839 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 13, 17, 22613]
  · decide
  · simp [certP2, certP3, certP13, certP17, certP22613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP503145598421 : Nat.Prime 503145598421 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 839, 29984839]
  · decide
  · simp [certP2, certP5, certP839, certP29984839]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row33 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (33*q^2) := by
  apply repeatCertificate 33 1 33 482254 20 33 1 [(2,4), (34549,1), (165701,1), (530389,1), (503145598421,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP34549, certP165701, certP530389, certP503145598421]
  · decide +kernel
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP2613109 : Nat.Prime 2613109 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 19, 73, 157]
  · decide
  · simp [certP2, certP3, certP19, certP73, certP157]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10661484721 : Nat.Prime 10661484721 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 5, 17, 2613109]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP2613109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP73121 : Nat.Prime 73121 := by norm_num
private theorem certP495181 : Nat.Prime 495181 := by norm_num
private theorem row34 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (34*q^2) := by
  apply repeatCertificate 34 2 17 241127 16 17 1 [(2,4), (5,1), (13,1), (41,1), (61,1), (10661484721,1), (73121,1), (495181,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP41, certP61, certP10661484721, certP73121, certP495181]
  · decide +kernel
private theorem certP547817 : Nat.Prime 547817 := by norm_num
private theorem certP313 : Nat.Prime 313 := by norm_num
private theorem certP13999 : Nat.Prime 13999 := by norm_num
private theorem certP677 : Nat.Prime 677 := by norm_num
private theorem certP751 : Nat.Prime 751 := by norm_num
private theorem certP40741751 : Nat.Prime 40741751 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 5, 5, 7, 31, 751]
  · decide
  · simp [certP2, certP5, certP7, certP31, certP751]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP992957955373 : Nat.Prime 992957955373 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 677, 40741751]
  · decide
  · simp [certP2, certP3, certP677, certP40741751]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5957747732239 : Nat.Prime 5957747732239 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 992957955373]
  · decide
  · simp [certP2, certP3, certP992957955373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4803317384924123723513 : Nat.Prime 4803317384924123723513 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 23, 313, 13999, 5957747732239]
  · decide
  · simp [certP2, certP23, certP313, certP13999, certP5957747732239]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row35 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (35*q^2) := by
  apply repeatCertificate 35 1 35 482254 24 35 1 [(2,4), (547817,1), (4803317384924123723513,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP547817, certP4803317384924123723513]
  · decide +kernel
private theorem certP1301 : Nat.Prime 1301 := by norm_num
private theorem certP662953 : Nat.Prime 662953 := by norm_num
private theorem certP132151 : Nat.Prime 132151 := by norm_num
private theorem certP318483911 : Nat.Prime 318483911 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 241, 132151]
  · decide
  · simp [certP2, certP5, certP241, certP132151]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP636967823 : Nat.Prime 636967823 := by
  apply prime_of_lucas_residues _ 5 [2, 318483911]
  · decide
  · simp [certP2, certP318483911]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5174726594053 : Nat.Prime 5174726594053 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 677, 636967823]
  · decide
  · simp [certP2, certP3, certP677, certP636967823]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row36 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (36*q^2) := by
  apply repeatCertificate 36 2 18 241127 12 2985984 12 [(1301,1), (662953,1), (5174726594053,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP1301, certP662953, certP5174726594053]
  · decide +kernel
private theorem certP5693 : Nat.Prime 5693 := by norm_num
private theorem certP619 : Nat.Prime 619 := by norm_num
private theorem certP4721 : Nat.Prime 4721 := by norm_num
private theorem certP23378393 : Nat.Prime 23378393 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 619, 4721]
  · decide
  · simp [certP2, certP619, certP4721]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP433 : Nat.Prime 433 := by norm_num
private theorem certP67103 : Nat.Prime 67103 := by norm_num
private theorem certP20533519 : Nat.Prime 20533519 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 17, 67103]
  · decide
  · simp [certP2, certP3, certP17, certP67103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13656597084673 : Nat.Prime 13656597084673 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 433, 20533519]
  · decide
  · simp [certP2, certP3, certP433, certP20533519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5244133280514433 : Nat.Prime 5244133280514433 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 13656597084673]
  · decide
  · simp [certP2, certP3, certP13656597084673]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row37 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (37*q^2) := by
  apply repeatCertificate 37 1 37 482254 36 37 1 [(2,4), (13,1), (5693,1), (23378393,1), (5244133280514433,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP5693, certP23378393, certP5244133280514433]
  · decide +kernel
private theorem certP45989 : Nat.Prime 45989 := by norm_num
private theorem certP3679121 : Nat.Prime 3679121 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 45989]
  · decide
  · simp [certP2, certP5, certP45989]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4723 : Nat.Prime 4723 := by norm_num
private theorem certP37097 : Nat.Prime 37097 := by norm_num
private theorem certP63533 : Nat.Prime 63533 := by norm_num
private theorem certP929173719877065457 : Nat.Prime 929173719877065457 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 3, 37, 47, 4723, 37097, 63533]
  · decide
  · simp [certP2, certP3, certP37, certP47, certP4723, certP37097, certP63533]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row38 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (38*q^2) := by
  apply repeatCertificate 38 2 19 241127 18 19 1 [(2,4), (29,1), (3679121,1), (929173719877065457,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP3679121, certP929173719877065457]
  · decide +kernel
private theorem certP1193 : Nat.Prime 1193 := by norm_num
private theorem certP12611 : Nat.Prime 12611 := by norm_num
private theorem certP10088801 : Nat.Prime 10088801 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 5, 12611]
  · decide
  · simp [certP2, certP5, certP12611]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8676368861 : Nat.Prime 8676368861 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 43, 10088801]
  · decide
  · simp [certP2, certP5, certP43, certP10088801]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP569 : Nat.Prime 569 := by norm_num
private theorem certP419 : Nat.Prime 419 := by norm_num
private theorem certP3169 : Nat.Prime 3169 := by norm_num
private theorem certP2655623 : Nat.Prime 2655623 := by
  apply prime_of_lucas_residues _ 5 [2, 419, 3169]
  · decide
  · simp [certP2, certP419, certP3169]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5311247 : Nat.Prime 5311247 := by
  apply prime_of_lucas_residues _ 5 [2, 2655623]
  · decide
  · simp [certP2, certP2655623]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12088398173 : Nat.Prime 12088398173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 569, 5311247]
  · decide
  · simp [certP2, certP569, certP5311247]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row39 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (39*q^2) := by
  apply repeatCertificate 39 1 39 482254 24 3159 5 [(2,4), (5,1), (61,1), (1193,1), (8676368861,1), (12088398173,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP61, certP1193, certP8676368861, certP12088398173]
  · decide +kernel
private theorem certP4483 : Nat.Prime 4483 := by norm_num
private theorem certP3514673 : Nat.Prime 3514673 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 7, 4483]
  · decide
  · simp [certP2, certP7, certP4483]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP971 : Nat.Prime 971 := by norm_num
private theorem certP361549 : Nat.Prime 361549 := by norm_num
private theorem certP112080191 : Nat.Prime 112080191 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 31, 361549]
  · decide
  · simp [certP2, certP5, certP31, certP361549]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4336158429409 : Nat.Prime 4336158429409 := by
  apply prime_of_lucas_residues _ 29 [2, 2, 2, 2, 2, 3, 13, 31, 112080191]
  · decide
  · simp [certP2, certP3, certP13, certP31, certP112080191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP101049836038947337 : Nat.Prime 101049836038947337 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 971, 4336158429409]
  · decide
  · simp [certP2, certP3, certP971, certP4336158429409]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row40 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (40*q^2) := by
  apply repeatCertificate 40 2 20 241127 16 81920 7 [(3514673,1), (101049836038947337,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP3514673, certP101049836038947337]
  · decide +kernel
private theorem certP1019 : Nat.Prime 1019 := by norm_num
private theorem certP57308561 : Nat.Prime 57308561 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 5, 19, 37, 1019]
  · decide
  · simp [certP2, certP5, certP19, certP37, certP1019]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20107 : Nat.Prime 20107 := by norm_num
private theorem certP2171557 : Nat.Prime 2171557 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 3, 20107]
  · decide
  · simp [certP2, certP3, certP20107]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13029343 : Nat.Prime 13029343 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 2171557]
  · decide
  · simp [certP2, certP3, certP2171557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3908802901 : Nat.Prime 3908802901 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 13029343]
  · decide
  · simp [certP2, certP3, certP5, certP13029343]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP539414800339 : Nat.Prime 539414800339 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 23, 3908802901]
  · decide
  · simp [certP2, certP3, certP23, certP3908802901]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9393003004090791762893509 : Nat.Prime 9393003004090791762893509 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 25321, 57308561, 539414800339]
  · decide
  · simp [certP2, certP3, certP25321, certP57308561, certP539414800339]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row41 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (41*q^2) := by
  apply repeatCertificate 41 1 41 482254 40 41 1 [(2,4), (13,1), (113,1), (9393003004090791762893509,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP113, certP9393003004090791762893509]
  · decide +kernel
private theorem certP9833 : Nat.Prime 9833 := by norm_num
private theorem certP4039967 : Nat.Prime 4039967 := by
  apply prime_of_lucas_residues _ 7 [2, 7, 59, 67, 73]
  · decide
  · simp [certP2, certP7, certP59, certP67, certP73]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12782455589 : Nat.Prime 12782455589 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 113, 4039967]
  · decide
  · simp [certP2, certP7, certP113, certP4039967]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP201857956605459023 : Nat.Prime 201857956605459023 := by
  apply prime_of_lucas_residues _ 5 [2, 11, 73, 9833, 12782455589]
  · decide
  · simp [certP2, certP11, certP73, certP9833, certP12782455589]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2422295479265508277 : Nat.Prime 2422295479265508277 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 201857956605459023]
  · decide
  · simp [certP2, certP3, certP201857956605459023]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row42 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (42*q^2) := by
  apply repeatCertificate 42 2 21 241127 12 1701 5 [(2,4), (17,1), (53,1), (409,1), (2422295479265508277,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP53, certP409, certP2422295479265508277]
  · decide +kernel
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP457 : Nat.Prime 457 := by norm_num
private theorem certP2719 : Nat.Prime 2719 := by norm_num
private theorem certP4970333 : Nat.Prime 4970333 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 457, 2719]
  · decide
  · simp [certP2, certP457, certP2719]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26660866213 : Nat.Prime 26660866213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 149, 4970333]
  · decide
  · simp [certP2, certP3, certP149, certP4970333]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1867 : Nat.Prime 1867 := by norm_num
private theorem certP63131 : Nat.Prime 63131 := by norm_num
private theorem certP12844380737 : Nat.Prime 12844380737 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 11, 17, 17, 63131]
  · decide
  · simp [certP2, certP11, certP17, certP63131]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2014358542222237 : Nat.Prime 2014358542222237 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 1867, 12844380737]
  · decide
  · simp [certP2, certP3, certP7, certP1867, certP12844380737]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16755817602950640979620486073 : Nat.Prime 16755817602950640979620486073 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 13, 26660866213, 2014358542222237]
  · decide
  · simp [certP2, certP3, certP13, certP26660866213, certP2014358542222237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row43 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (43*q^2) := by
  apply repeatCertificate 43 1 43 482254 42 43 1 [(2,4), (16755817602950640979620486073,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP16755817602950640979620486073]
  · decide +kernel
private theorem certP637349 : Nat.Prime 637349 := by norm_num
private theorem certP389 : Nat.Prime 389 := by norm_num
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP313009 : Nat.Prime 313009 := by norm_num
private theorem certP8764253 : Nat.Prime 8764253 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 313009]
  · decide
  · simp [certP2, certP7, certP313009]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP35617924193 : Nat.Prime 35617924193 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 127, 8764253]
  · decide
  · simp [certP2, certP127, certP8764253]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP55421490044309 : Nat.Prime 55421490044309 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 389, 35617924193]
  · decide
  · simp [certP2, certP389, certP35617924193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row44 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (44*q^2) := by
  apply repeatCertificate 44 2 22 241127 20 45056 12 [(13,1), (53,2), (637349,1), (55421490044309,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP53, certP637349, certP55421490044309]
  · decide +kernel
private theorem certP35837 : Nat.Prime 35837 := by norm_num
private theorem certP4587137 : Nat.Prime 4587137 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 35837]
  · decide
  · simp [certP2, certP35837]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP449741 : Nat.Prime 449741 := by norm_num
private theorem certP198637 : Nat.Prime 198637 := by norm_num
private theorem certP43700141 : Nat.Prime 43700141 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 11, 198637]
  · decide
  · simp [certP2, certP5, certP11, certP198637]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP349601129 : Nat.Prime 349601129 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 43700141]
  · decide
  · simp [certP2, certP43700141]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4195213549 : Nat.Prime 4195213549 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 349601129]
  · decide
  · simp [certP2, certP3, certP349601129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10656417863512089233 : Nat.Prime 10656417863512089233 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 353, 449741, 4195213549]
  · decide
  · simp [certP2, certP353, certP449741, certP4195213549]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row45 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (45*q^2) := by
  apply repeatCertificate 45 1 45 482254 24 3645 3 [(2,4), (4587137,1), (10656417863512089233,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP4587137, certP10656417863512089233]
  · decide +kernel
private theorem certP8741 : Nat.Prime 8741 := by norm_num
private theorem certP2837 : Nat.Prime 2837 := by norm_num
private theorem certP1123 : Nat.Prime 1123 := by norm_num
private theorem certP42187 : Nat.Prime 42187 := by norm_num
private theorem certP1518733 : Nat.Prime 1518733 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 42187]
  · decide
  · simp [certP2, certP3, certP42187]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP491194701793 : Nat.Prime 491194701793 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 3, 1123, 1518733]
  · decide
  · simp [certP2, certP3, certP1123, certP1518733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP434778043123863193 : Nat.Prime 434778043123863193 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 13, 2837, 491194701793]
  · decide
  · simp [certP2, certP3, certP13, certP2837, certP491194701793]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row46 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (46*q^2) := by
  apply repeatCertificate 46 2 23 241127 22 23 1 [(2,4), (89,1), (641,1), (8741,1), (434778043123863193,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP89, certP641, certP8741, certP434778043123863193]
  · decide +kernel
private theorem certP17183 : Nat.Prime 17183 := by norm_num
private theorem certP1299869 : Nat.Prime 1299869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 71, 199]
  · decide
  · simp [certP2, certP23, certP71, certP199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP293 : Nat.Prime 293 := by norm_num
private theorem certP1091 : Nat.Prime 1091 := by norm_num
private theorem certP3835957 : Nat.Prime 3835957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 293, 1091]
  · decide
  · simp [certP2, certP3, certP293, certP1091]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1396288349 : Nat.Prime 1396288349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 13, 3835957]
  · decide
  · simp [certP2, certP7, certP13, certP3835957]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1736982706157 : Nat.Prime 1736982706157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 311, 1396288349]
  · decide
  · simp [certP2, certP311, certP1396288349]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP45159284409564817488554197 : Nat.Prime 45159284409564817488554197 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 97, 17183, 1299869, 1736982706157]
  · decide
  · simp [certP2, certP3, certP97, certP17183, certP1299869, certP1736982706157]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row47 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (47*q^2) := by
  apply repeatCertificate 47 1 47 482254 46 47 1 [(2,4), (13,1), (41,1), (45159284409564817488554197,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP41, certP45159284409564817488554197]
  · decide +kernel
private theorem certP701 : Nat.Prime 701 := by norm_num
private theorem certP3499 : Nat.Prime 3499 := by norm_num
private theorem certP251 : Nat.Prime 251 := by norm_num
private theorem certP17339081 : Nat.Prime 17339081 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 11, 157, 251]
  · decide
  · simp [certP2, certP5, certP11, certP157, certP251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33082966549 : Nat.Prime 33082966549 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 53, 17339081]
  · decide
  · simp [certP2, certP3, certP53, certP17339081]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP143076022744319437 : Nat.Prime 143076022744319437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 103, 3499, 33082966549]
  · decide
  · simp [certP2, certP3, certP103, certP3499, certP33082966549]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row48 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (48*q^2) := by
  apply repeatCertificate 48 2 24 241127 16 6291456 7 [(89,1), (701,1), (143076022744319437,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP89, certP701, certP143076022744319437]
  · decide +kernel
private theorem certP285221 : Nat.Prime 285221 := by norm_num
private theorem certP367 : Nat.Prime 367 := by norm_num
private theorem certP19009 : Nat.Prime 19009 := by norm_num
private theorem certP321914525633 : Nat.Prime 321914525633 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 7, 103, 367, 19009]
  · decide
  · simp [certP2, certP7, certP103, certP367, certP19009]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP90474721258205917 : Nat.Prime 90474721258205917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 37, 211, 321914525633]
  · decide
  · simp [certP2, certP3, certP37, certP211, certP321914525633]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row49 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (49*q^2) := by
  apply repeatCertificate 49 1 49 482254 42 117649 3 [(2,4), (5,1), (61,1), (285221,1), (90474721258205917,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP61, certP285221, certP90474721258205917]
  · decide +kernel
private theorem certP11801 : Nat.Prime 11801 := by norm_num
private theorem certP116827 : Nat.Prime 116827 := by norm_num
private theorem certP232384501 : Nat.Prime 232384501 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 5, 5, 113, 457]
  · decide
  · simp [certP2, certP3, certP5, certP113, certP457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1791819750489583 : Nat.Prime 1791819750489583 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 11, 116827, 232384501]
  · decide
  · simp [certP2, certP3, certP11, certP116827, certP232384501]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27319682219181619126037 : Nat.Prime 27319682219181619126037 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 19, 11801, 1791819750489583]
  · decide
  · simp [certP2, certP17, certP19, certP11801, certP1791819750489583]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row50 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (50*q^2) := by
  apply repeatCertificate 50 2 25 241127 20 15625 3 [(2,4), (13,1), (27319682219181619126037,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP27319682219181619126037]
  · decide +kernel
private theorem certP1777 : Nat.Prime 1777 := by norm_num
private theorem certP5381 : Nat.Prime 5381 := by norm_num
private theorem certP6653 : Nat.Prime 6653 := by norm_num
private theorem certP45943 : Nat.Prime 45943 := by norm_num
private theorem certP1929607 : Nat.Prime 1929607 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 7, 45943]
  · decide
  · simp [certP2, certP3, certP7, certP45943]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP283 : Nat.Prime 283 := by norm_num
private theorem certP568289 : Nat.Prime 568289 := by norm_num
private theorem certP3859818889 : Nat.Prime 3859818889 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 283, 568289]
  · decide
  · simp [certP2, certP3, certP283, certP568289]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP991022037756717656381 : Nat.Prime 991022037756717656381 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 6653, 1929607, 3859818889]
  · decide
  · simp [certP2, certP5, certP6653, certP1929607, certP3859818889]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row51 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (51*q^2) := by
  apply repeatCertificate 51 1 51 482254 32 51 1 [(2,4), (1777,1), (5381,1), (991022037756717656381,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1777, certP5381, certP991022037756717656381]
  · decide +kernel
private theorem certP493393 : Nat.Prime 493393 := by norm_num
private theorem certP233983 : Nat.Prime 233983 := by norm_num
private theorem certP442227871 : Nat.Prime 442227871 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 3, 3, 5, 7, 233983]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP233983]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5306734453 : Nat.Prime 5306734453 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 3, 442227871]
  · decide
  · simp [certP2, certP3, certP442227871]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP396619 : Nat.Prime 396619 := by norm_num
private theorem certP7905409909 : Nat.Prime 7905409909 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 151, 396619]
  · decide
  · simp [certP2, certP3, certP11, certP151, certP396619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row52 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (52*q^2) := by
  apply repeatCertificate 52 2 26 241127 24 6656 9 [(493393,1), (5306734453,1), (7905409909,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP493393, certP5306734453, certP7905409909]
  · decide +kernel
private theorem certP438721 : Nat.Prime 438721 := by norm_num
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP831893 : Nat.Prime 831893 := by norm_num
private theorem certP4991359 : Nat.Prime 4991359 := by
  apply prime_of_lucas_residues _ 15 [2, 3, 831893]
  · decide
  · simp [certP2, certP3, certP831893]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3314262377 : Nat.Prime 3314262377 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 83, 4991359]
  · decide
  · simp [certP2, certP83, certP4991359]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP474899 : Nat.Prime 474899 := by norm_num
private theorem certP10126746277 : Nat.Prime 10126746277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1777, 474899]
  · decide
  · simp [certP2, certP3, certP1777, certP474899]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26977652081929 : Nat.Prime 26977652081929 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 37, 10126746277]
  · decide
  · simp [certP2, certP3, certP37, certP10126746277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row53 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (53*q^2) := by
  apply repeatCertificate 53 1 53 482254 52 53 1 [(2,4), (438721,1), (3314262377,1), (26977652081929,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP438721, certP3314262377, certP26977652081929]
  · decide +kernel
private theorem certP1127101 : Nat.Prime 1127101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 13, 17, 17]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP17]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP425533 : Nat.Prime 425533 := by norm_num
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP2339 : Nat.Prime 2339 := by norm_num
private theorem certP3396229 : Nat.Prime 3396229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 11, 2339]
  · decide
  · simp [certP2, certP3, certP11, certP2339]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14889067937 : Nat.Prime 14889067937 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 137, 3396229]
  · decide
  · simp [certP2, certP137, certP3396229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row54 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (54*q^2) := by
  apply repeatCertificate 54 2 27 241127 18 177147 4 [(2,4), (5,1), (1127101,1), (425533,1), (14889067937,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP1127101, certP425533, certP14889067937]
  · decide +kernel
private theorem certP541 : Nat.Prime 541 := by norm_num
private theorem certP337 : Nat.Prime 337 := by norm_num
private theorem certP2113 : Nat.Prime 2113 := by norm_num
private theorem certP2213 : Nat.Prime 2213 := by norm_num
private theorem certP34667 : Nat.Prime 34667 := by norm_num
private theorem certP13655816639 : Nat.Prime 13655816639 := by
  apply prime_of_lucas_residues _ 11 [2, 89, 2213, 34667]
  · decide
  · simp [certP2, certP89, certP2213, certP34667]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17485972778273443 : Nat.Prime 17485972778273443 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 101, 2113, 13655816639]
  · decide
  · simp [certP2, certP3, certP101, certP2113, certP13655816639]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP70713273915337803493 : Nat.Prime 70713273915337803493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 337, 17485972778273443]
  · decide
  · simp [certP2, certP3, certP337, certP17485972778273443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row55 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (55*q^2) := by
  apply repeatCertificate 55 1 55 482254 40 171875 6 [(2,4), (157,1), (541,1), (70713273915337803493,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP157, certP541, certP70713273915337803493]
  · decide +kernel
private theorem certP761 : Nat.Prime 761 := by norm_num
private theorem certP3719 : Nat.Prime 3719 := by norm_num
private theorem certP131206321 : Nat.Prime 131206321 := by
  apply prime_of_lucas_residues _ 23 [2, 2, 2, 2, 3, 3, 5, 7, 7, 3719]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP3719]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1301347 : Nat.Prime 1301347 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 3, 3, 3, 29, 277]
  · decide
  · simp [certP2, certP3, certP29, certP277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP270680177 : Nat.Prime 270680177 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 13, 1301347]
  · decide
  · simp [certP2, certP13, certP1301347]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2165441417 : Nat.Prime 2165441417 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 270680177]
  · decide
  · simp [certP2, certP270680177]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row56 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (56*q^2) := by
  apply repeatCertificate 56 2 28 241127 24 458752 8 [(5,1), (353,1), (761,1), (131206321,1), (2165441417,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP353, certP761, certP131206321, certP2165441417]
  · decide +kernel
private theorem certP3019 : Nat.Prime 3019 := by norm_num
private theorem certP15679 : Nat.Prime 15679 := by norm_num
private theorem certP4733490101 : Nat.Prime 4733490101 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 5, 3019, 15679]
  · decide
  · simp [certP2, certP5, certP3019, certP15679]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP599 : Nat.Prime 599 := by norm_num
private theorem certP1427 : Nat.Prime 1427 := by norm_num
private theorem certP2238141049 : Nat.Prime 2238141049 := by
  apply prime_of_lucas_residues _ 31 [2, 2, 2, 3, 11, 13, 457, 1427]
  · decide
  · simp [certP2, certP3, certP11, certP13, certP457, certP1427]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1351371660257809 : Nat.Prime 1351371660257809 := by
  apply prime_of_lucas_residues _ 26 [2, 2, 2, 2, 3, 3, 7, 599, 2238141049]
  · decide
  · simp [certP2, certP3, certP7, certP599, certP2238141049]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row57 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (57*q^2) := by
  apply repeatCertificate 57 1 57 482254 36 4617 5 [(2,4), (29,1), (4733490101,1), (1351371660257809,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP4733490101, certP1351371660257809]
  · decide +kernel
private theorem certP26993 : Nat.Prime 26993 := by norm_num
private theorem certP1459 : Nat.Prime 1459 := by norm_num
private theorem certP338831388108934264501 : Nat.Prime 338831388108934264501 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 5, 11, 41, 61, 653, 1459, 1627, 5297]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP41, certP61, certP653, certP1459, certP1627, certP5297]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row58 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (58*q^2) := by
  apply repeatCertificate 58 2 29 241127 28 29 1 [(2,4), (61,1), (26993,1), (338831388108934264501,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP26993, certP338831388108934264501]
  · decide +kernel
private theorem certP5437 : Nat.Prime 5437 := by norm_num
private theorem certP23677 : Nat.Prime 23677 := by norm_num
private theorem certP97429 : Nat.Prime 97429 := by norm_num
private theorem certP205357 : Nat.Prime 205357 := by norm_num
private theorem certP204931 : Nat.Prime 204931 := by norm_num
private theorem certP966585664949257 : Nat.Prime 966585664949257 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 11, 29, 205357, 204931]
  · decide
  · simp [certP2, certP3, certP11, certP29, certP205357, certP204931]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row59 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (59*q^2) := by
  apply repeatCertificate 59 1 59 482254 58 59 1 [(2,4), (5,1), (5437,1), (23677,1), (97429,1), (966585664949257,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP5437, certP23677, certP97429, certP966585664949257]
  · decide +kernel
private theorem certP1181 : Nat.Prime 1181 := by norm_num
private theorem certP14783 : Nat.Prime 14783 := by norm_num
private theorem certP19513561 : Nat.Prime 19513561 := by
  apply prime_of_lucas_residues _ 26 [2, 2, 2, 3, 5, 11, 14783]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP14783]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3122169761 : Nat.Prime 3122169761 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 19513561]
  · decide
  · simp [certP2, certP5, certP19513561]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15241 : Nat.Prime 15241 := by norm_num
private theorem certP28316985469 : Nat.Prime 28316985469 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 107, 1447, 15241]
  · decide
  · simp [certP2, certP3, certP107, certP1447, certP15241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row60 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (60*q^2) := by
  apply repeatCertificate 60 2 30 241127 16 7680 9 [(13,2), (1181,1), (3122169761,1), (28316985469,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP1181, certP3122169761, certP28316985469]
  · decide +kernel
private theorem certP3797 : Nat.Prime 3797 := by norm_num
private theorem certP12067201 : Nat.Prime 12067201 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 419]
  · decide
  · simp [certP2, certP3, certP5, certP419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP231661 : Nat.Prime 231661 := by norm_num
private theorem certP118717 : Nat.Prime 118717 := by norm_num
private theorem certP12584003 : Nat.Prime 12584003 := by
  apply prime_of_lucas_residues _ 2 [2, 53, 118717]
  · decide
  · simp [certP2, certP53, certP118717]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP34982672627797 : Nat.Prime 34982672627797 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 231661, 12584003]
  · decide
  · simp [certP2, certP3, certP231661, certP12584003]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row61 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (61*q^2) := by
  apply repeatCertificate 61 1 61 482254 60 61 1 [(2,4), (73,1), (593,1), (3797,1), (12067201,1), (34982672627797,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP593, certP3797, certP12067201, certP34982672627797]
  · decide +kernel
private theorem certP764111 : Nat.Prime 764111 := by norm_num
private theorem certP577667917 : Nat.Prime 577667917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 7, 764111]
  · decide
  · simp [certP2, certP3, certP7, certP764111]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP953 : Nat.Prime 953 := by norm_num
private theorem certP2619299 : Nat.Prime 2619299 := by
  apply prime_of_lucas_residues _ 6 [2, 11, 67, 1777]
  · decide
  · simp [certP2, certP11, certP67, certP1777]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP294063460133 : Nat.Prime 294063460133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 17, 127, 2619299]
  · decide
  · simp [certP2, certP13, certP17, certP127, certP2619299]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11209699100269961 : Nat.Prime 11209699100269961 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 953, 294063460133]
  · decide
  · simp [certP2, certP5, certP953, certP294063460133]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row62 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (62*q^2) := by
  apply repeatCertificate 62 2 31 241127 30 31 1 [(2,4), (113,1), (577667917,1), (11209699100269961,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP577667917, certP11209699100269961]
  · decide +kernel
private theorem certP3617 : Nat.Prime 3617 := by norm_num
private theorem certP7517 : Nat.Prime 7517 := by norm_num
private theorem certP22147 : Nat.Prime 22147 := by norm_num
private theorem certP89252411 : Nat.Prime 89252411 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 13, 31, 22147]
  · decide
  · simp [certP2, certP5, certP13, certP31, certP22147]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1550715400862912321 : Nat.Prime 1550715400862912321 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 5, 31, 233, 7517, 89252411]
  · decide
  · simp [certP2, certP5, certP31, certP233, certP7517, certP89252411]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row63 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (63*q^2) := by
  apply repeatCertificate 63 1 63 482254 36 413343 5 [(2,4), (13,1), (37,1), (3617,1), (1550715400862912321,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP37, certP3617, certP1550715400862912321]
  · decide +kernel
private theorem certP98873 : Nat.Prime 98873 := by norm_num
private theorem certP491 : Nat.Prime 491 := by norm_num
private theorem certP99679 : Nat.Prime 99679 := by norm_num
private theorem certP5183309 : Nat.Prime 5183309 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 99679]
  · decide
  · simp [certP2, certP13, certP99679]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10366619 : Nat.Prime 10366619 := by
  apply prime_of_lucas_residues _ 2 [2, 5183309]
  · decide
  · simp [certP2, certP5183309]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP509000992901 : Nat.Prime 509000992901 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 5, 5, 491, 10366619]
  · decide
  · simp [certP2, certP5, certP491, certP10366619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row64 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (64*q^2) := by
  apply repeatCertificate 64 2 32 241127 32 33554432 5 [(5,1), (17,1), (29,1), (109,1), (98873,1), (509000992901,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP17, certP29, certP109, certP98873, certP509000992901]
  · decide +kernel
theorem range1_64 (s : ℕ) (lo : 1 ≤ s) (hi : s ≤ 64) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62
  · exact row63
  · exact row64
end TotientCounterexample.RepeatedRange_1_64
#print axioms TotientCounterexample.RepeatedRange_1_64.range1_64
