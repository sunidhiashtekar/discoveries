import Repeated
namespace TotientCounterexample.RepeatedRange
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
theorem range1_16 (s : ℕ) (lo : 1 ≤ s) (hi : s ≤ 16) :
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
end TotientCounterexample.RepeatedRange
#print axioms TotientCounterexample.RepeatedRange.range1_16
