import Repeated
namespace TotientCounterexample.RepeatedRange_2049_2112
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
private theorem certP1051 : Nat.Prime 1051 := by norm_num
private theorem certP1091 : Nat.Prime 1091 := by norm_num
private theorem certP268091 : Nat.Prime 268091 := by norm_num
private theorem certP4918466117297 : Nat.Prime 4918466117297 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 1051, 1091, 268091]
  · decide
  · simp [certP2, certP1051, certP1091, certP268091]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP191 : Nat.Prime 191 := by norm_num
private theorem certP28411 : Nat.Prime 28411 := by norm_num
private theorem certP32911 : Nat.Prime 32911 := by norm_num
private theorem certP38711 : Nat.Prime 38711 := by norm_num
private theorem certP2548035443 : Nat.Prime 2548035443 := by
  apply prime_of_lucas_residues _ 2 [2, 32911, 38711]
  · decide
  · simp [certP2, certP32911, certP38711]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP55307667517899773 : Nat.Prime 55307667517899773 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 191, 28411, 2548035443]
  · decide
  · simp [certP2, certP191, certP28411, certP2548035443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3429075386109785927 : Nat.Prime 3429075386109785927 := by
  apply prime_of_lucas_residues _ 5 [2, 31, 55307667517899773]
  · decide
  · simp [certP2, certP31, certP55307667517899773]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP68581507722195718541 : Nat.Prime 68581507722195718541 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 3429075386109785927]
  · decide
  · simp [certP2, certP5, certP3429075386109785927]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2049 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2049*q^2) := by
  apply repeatCertificate 2049 1 2049 482254 1364 2049 1 [(2,4), (5,1), (17,1), (4918466117297,1), (68581507722195718541,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP17, certP4918466117297, certP68581507722195718541]
  · decide +kernel
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP64453 : Nat.Prime 64453 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP25423 : Nat.Prime 25423 := by norm_num
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP28109 : Nat.Prime 28109 := by norm_num
private theorem certP1038402679 : Nat.Prime 1038402679 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 47, 131, 28109]
  · decide
  · simp [certP2, certP3, certP47, certP131, certP28109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP229938001494570071 : Nat.Prime 229938001494570071 := by
  apply prime_of_lucas_residues _ 23 [2, 5, 13, 67, 25423, 1038402679]
  · decide
  · simp [certP2, certP5, certP13, certP67, certP25423, certP1038402679]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP237296017542396313273 : Nat.Prime 237296017542396313273 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 43, 229938001494570071]
  · decide
  · simp [certP2, certP3, certP43, certP229938001494570071]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2050 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2050*q^2) := by
  apply repeatCertificate 2050 2 1025 241127 800 400390625 5 [(2,4), (101,1), (64453,1), (237296017542396313273,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP101, certP64453, certP237296017542396313273]
  · decide +kernel
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP1997 : Nat.Prime 1997 := by norm_num
private theorem certP16073 : Nat.Prime 16073 := by norm_num
private theorem certP1382279 : Nat.Prime 1382279 := by
  apply prime_of_lucas_residues _ 13 [2, 43, 16073]
  · decide
  · simp [certP2, certP43, certP16073]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP231874537693 : Nat.Prime 231874537693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 1997, 1382279]
  · decide
  · simp [certP2, certP3, certP7, certP1997, certP1382279]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP281 : Nat.Prime 281 := by norm_num
private theorem certP293 : Nat.Prime 293 := by norm_num
private theorem certP3217 : Nat.Prime 3217 := by norm_num
private theorem certP2741 : Nat.Prime 2741 := by norm_num
private theorem certP394747 : Nat.Prime 394747 := by norm_num
private theorem certP8656012217 : Nat.Prime 8656012217 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2741, 394747]
  · decide
  · simp [certP2, certP2741, certP394747]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6712958065899288569137 : Nat.Prime 6712958065899288569137 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 3, 61, 281, 293, 3217, 8656012217]
  · decide
  · simp [certP2, certP3, certP61, certP281, certP293, certP3217, certP8656012217]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2051 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2051*q^2) := by
  apply repeatCertificate 2051 1 2051 482254 1752 2051 1 [(2,4), (37,1), (231874537693,1), (6712958065899288569137,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP231874537693, certP6712958065899288569137]
  · decide +kernel
private theorem certP1212121 : Nat.Prime 1212121 := by
  apply prime_of_lucas_residues _ 23 [2, 2, 2, 3, 3, 5, 7, 13, 37]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP13, certP37]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19393937 : Nat.Prime 19393937 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 1212121]
  · decide
  · simp [certP2, certP1212121]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1327 : Nat.Prime 1327 := by norm_num
private theorem certP2957 : Nat.Prime 2957 := by norm_num
private theorem certP78478781 : Nat.Prime 78478781 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 1327, 2957]
  · decide
  · simp [certP2, certP5, certP1327, certP2957]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP87833 : Nat.Prime 87833 := by norm_num
private theorem certP35364727789 : Nat.Prime 35364727789 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 29, 89, 87833]
  · decide
  · simp [certP2, certP3, certP13, certP29, certP89, certP87833]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2052 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2052*q^2) := by
  apply repeatCertificate 2052 2 1026 241127 648 139586167296 9 [(19393937,1), (78478781,1), (35364727789,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP19393937, certP78478781, certP35364727789]
  · decide +kernel
private theorem certP3137 : Nat.Prime 3137 := by norm_num
private theorem certP10273 : Nat.Prime 10273 := by norm_num
private theorem certP59797 : Nat.Prime 59797 := by norm_num
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP147347 : Nat.Prime 147347 := by norm_num
private theorem certP1201 : Nat.Prime 1201 := by norm_num
private theorem certP11027 : Nat.Prime 11027 := by norm_num
private theorem certP7469292829 : Nat.Prime 7469292829 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 47, 1201, 11027]
  · decide
  · simp [certP2, certP3, certP47, certP1201, certP11027]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1254658795141115821 : Nat.Prime 1254658795141115821 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 19, 147347, 7469292829]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP147347, certP7469292829]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP48816264401350534363469 : Nat.Prime 48816264401350534363469 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 71, 137, 1254658795141115821]
  · decide
  · simp [certP2, certP71, certP137, certP1254658795141115821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2053 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2053*q^2) := by
  apply repeatCertificate 2053 1 2053 482254 2052 2053 1 [(2,4), (3137,1), (10273,1), (59797,1), (48816264401350534363469,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP3137, certP10273, certP59797, certP48816264401350534363469]
  · decide +kernel
private theorem certP2579 : Nat.Prime 2579 := by norm_num
private theorem certP14593 : Nat.Prime 14593 := by norm_num
private theorem certP631 : Nat.Prime 631 := by norm_num
private theorem certP5189 : Nat.Prime 5189 := by norm_num
private theorem certP38237 : Nat.Prime 38237 := by norm_num
private theorem certP7188557 : Nat.Prime 7188557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 47, 38237]
  · decide
  · simp [certP2, certP47, certP38237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2118347770883671 : Nat.Prime 2118347770883671 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5, 631, 5189, 7188557]
  · decide
  · simp [certP2, certP3, certP5, certP631, certP5189, certP7188557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP76355231080648364930411 : Nat.Prime 76355231080648364930411 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 13, 19, 14593, 2118347770883671]
  · decide
  · simp [certP2, certP5, certP13, certP19, certP14593, certP2118347770883671]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5513763946795779728354839133 : Nat.Prime 5513763946795779728354839133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 2579, 76355231080648364930411]
  · decide
  · simp [certP2, certP7, certP2579, certP76355231080648364930411]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2054 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2054*q^2) := by
  apply repeatCertificate 2054 2 1027 241127 936 29332147 5 [(2,4), (5,1), (5513763946795779728354839133,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP5513763946795779728354839133]
  · decide +kernel
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP80149 : Nat.Prime 80149 := by norm_num
private theorem certP33021389 : Nat.Prime 33021389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 103, 80149]
  · decide
  · simp [certP2, certP103, certP80149]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP593 : Nat.Prime 593 := by norm_num
private theorem certP43117 : Nat.Prime 43117 := by norm_num
private theorem certP1034809 : Nat.Prime 1034809 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 43117]
  · decide
  · simp [certP2, certP3, certP43117]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP881657269 : Nat.Prime 881657269 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 71, 1034809]
  · decide
  · simp [certP2, certP3, certP71, certP1034809]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP463 : Nat.Prime 463 := by norm_num
private theorem certP13967 : Nat.Prime 13967 := by norm_num
private theorem certP68633839 : Nat.Prime 68633839 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 7, 13, 13967]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP13967]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1921747493 : Nat.Prime 1921747493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 68633839]
  · decide
  · simp [certP2, certP7, certP68633839]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3843494987 : Nat.Prime 3843494987 := by
  apply prime_of_lucas_residues _ 2 [2, 1921747493]
  · decide
  · simp [certP2, certP1921747493]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10677229073887 : Nat.Prime 10677229073887 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 463, 3843494987]
  · decide
  · simp [certP2, certP3, certP463, certP3843494987]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP513571450875541488337401269 : Nat.Prime 513571450875541488337401269 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 593, 881657269, 10677229073887]
  · decide
  · simp [certP2, certP23, certP593, certP881657269, certP10677229073887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2055 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2055*q^2) := by
  apply repeatCertificate 2055 1 2055 482254 1088 2055 1 [(2,4), (33021389,1), (513571450875541488337401269,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP33021389, certP513571450875541488337401269]
  · decide +kernel
private theorem certP287501 : Nat.Prime 287501 := by norm_num
private theorem certP401 : Nat.Prime 401 := by norm_num
private theorem certP1571 : Nat.Prime 1571 := by norm_num
private theorem certP798488242501 : Nat.Prime 798488242501 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 5, 5, 13, 13, 401, 1571]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP401, certP1571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP521 : Nat.Prime 521 := by norm_num
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP2969 : Nat.Prime 2969 := by norm_num
private theorem certP5201689 : Nat.Prime 5201689 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 73, 2969]
  · decide
  · simp [certP2, certP3, certP73, certP2969]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP796763510887 : Nat.Prime 796763510887 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 7, 7, 521, 5201689]
  · decide
  · simp [certP2, certP3, certP7, certP521, certP5201689]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3187054043549 : Nat.Prime 3187054043549 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 796763510887]
  · decide
  · simp [certP2, certP796763510887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2056 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2056*q^2) := by
  apply repeatCertificate 2056 2 1028 241127 1024 4210688 7 [(5,1), (287501,1), (798488242501,1), (3187054043549,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP287501, certP798488242501, certP3187054043549]
  · decide +kernel
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP9497 : Nat.Prime 9497 := by norm_num
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP168013 : Nat.Prime 168013 := by norm_num
private theorem certP3391 : Nat.Prime 3391 := by norm_num
private theorem certP10007 : Nat.Prime 10007 := by norm_num
private theorem certP12216145321 : Nat.Prime 12216145321 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 5, 3391, 10007]
  · decide
  · simp [certP2, certP3, certP5, certP3391, certP10007]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP732968719261 : Nat.Prime 732968719261 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 5, 12216145321]
  · decide
  · simp [certP2, certP3, certP5, certP12216145321]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP101696336790925749732973 : Nat.Prime 101696336790925749732973 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 7, 29, 113, 168013, 732968719261]
  · decide
  · simp [certP2, certP3, certP7, certP29, certP113, certP168013, certP732968719261]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2057 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2057*q^2) := by
  apply repeatCertificate 2057 1 2057 482254 1760 30116537 3 [(2,4), (41,1), (101,1), (9497,1), (101696336790925749732973,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP101, certP9497, certP101696336790925749732973]
  · decide +kernel
private theorem certP373 : Nat.Prime 373 := by norm_num
private theorem certP757 : Nat.Prime 757 := by norm_num
private theorem certP5147 : Nat.Prime 5147 := by norm_num
private theorem certP163 : Nat.Prime 163 := by norm_num
private theorem certP937 : Nat.Prime 937 := by norm_num
private theorem certP15273101 : Nat.Prime 15273101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 163, 937]
  · decide
  · simp [certP2, certP5, certP163, certP937]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30546203 : Nat.Prime 30546203 := by
  apply prime_of_lucas_residues _ 2 [2, 15273101]
  · decide
  · simp [certP2, certP15273101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9118835796779 : Nat.Prime 9118835796779 := by
  apply prime_of_lucas_residues _ 6 [2, 29, 5147, 30546203]
  · decide
  · simp [certP2, certP29, certP5147, certP30546203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10121907734424691 : Nat.Prime 10121907734424691 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 37, 9118835796779]
  · decide
  · simp [certP2, certP3, certP5, certP37, certP9118835796779]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3158035213140503593 : Nat.Prime 3158035213140503593 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 13, 10121907734424691]
  · decide
  · simp [certP2, certP3, certP13, certP10121907734424691]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2058 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2058*q^2) := by
  apply repeatCertificate 2058 2 1029 241127 588 480490398549 5 [(2,4), (373,1), (757,1), (3158035213140503593,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP373, certP757, certP3158035213140503593]
  · decide +kernel
private theorem certP632881 : Nat.Prime 632881 := by norm_num
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP563 : Nat.Prime 563 := by norm_num
private theorem certP743 : Nat.Prime 743 := by norm_num
private theorem certP35660750222021 : Nat.Prime 35660750222021 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 11, 197, 281, 563, 743]
  · decide
  · simp [certP2, certP5, certP7, certP11, certP197, certP281, certP563, certP743]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP983 : Nat.Prime 983 := by norm_num
private theorem certP1229369 : Nat.Prime 1229369 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 29, 757]
  · decide
  · simp [certP2, certP7, certP29, certP757]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP140148067 : Nat.Prime 140148067 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 19, 1229369]
  · decide
  · simp [certP2, certP3, certP19, certP1229369]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3612212717355421 : Nat.Prime 3612212717355421 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 19, 23, 983, 140148067]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP23, certP983, certP140148067]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2059 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2059*q^2) := by
  apply repeatCertificate 2059 1 2059 482254 1960 2059 1 [(2,4), (632881,1), (35660750222021,1), (3612212717355421,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP632881, certP35660750222021, certP3612212717355421]
  · decide +kernel
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP331 : Nat.Prime 331 := by norm_num
private theorem certP569 : Nat.Prime 569 := by norm_num
private theorem certP766163053 : Nat.Prime 766163053 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 113, 331, 569]
  · decide
  · simp [certP2, certP3, certP113, certP331, certP569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP3109 : Nat.Prime 3109 := by norm_num
private theorem certP44449 : Nat.Prime 44449 := by norm_num
private theorem certP3023 : Nat.Prime 3023 := by norm_num
private theorem certP15798199 : Nat.Prime 15798199 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 13, 67, 3023]
  · decide
  · simp [certP2, certP3, certP13, certP67, certP3023]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP161992236781278017801 : Nat.Prime 161992236781278017801 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 7, 53, 3109, 44449, 15798199]
  · decide
  · simp [certP2, certP5, certP7, certP53, certP3109, certP44449, certP15798199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2060 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2060*q^2) := by
  apply repeatCertificate 2060 2 1030 241127 816 263680 9 [(317,1), (766163053,1), (161992236781278017801,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP317, certP766163053, certP161992236781278017801]
  · decide +kernel
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP37507 : Nat.Prime 37507 := by norm_num
private theorem certP49284199 : Nat.Prime 49284199 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 73, 37507]
  · decide
  · simp [certP2, certP3, certP73, certP37507]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2621 : Nat.Prime 2621 := by norm_num
private theorem certP1625021 : Nat.Prime 1625021 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 31, 2621]
  · decide
  · simp [certP2, certP5, certP31, certP2621]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP1483 : Nat.Prime 1483 := by norm_num
private theorem certP705495727 : Nat.Prime 705495727 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 13, 19, 107, 1483]
  · decide
  · simp [certP2, certP3, certP13, certP19, certP107, certP1483]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8588249560545500782612217 : Nat.Prime 8588249560545500782612217 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 19, 49284199, 1625021, 705495727]
  · decide
  · simp [certP2, certP19, certP49284199, certP1625021, certP705495727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2061 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2061*q^2) := by
  apply repeatCertificate 2061 1 2061 482254 1368 13522221 5 [(2,4), (37,1), (89,1), (157,1), (8588249560545500782612217,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP89, certP157, certP8588249560545500782612217]
  · decide +kernel
private theorem certP881 : Nat.Prime 881 := by norm_num
private theorem certP84787 : Nat.Prime 84787 := by norm_num
private theorem certP859 : Nat.Prime 859 := by norm_num
private theorem certP2237 : Nat.Prime 2237 := by norm_num
private theorem certP887771347 : Nat.Prime 887771347 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 11, 859, 2237]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP859, certP2237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP547 : Nat.Prime 547 := by norm_num
private theorem certP48073 : Nat.Prime 48073 := by norm_num
private theorem certP162193302409 : Nat.Prime 162193302409 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 257, 547, 48073]
  · decide
  · simp [certP2, certP3, certP257, certP547, certP48073]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23031448942079 : Nat.Prime 23031448942079 := by
  apply prime_of_lucas_residues _ 7 [2, 71, 162193302409]
  · decide
  · simp [certP2, certP71, certP162193302409]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP40893320901342397620827 : Nat.Prime 40893320901342397620827 := by
  apply prime_of_lucas_residues _ 2 [2, 887771347, 23031448942079]
  · decide
  · simp [certP2, certP887771347, certP23031448942079]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP83213327982290828809849412377 : Nat.Prime 83213327982290828809849412377 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 84787, 40893320901342397620827]
  · decide
  · simp [certP2, certP3, certP84787, certP40893320901342397620827]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2062 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2062*q^2) := by
  apply repeatCertificate 2062 2 1031 241127 1030 1031 1 [(2,4), (13,1), (881,1), (83213327982290828809849412377,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP881, certP83213327982290828809849412377]
  · decide +kernel
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP2767 : Nat.Prime 2767 := by norm_num
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP7513171 : Nat.Prime 7513171 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 7, 7, 19, 269]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP19, certP269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3005268401 : Nat.Prime 3005268401 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 5, 7513171]
  · decide
  · simp [certP2, certP5, certP7513171]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3371 : Nat.Prime 3371 := by norm_num
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP1642057 : Nat.Prime 1642057 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 13, 19, 277]
  · decide
  · simp [certP2, certP3, certP13, certP19, certP277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP38194081614301 : Nat.Prime 38194081614301 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 23, 3371, 1642057]
  · decide
  · simp [certP2, certP3, certP5, certP23, certP3371, certP1642057]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP643757842323838090043663575431637 : Nat.Prime 643757842323838090043663575431637 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 13, 61, 71, 2767, 3005268401, 38194081614301]
  · decide
  · simp [certP2, certP3, certP13, certP61, certP71, certP2767, certP3005268401, certP38194081614301]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2063 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2063*q^2) := by
  apply repeatCertificate 2063 1 2063 482254 2062 2063 1 [(2,4), (149,1), (643757842323838090043663575431637,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP149, certP643757842323838090043663575431637]
  · decide +kernel
private theorem certP4397 : Nat.Prime 4397 := by norm_num
private theorem certP10613 : Nat.Prime 10613 := by norm_num
private theorem certP1789 : Nat.Prime 1789 := by norm_num
private theorem certP220687 : Nat.Prime 220687 := by norm_num
private theorem certP7944733 : Nat.Prime 7944733 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 220687]
  · decide
  · simp [certP2, certP3, certP220687]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6651743593717 : Nat.Prime 6651743593717 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 13, 1789, 7944733]
  · decide
  · simp [certP2, certP3, certP13, certP1789, certP7944733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2064 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2064*q^2) := by
  apply repeatCertificate 2064 2 1032 241127 672 5478285312 7 [(5,2), (157,1), (1201,1), (4397,1), (10613,1), (6651743593717,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP157, certP1201, certP4397, certP10613, certP6651743593717]
  · decide +kernel
private theorem certP25873 : Nat.Prime 25873 := by norm_num
private theorem certP1429 : Nat.Prime 1429 := by norm_num
private theorem certP53593217 : Nat.Prime 53593217 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 293, 1429]
  · decide
  · simp [certP2, certP293, certP1429]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2081 : Nat.Prime 2081 := by norm_num
private theorem certP719 : Nat.Prime 719 := by norm_num
private theorem certP358697 : Nat.Prime 358697 := by norm_num
private theorem certP24391397 : Nat.Prime 24391397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 358697]
  · decide
  · simp [certP2, certP17, certP358697]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP146348383 : Nat.Prime 146348383 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 24391397]
  · decide
  · simp [certP2, certP3, certP24391397]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP432472643119471 : Nat.Prime 432472643119471 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 137, 719, 146348383]
  · decide
  · simp [certP2, certP3, certP5, certP137, certP719, certP146348383]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16199560265969144719 : Nat.Prime 16199560265969144719 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 2081, 432472643119471]
  · decide
  · simp [certP2, certP3, certP2081, certP432472643119471]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP69454923891092967058381681841 : Nat.Prime 69454923891092967058381681841 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 53593217, 16199560265969144719]
  · decide
  · simp [certP2, certP5, certP53593217, certP16199560265969144719]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2065 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2065*q^2) := by
  apply repeatCertificate 2065 1 2065 482254 1392 2065 1 [(2,4), (17,1), (25873,1), (69454923891092967058381681841,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP25873, certP69454923891092967058381681841]
  · decide +kernel
private theorem certP2213 : Nat.Prime 2213 := by norm_num
private theorem certP1186169 : Nat.Prime 1186169 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 67, 2213]
  · decide
  · simp [certP2, certP67, certP2213]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP599 : Nat.Prime 599 := by norm_num
private theorem certP138493 : Nat.Prime 138493 := by norm_num
private theorem certP1969074638953 : Nat.Prime 1969074638953 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 23, 43, 599, 138493]
  · decide
  · simp [certP2, certP3, certP23, certP43, certP599, certP138493]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2339 : Nat.Prime 2339 := by norm_num
private theorem certP1303 : Nat.Prime 1303 := by norm_num
private theorem certP1721 : Nat.Prime 1721 := by norm_num
private theorem certP4484927 : Nat.Prime 4484927 := by
  apply prime_of_lucas_residues _ 5 [2, 1303, 1721]
  · decide
  · simp [certP2, certP1303, certP1721]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP734317097711 : Nat.Prime 734317097711 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 7, 2339, 4484927]
  · decide
  · simp [certP2, certP5, certP7, certP2339, certP4484927]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP411217574718161 : Nat.Prime 411217574718161 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 7, 734317097711]
  · decide
  · simp [certP2, certP5, certP7, certP734317097711]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2066 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2066*q^2) := by
  apply repeatCertificate 2066 2 1033 241127 1032 1033 1 [(2,4), (1186169,1), (1969074638953,1), (411217574718161,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1186169, certP1969074638953, certP411217574718161]
  · decide +kernel
private theorem certP32213 : Nat.Prime 32213 := by norm_num
private theorem certP73553 : Nat.Prime 73553 := by norm_num
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP162359 : Nat.Prime 162359 := by norm_num
private theorem certP15439 : Nat.Prime 15439 := by norm_num
private theorem certP3242191 : Nat.Prime 3242191 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 5, 7, 15439]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP15439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP265859663 : Nat.Prime 265859663 := by
  apply prime_of_lucas_residues _ 5 [2, 41, 3242191]
  · decide
  · simp [certP2, certP41, certP3242191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP327361153245728929 : Nat.Prime 327361153245728929 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 79, 162359, 265859663]
  · decide
  · simp [certP2, certP3, certP79, certP162359, certP265859663]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2067 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2067*q^2) := by
  apply repeatCertificate 2067 1 2067 482254 1248 62164473111 6 [(2,4), (32213,1), (73553,1), (327361153245728929,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP32213, certP73553, certP327361153245728929]
  · decide +kernel
private theorem certP2777 : Nat.Prime 2777 := by norm_num
private theorem certP7993 : Nat.Prime 7993 := by norm_num
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP839 : Nat.Prime 839 := by norm_num
private theorem certP5000413153 : Nat.Prime 5000413153 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 3, 7, 7, 7, 181, 839]
  · decide
  · simp [certP2, certP3, certP7, certP181, certP839]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7963 : Nat.Prime 7963 := by norm_num
private theorem certP45427 : Nat.Prime 45427 := by norm_num
private theorem certP3997577 : Nat.Prime 3997577 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 45427]
  · decide
  · simp [certP2, certP11, certP45427]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2928608919893 : Nat.Prime 2928608919893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 7963, 3997577]
  · decide
  · simp [certP2, certP23, certP7963, certP3997577]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2068 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2068*q^2) := by
  apply repeatCertificate 2068 2 1034 241127 920 264704 9 [(149,1), (2777,1), (7993,1), (5000413153,1), (2928608919893,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP149, certP2777, certP7993, certP5000413153, certP2928608919893]
  · decide +kernel
private theorem certP93941 : Nat.Prime 93941 := by norm_num
private theorem certP223 : Nat.Prime 223 := by norm_num
private theorem certP6393857 : Nat.Prime 6393857 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 223]
  · decide
  · simp [certP2, certP7, certP223]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14415487690489 : Nat.Prime 14415487690489 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 93941, 6393857]
  · decide
  · simp [certP2, certP3, certP93941, certP6393857]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP659 : Nat.Prime 659 := by norm_num
private theorem certP439567 : Nat.Prime 439567 := by norm_num
private theorem certP1758269 : Nat.Prime 1758269 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 439567]
  · decide
  · simp [certP2, certP439567]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1418715929513542321 : Nat.Prime 1418715929513542321 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 3, 5, 17, 167, 599, 659, 1758269]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP167, certP599, certP659, certP1758269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2069 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2069*q^2) := by
  apply repeatCertificate 2069 1 2069 482254 2068 2069 1 [(2,4), (5,1), (13,1), (73,1), (14415487690489,1), (1418715929513542321,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP73, certP14415487690489, certP1418715929513542321]
  · decide +kernel
private theorem certP209353 : Nat.Prime 209353 := by norm_num
private theorem certP132749 : Nat.Prime 132749 := by norm_num
private theorem certP16447 : Nat.Prime 16447 := by norm_num
private theorem certP24419 : Nat.Prime 24419 := by norm_num
private theorem certP1465141 : Nat.Prime 1465141 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 24419]
  · decide
  · simp [certP2, certP3, certP5, certP24419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP96388696109 : Nat.Prime 96388696109 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 16447, 1465141]
  · decide
  · simp [certP2, certP16447, certP1465141]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4836700141474436299 : Nat.Prime 4836700141474436299 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 7, 132749, 96388696109]
  · decide
  · simp [certP2, certP3, certP7, certP132749, certP96388696109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP371864853677120560412317 : Nat.Prime 371864853677120560412317 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 43, 149, 4836700141474436299]
  · decide
  · simp [certP2, certP3, certP43, certP149, certP4836700141474436299]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2070 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2070*q^2) := by
  apply repeatCertificate 2070 2 1035 241127 528 83835 3 [(2,4), (61,1), (209353,1), (371864853677120560412317,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP209353, certP371864853677120560412317]
  · decide +kernel
private theorem certP108541 : Nat.Prime 108541 := by norm_num
private theorem certP6449 : Nat.Prime 6449 := by norm_num
private theorem certP1087 : Nat.Prime 1087 := by norm_num
private theorem certP17107 : Nat.Prime 17107 := by norm_num
private theorem certP223143709 : Nat.Prime 223143709 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1087, 17107]
  · decide
  · simp [certP2, certP3, certP1087, certP17107]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28781075586821 : Nat.Prime 28781075586821 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 6449, 223143709]
  · decide
  · simp [certP2, certP5, certP6449, certP223143709]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8519198373699017 : Nat.Prime 8519198373699017 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 37, 28781075586821]
  · decide
  · simp [certP2, certP37, certP28781075586821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29101581644555842073 : Nat.Prime 29101581644555842073 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 61, 8519198373699017]
  · decide
  · simp [certP2, certP7, certP61, certP8519198373699017]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1074122848802182023196132537 : Nat.Prime 1074122848802182023196132537 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 2, 3, 3, 3, 3, 7, 79, 103, 29101581644555842073]
  · decide
  · simp [certP2, certP3, certP7, certP79, certP103, certP29101581644555842073]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2071 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2071*q^2) := by
  apply repeatCertificate 2071 1 2071 482254 1944 2071 1 [(2,4), (5,1), (137,1), (108541,1), (1074122848802182023196132537,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP137, certP108541, certP1074122848802182023196132537]
  · decide +kernel
private theorem certP33191 : Nat.Prime 33191 := by norm_num
private theorem certP29179 : Nat.Prime 29179 := by norm_num
private theorem certP7703257 : Nat.Prime 7703257 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 11, 29179]
  · decide
  · simp [certP2, certP3, certP11, certP29179]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14928912067 : Nat.Prime 14928912067 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 17, 19, 7703257]
  · decide
  · simp [certP2, certP3, certP17, certP19, certP7703257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1162455950895459763 : Nat.Prime 1162455950895459763 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 17, 23, 33191, 14928912067]
  · decide
  · simp [certP2, certP3, certP17, certP23, certP33191, certP14928912067]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP83696828464473102937 : Nat.Prime 83696828464473102937 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 1162455950895459763]
  · decide
  · simp [certP2, certP3, certP1162455950895459763]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3110843720367536289962417 : Nat.Prime 3110843720367536289962417 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 23, 101, 83696828464473102937]
  · decide
  · simp [certP2, certP23, certP101, certP83696828464473102937]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2072 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2072*q^2) := by
  apply repeatCertificate 2072 2 1036 241127 864 4243456 7 [(13,1), (17,1), (29,1), (137,1), (3110843720367536289962417,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP17, certP29, certP137, certP3110843720367536289962417]
  · decide +kernel
private theorem certP3517 : Nat.Prime 3517 := by norm_num
private theorem certP409 : Nat.Prime 409 := by norm_num
private theorem certP187367 : Nat.Prime 187367 := by norm_num
private theorem certP1124203 : Nat.Prime 1124203 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 187367]
  · decide
  · simp [certP2, certP3, certP187367]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP625326676721 : Nat.Prime 625326676721 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 17, 409, 1124203]
  · decide
  · simp [certP2, certP5, certP17, certP409, certP1124203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1667 : Nat.Prime 1667 := by norm_num
private theorem certP4813 : Nat.Prime 4813 := by norm_num
private theorem certP675485299 : Nat.Prime 675485299 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 23, 113, 4813]
  · decide
  · simp [certP2, certP3, certP23, certP113, certP4813]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2701941197 : Nat.Prime 2701941197 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 675485299]
  · decide
  · simp [certP2, certP675485299]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16211647183 : Nat.Prime 16211647183 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 2701941197]
  · decide
  · simp [certP2, certP3, certP2701941197]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP162116471831 : Nat.Prime 162116471831 := by
  apply prime_of_lucas_residues _ 13 [2, 5, 16211647183]
  · decide
  · simp [certP2, certP5, certP16211647183]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP42158712732595213 : Nat.Prime 42158712732595213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 1667, 162116471831]
  · decide
  · simp [certP2, certP3, certP13, certP1667, certP162116471831]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP168634850930380853 : Nat.Prime 168634850930380853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 42158712732595213]
  · decide
  · simp [certP2, certP42158712732595213]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2073 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2073*q^2) := by
  apply repeatCertificate 2073 1 2073 482254 1380 167913 5 [(2,4), (3517,1), (625326676721,1), (168634850930380853,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP3517, certP625326676721, certP168634850930380853]
  · decide +kernel
private theorem certP20177 : Nat.Prime 20177 := by norm_num
private theorem certP447409 : Nat.Prime 447409 := by norm_num
private theorem certP5231 : Nat.Prime 5231 := by norm_num
private theorem certP209189 : Nat.Prime 209189 := by norm_num
private theorem certP42569 : Nat.Prime 42569 := by norm_num
private theorem certP522066217 : Nat.Prime 522066217 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 7, 73, 42569]
  · decide
  · simp [certP2, certP3, certP7, certP73, certP42569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP50673676578758033 : Nat.Prime 50673676578758033 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 29, 209189, 522066217]
  · decide
  · simp [certP2, certP29, certP209189, certP522066217]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP93306048768586111259297 : Nat.Prime 93306048768586111259297 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 11, 5231, 50673676578758033]
  · decide
  · simp [certP2, certP11, certP5231, certP50673676578758033]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2074 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2074*q^2) := by
  apply repeatCertificate 2074 2 1037 241127 960 1037 1 [(2,4), (20177,1), (447409,1), (93306048768586111259297,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP20177, certP447409, certP93306048768586111259297]
  · decide +kernel
private theorem certP809 : Nat.Prime 809 := by norm_num
private theorem certP3378103 : Nat.Prime 3378103 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 7, 13, 23, 269]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP23, certP269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1278990333037 : Nat.Prime 1278990333037 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 13, 809, 3378103]
  · decide
  · simp [certP2, certP3, certP13, certP809, certP3378103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2113 : Nat.Prime 2113 := by norm_num
private theorem certP32143 : Nat.Prime 32143 := by norm_num
private theorem certP1464011 : Nat.Prime 1464011 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 281, 521]
  · decide
  · simp [certP2, certP5, certP281, certP521]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2766980791 : Nat.Prime 2766980791 := by
  apply prime_of_lucas_residues _ 15 [2, 3, 3, 3, 5, 7, 1464011]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP1464011]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP751712965252335077 : Nat.Prime 751712965252335077 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2113, 32143, 2766980791]
  · decide
  · simp [certP2, certP2113, certP32143, certP2766980791]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP76914689262105187909931763107921 : Nat.Prime 76914689262105187909931763107921 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 1278990333037, 751712965252335077]
  · decide
  · simp [certP2, certP5, certP1278990333037, certP751712965252335077]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2075 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2075*q^2) := by
  apply repeatCertificate 2075 1 2075 482254 1640 1296875 3 [(2,4), (76914689262105187909931763107921,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP76914689262105187909931763107921]
  · decide +kernel
private theorem certP6803 : Nat.Prime 6803 := by norm_num
private theorem certP17569 : Nat.Prime 17569 := by norm_num
private theorem certP189127 : Nat.Prime 189127 := by norm_num
private theorem certP64007 : Nat.Prime 64007 := by norm_num
private theorem certP3456379 : Nat.Prime 3456379 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 64007]
  · decide
  · simp [certP2, certP3, certP64007]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP265891 : Nat.Prime 265891 := by norm_num
private theorem certP100506799 : Nat.Prime 100506799 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 3, 7, 265891]
  · decide
  · simp [certP2, certP3, certP7, certP265891]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3473895894208211 : Nat.Prime 3473895894208211 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 3456379, 100506799]
  · decide
  · simp [certP2, certP5, certP3456379, certP100506799]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP314107161452691718838412427517 : Nat.Prime 314107161452691718838412427517 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 6803, 17569, 189127, 3473895894208211]
  · decide
  · simp [certP2, certP6803, certP17569, certP189127, certP3473895894208211]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2076 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2076*q^2) := by
  apply repeatCertificate 2076 2 1038 241127 688 265728 9 [(101,1), (314107161452691718838412427517,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP101, certP314107161452691718838412427517]
  · decide +kernel
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP246509 : Nat.Prime 246509 := by norm_num
private theorem certP797 : Nat.Prime 797 := by norm_num
private theorem certP26497 : Nat.Prime 26497 := by norm_num
private theorem certP422362181 : Nat.Prime 422362181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 797, 26497]
  · decide
  · simp [certP2, certP5, certP797, certP26497]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP268693 : Nat.Prime 268693 := by norm_num
private theorem certP468600593 : Nat.Prime 468600593 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 109, 268693]
  · decide
  · simp [certP2, certP109, certP268693]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22861 : Nat.Prime 22861 := by norm_num
private theorem certP17918634689 : Nat.Prime 17918634689 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 37, 331, 22861]
  · decide
  · simp [certP2, certP37, certP331, certP22861]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2077 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2077*q^2) := by
  apply repeatCertificate 2077 1 2077 482254 1980 2077 1 [(2,4), (97,1), (246509,1), (422362181,1), (468600593,1), (17918634689,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP97, certP246509, certP422362181, certP468600593, certP17918634689]
  · decide +kernel
private theorem certP421 : Nat.Prime 421 := by norm_num
private theorem certP769 : Nat.Prime 769 := by norm_num
private theorem certP1601 : Nat.Prime 1601 := by norm_num
private theorem certP20897 : Nat.Prime 20897 := by norm_num
private theorem certP429307969 : Nat.Prime 429307969 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 2, 2, 3, 107, 20897]
  · decide
  · simp [certP2, certP3, certP107, certP20897]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4293079691 : Nat.Prime 4293079691 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 429307969]
  · decide
  · simp [certP2, certP5, certP429307969]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP200881 : Nat.Prime 200881 := by norm_num
private theorem certP89393 : Nat.Prime 89393 := by norm_num
private theorem certP4745686007144046541511525351 : Nat.Prime 4745686007144046541511525351 := by
  apply prime_of_lucas_residues _ 13 [2, 5, 5, 769, 1601, 4293079691, 200881, 89393]
  · decide
  · simp [certP2, certP5, certP769, certP1601, certP4293079691, certP200881, certP89393]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP982983434031760648236365269003333 : Nat.Prime 982983434031760648236365269003333 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 41, 421, 4745686007144046541511525351]
  · decide
  · simp [certP2, certP3, certP41, certP421, certP4745686007144046541511525351]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2078 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2078*q^2) := by
  apply repeatCertificate 2078 2 1039 241127 1038 1039 1 [(2,4), (982983434031760648236365269003333,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP982983434031760648236365269003333]
  · decide +kernel
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP40253 : Nat.Prime 40253 := by norm_num
private theorem certP695269 : Nat.Prime 695269 := by norm_num
private theorem certP1531 : Nat.Prime 1531 := by norm_num
private theorem certP844897 : Nat.Prime 844897 := by norm_num
private theorem certP623533987 : Nat.Prime 623533987 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 41, 844897]
  · decide
  · simp [certP2, certP3, certP41, certP844897]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4925893555940521 : Nat.Prime 4925893555940521 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 43, 1531, 623533987]
  · decide
  · simp [certP2, certP3, certP5, certP43, certP1531, certP623533987]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2079 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2079*q^2) := by
  apply repeatCertificate 2079 1 2079 482254 1080 1104865839 5 [(2,4), (233,1), (40253,1), (695269,1), (4925893555940521,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP233, certP40253, certP695269, certP4925893555940521]
  · decide +kernel
private theorem certP329668153 : Nat.Prime 329668153 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 11, 47, 163, 163]
  · decide
  · simp [certP2, certP3, certP11, certP47, certP163]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1318672613 : Nat.Prime 1318672613 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 329668153]
  · decide
  · simp [certP2, certP329668153]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8039 : Nat.Prime 8039 := by norm_num
private theorem certP238581443 : Nat.Prime 238581443 := by
  apply prime_of_lucas_residues _ 5 [2, 11, 19, 71, 8039]
  · decide
  · simp [certP2, certP11, certP19, certP71, certP8039]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2187791832311 : Nat.Prime 2187791832311 := by
  apply prime_of_lucas_residues _ 13 [2, 5, 7, 131, 238581443]
  · decide
  · simp [certP2, certP5, certP7, certP131, certP238581443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1973327121794105271871813 : Nat.Prime 1973327121794105271871813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 19, 1318672613, 2187791832311]
  · decide
  · simp [certP2, certP3, certP19, certP1318672613, certP2187791832311]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8998371675381120039735467281 : Nat.Prime 8998371675381120039735467281 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 5, 19, 1973327121794105271871813]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP1973327121794105271871813]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2080 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2080*q^2) := by
  apply repeatCertificate 2080 2 1040 241127 768 1090519040 6 [(8998371675381120039735467281,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP8998371675381120039735467281]
  · decide +kernel
private theorem certP8831 : Nat.Prime 8831 := by norm_num
private theorem certP12611 : Nat.Prime 12611 := by norm_num
private theorem certP1657 : Nat.Prime 1657 := by norm_num
private theorem certP3457 : Nat.Prime 3457 := by norm_num
private theorem certP77743 : Nat.Prime 77743 := by norm_num
private theorem certP79248479399193679 : Nat.Prime 79248479399193679 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 7, 19, 223, 1657, 3457, 77743]
  · decide
  · simp [certP2, certP3, certP7, certP19, certP223, certP1657, certP3457, certP77743]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP585869219089672235242956065099 : Nat.Prime 585869219089672235242956065099 := by
  apply prime_of_lucas_residues _ 2 [2, 8831, 12611, 33191, 79248479399193679]
  · decide
  · simp [certP2, certP8831, certP12611, certP33191, certP79248479399193679]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP99316550020081237318385912155582481 : Nat.Prime 99316550020081237318385912155582481 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 13, 163, 585869219089672235242956065099]
  · decide
  · simp [certP2, certP5, certP13, certP163, certP585869219089672235242956065099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2081 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2081*q^2) := by
  apply repeatCertificate 2081 1 2081 482254 2080 2081 1 [(2,4), (99316550020081237318385912155582481,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP99316550020081237318385912155582481]
  · decide +kernel
private theorem certP773 : Nat.Prime 773 := by norm_num
private theorem certP25717 : Nat.Prime 25717 := by norm_num
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP7253 : Nat.Prime 7253 := by norm_num
private theorem certP32856091 : Nat.Prime 32856091 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 151, 7253]
  · decide
  · simp [certP2, certP3, certP5, certP151, certP7253]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6793 : Nat.Prime 6793 := by norm_num
private theorem certP21517 : Nat.Prime 21517 := by norm_num
private theorem certP3227551 : Nat.Prime 3227551 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 5, 5, 21517]
  · decide
  · simp [certP2, certP3, certP5, certP21517]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10743129432071 : Nat.Prime 10743129432071 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 7, 7, 6793, 3227551]
  · decide
  · simp [certP2, certP5, certP7, certP6793, certP3227551]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1289175531848521 : Nat.Prime 1289175531848521 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 3, 5, 10743129432071]
  · decide
  · simp [certP2, certP3, certP5, certP10743129432071]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP39214867547278857261258600733 : Nat.Prime 39214867547278857261258600733 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 25717, 32856091, 1289175531848521]
  · decide
  · simp [certP2, certP3, certP25717, certP32856091, certP1289175531848521]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2082 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2082*q^2) := by
  apply repeatCertificate 2082 2 1041 241127 692 1041 1 [(2,4), (17,1), (773,1), (39214867547278857261258600733,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP773, certP39214867547278857261258600733]
  · decide +kernel
private theorem certP829 : Nat.Prime 829 := by norm_num
private theorem certP383 : Nat.Prime 383 := by norm_num
private theorem certP487831 : Nat.Prime 487831 := by norm_num
private theorem certP193181077 : Nat.Prime 193181077 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 11, 487831]
  · decide
  · simp [certP2, certP3, certP11, certP487831]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP423461 : Nat.Prime 423461 := by norm_num
private theorem certP479 : Nat.Prime 479 := by norm_num
private theorem certP1033 : Nat.Prime 1033 := by norm_num
private theorem certP27709193 : Nat.Prime 27709193 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 479, 1033]
  · decide
  · simp [certP2, certP7, certP479, certP1033]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP55418387 : Nat.Prime 55418387 := by
  apply prime_of_lucas_residues _ 2 [2, 27709193]
  · decide
  · simp [certP2, certP27709193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP332510323 : Nat.Prime 332510323 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 55418387]
  · decide
  · simp [certP2, certP3, certP55418387]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28161030777580601 : Nat.Prime 28161030777580601 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 423461, 332510323]
  · decide
  · simp [certP2, certP5, certP423461, certP332510323]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3250397703823191990044538261961 : Nat.Prime 3250397703823191990044538261961 := by
  apply prime_of_lucas_residues _ 22 [2, 2, 2, 3, 5, 13, 383, 193181077, 28161030777580601]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP383, certP193181077, certP28161030777580601]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2083 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2083*q^2) := by
  apply repeatCertificate 2083 1 2083 482254 2082 2083 1 [(2,4), (37,1), (829,1), (3250397703823191990044538261961,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP829, certP3250397703823191990044538261961]
  · decide +kernel
private theorem certP449 : Nat.Prime 449 := by norm_num
private theorem certP3169 : Nat.Prime 3169 := by norm_num
private theorem certP35053 : Nat.Prime 35053 := by norm_num
private theorem certP165779 : Nat.Prime 165779 := by norm_num
private theorem certP7211 : Nat.Prime 7211 := by norm_num
private theorem certP551295373 : Nat.Prime 551295373 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 23, 277, 7211]
  · decide
  · simp [certP2, certP3, certP23, certP277, certP7211]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP82694305951 : Nat.Prime 82694305951 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 5, 551295373]
  · decide
  · simp [certP2, certP3, certP5, certP551295373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3473160849943 : Nat.Prime 3473160849943 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 7, 82694305951]
  · decide
  · simp [certP2, certP3, certP7, certP82694305951]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP43594666186361653497544561 : Nat.Prime 43594666186361653497544561 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 3, 3, 5, 35053, 165779, 3473160849943]
  · decide
  · simp [certP2, certP3, certP5, certP35053, certP165779, certP3473160849943]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2084 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2084*q^2) := by
  apply repeatCertificate 2084 2 1042 241127 1040 266752 9 [(449,1), (3169,1), (43594666186361653497544561,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP449, certP3169, certP43594666186361653497544561]
  · decide +kernel
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP72559 : Nat.Prime 72559 := by norm_num
private theorem certP78363721 : Nat.Prime 78363721 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 3, 3, 5, 72559]
  · decide
  · simp [certP2, certP3, certP5, certP72559]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP404197 : Nat.Prime 404197 := by norm_num
private theorem certP6563 : Nat.Prime 6563 := by norm_num
private theorem certP453372041 : Nat.Prime 453372041 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 5, 11, 157, 6563]
  · decide
  · simp [certP2, certP5, certP11, certP157, certP6563]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11787673067 : Nat.Prime 11787673067 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 453372041]
  · decide
  · simp [certP2, certP13, certP453372041]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3925982682705651977 : Nat.Prime 3925982682705651977 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 103, 404197, 11787673067]
  · decide
  · simp [certP2, certP103, certP404197, certP11787673067]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2085 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2085*q^2) := by
  apply repeatCertificate 2085 1 2085 482254 1104 168885 5 [(2,4), (41,1), (73,1), (241,1), (78363721,1), (3925982682705651977,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP73, certP241, certP78363721, certP3925982682705651977]
  · decide +kernel
private theorem certP367561 : Nat.Prime 367561 := by norm_num
private theorem certP1277 : Nat.Prime 1277 := by norm_num
private theorem certP81307 : Nat.Prime 81307 := by norm_num
private theorem certP308579903909 : Nat.Prime 308579903909 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 743, 1277, 81307]
  · decide
  · simp [certP2, certP743, certP1277, certP81307]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2381 : Nat.Prime 2381 := by norm_num
private theorem certP2393 : Nat.Prime 2393 := by norm_num
private theorem certP1675133503 : Nat.Prime 1675133503 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 7, 2381, 2393]
  · decide
  · simp [certP2, certP3, certP7, certP2381, certP2393]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP504215184403001 : Nat.Prime 504215184403001 := by
  apply prime_of_lucas_residues _ 12 [2, 2, 2, 5, 5, 5, 7, 43, 1675133503]
  · decide
  · simp [certP2, certP5, certP7, certP43, certP1675133503]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2086 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2086*q^2) := by
  apply repeatCertificate 2086 2 1043 241127 888 1043 1 [(2,4), (13,1), (367561,1), (308579903909,1), (504215184403001,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP367561, certP308579903909, certP504215184403001]
  · decide +kernel
private theorem certP389 : Nat.Prime 389 := by norm_num
private theorem certP647 : Nat.Prime 647 := by norm_num
private theorem certP3998461 : Nat.Prime 3998461 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 103, 647]
  · decide
  · simp [certP2, certP3, certP5, certP103, certP647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP953 : Nat.Prime 953 := by norm_num
private theorem certP26399071 : Nat.Prime 26399071 := by
  apply prime_of_lucas_residues _ 15 [2, 3, 3, 5, 521, 563]
  · decide
  · simp [certP2, certP3, certP5, certP521, certP563]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3181 : Nat.Prime 3181 := by norm_num
private theorem certP516611 : Nat.Prime 516611 := by norm_num
private theorem certP9725283699539 : Nat.Prime 9725283699539 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 269, 3181, 516611]
  · decide
  · simp [certP2, certP11, certP269, certP3181, certP516611]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP64593341339985984250654249 : Nat.Prime 64593341339985984250654249 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 11, 953, 26399071, 9725283699539]
  · decide
  · simp [certP2, certP3, certP11, certP953, certP26399071, certP9725283699539]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2087 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2087*q^2) := by
  apply repeatCertificate 2087 1 2087 482254 2086 2087 1 [(2,4), (389,1), (3998461,1), (64593341339985984250654249,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP389, certP3998461, certP64593341339985984250654249]
  · decide +kernel
private theorem certP397 : Nat.Prime 397 := by norm_num
private theorem certP1913 : Nat.Prime 1913 := by norm_num
private theorem certP1209017 : Nat.Prime 1209017 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 79, 1913]
  · decide
  · simp [certP2, certP79, certP1913]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1733 : Nat.Prime 1733 := by norm_num
private theorem certP3395501561 : Nat.Prime 3395501561 := by
  apply prime_of_lucas_residues _ 12 [2, 2, 2, 5, 11, 61, 73, 1733]
  · decide
  · simp [certP2, certP5, certP11, certP61, certP73, certP1733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13513 : Nat.Prime 13513 := by norm_num
private theorem certP618354881 : Nat.Prime 618354881 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 2, 2, 5, 11, 13, 13513]
  · decide
  · simp [certP2, certP5, certP11, certP13, certP13513]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1236709763 : Nat.Prime 1236709763 := by
  apply prime_of_lucas_residues _ 2 [2, 618354881]
  · decide
  · simp [certP2, certP618354881]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14840517157 : Nat.Prime 14840517157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1236709763]
  · decide
  · simp [certP2, certP3, certP1236709763]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2088 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2088*q^2) := by
  apply repeatCertificate 2088 2 1044 241127 672 346374144 7 [(397,1), (1209017,1), (3395501561,1), (14840517157,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP397, certP1209017, certP3395501561, certP14840517157]
  · decide +kernel
private theorem certP17443 : Nat.Prime 17443 := by norm_num
private theorem certP3767689 : Nat.Prime 3767689 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 3, 17443]
  · decide
  · simp [certP2, certP3, certP17443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1027863884132509 : Nat.Prime 1027863884132509 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 97, 223, 1051, 3767689]
  · decide
  · simp [certP2, certP3, certP97, certP223, certP1051, certP3767689]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP39511 : Nat.Prime 39511 := by norm_num
private theorem certP2142967 : Nat.Prime 2142967 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 7, 37, 197]
  · decide
  · simp [certP2, certP3, certP7, certP37, certP197]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP137149889 : Nat.Prime 137149889 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2142967]
  · decide
  · simp [certP2, certP2142967]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP75865009699907 : Nat.Prime 75865009699907 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 39511, 137149889]
  · decide
  · simp [certP2, certP7, certP39511, certP137149889]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1154361987593784913 : Nat.Prime 1154361987593784913 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 317, 75865009699907]
  · decide
  · simp [certP2, certP3, certP317, certP75865009699907]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2089 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2089*q^2) := by
  apply repeatCertificate 2089 1 2089 482254 2088 2089 1 [(2,4), (5,1), (17,1), (1027863884132509,1), (1154361987593784913,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP17, certP1027863884132509, certP1154361987593784913]
  · decide +kernel
private theorem certP19841 : Nat.Prime 19841 := by norm_num
private theorem certP190759 : Nat.Prime 190759 := by norm_num
private theorem certP220732412284081 : Nat.Prime 220732412284081 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 5, 19841, 190759]
  · decide
  · simp [certP2, certP3, certP5, certP19841, certP190759]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3323 : Nat.Prime 3323 := by norm_num
private theorem certP777191 : Nat.Prime 777191 := by norm_num
private theorem certP8625903014621 : Nat.Prime 8625903014621 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 167, 3323, 777191]
  · decide
  · simp [certP2, certP5, certP167, certP3323, certP777191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP793583077345133 : Nat.Prime 793583077345133 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 23, 8625903014621]
  · decide
  · simp [certP2, certP23, certP8625903014621]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2090 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2090*q^2) := by
  apply repeatCertificate 2090 2 1045 241127 720 3265625 6 [(2,4), (220732412284081,1), (793583077345133,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP220732412284081, certP793583077345133]
  · decide +kernel
private theorem certP22717 : Nat.Prime 22717 := by norm_num
private theorem certP1637 : Nat.Prime 1637 := by norm_num
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP7193 : Nat.Prime 7193 := by norm_num
private theorem certP10071710531 : Nat.Prime 10071710531 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 7, 83, 241, 7193]
  · decide
  · simp [certP2, certP5, certP7, certP83, certP241, certP7193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP114997 : Nat.Prime 114997 := by norm_num
private theorem certP33119137 : Nat.Prime 33119137 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 3, 114997]
  · decide
  · simp [certP2, certP3, certP114997]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26429071327 : Nat.Prime 26429071327 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 19, 33119137]
  · decide
  · simp [certP2, certP3, certP7, certP19, certP33119137]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP85493445639299390398884877801 : Nat.Prime 85493445639299390398884877801 := by
  apply prime_of_lucas_residues _ 39 [2, 2, 2, 3, 3, 5, 5, 109, 1637, 10071710531, 26429071327]
  · decide
  · simp [certP2, certP3, certP5, certP109, certP1637, certP10071710531, certP26429071327]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2091 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2091*q^2) := by
  apply repeatCertificate 2091 1 2091 482254 1280 2091 1 [(2,4), (13,1), (22717,1), (85493445639299390398884877801,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP22717, certP85493445639299390398884877801]
  · decide +kernel
private theorem certP69821 : Nat.Prime 69821 := by norm_num
private theorem certP11251 : Nat.Prime 11251 := by norm_num
private theorem certP1080097 : Nat.Prime 1080097 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 11251]
  · decide
  · simp [certP2, certP3, certP11251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP419 : Nat.Prime 419 := by norm_num
private theorem certP3571 : Nat.Prime 3571 := by norm_num
private theorem certP1671517 : Nat.Prime 1671517 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 3, 3, 7, 11, 67]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP67]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP358139232421 : Nat.Prime 358139232421 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 3571, 1671517]
  · decide
  · simp [certP2, certP3, certP5, certP3571, certP1671517]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP104405981034329448241 : Nat.Prime 104405981034329448241 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 2, 3, 5, 13, 223, 419, 358139232421]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP223, certP419, certP358139232421]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2092 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2092*q^2) := by
  apply repeatCertificate 2092 2 1046 241127 1044 2142208 12 [(69821,1), (1080097,1), (104405981034329448241,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP69821, certP1080097, certP104405981034329448241]
  · decide +kernel
private theorem certP30869 : Nat.Prime 30869 := by norm_num
private theorem certP5803373 : Nat.Prime 5803373 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 47, 30869]
  · decide
  · simp [certP2, certP47, certP30869]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20518177877 : Nat.Prime 20518177877 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 7, 37, 101, 109, 257]
  · decide
  · simp [certP2, certP7, certP37, certP101, certP109, certP257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP179 : Nat.Prime 179 := by norm_num
private theorem certP191453 : Nat.Prime 191453 := by norm_num
private theorem certP54709452288541 : Nat.Prime 54709452288541 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 3, 3, 5, 7, 7, 179, 181, 191453]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP179, certP181, certP191453]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2093 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2093*q^2) := by
  apply repeatCertificate 2093 1 2093 482254 1584 2093 1 [(2,4), (29,1), (233,1), (5803373,1), (20518177877,1), (54709452288541,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP233, certP5803373, certP20518177877, certP54709452288541]
  · decide +kernel
private theorem certP5861 : Nat.Prime 5861 := by norm_num
private theorem certP13116919 : Nat.Prime 13116919 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 373, 5861]
  · decide
  · simp [certP2, certP3, certP373, certP5861]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP52467677 : Nat.Prime 52467677 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13116919]
  · decide
  · simp [certP2, certP13116919]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4139 : Nat.Prime 4139 := by norm_num
private theorem certP16493 : Nat.Prime 16493 := by norm_num
private theorem certP313 : Nat.Prime 313 := by norm_num
private theorem certP16069 : Nat.Prime 16069 := by norm_num
private theorem certP3188764499 : Nat.Prime 3188764499 := by
  apply prime_of_lucas_residues _ 2 [2, 313, 317, 16069]
  · decide
  · simp [certP2, certP313, certP317, certP16069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24815463027203474922001 : Nat.Prime 24815463027203474922001 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 5, 5, 5, 19, 4139, 16493, 3188764499]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP4139, certP16493, certP3188764499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2094 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2094*q^2) := by
  apply repeatCertificate 2094 2 1047 241127 696 84807 5 [(2,4), (5,1), (52467677,1), (24815463027203474922001,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP52467677, certP24815463027203474922001]
  · decide +kernel
private theorem certP877 : Nat.Prime 877 := by norm_num
private theorem certP2130853 : Nat.Prime 2130853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 41, 61, 71]
  · decide
  · simp [certP2, certP3, certP41, certP61, certP71]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP63925591 : Nat.Prime 63925591 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 2130853]
  · decide
  · simp [certP2, certP3, certP5, certP2130853]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP767107093 : Nat.Prime 767107093 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 63925591]
  · decide
  · simp [certP2, certP3, certP63925591]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP227 : Nat.Prime 227 := by norm_num
private theorem certP505693 : Nat.Prime 505693 := by norm_num
private theorem certP918338489 : Nat.Prime 918338489 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 227, 505693]
  · decide
  · simp [certP2, certP227, certP505693]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21491 : Nat.Prime 21491 := by norm_num
private theorem certP74702717 : Nat.Prime 74702717 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 79, 21491]
  · decide
  · simp [certP2, certP11, certP79, certP21491]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1222734071857 : Nat.Prime 1222734071857 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 11, 31, 74702717]
  · decide
  · simp [certP2, certP3, certP11, certP31, certP74702717]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP58573302589809017373098484105653 : Nat.Prime 58573302589809017373098484105653 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 767107093, 918338489, 1222734071857]
  · decide
  · simp [certP2, certP17, certP767107093, certP918338489, certP1222734071857]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2095 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2095*q^2) := by
  apply repeatCertificate 2095 1 2095 482254 1672 2095 1 [(2,4), (877,1), (58573302589809017373098484105653,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP877, certP58573302589809017373098484105653]
  · decide +kernel
private theorem certP13109 : Nat.Prime 13109 := by norm_num
private theorem certP267863 : Nat.Prime 267863 := by norm_num
private theorem certP24643397 : Nat.Prime 24643397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 267863]
  · decide
  · simp [certP2, certP23, certP267863]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1628829968113 : Nat.Prime 1628829968113 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 3, 3, 3, 3, 17, 24643397]
  · decide
  · simp [certP2, certP3, certP17, certP24643397]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3079 : Nat.Prime 3079 := by norm_num
private theorem certP626389 : Nat.Prime 626389 := by norm_num
private theorem certP2505557 : Nat.Prime 2505557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 626389]
  · decide
  · simp [certP2, certP626389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2869834921117 : Nat.Prime 2869834921117 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 31, 3079, 2505557]
  · decide
  · simp [certP2, certP3, certP31, certP3079, certP2505557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2096 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2096*q^2) := by
  apply repeatCertificate 2096 2 1048 241127 1040 274726912 7 [(13109,1), (1628829968113,1), (2869834921117,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13109, certP1628829968113, certP2869834921117]
  · decide +kernel
private theorem certP457 : Nat.Prime 457 := by norm_num
private theorem certP1447 : Nat.Prime 1447 := by norm_num
private theorem certP1892677 : Nat.Prime 1892677 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 109, 1447]
  · decide
  · simp [certP2, certP3, certP109, certP1447]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP247769 : Nat.Prime 247769 := by norm_num
private theorem certP22877 : Nat.Prime 22877 := by norm_num
private theorem certP4581256513 : Nat.Prime 4581256513 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 3, 7, 149, 22877]
  · decide
  · simp [certP2, certP3, certP7, certP149, certP22877]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP137437695391 : Nat.Prime 137437695391 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 4581256513]
  · decide
  · simp [certP2, certP3, certP5, certP4581256513]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4595084879138951704261 : Nat.Prime 4595084879138951704261 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 5, 13, 173, 247769, 137437695391]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP173, certP247769, certP137437695391]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2097 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2097*q^2) := by
  apply repeatCertificate 2097 1 2097 482254 1392 169857 3 [(2,4), (97,1), (457,1), (1892677,1), (4595084879138951704261,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP97, certP457, certP1892677, certP4595084879138951704261]
  · decide +kernel
private theorem certP295901 : Nat.Prime 295901 := by norm_num
private theorem certP29027 : Nat.Prime 29027 := by norm_num
private theorem certP19157821 : Nat.Prime 19157821 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 5, 11, 29027]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP29027]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP72229 : Nat.Prime 72229 := by norm_num
private theorem certP39292577 : Nat.Prime 39292577 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 17, 72229]
  · decide
  · simp [certP2, certP17, certP72229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1730052165311 : Nat.Prime 1730052165311 := by
  apply prime_of_lucas_residues _ 13 [2, 5, 7, 17, 37, 39292577]
  · decide
  · simp [certP2, certP5, certP7, certP17, certP37, certP39292577]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP198864178222143283987 : Nat.Prime 198864178222143283987 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 19157821, 1730052165311]
  · decide
  · simp [certP2, certP3, certP19157821, certP1730052165311]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20424942016839892411736797 : Nat.Prime 20424942016839892411736797 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 317, 198864178222143283987]
  · decide
  · simp [certP2, certP3, certP317, certP198864178222143283987]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2098 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2098*q^2) := by
  apply repeatCertificate 2098 2 1049 241127 1048 1049 1 [(2,4), (13,2), (295901,1), (20424942016839892411736797,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP295901, certP20424942016839892411736797]
  · decide +kernel
private theorem certP557789 : Nat.Prime 557789 := by norm_num
private theorem certP251 : Nat.Prime 251 := by norm_num
private theorem certP2711 : Nat.Prime 2711 := by norm_num
private theorem certP798521 : Nat.Prime 798521 := by norm_num
private theorem certP4346899185449 : Nat.Prime 4346899185449 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 251, 2711, 798521]
  · decide
  · simp [certP2, certP251, certP2711, certP798521]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP234931 : Nat.Prime 234931 := by norm_num
private theorem certP63431371 : Nat.Prime 63431371 := by
  apply prime_of_lucas_residues _ 14 [2, 3, 3, 3, 5, 234931]
  · decide
  · simp [certP2, certP3, certP5, certP234931]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1395490163 : Nat.Prime 1395490163 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 63431371]
  · decide
  · simp [certP2, certP11, certP63431371]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP83958270166733 : Nat.Prime 83958270166733 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 13, 13, 89, 1395490163]
  · decide
  · simp [certP2, certP13, certP89, certP1395490163]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2099 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2099*q^2) := by
  apply repeatCertificate 2099 1 2099 482254 2098 2099 1 [(2,4), (5,1), (101,1), (557789,1), (4346899185449,1), (83958270166733,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP101, certP557789, certP4346899185449, certP83958270166733]
  · decide +kernel
private theorem certP6421 : Nat.Prime 6421 := by norm_num
private theorem certP2157457 : Nat.Prime 2157457 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 7, 6421]
  · decide
  · simp [certP2, certP3, certP7, certP6421]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP164419 : Nat.Prime 164419 := by norm_num
private theorem certP8549789 : Nat.Prime 8549789 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 164419]
  · decide
  · simp [certP2, certP13, certP164419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP126923 : Nat.Prime 126923 := by norm_num
private theorem certP3807691 : Nat.Prime 3807691 := by
  apply prime_of_lucas_residues _ 14 [2, 3, 5, 126923]
  · decide
  · simp [certP2, certP3, certP5, certP126923]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3609691069 : Nat.Prime 3609691069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 79, 3807691]
  · decide
  · simp [certP2, certP3, certP79, certP3807691]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2100 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2100*q^2) := by
  apply repeatCertificate 2100 2 1050 241127 480 13608000000 9 [(17,1), (409,1), (2157457,1), (8549789,1), (3609691069,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP409, certP2157457, certP8549789, certP3609691069]
  · decide +kernel
private theorem certP8111 : Nat.Prime 8111 := by norm_num
private theorem certP24138337 : Nat.Prime 24138337 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 3, 31, 8111]
  · decide
  · simp [certP2, certP3, certP31, certP8111]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9833 : Nat.Prime 9833 := by norm_num
private theorem certP2808361 : Nat.Prime 2808361 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 5, 29, 269]
  · decide
  · simp [certP2, certP3, certP5, certP29, certP269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP883667638817 : Nat.Prime 883667638817 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 9833, 2808361]
  · decide
  · simp [certP2, certP9833, certP2808361]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4057 : Nat.Prime 4057 := by norm_num
private theorem certP8161 : Nat.Prime 8161 := by norm_num
private theorem certP184013 : Nat.Prime 184013 := by norm_num
private theorem certP121850379746021 : Nat.Prime 121850379746021 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 4057, 8161, 184013]
  · decide
  · simp [certP2, certP5, certP4057, certP8161, certP184013]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2101 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2101*q^2) := by
  apply repeatCertificate 2101 1 2101 482254 1900 2101 1 [(2,4), (29,1), (24138337,1), (883667638817,1), (121850379746021,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP24138337, certP883667638817, certP121850379746021]
  · decide +kernel
private theorem certP33217501 : Nat.Prime 33217501 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 3, 5, 5, 5, 5, 43, 103]
  · decide
  · simp [certP2, certP3, certP5, certP43, certP103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP145759 : Nat.Prime 145759 := by norm_num
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP105023 : Nat.Prime 105023 := by norm_num
private theorem certP1260277 : Nat.Prime 1260277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 105023]
  · decide
  · simp [certP2, certP3, certP105023]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3145651393 : Nat.Prime 3145651393 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 3, 13, 1260277]
  · decide
  · simp [certP2, certP3, certP13, certP1260277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2598308050619 : Nat.Prime 2598308050619 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 59, 3145651393]
  · decide
  · simp [certP2, certP7, certP59, certP3145651393]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30984001707227626273838161 : Nat.Prime 30984001707227626273838161 := by
  apply prime_of_lucas_residues _ 23 [2, 2, 2, 2, 3, 5, 7, 11, 19, 233, 145759, 2598308050619]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP11, certP19, certP233, certP145759, certP2598308050619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2102 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2102*q^2) := by
  apply repeatCertificate 2102 2 1051 241127 1050 1051 1 [(2,4), (33217501,1), (30984001707227626273838161,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP33217501, certP30984001707227626273838161]
  · decide +kernel
private theorem certP56489 : Nat.Prime 56489 := by norm_num
private theorem certP197741 : Nat.Prime 197741 := by norm_num
private theorem certP2372893 : Nat.Prime 2372893 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 197741]
  · decide
  · simp [certP2, certP3, certP197741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP733 : Nat.Prime 733 := by norm_num
private theorem certP1907 : Nat.Prime 1907 := by norm_num
private theorem certP243461 : Nat.Prime 243461 := by norm_num
private theorem certP75550447946203 : Nat.Prime 75550447946203 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 37, 733, 1907, 243461]
  · decide
  · simp [certP2, certP3, certP37, certP733, certP1907, certP243461]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP563300838112738727843140588169 : Nat.Prime 563300838112738727843140588169 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 67, 409, 1303, 2372893, 75550447946203]
  · decide
  · simp [certP2, certP11, certP67, certP409, certP1303, certP2372893, certP75550447946203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2103 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2103*q^2) := by
  apply repeatCertificate 2103 1 2103 482254 1400 2103 1 [(2,4), (56489,1), (563300838112738727843140588169,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP56489, certP563300838112738727843140588169]
  · decide +kernel
private theorem certP5981 : Nat.Prime 5981 := by norm_num
private theorem certP31193 : Nat.Prime 31193 := by norm_num
private theorem certP461 : Nat.Prime 461 := by norm_num
private theorem certP30109 : Nat.Prime 30109 := by norm_num
private theorem certP14713 : Nat.Prime 14713 := by norm_num
private theorem certP185530931 : Nat.Prime 185530931 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 13, 97, 14713]
  · decide
  · simp [certP2, certP5, certP13, certP97, certP14713]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1113185587 : Nat.Prime 1113185587 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 185530931]
  · decide
  · simp [certP2, certP3, certP185530931]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1005507145169491 : Nat.Prime 1005507145169491 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 30109, 1113185587]
  · decide
  · simp [certP2, certP3, certP5, certP30109, certP1113185587]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37083103513850828081 : Nat.Prime 37083103513850828081 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 461, 1005507145169491]
  · decide
  · simp [certP2, certP5, certP461, certP1005507145169491]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2104 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2104*q^2) := by
  apply repeatCertificate 2104 2 1052 241127 1048 17235968 8 [(5,1), (29,1), (5981,1), (31193,1), (37083103513850828081,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP29, certP5981, certP31193, certP37083103513850828081]
  · decide +kernel
private theorem certP1213 : Nat.Prime 1213 := by norm_num
private theorem certP274961 : Nat.Prime 274961 := by norm_num
private theorem certP2280547 : Nat.Prime 2280547 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 31, 61, 67]
  · decide
  · simp [certP2, certP3, certP31, certP61, certP67]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP349 : Nat.Prime 349 := by norm_num
private theorem certP39239 : Nat.Prime 39239 := by norm_num
private theorem certP7914547893341 : Nat.Prime 7914547893341 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 11, 37, 71, 349, 39239]
  · decide
  · simp [certP2, certP5, certP11, certP37, certP71, certP349, certP39239]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP251176820493032653825733 : Nat.Prime 251176820493032653825733 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 7, 71, 2280547, 7914547893341]
  · decide
  · simp [certP2, certP7, certP71, certP2280547, certP7914547893341]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2105 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2105*q^2) := by
  apply repeatCertificate 2105 1 2105 482254 1680 1315625 5 [(2,4), (1213,1), (274961,1), (251176820493032653825733,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1213, certP274961, certP251176820493032653825733]
  · decide +kernel
private theorem certP396301 : Nat.Prime 396301 := by norm_num
private theorem certP23778061 : Nat.Prime 23778061 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 396301]
  · decide
  · simp [certP2, certP3, certP5, certP396301]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30855313 : Nat.Prime 30855313 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 47, 47, 97]
  · decide
  · simp [certP2, certP3, certP47, certP97]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP592087 : Nat.Prime 592087 := by norm_num
private theorem certP99470617 : Nat.Prime 99470617 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 7, 592087]
  · decide
  · simp [certP2, certP3, certP7, certP592087]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2106 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2106*q^2) := by
  apply repeatCertificate 2106 2 1053 241127 648 45328197213 5 [(2,4), (157,1), (23778061,1), (30855313,1), (99470617,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP157, certP23778061, certP30855313, certP99470617]
  · decide +kernel
private theorem certP55213 : Nat.Prime 55213 := by norm_num
private theorem certP919939 : Nat.Prime 919939 := by norm_num
private theorem certP184903 : Nat.Prime 184903 := by norm_num
private theorem certP2629729 : Nat.Prime 2629729 := by
  apply prime_of_lucas_residues _ 26 [2, 2, 2, 2, 2, 3, 3, 23, 397]
  · decide
  · simp [certP2, certP3, certP23, certP397]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10334834971 : Nat.Prime 10334834971 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 131, 2629729]
  · decide
  · simp [certP2, certP3, certP5, certP131, certP2629729]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP189858606904435544827957 : Nat.Prime 189858606904435544827957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 919939, 184903, 10334834971]
  · decide
  · simp [certP2, certP3, certP919939, certP184903, certP10334834971]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2107 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2107*q^2) := by
  apply repeatCertificate 2107 1 2107 482254 1764 12146435707 5 [(2,4), (55213,1), (189858606904435544827957,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP55213, certP189858606904435544827957]
  · decide +kernel
private theorem certP21407 : Nat.Prime 21407 := by norm_num
private theorem certP25334970431 : Nat.Prime 25334970431 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 7, 11, 29, 53, 21407]
  · decide
  · simp [certP2, certP5, certP7, certP11, certP29, certP53, certP21407]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP304019645173 : Nat.Prime 304019645173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 25334970431]
  · decide
  · simp [certP2, certP3, certP25334970431]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP359837 : Nat.Prime 359837 := by norm_num
private theorem certP2878697 : Nat.Prime 2878697 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 359837]
  · decide
  · simp [certP2, certP359837]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3232028269781 : Nat.Prime 3232028269781 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 73, 769, 2878697]
  · decide
  · simp [certP2, certP5, certP73, certP769, certP2878697]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP252098205042919 : Nat.Prime 252098205042919 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 13, 3232028269781]
  · decide
  · simp [certP2, certP3, certP13, certP3232028269781]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2940473463620607217 : Nat.Prime 2940473463620607217 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 252098205042919]
  · decide
  · simp [certP2, certP3, certP252098205042919]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2108 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2108*q^2) := by
  apply repeatCertificate 2108 2 1054 241127 960 269824 9 [(61,1), (304019645173,1), (2940473463620607217,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP61, certP304019645173, certP2940473463620607217]
  · decide +kernel
private theorem certP460633 : Nat.Prime 460633 := by norm_num
private theorem certP1848589 : Nat.Prime 1848589 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 3, 7, 59, 373]
  · decide
  · simp [certP2, certP3, certP7, certP59, certP373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1307 : Nat.Prime 1307 := by norm_num
private theorem certP22817 : Nat.Prime 22817 := by norm_num
private theorem certP119287277 : Nat.Prime 119287277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1307, 22817]
  · decide
  · simp [certP2, certP1307, certP22817]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP153911 : Nat.Prime 153911 := by norm_num
private theorem certP24010117 : Nat.Prime 24010117 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 13, 153911]
  · decide
  · simp [certP2, certP3, certP13, certP153911]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP641070123901 : Nat.Prime 641070123901 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 89, 24010117]
  · decide
  · simp [certP2, certP3, certP5, certP89, certP24010117]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2109 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2109*q^2) := by
  apply repeatCertificate 2109 1 2109 482254 1296 170829 5 [(2,4), (5,1), (460633,1), (1848589,1), (119287277,1), (641070123901,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP460633, certP1848589, certP119287277, certP641070123901]
  · decide +kernel
private theorem certP4783 : Nat.Prime 4783 := by norm_num
private theorem certP2762173 : Nat.Prime 2762173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 7, 97, 113]
  · decide
  · simp [certP2, certP3, certP7, certP97, certP113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2747986479473 : Nat.Prime 2747986479473 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 13, 4783, 2762173]
  · decide
  · simp [certP2, certP13, certP4783, certP2762173]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP158759 : Nat.Prime 158759 := by norm_num
private theorem certP42611 : Nat.Prime 42611 := by norm_num
private theorem certP3664547 : Nat.Prime 3664547 := by
  apply prime_of_lucas_residues _ 2 [2, 43, 42611]
  · decide
  · simp [certP2, certP43, certP42611]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2327119268693 : Nat.Prime 2327119268693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 158759, 3664547]
  · decide
  · simp [certP2, certP158759, certP3664547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP406557044717741873 : Nat.Prime 406557044717741873 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 61, 179, 2327119268693]
  · decide
  · simp [certP2, certP61, certP179, certP2327119268693]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2110 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2110*q^2) := by
  apply repeatCertificate 2110 2 1055 241127 840 659375 5 [(2,4), (2747986479473,1), (406557044717741873,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2747986479473, certP406557044717741873]
  · decide +kernel
private theorem certP24749 : Nat.Prime 24749 := by norm_num
private theorem certP8849 : Nat.Prime 8849 := by norm_num
private theorem certP18869 : Nat.Prime 18869 := by norm_num
private theorem certP1831 : Nat.Prime 1831 := by norm_num
private theorem certP919 : Nat.Prime 919 := by norm_num
private theorem certP52567 : Nat.Prime 52567 := by norm_num
private theorem certP193236293 : Nat.Prime 193236293 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 919, 52567]
  · decide
  · simp [certP2, certP919, certP52567]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3378543346813 : Nat.Prime 3378543346813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 31, 47, 193236293]
  · decide
  · simp [certP2, certP3, certP31, certP47, certP193236293]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37116677208087619 : Nat.Prime 37116677208087619 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 1831, 3378543346813]
  · decide
  · simp [certP2, certP3, certP1831, certP3378543346813]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP668100189745577143 : Nat.Prime 668100189745577143 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 37116677208087619]
  · decide
  · simp [certP2, certP3, certP37116677208087619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1784862057092111239033626929 : Nat.Prime 1784862057092111239033626929 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 8849, 18869, 668100189745577143]
  · decide
  · simp [certP2, certP8849, certP18869, certP668100189745577143]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2111 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2111*q^2) := by
  apply repeatCertificate 2111 1 2111 482254 2110 2111 1 [(2,4), (2381,1), (24749,1), (1784862057092111239033626929,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2381, certP24749, certP1784862057092111239033626929]
  · decide +kernel
private theorem certP247007 : Nat.Prime 247007 := by norm_num
private theorem certP13832393 : Nat.Prime 13832393 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 247007]
  · decide
  · simp [certP2, certP7, certP247007]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP994069 : Nat.Prime 994069 := by norm_num
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP66354823 : Nat.Prime 66354823 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 3, 59, 59, 353]
  · decide
  · simp [certP2, certP3, certP59, certP353]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP140365587975306737 : Nat.Prime 140365587975306737 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 19, 994069, 66354823]
  · decide
  · simp [certP2, certP7, certP19, certP994069, certP66354823]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2112 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2112*q^2) := by
  apply repeatCertificate 2112 2 1056 241127 640 17716740096 6 [(241,1), (13832393,1), (140365587975306737,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP241, certP13832393, certP140365587975306737]
  · decide +kernel
theorem range2049_2112 (s : ℕ) (lo : 2049 ≤ s) (hi : s ≤ 2112) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row2049
  · exact row2050
  · exact row2051
  · exact row2052
  · exact row2053
  · exact row2054
  · exact row2055
  · exact row2056
  · exact row2057
  · exact row2058
  · exact row2059
  · exact row2060
  · exact row2061
  · exact row2062
  · exact row2063
  · exact row2064
  · exact row2065
  · exact row2066
  · exact row2067
  · exact row2068
  · exact row2069
  · exact row2070
  · exact row2071
  · exact row2072
  · exact row2073
  · exact row2074
  · exact row2075
  · exact row2076
  · exact row2077
  · exact row2078
  · exact row2079
  · exact row2080
  · exact row2081
  · exact row2082
  · exact row2083
  · exact row2084
  · exact row2085
  · exact row2086
  · exact row2087
  · exact row2088
  · exact row2089
  · exact row2090
  · exact row2091
  · exact row2092
  · exact row2093
  · exact row2094
  · exact row2095
  · exact row2096
  · exact row2097
  · exact row2098
  · exact row2099
  · exact row2100
  · exact row2101
  · exact row2102
  · exact row2103
  · exact row2104
  · exact row2105
  · exact row2106
  · exact row2107
  · exact row2108
  · exact row2109
  · exact row2110
  · exact row2111
  · exact row2112
end TotientCounterexample.RepeatedRange_2049_2112
#print axioms TotientCounterexample.RepeatedRange_2049_2112.range2049_2112
