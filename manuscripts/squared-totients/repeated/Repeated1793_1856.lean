import Repeated
namespace TotientCounterexample.RepeatedRange_1793_1856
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
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP6029 : Nat.Prime 6029 := by norm_num
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP7523 : Nat.Prime 7523 := by norm_num
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP1103 : Nat.Prime 1103 := by norm_num
private theorem certP239 : Nat.Prime 239 := by norm_num
private theorem certP49477 : Nat.Prime 49477 := by norm_num
private theorem certP23650007 : Nat.Prime 23650007 := by
  apply prime_of_lucas_residues _ 5 [2, 239, 49477]
  · decide
  · simp [certP2, certP239, certP49477]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP85718457071207 : Nat.Prime 85718457071207 := by
  apply prime_of_lucas_residues _ 5 [2, 31, 53, 1103, 23650007]
  · decide
  · simp [certP2, certP31, certP53, certP1103, certP23650007]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP213953268849732673 : Nat.Prime 213953268849732673 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 3, 13, 85718457071207]
  · decide
  · simp [certP2, certP3, certP13, certP85718457071207]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP35516242629055623719 : Nat.Prime 35516242629055623719 := by
  apply prime_of_lucas_residues _ 7 [2, 83, 213953268849732673]
  · decide
  · simp [certP2, certP83, certP213953268849732673]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1068754773193541828952149 : Nat.Prime 1068754773193541828952149 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7523, 35516242629055623719]
  · decide
  · simp [certP2, certP7523, certP35516242629055623719]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP239401069195353369685281377 : Nat.Prime 239401069195353369685281377 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 7, 1068754773193541828952149]
  · decide
  · simp [certP2, certP7, certP1068754773193541828952149]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13406459874939788702375757113 : Nat.Prime 13406459874939788702375757113 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 239401069195353369685281377]
  · decide
  · simp [certP2, certP7, certP239401069195353369685281377]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1793 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1793*q^2) := by
  apply repeatCertificate 1793 1 1793 482254 1620 1793 1 [(2,4), (17,1), (29,1), (6029,1), (13406459874939788702375757113,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP29, certP6029, certP13406459874939788702375757113]
  · decide +kernel
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP2609 : Nat.Prime 2609 := by norm_num
private theorem certP213181 : Nat.Prime 213181 := by norm_num
private theorem certP2558173 : Nat.Prime 2558173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 213181]
  · decide
  · simp [certP2, certP3, certP213181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP92094229 : Nat.Prime 92094229 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 2558173]
  · decide
  · simp [certP2, certP3, certP2558173]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP480547686923 : Nat.Prime 480547686923 := by
  apply prime_of_lucas_residues _ 2 [2, 2609, 92094229]
  · decide
  · simp [certP2, certP2609, certP92094229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP1201 : Nat.Prime 1201 := by norm_num
private theorem certP4637 : Nat.Prime 4637 := by norm_num
private theorem certP506203187153 : Nat.Prime 506203187153 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 13, 19, 23, 1201, 4637]
  · decide
  · simp [certP2, certP13, certP19, certP23, certP1201, certP4637]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP122349365509148202121379749993 : Nat.Prime 122349365509148202121379749993 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 19, 1103, 480547686923, 506203187153]
  · decide
  · simp [certP2, certP3, certP19, certP1103, certP480547686923, certP506203187153]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1794 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1794*q^2) := by
  apply repeatCertificate 1794 2 897 241127 528 72657 5 [(2,4), (5,2), (122349365509148202121379749993,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP122349365509148202121379749993]
  · decide +kernel
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP156329 : Nat.Prime 156329 := by norm_num
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP487 : Nat.Prime 487 := by norm_num
private theorem certP617 : Nat.Prime 617 := by norm_num
private theorem certP227 : Nat.Prime 227 := by norm_num
private theorem certP15254401 : Nat.Prime 15254401 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 7, 227]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP227]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP271 : Nat.Prime 271 := by norm_num
private theorem certP9127 : Nat.Prime 9127 := by norm_num
private theorem certP1033888307 : Nat.Prime 1033888307 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 19, 271, 9127]
  · decide
  · simp [certP2, certP11, certP19, certP271, certP9127]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP657293547054871441228491101 : Nat.Prime 657293547054871441228491101 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 5, 19, 73, 487, 617, 15254401, 1033888307]
  · decide
  · simp [certP2, certP5, certP19, certP73, certP487, certP617, certP15254401, certP1033888307]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1795 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1795*q^2) := by
  apply repeatCertificate 1795 1 1795 482254 1432 1795 1 [(2,4), (269,1), (156329,1), (657293547054871441228491101,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP269, certP156329, certP657293547054871441228491101]
  · decide +kernel
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP461 : Nat.Prime 461 := by norm_num
private theorem certP1521301 : Nat.Prime 1521301 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 11, 461]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP461]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP268043 : Nat.Prime 268043 := by norm_num
private theorem certP1608259 : Nat.Prime 1608259 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 268043]
  · decide
  · simp [certP2, certP3, certP268043]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3512437657 : Nat.Prime 3512437657 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 7, 13, 1608259]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP1608259]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1303 : Nat.Prime 1303 := by norm_num
private theorem certP5446541 : Nat.Prime 5446541 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 11, 19, 1303]
  · decide
  · simp [certP2, certP5, certP11, certP19, certP1303]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10893083 : Nat.Prime 10893083 := by
  apply prime_of_lucas_residues _ 2 [2, 5446541]
  · decide
  · simp [certP2, certP5446541]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33071399989 : Nat.Prime 33071399989 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 23, 10893083]
  · decide
  · simp [certP2, certP3, certP11, certP23, certP10893083]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1796 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1796*q^2) := by
  apply repeatCertificate 1796 2 898 241127 896 229888 9 [(5,1), (13,2), (229,1), (1521301,1), (3512437657,1), (33071399989,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP13, certP229, certP1521301, certP3512437657, certP33071399989]
  · decide +kernel
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP187823 : Nat.Prime 187823 := by norm_num
private theorem certP1040539421 : Nat.Prime 1040539421 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 277, 187823]
  · decide
  · simp [certP2, certP5, certP277, certP187823]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13585282680577 : Nat.Prime 13585282680577 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 17, 1040539421]
  · decide
  · simp [certP2, certP3, certP17, certP1040539421]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP569 : Nat.Prime 569 := by norm_num
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP8017 : Nat.Prime 8017 := by norm_num
private theorem certP21677969 : Nat.Prime 21677969 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 13, 13, 8017]
  · decide
  · simp [certP2, certP13, certP8017]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3410248015267 : Nat.Prime 3410248015267 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 157, 167, 21677969]
  · decide
  · simp [certP2, certP3, certP157, certP167, certP21677969]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP178519663103196917 : Nat.Prime 178519663103196917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 569, 3410248015267]
  · decide
  · simp [certP2, certP23, certP569, certP3410248015267]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1797 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1797*q^2) := by
  apply repeatCertificate 1797 1 1797 482254 1196 1797 1 [(2,4), (29,1), (241,1), (13585282680577,1), (178519663103196917,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP241, certP13585282680577, certP178519663103196917]
  · decide +kernel
private theorem certP1249 : Nat.Prime 1249 := by norm_num
private theorem certP557 : Nat.Prime 557 := by norm_num
private theorem certP6977 : Nat.Prime 6977 := by norm_num
private theorem certP155447561 : Nat.Prime 155447561 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 557, 6977]
  · decide
  · simp [certP2, certP5, certP557, certP6977]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP613 : Nat.Prime 613 := by norm_num
private theorem certP1583 : Nat.Prime 1583 := by norm_num
private theorem certP1940759 : Nat.Prime 1940759 := by
  apply prime_of_lucas_residues _ 7 [2, 613, 1583]
  · decide
  · simp [certP2, certP613, certP1583]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1993 : Nat.Prime 1993 := by norm_num
private theorem certP3930197 : Nat.Prime 3930197 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 17, 29, 1993]
  · decide
  · simp [certP2, certP17, certP29, certP1993]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16368754918176359 : Nat.Prime 16368754918176359 := by
  apply prime_of_lucas_residues _ 23 [2, 29, 37, 1940759, 3930197]
  · decide
  · simp [certP2, certP29, certP37, certP1940759, certP3930197]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10345053108287458889 : Nat.Prime 10345053108287458889 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 79, 16368754918176359]
  · decide
  · simp [certP2, certP79, certP16368754918176359]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1798 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1798*q^2) := by
  apply repeatCertificate 1798 2 899 241127 840 899 1 [(2,4), (241,1), (1249,1), (155447561,1), (10345053108287458889,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP241, certP1249, certP155447561, certP10345053108287458889]
  · decide +kernel
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP33923 : Nat.Prime 33923 := by norm_num
private theorem certP43964209 : Nat.Prime 43964209 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 2, 3, 3, 3, 3, 33923]
  · decide
  · simp [certP2, certP3, certP33923]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1063 : Nat.Prime 1063 := by norm_num
private theorem certP773 : Nat.Prime 773 := by norm_num
private theorem certP5203837 : Nat.Prime 5203837 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 11, 17, 773]
  · decide
  · simp [certP2, certP3, certP11, certP17, certP773]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3919 : Nat.Prime 3919 := by norm_num
private theorem certP9413 : Nat.Prime 9413 := by norm_num
private theorem certP221337283 : Nat.Prime 221337283 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3919, 9413]
  · decide
  · simp [certP2, certP3, certP3919, certP9413]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1719790688911 : Nat.Prime 1719790688911 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 5, 7, 37, 221337283]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP37, certP221337283]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP114159954907449795023293 : Nat.Prime 114159954907449795023293 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1063, 5203837, 1719790688911]
  · decide
  · simp [certP2, certP3, certP1063, certP5203837, certP1719790688911]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1369919458889397540279517 : Nat.Prime 1369919458889397540279517 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 114159954907449795023293]
  · decide
  · simp [certP2, certP3, certP114159954907449795023293]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1799 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1799*q^2) := by
  apply repeatCertificate 1799 1 1799 482254 1536 1799 1 [(2,4), (5,1), (113,1), (43964209,1), (1369919458889397540279517,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP113, certP43964209, certP1369919458889397540279517]
  · decide +kernel
private theorem certP18637 : Nat.Prime 18637 := by norm_num
private theorem certP3547 : Nat.Prime 3547 := by norm_num
private theorem certP1149229 : Nat.Prime 1149229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 3547]
  · decide
  · simp [certP2, certP3, certP3547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP600973 : Nat.Prime 600973 := by norm_num
private theorem certP1085357239 : Nat.Prime 1085357239 := by
  apply prime_of_lucas_residues _ 15 [2, 3, 7, 43, 600973]
  · decide
  · simp [certP2, certP3, certP7, certP43, certP600973]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3429728875241 : Nat.Prime 3429728875241 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 2, 5, 79, 1085357239]
  · decide
  · simp [certP2, certP5, certP79, certP1085357239]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17630052814863021471694321 : Nat.Prime 17630052814863021471694321 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 5, 18637, 1149229, 3429728875241]
  · decide
  · simp [certP2, certP3, certP5, certP18637, certP1149229, certP3429728875241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1800 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1800*q^2) := by
  apply repeatCertificate 1800 2 900 241127 480 186624000000 7 [(17630052814863021471694321,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17630052814863021471694321]
  · decide +kernel
private theorem certP291689 : Nat.Prime 291689 := by norm_num
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP967 : Nat.Prime 967 := by norm_num
private theorem certP518283840961 : Nat.Prime 518283840961 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 3, 3, 5, 149, 967, 1249]
  · decide
  · simp [certP2, certP3, certP5, certP149, certP967, certP1249]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP112403 : Nat.Prime 112403 := by norm_num
private theorem certP311 : Nat.Prime 311 := by norm_num
private theorem certP18691 : Nat.Prime 18691 := by norm_num
private theorem certP104632219 : Nat.Prime 104632219 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 311, 18691]
  · decide
  · simp [certP2, certP3, certP311, certP18691]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP446917061865767 : Nat.Prime 446917061865767 := by
  apply prime_of_lucas_residues _ 5 [2, 19, 112403, 104632219]
  · decide
  · simp [certP2, certP19, certP112403, certP104632219]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP368259658977392009 : Nat.Prime 368259658977392009 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 103, 446917061865767]
  · decide
  · simp [certP2, certP103, certP446917061865767]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1801 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1801*q^2) := by
  apply repeatCertificate 1801 1 1801 482254 1800 1801 1 [(2,4), (291689,1), (518283840961,1), (368259658977392009,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP291689, certP518283840961, certP368259658977392009]
  · decide +kernel
private theorem certP26021 : Nat.Prime 26021 := by norm_num
private theorem certP409 : Nat.Prime 409 := by norm_num
private theorem certP25633 : Nat.Prime 25633 := by norm_num
private theorem certP1877 : Nat.Prime 1877 := by norm_num
private theorem certP1407751 : Nat.Prime 1407751 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 5, 5, 1877]
  · decide
  · simp [certP2, certP3, certP5, certP1877]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP59034865942589 : Nat.Prime 59034865942589 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 409, 25633, 1407751]
  · decide
  · simp [certP2, certP409, certP25633, certP1407751]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP643 : Nat.Prime 643 := by norm_num
private theorem certP1538057 : Nat.Prime 1538057 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 23, 643]
  · decide
  · simp [certP2, certP13, certP23, certP643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5023294163 : Nat.Prime 5023294163 := by
  apply prime_of_lucas_residues _ 2 [2, 23, 71, 1538057]
  · decide
  · simp [certP2, certP23, certP71, certP1538057]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19440148410811 : Nat.Prime 19440148410811 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5, 43, 5023294163]
  · decide
  · simp [certP2, certP3, certP5, certP43, certP5023294163]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP311042374572977 : Nat.Prime 311042374572977 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 19440148410811]
  · decide
  · simp [certP2, certP19440148410811]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1802 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1802*q^2) := by
  apply repeatCertificate 1802 2 901 241127 832 901 1 [(2,4), (26021,1), (59034865942589,1), (311042374572977,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP26021, certP59034865942589, certP311042374572977]
  · decide +kernel
private theorem certP1913 : Nat.Prime 1913 := by norm_num
private theorem certP6803 : Nat.Prime 6803 := by norm_num
private theorem certP25116677 : Nat.Prime 25116677 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 71, 6803]
  · decide
  · simp [certP2, certP13, certP71, certP6803]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33413 : Nat.Prime 33413 := by norm_num
private theorem certP34081261 : Nat.Prime 34081261 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 17, 33413]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP33413]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP925733 : Nat.Prime 925733 := by norm_num
private theorem certP602999 : Nat.Prime 602999 := by norm_num
private theorem certP1205999 : Nat.Prime 1205999 := by
  apply prime_of_lucas_residues _ 7 [2, 602999]
  · decide
  · simp [certP2, certP602999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4465732289069 : Nat.Prime 4465732289069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 925733, 1205999]
  · decide
  · simp [certP2, certP925733, certP1205999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1803 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1803*q^2) := by
  apply repeatCertificate 1803 1 1803 482254 1200 146043 5 [(2,4), (29,1), (1913,1), (25116677,1), (34081261,1), (4465732289069,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP1913, certP25116677, certP34081261, certP4465732289069]
  · decide +kernel
private theorem certP4649 : Nat.Prime 4649 := by norm_num
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP251 : Nat.Prime 251 := by norm_num
private theorem certP1736921 : Nat.Prime 1736921 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 173, 251]
  · decide
  · simp [certP2, certP5, certP173, certP251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3473843 : Nat.Prime 3473843 := by
  apply prime_of_lucas_residues _ 2 [2, 1736921]
  · decide
  · simp [certP2, certP1736921]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP208430581 : Nat.Prime 208430581 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 3473843]
  · decide
  · simp [certP2, certP3, certP5, certP3473843]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP223 : Nat.Prime 223 := by norm_num
private theorem certP641 : Nat.Prime 641 := by norm_num
private theorem certP2011 : Nat.Prime 2011 := by norm_num
private theorem certP6427 : Nat.Prime 6427 := by norm_num
private theorem certP74911543813 : Nat.Prime 74911543813 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 7, 23, 2011, 6427]
  · decide
  · simp [certP2, certP3, certP7, certP23, certP2011, certP6427]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10756099106845793 : Nat.Prime 10756099106845793 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 7, 641, 74911543813]
  · decide
  · simp [certP2, certP7, certP641, certP74911543813]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28783321209919342069 : Nat.Prime 28783321209919342069 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 223, 10756099106845793]
  · decide
  · simp [certP2, certP3, certP223, certP10756099106845793]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1804 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1804*q^2) := by
  apply repeatCertificate 1804 2 902 241127 800 230912 9 [(4649,1), (208430581,1), (28783321209919342069,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP4649, certP208430581, certP28783321209919342069]
  · decide +kernel
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP12071 : Nat.Prime 12071 := by norm_num
private theorem certP16392419 : Nat.Prime 16392419 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 97, 12071]
  · decide
  · simp [certP2, certP7, certP97, certP12071]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP347 : Nat.Prime 347 := by norm_num
private theorem certP21517 : Nat.Prime 21517 := by norm_num
private theorem certP24509 : Nat.Prime 24509 := by norm_num
private theorem certP19680635817990869 : Nat.Prime 19680635817990869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 23, 167, 347, 21517, 24509]
  · decide
  · simp [certP2, certP7, certP23, certP167, certP347, certP21517, certP24509]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP39361271635981739 : Nat.Prime 39361271635981739 := by
  apply prime_of_lucas_residues _ 2 [2, 19680635817990869]
  · decide
  · simp [certP2, certP19680635817990869]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14424682673358837943371146197 : Nat.Prime 14424682673358837943371146197 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 3, 23, 16392419, 39361271635981739]
  · decide
  · simp [certP2, certP3, certP23, certP16392419, certP39361271635981739]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1805 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1805*q^2) := by
  apply repeatCertificate 1805 1 1805 482254 1368 235229405 3 [(2,4), (13,1), (14424682673358837943371146197,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP14424682673358837943371146197]
  · decide +kernel
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP263 : Nat.Prime 263 := by norm_num
private theorem certP5920657 : Nat.Prime 5920657 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 7, 67, 263]
  · decide
  · simp [certP2, certP3, certP7, certP67, certP263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP289243 : Nat.Prime 289243 := by norm_num
private theorem certP18511553 : Nat.Prime 18511553 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 289243]
  · decide
  · simp [certP2, certP289243]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP116981 : Nat.Prime 116981 := by norm_num
private theorem certP45856553 : Nat.Prime 45856553 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 7, 116981]
  · decide
  · simp [certP2, certP7, certP116981]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9721589237 : Nat.Prime 9721589237 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 53, 45856553]
  · decide
  · simp [certP2, certP53, certP45856553]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1806 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1806*q^2) := by
  apply repeatCertificate 1806 2 903 241127 504 175616343 5 [(2,4), (5,1), (233,1), (5920657,1), (18511553,1), (9721589237,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP233, certP5920657, certP18511553, certP9721589237]
  · decide +kernel
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP1361 : Nat.Prime 1361 := by norm_num
private theorem certP17801881 : Nat.Prime 17801881 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 109, 1361]
  · decide
  · simp [certP2, certP3, certP5, certP109, certP1361]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP1123 : Nat.Prime 1123 := by norm_num
private theorem certP8388811 : Nat.Prime 8388811 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 5, 83, 1123]
  · decide
  · simp [certP2, certP3, certP5, certP83, certP1123]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1549 : Nat.Prime 1549 := by norm_num
private theorem certP36971533 : Nat.Prime 36971533 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 13, 17, 1549]
  · decide
  · simp [certP2, certP3, certP13, certP17, certP1549]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1093579036781069339 : Nat.Prime 1093579036781069339 := by
  apply prime_of_lucas_residues _ 2 [2, 41, 43, 8388811, 36971533]
  · decide
  · simp [certP2, certP41, certP43, certP8388811, certP36971533]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2412375208292016003020355001 : Nat.Prime 2412375208292016003020355001 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 3, 5, 5, 5, 5, 7, 47, 149, 1093579036781069339]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP47, certP149, certP1093579036781069339]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1807 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1807*q^2) := by
  apply repeatCertificate 1807 1 1807 482254 1656 1807 1 [(2,4), (17801881,1), (2412375208292016003020355001,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17801881, certP2412375208292016003020355001]
  · decide +kernel
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP4057 : Nat.Prime 4057 := by norm_num
private theorem certP9463 : Nat.Prime 9463 := by norm_num
private theorem certP152874518963 : Nat.Prime 152874518963 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 181, 4057, 9463]
  · decide
  · simp [certP2, certP11, certP181, certP4057, certP9463]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP433 : Nat.Prime 433 := by norm_num
private theorem certP6089 : Nat.Prime 6089 := by norm_num
private theorem certP294247 : Nat.Prime 294247 := by norm_num
private theorem certP8827411 : Nat.Prime 8827411 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 294247]
  · decide
  · simp [certP2, certP3, certP5, certP294247]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP55345086211951247 : Nat.Prime 55345086211951247 := by
  apply prime_of_lucas_residues _ 5 [2, 29, 41, 433, 6089, 8827411]
  · decide
  · simp [certP2, certP29, certP41, certP433, certP6089, certP8827411]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP135373654905884971947727949777 : Nat.Prime 135373654905884971947727949777 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 152874518963, 55345086211951247]
  · decide
  · simp [certP2, certP152874518963, certP55345086211951247]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1808 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1808*q^2) := by
  apply repeatCertificate 1808 2 904 241127 896 59244544 7 [(135373654905884971947727949777,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP135373654905884971947727949777]
  · decide +kernel
private theorem certP5009 : Nat.Prime 5009 := by norm_num
private theorem certP351773 : Nat.Prime 351773 := by norm_num
private theorem certP15478013 : Nat.Prime 15478013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 351773]
  · decide
  · simp [certP2, certP11, certP351773]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2711 : Nat.Prime 2711 := by norm_num
private theorem certP68853979 : Nat.Prime 68853979 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 17, 83, 2711]
  · decide
  · simp [certP2, certP3, certP17, certP83, certP2711]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9227 : Nat.Prime 9227 := by norm_num
private theorem certP74129719 : Nat.Prime 74129719 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 13, 103, 9227]
  · decide
  · simp [certP2, certP3, certP13, certP103, certP9227]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP81666017844830417 : Nat.Prime 81666017844830417 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 68853979, 74129719]
  · decide
  · simp [certP2, certP68853979, certP74129719]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1809 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1809*q^2) := by
  apply repeatCertificate 1809 1 1809 482254 1188 961376769 5 [(2,4), (5,1), (5009,1), (15478013,1), (81666017844830417,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP5009, certP15478013, certP81666017844830417]
  · decide +kernel
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP9433 : Nat.Prime 9433 := by norm_num
private theorem certP307 : Nat.Prime 307 := by norm_num
private theorem certP9539 : Nat.Prime 9539 := by norm_num
private theorem certP11003 : Nat.Prime 11003 := by norm_num
private theorem certP280373 : Nat.Prime 280373 := by norm_num
private theorem certP180683511180005741 : Nat.Prime 180683511180005741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 307, 9539, 11003, 280373]
  · decide
  · simp [certP2, certP5, certP307, certP9539, certP11003, certP280373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1810 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1810*q^2) := by
  apply repeatCertificate 1810 2 905 241127 720 2828125 6 [(2,4), (37,1), (61,1), (89,1), (353,1), (9433,1), (180683511180005741,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP61, certP89, certP353, certP9433, certP180683511180005741]
  · decide +kernel
private theorem certP525541 : Nat.Prime 525541 := by norm_num
private theorem certP281 : Nat.Prime 281 := by norm_num
private theorem certP8236673 : Nat.Prime 8236673 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 229, 281]
  · decide
  · simp [certP2, certP229, certP281]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP38747 : Nat.Prime 38747 := by norm_num
private theorem certP75169181 : Nat.Prime 75169181 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 97, 38747]
  · decide
  · simp [certP2, certP5, certP97, certP38747]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP84391 : Nat.Prime 84391 := by norm_num
private theorem certP86371 : Nat.Prime 86371 := by norm_num
private theorem certP2591131 : Nat.Prime 2591131 := by
  apply prime_of_lucas_residues _ 10 [2, 3, 5, 86371]
  · decide
  · simp [certP2, certP3, certP5, certP86371]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8746725448841 : Nat.Prime 8746725448841 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 84391, 2591131]
  · decide
  · simp [certP2, certP5, certP84391, certP2591131]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP108309645253922039846152834661 : Nat.Prime 108309645253922039846152834661 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 8236673, 75169181, 8746725448841]
  · decide
  · simp [certP2, certP5, certP8236673, certP75169181, certP8746725448841]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1811 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1811*q^2) := by
  apply repeatCertificate 1811 1 1811 482254 1810 1811 1 [(2,4), (525541,1), (108309645253922039846152834661,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP525541, certP108309645253922039846152834661]
  · decide +kernel
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP4409 : Nat.Prime 4409 := by norm_num
private theorem certP7358550457 : Nat.Prime 7358550457 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 197, 353, 4409]
  · decide
  · simp [certP2, certP3, certP197, certP353, certP4409]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP80863 : Nat.Prime 80863 := by norm_num
private theorem certP1940713 : Nat.Prime 1940713 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 80863]
  · decide
  · simp [certP2, certP3, certP80863]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19407131 : Nat.Prime 19407131 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 1940713]
  · decide
  · simp [certP2, certP5, certP1940713]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8539137641 : Nat.Prime 8539137641 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 11, 19407131]
  · decide
  · simp [certP2, certP5, certP11, certP19407131]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP227114387910655791209253433561 : Nat.Prime 227114387910655791209253433561 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 5, 19, 59, 97, 277, 7358550457, 8539137641]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP59, certP97, certP277, certP7358550457, certP8539137641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1812 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1812*q^2) := by
  apply repeatCertificate 1812 2 906 241127 600 18786816 9 [(227114387910655791209253433561,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP227114387910655791209253433561]
  · decide +kernel
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP19423 : Nat.Prime 19423 := by norm_num
private theorem certP33839838289 : Nat.Prime 33839838289 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 3, 3, 3, 37, 109, 19423]
  · decide
  · simp [certP2, certP3, certP37, certP109, certP19423]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28961 : Nat.Prime 28961 := by norm_num
private theorem certP176951711 : Nat.Prime 176951711 := by
  apply prime_of_lucas_residues _ 17 [2, 5, 13, 47, 28961]
  · decide
  · simp [certP2, certP5, certP13, certP47, certP28961]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP353903423 : Nat.Prime 353903423 := by
  apply prime_of_lucas_residues _ 5 [2, 176951711]
  · decide
  · simp [certP2, certP176951711]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13533266895521 : Nat.Prime 13533266895521 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 5, 239, 353903423]
  · decide
  · simp [certP2, certP5, certP239, certP353903423]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1813 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1813*q^2) := by
  apply repeatCertificate 1813 1 1813 482254 1512 4353013 3 [(2,4), (13,1), (73,1), (137,1), (229,1), (33839838289,1), (13533266895521,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP73, certP137, certP229, certP33839838289, certP13533266895521]
  · decide +kernel
private theorem certP1117 : Nat.Prime 1117 := by norm_num
private theorem certP1597 : Nat.Prime 1597 := by norm_num
private theorem certP3221 : Nat.Prime 3221 := by norm_num
private theorem certP6802753 : Nat.Prime 6802753 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 3, 11, 3221]
  · decide
  · simp [certP2, certP3, certP11, certP3221]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1376332986961 : Nat.Prime 1376332986961 := by
  apply prime_of_lucas_residues _ 37 [2, 2, 2, 2, 3, 3, 5, 281, 6802753]
  · decide
  · simp [certP2, certP3, certP5, certP281, certP6802753]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP373 : Nat.Prime 373 := by norm_num
private theorem certP1553 : Nat.Prime 1553 := by norm_num
private theorem certP1859513733977 : Nat.Prime 1859513733977 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 53, 67, 113, 373, 1553]
  · decide
  · simp [certP2, certP53, certP67, certP113, certP373, certP1553]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1814 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1814*q^2) := by
  apply repeatCertificate 1814 2 907 241127 906 907 1 [(2,4), (5,3), (1117,1), (1597,1), (1376332986961,1), (1859513733977,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP1117, certP1597, certP1376332986961, certP1859513733977]
  · decide +kernel
private theorem certP313897 : Nat.Prime 313897 := by norm_num
private theorem certP326141 : Nat.Prime 326141 := by norm_num
private theorem certP269641 : Nat.Prime 269641 := by norm_num
private theorem certP248033 : Nat.Prime 248033 := by norm_num
private theorem certP1488199 : Nat.Prime 1488199 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 248033]
  · decide
  · simp [certP2, certP3, certP248033]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP44943300254609 : Nat.Prime 44943300254609 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 269641, 1488199]
  · decide
  · simp [certP2, certP7, certP269641, certP1488199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1815 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1815*q^2) := by
  apply repeatCertificate 1815 1 1815 482254 880 83041921875 6 [(2,4), (41,1), (313897,1), (326141,1), (44943300254609,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP313897, certP326141, certP44943300254609]
  · decide +kernel
private theorem certP337 : Nat.Prime 337 := by norm_num
private theorem certP23143 : Nat.Prime 23143 := by norm_num
private theorem certP326594017 : Nat.Prime 326594017 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 3, 3, 7, 7, 23143]
  · decide
  · simp [certP2, certP3, certP7, certP23143]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP887 : Nat.Prime 887 := by norm_num
private theorem certP919 : Nat.Prime 919 := by norm_num
private theorem certP305392891 : Nat.Prime 305392891 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 11, 19, 53, 919]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP19, certP53, certP919]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15169475681753 : Nat.Prime 15169475681753 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 887, 305392891]
  · decide
  · simp [certP2, certP7, certP887, certP305392891]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5410051918566778252006693 : Nat.Prime 5410051918566778252006693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 13, 326594017, 15169475681753]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP326594017, certP15169475681753]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1816 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1816*q^2) := by
  apply repeatCertificate 1816 2 908 241127 904 14876672 8 [(5,1), (61,1), (337,1), (5410051918566778252006693,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP61, certP337, certP5410051918566778252006693]
  · decide +kernel
private theorem certP421 : Nat.Prime 421 := by norm_num
private theorem certP2521 : Nat.Prime 2521 := by norm_num
private theorem certP8461 : Nat.Prime 8461 := by norm_num
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP571397 : Nat.Prime 571397 := by norm_num
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP421332419 : Nat.Prime 421332419 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 103, 131, 1201]
  · decide
  · simp [certP2, certP13, certP103, certP131, certP1201]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP218250193043 : Nat.Prime 218250193043 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 37, 421332419]
  · decide
  · simp [certP2, certP7, certP37, certP421332419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP130932904231456289264321 : Nat.Prime 130932904231456289264321 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 5, 17, 193, 571397, 218250193043]
  · decide
  · simp [certP2, certP5, certP17, certP193, certP571397, certP218250193043]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1817 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1817*q^2) := by
  apply repeatCertificate 1817 1 1817 482254 1716 1817 1 [(2,4), (41,1), (421,1), (2521,1), (8461,1), (130932904231456289264321,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP421, certP2521, certP8461, certP130932904231456289264321]
  · decide +kernel
private theorem certP11149 : Nat.Prime 11149 := by norm_num
private theorem certP2903 : Nat.Prime 2903 := by norm_num
private theorem certP86869 : Nat.Prime 86869 := by norm_num
private theorem certP20848561 : Nat.Prime 20848561 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 5, 86869]
  · decide
  · simp [certP2, certP3, certP5, certP86869]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1321 : Nat.Prime 1321 := by norm_num
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP4862141 : Nat.Prime 4862141 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 29, 83, 101]
  · decide
  · simp [certP2, certP5, certP29, certP83, certP101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12845776523 : Nat.Prime 12845776523 := by
  apply prime_of_lucas_residues _ 2 [2, 1321, 4862141]
  · decide
  · simp [certP2, certP1321, certP4862141]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP77074659139 : Nat.Prime 77074659139 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 12845776523]
  · decide
  · simp [certP2, certP3, certP12845776523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19349666357252750546081477 : Nat.Prime 19349666357252750546081477 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 61, 2903, 20848561, 77074659139]
  · decide
  · simp [certP2, certP17, certP61, certP2903, certP20848561, certP77074659139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1818 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1818*q^2) := by
  apply repeatCertificate 1818 2 909 241127 600 73629 3 [(2,4), (17,1), (11149,1), (19349666357252750546081477,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP11149, certP19349666357252750546081477]
  · decide +kernel
private theorem certP6521 : Nat.Prime 6521 := by norm_num
private theorem certP266947 : Nat.Prime 266947 := by norm_num
private theorem certP1067789 : Nat.Prime 1067789 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 266947]
  · decide
  · simp [certP2, certP266947]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP285661 : Nat.Prime 285661 := by norm_num
private theorem certP647850010579 : Nat.Prime 647850010579 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 31, 89, 137, 285661]
  · decide
  · simp [certP2, certP3, certP31, certP89, certP137, certP285661]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2591400042317 : Nat.Prime 2591400042317 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 647850010579]
  · decide
  · simp [certP2, certP647850010579]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP46645200761707 : Nat.Prime 46645200761707 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 2591400042317]
  · decide
  · simp [certP2, certP3, certP2591400042317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP57093725732329369 : Nat.Prime 57093725732329369 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 17, 46645200761707]
  · decide
  · simp [certP2, certP3, certP17, certP46645200761707]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP67060457536598069054655101 : Nat.Prime 67060457536598069054655101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 11, 1067789, 57093725732329369]
  · decide
  · simp [certP2, certP5, certP11, certP1067789, certP57093725732329369]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9304021258751815232705816218200397 : Nat.Prime 9304021258751815232705816218200397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 197, 6521, 67060457536598069054655101]
  · decide
  · simp [certP2, certP3, certP197, certP6521, certP67060457536598069054655101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1819 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1819*q^2) := by
  apply repeatCertificate 1819 1 1819 482254 1696 1819 1 [(2,4), (5,1), (9304021258751815232705816218200397,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP9304021258751815232705816218200397]
  · decide +kernel
private theorem certP30781 : Nat.Prime 30781 := by norm_num
private theorem certP443 : Nat.Prime 443 := by norm_num
private theorem certP691 : Nat.Prime 691 := by norm_num
private theorem certP22777 : Nat.Prime 22777 := by norm_num
private theorem certP638839 : Nat.Prime 638839 := by norm_num
private theorem certP320702402215802809 : Nat.Prime 320702402215802809 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 443, 691, 22777, 638839]
  · decide
  · simp [certP2, certP3, certP443, certP691, certP22777, certP638839]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP262780411906135151143127981 : Nat.Prime 262780411906135151143127981 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 11, 11, 11, 30781, 320702402215802809]
  · decide
  · simp [certP2, certP5, certP11, certP30781, certP320702402215802809]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1820 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1820*q^2) := by
  apply repeatCertificate 1820 2 910 241127 576 232960 9 [(17,1), (29,1), (137,1), (262780411906135151143127981,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP29, certP137, certP262780411906135151143127981]
  · decide +kernel
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP1237 : Nat.Prime 1237 := by norm_num
private theorem certP5014600081 : Nat.Prime 5014600081 := by
  apply prime_of_lucas_residues _ 22 [2, 2, 2, 2, 3, 5, 7, 19, 127, 1237]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP19, certP127, certP1237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1607 : Nat.Prime 1607 := by norm_num
private theorem certP4348543 : Nat.Prime 4348543 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 11, 41, 1607]
  · decide
  · simp [certP2, certP3, certP11, certP41, certP1607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26091259 : Nat.Prime 26091259 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 4348543]
  · decide
  · simp [certP2, certP3, certP4348543]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP192757 : Nat.Prime 192757 := by norm_num
private theorem certP276209 : Nat.Prime 276209 := by norm_num
private theorem certP30382991 : Nat.Prime 30382991 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 11, 276209]
  · decide
  · simp [certP2, certP5, certP11, certP276209]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP35139205177123 : Nat.Prime 35139205177123 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 192757, 30382991]
  · decide
  · simp [certP2, certP3, certP192757, certP30382991]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP44007652959861939257137 : Nat.Prime 44007652959861939257137 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 3, 26091259, 35139205177123]
  · decide
  · simp [certP2, certP3, certP26091259, certP35139205177123]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1821 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1821*q^2) := by
  apply repeatCertificate 1821 1 1821 482254 1212 147501 5 [(2,4), (5014600081,1), (44007652959861939257137,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5014600081, certP44007652959861939257137]
  · decide +kernel
private theorem certP653 : Nat.Prime 653 := by norm_num
private theorem certP11821 : Nat.Prime 11821 := by norm_num
private theorem certP1749509 : Nat.Prime 1749509 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 37, 11821]
  · decide
  · simp [certP2, certP37, certP11821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP157455811 : Nat.Prime 157455811 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5, 1749509]
  · decide
  · simp [certP2, certP3, certP5, certP1749509]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3279503487619369 : Nat.Prime 3279503487619369 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 443, 653, 157455811]
  · decide
  · simp [certP2, certP3, certP443, certP653, certP157455811]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5099 : Nat.Prime 5099 := by norm_num
private theorem certP3926231 : Nat.Prime 3926231 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 7, 11, 5099]
  · decide
  · simp [certP2, certP5, certP7, certP11, certP5099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20883433 : Nat.Prime 20883433 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 19, 41, 1117]
  · decide
  · simp [certP2, certP3, certP19, certP41, certP1117]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1879508971 : Nat.Prime 1879508971 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 5, 20883433]
  · decide
  · simp [certP2, certP3, certP5, certP20883433]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP44276318320309807 : Nat.Prime 44276318320309807 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3926231, 1879508971]
  · decide
  · simp [certP2, certP3, certP3926231, certP1879508971]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP177105273281239229 : Nat.Prime 177105273281239229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 44276318320309807]
  · decide
  · simp [certP2, certP44276318320309807]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1822 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1822*q^2) := by
  apply repeatCertificate 1822 2 911 241127 910 911 1 [(2,4), (3279503487619369,1), (177105273281239229,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP3279503487619369, certP177105273281239229]
  · decide +kernel
private theorem certP22853 : Nat.Prime 22853 := by norm_num
private theorem certP88681 : Nat.Prime 88681 := by norm_num
private theorem certP1069 : Nat.Prime 1069 := by norm_num
private theorem certP2873473 : Nat.Prime 2873473 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 2, 2, 3, 7, 1069]
  · decide
  · simp [certP2, certP3, certP7, certP1069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6689 : Nat.Prime 6689 := by norm_num
private theorem certP323573687 : Nat.Prime 323573687 := by
  apply prime_of_lucas_residues _ 5 [2, 19, 19, 67, 6689]
  · decide
  · simp [certP2, certP19, certP67, certP6689]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP264619 : Nat.Prime 264619 := by norm_num
private theorem certP39163613 : Nat.Prime 39163613 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 37, 264619]
  · decide
  · simp [certP2, certP37, certP264619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2584798459 : Nat.Prime 2584798459 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 11, 39163613]
  · decide
  · simp [certP2, certP3, certP11, certP39163613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10036473210366579997 : Nat.Prime 10036473210366579997 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 323573687, 2584798459]
  · decide
  · simp [certP2, certP3, certP323573687, certP2584798459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1823 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1823*q^2) := by
  apply repeatCertificate 1823 1 1823 482254 1822 1823 1 [(2,4), (22853,1), (88681,1), (2873473,1), (10036473210366579997,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP22853, certP88681, certP2873473, certP10036473210366579997]
  · decide +kernel
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP47713 : Nat.Prime 47713 := by norm_num
private theorem certP3063174601 : Nat.Prime 3063174601 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 5, 5, 107, 47713]
  · decide
  · simp [certP2, certP3, certP5, certP107, certP47713]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP167971 : Nat.Prime 167971 := by norm_num
private theorem certP3432557 : Nat.Prime 3432557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 29, 127, 233]
  · decide
  · simp [certP2, certP29, certP127, certP233]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5231216869 : Nat.Prime 5231216869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 127, 3432557]
  · decide
  · simp [certP2, certP3, certP127, certP3432557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3514770914811197 : Nat.Prime 3514770914811197 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 167971, 5231216869]
  · decide
  · simp [certP2, certP167971, certP5231216869]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1824 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1824*q^2) := by
  apply repeatCertificate 1824 2 912 241127 576 77460406272 6 [(5,1), (3063174601,1), (3514770914811197,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP3063174601, certP3514770914811197]
  · decide +kernel
private theorem certP17117 : Nat.Prime 17117 := by norm_num
private theorem certP787 : Nat.Prime 787 := by norm_num
private theorem certP40993 : Nat.Prime 40993 := by norm_num
private theorem certP1290459641 : Nat.Prime 1290459641 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 787, 40993]
  · decide
  · simp [certP2, certP5, certP787, certP40993]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP309710313841 : Nat.Prime 309710313841 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 5, 1290459641]
  · decide
  · simp [certP2, certP3, certP5, certP1290459641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4363 : Nat.Prime 4363 := by norm_num
private theorem certP30937 : Nat.Prime 30937 := by norm_num
private theorem certP1619737573 : Nat.Prime 1619737573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 4363, 30937]
  · decide
  · simp [certP2, certP3, certP4363, certP30937]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15180180534157 : Nat.Prime 15180180534157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 71, 1619737573]
  · decide
  · simp [certP2, certP3, certP11, certP71, certP1619737573]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1825 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1825*q^2) := by
  apply repeatCertificate 1825 1 1825 482254 1440 1140625 3 [(2,4), (569,1), (17117,1), (309710313841,1), (15180180534157,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP569, certP17117, certP309710313841, certP15180180534157]
  · decide +kernel
private theorem certP5683 : Nat.Prime 5683 := by norm_num
private theorem certP1109412529 : Nat.Prime 1109412529 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 2, 3, 7, 7, 83, 5683]
  · decide
  · simp [certP2, certP3, certP7, certP83, certP5683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8447 : Nat.Prime 8447 := by norm_num
private theorem certP47797 : Nat.Prime 47797 := by norm_num
private theorem certP199 : Nat.Prime 199 := by norm_num
private theorem certP541 : Nat.Prime 541 := by norm_num
private theorem certP3677 : Nat.Prime 3677 := by norm_num
private theorem certP11935543 : Nat.Prime 11935543 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 541, 3677]
  · decide
  · simp [certP2, certP3, certP541, certP3677]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4798088287 : Nat.Prime 4798088287 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 67, 11935543]
  · decide
  · simp [certP2, certP3, certP67, certP11935543]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9548195691131 : Nat.Prime 9548195691131 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 199, 4798088287]
  · decide
  · simp [certP2, certP5, certP199, certP4798088287]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP431760061545747768280049 : Nat.Prime 431760061545747768280049 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 8447, 47797, 9548195691131]
  · decide
  · simp [certP2, certP7, certP8447, certP47797, certP9548195691131]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1826 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1826*q^2) := by
  apply repeatCertificate 1826 2 913 241127 820 913 1 [(2,4), (1109412529,1), (431760061545747768280049,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1109412529, certP431760061545747768280049]
  · decide +kernel
private theorem certP142061 : Nat.Prime 142061 := by norm_num
private theorem certP163 : Nat.Prime 163 := by norm_num
private theorem certP21523 : Nat.Prime 21523 := by norm_num
private theorem certP35082491 : Nat.Prime 35082491 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 163, 21523]
  · decide
  · simp [certP2, certP5, certP163, certP21523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15053 : Nat.Prime 15053 := by norm_num
private theorem certP1836467 : Nat.Prime 1836467 := by
  apply prime_of_lucas_residues _ 2 [2, 61, 15053]
  · decide
  · simp [certP2, certP61, certP15053]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3092536175966257 : Nat.Prime 3092536175966257 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 35082491, 1836467]
  · decide
  · simp [certP2, certP3, certP35082491, certP1836467]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1827 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1827*q^2) := by
  apply repeatCertificate 1827 1 1827 482254 1008 28780659747 5 [(2,4), (17,1), (173,1), (569,1), (142061,1), (3092536175966257,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP173, certP569, certP142061, certP3092536175966257]
  · decide +kernel
private theorem certP16747 : Nat.Prime 16747 := by norm_num
private theorem certP69257 : Nat.Prime 69257 := by norm_num
private theorem certP55672654993 : Nat.Prime 55672654993 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 16747, 69257]
  · decide
  · simp [certP2, certP3, certP16747, certP69257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1403951 : Nat.Prime 1403951 := by
  apply prime_of_lucas_residues _ 17 [2, 5, 5, 43, 653]
  · decide
  · simp [certP2, certP5, certP43, certP653]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP54101 : Nat.Prime 54101 := by norm_num
private theorem certP23371633 : Nat.Prime 23371633 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 3, 54101]
  · decide
  · simp [certP2, certP3, certP54101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP659234562028857815041 : Nat.Prime 659234562028857815041 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 109, 1403951, 23371633]
  · decide
  · simp [certP2, certP3, certP5, certP109, certP1403951, certP23371633]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1828 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1828*q^2) := by
  apply repeatCertificate 1828 2 914 241127 912 233984 9 [(55672654993,1), (659234562028857815041,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP55672654993, certP659234562028857815041]
  · decide +kernel
private theorem certP1613 : Nat.Prime 1613 := by norm_num
private theorem certP29761 : Nat.Prime 29761 := by norm_num
private theorem certP650327 : Nat.Prime 650327 := by norm_num
private theorem certP304353037 : Nat.Prime 304353037 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 13, 650327]
  · decide
  · simp [certP2, certP3, certP13, certP650327]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP631 : Nat.Prime 631 := by norm_num
private theorem certP440893 : Nat.Prime 440893 := by norm_num
private theorem certP114619834997 : Nat.Prime 114619834997 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 103, 631, 440893]
  · decide
  · simp [certP2, certP103, certP631, certP440893]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP144420992096221 : Nat.Prime 144420992096221 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 7, 114619834997]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP114619834997]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14442099209622101 : Nat.Prime 14442099209622101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 144420992096221]
  · decide
  · simp [certP2, certP5, certP144420992096221]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP50640862370856578945032911029121841 : Nat.Prime 50640862370856578945032911029121841 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 5, 1613, 29761, 304353037, 14442099209622101]
  · decide
  · simp [certP2, certP3, certP5, certP1613, certP29761, certP304353037, certP14442099209622101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1829 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1829*q^2) := by
  apply repeatCertificate 1829 1 1829 482254 1740 1829 1 [(2,4), (50640862370856578945032911029121841,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP50640862370856578945032911029121841]
  · decide +kernel
private theorem certP48593 : Nat.Prime 48593 := by norm_num
private theorem certP227651 : Nat.Prime 227651 := by norm_num
private theorem certP35387892649 : Nat.Prime 35387892649 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 17, 127, 227651]
  · decide
  · simp [certP2, certP3, certP17, certP127, certP227651]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP523 : Nat.Prime 523 := by norm_num
private theorem certP3015619 : Nat.Prime 3015619 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 31, 31, 523]
  · decide
  · simp [certP2, certP3, certP31, certP523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP52146083749 : Nat.Prime 52146083749 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 131, 3015619]
  · decide
  · simp [certP2, certP3, certP11, certP131, certP3015619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1830 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1830*q^2) := by
  apply repeatCertificate 1830 2 915 241127 480 46321875 5 [(2,4), (53,1), (48593,1), (35387892649,1), (52146083749,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP48593, certP35387892649, certP52146083749]
  · decide +kernel
private theorem certP1097 : Nat.Prime 1097 := by norm_num
private theorem certP58909 : Nat.Prime 58909 := by norm_num
private theorem certP28817 : Nat.Prime 28817 := by norm_num
private theorem certP4153 : Nat.Prime 4153 := by norm_num
private theorem certP421679009 : Nat.Prime 421679009 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 19, 167, 4153]
  · decide
  · simp [certP2, certP19, certP167, certP4153]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP271853894980641317 : Nat.Prime 271853894980641317 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 17, 47, 28817, 421679009]
  · decide
  · simp [certP2, certP7, certP17, certP47, certP28817, certP421679009]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8155616849419239511 : Nat.Prime 8155616849419239511 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 5, 271853894980641317]
  · decide
  · simp [certP2, certP3, certP5, certP271853894980641317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5806799196786498531833 : Nat.Prime 5806799196786498531833 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 89, 8155616849419239511]
  · decide
  · simp [certP2, certP89, certP8155616849419239511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1831 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1831*q^2) := by
  apply repeatCertificate 1831 1 1831 482254 1830 1831 1 [(2,4), (13,1), (89,1), (137,1), (1097,1), (58909,1), (5806799196786498531833,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP89, certP137, certP1097, certP58909, certP5806799196786498531833]
  · decide +kernel
private theorem certP1579 : Nat.Prime 1579 := by norm_num
private theorem certP16561 : Nat.Prime 16561 := by norm_num
private theorem certP2980981 : Nat.Prime 2980981 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 16561]
  · decide
  · simp [certP2, certP3, certP5, certP16561]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP107315317 : Nat.Prime 107315317 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 2980981]
  · decide
  · simp [certP2, certP3, certP2980981]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1717045073 : Nat.Prime 1717045073 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 107315317]
  · decide
  · simp [certP2, certP107315317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1327 : Nat.Prime 1327 := by norm_num
private theorem certP3444893 : Nat.Prime 3444893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 59, 1327]
  · decide
  · simp [certP2, certP11, certP59, certP1327]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP709 : Nat.Prime 709 := by norm_num
private theorem certP8861 : Nat.Prime 8861 := by norm_num
private theorem certP12564899 : Nat.Prime 12564899 := by
  apply prime_of_lucas_residues _ 2 [2, 709, 8861]
  · decide
  · simp [certP2, certP709, certP8861]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP148643673731017171807823 : Nat.Prime 148643673731017171807823 := by
  apply prime_of_lucas_residues _ 5 [2, 1717045073, 3444893, 12564899]
  · decide
  · simp [certP2, certP1717045073, certP3444893, certP12564899]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2303897269821646337817167506873 : Nat.Prime 2303897269821646337817167506873 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 409, 1579, 148643673731017171807823]
  · decide
  · simp [certP2, certP3, certP409, certP1579, certP148643673731017171807823]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1832 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1832*q^2) := by
  apply repeatCertificate 1832 2 916 241127 912 3751936 7 [(2303897269821646337817167506873,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2303897269821646337817167506873]
  · decide +kernel
private theorem certP4877 : Nat.Prime 4877 := by norm_num
private theorem certP19469 : Nat.Prime 19469 := by norm_num
private theorem certP98573 : Nat.Prime 98573 := by norm_num
private theorem certP12691381 : Nat.Prime 12691381 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 13, 53, 307]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP53, certP307]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP491 : Nat.Prime 491 := by norm_num
private theorem certP4663 : Nat.Prime 4663 := by norm_num
private theorem certP81373 : Nat.Prime 81373 := by norm_num
private theorem certP1490449350473 : Nat.Prime 1490449350473 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 491, 4663, 81373]
  · decide
  · simp [certP2, certP491, certP4663, certP81373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1833 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1833*q^2) := by
  apply repeatCertificate 1833 1 1833 482254 1104 148473 5 [(2,4), (4877,1), (19469,1), (98573,1), (12691381,1), (1490449350473,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP4877, certP19469, certP98573, certP12691381, certP1490449350473]
  · decide +kernel
private theorem certP16453 : Nat.Prime 16453 := by norm_num
private theorem certP8867 : Nat.Prime 8867 := by norm_num
private theorem certP3316259 : Nat.Prime 3316259 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 17, 8867]
  · decide
  · simp [certP2, certP11, certP17, certP8867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP292309 : Nat.Prime 292309 := by norm_num
private theorem certP1915469307629 : Nat.Prime 1915469307629 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 79, 89, 233, 292309]
  · decide
  · simp [certP2, certP79, certP89, certP233, certP292309]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP91942526766193 : Nat.Prime 91942526766193 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 1915469307629]
  · decide
  · simp [certP2, certP3, certP1915469307629]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7214057786070898700812421 : Nat.Prime 7214057786070898700812421 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 7, 13, 13, 3316259, 91942526766193]
  · decide
  · simp [certP2, certP5, certP7, certP13, certP3316259, certP91942526766193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1834 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1834*q^2) := by
  apply repeatCertificate 1834 2 917 241127 780 917 1 [(2,4), (37,1), (101,1), (16453,1), (7214057786070898700812421,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP101, certP16453, certP7214057786070898700812421]
  · decide +kernel
private theorem certP521 : Nat.Prime 521 := by norm_num
private theorem certP22573 : Nat.Prime 22573 := by norm_num
private theorem certP32579 : Nat.Prime 32579 := by norm_num
private theorem certP2736637 : Nat.Prime 2736637 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 32579]
  · decide
  · simp [certP2, certP3, certP7, certP32579]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP98389 : Nat.Prime 98389 := by norm_num
private theorem certP7459 : Nat.Prime 7459 := by norm_num
private theorem certP134213 : Nat.Prime 134213 := by norm_num
private theorem certP2708962439503 : Nat.Prime 2708962439503 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 11, 41, 7459, 134213]
  · decide
  · simp [certP2, certP3, certP11, certP41, certP7459, certP134213]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP938193011220117547841 : Nat.Prime 938193011220117547841 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 5, 11, 98389, 2708962439503]
  · decide
  · simp [certP2, certP5, certP11, certP98389, certP2708962439503]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1835 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1835*q^2) := by
  apply repeatCertificate 1835 1 1835 482254 1464 1835 1 [(2,4), (521,1), (22573,1), (2736637,1), (938193011220117547841,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP521, certP22573, certP2736637, certP938193011220117547841]
  · decide +kernel
private theorem certP397 : Nat.Prime 397 := by norm_num
private theorem certP1973 : Nat.Prime 1973 := by norm_num
private theorem certP59809 : Nat.Prime 59809 := by norm_num
private theorem certP11933 : Nat.Prime 11933 := by norm_num
private theorem certP13649 : Nat.Prime 13649 := by norm_num
private theorem certP419 : Nat.Prime 419 := by norm_num
private theorem certP72704881 : Nat.Prime 72704881 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 3, 5, 241, 419]
  · decide
  · simp [certP2, certP3, certP5, certP241, certP419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1836 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1836*q^2) := by
  apply repeatCertificate 1836 2 918 241127 576 1541887488 9 [(5,1), (397,1), (1973,1), (59809,1), (11933,1), (13649,1), (72704881,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP397, certP1973, certP59809, certP11933, certP13649, certP72704881]
  · decide +kernel
private theorem certP1013 : Nat.Prime 1013 := by norm_num
private theorem certP1511 : Nat.Prime 1511 := by norm_num
private theorem certP6763 : Nat.Prime 6763 := by norm_num
private theorem certP56346976003 : Nat.Prime 56346976003 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 919, 1511, 6763]
  · decide
  · simp [certP2, certP3, certP919, certP1511, certP6763]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP431 : Nat.Prime 431 := by norm_num
private theorem certP361927 : Nat.Prime 361927 := by norm_num
private theorem certP3252999877 : Nat.Prime 3252999877 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 3, 7, 107, 361927]
  · decide
  · simp [certP2, certP3, certP7, certP107, certP361927]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP32529998771 : Nat.Prime 32529998771 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 3252999877]
  · decide
  · simp [certP2, certP5, certP3252999877]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP108518124100129741 : Nat.Prime 108518124100129741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 43, 431, 32529998771]
  · decide
  · simp [certP2, certP3, certP5, certP43, certP431, certP32529998771]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP43365226410303679353844088241517 : Nat.Prime 43365226410303679353844088241517 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 197, 56346976003, 108518124100129741]
  · decide
  · simp [certP2, certP3, certP197, certP56346976003, certP108518124100129741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1837 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1837*q^2) := by
  apply repeatCertificate 1837 1 1837 482254 1660 1837 1 [(2,4), (1013,1), (43365226410303679353844088241517,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1013, certP43365226410303679353844088241517]
  · decide +kernel
private theorem certP410353 : Nat.Prime 410353 := by norm_num
private theorem certP3581 : Nat.Prime 3581 := by norm_num
private theorem certP2617 : Nat.Prime 2617 := by norm_num
private theorem certP3218911 : Nat.Prime 3218911 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 41, 2617]
  · decide
  · simp [certP2, certP3, certP5, certP41, certP2617]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP118488113911 : Nat.Prime 118488113911 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5, 409, 3218911]
  · decide
  · simp [certP2, certP3, certP5, certP409, certP3218911]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP513753021653721665129 : Nat.Prime 513753021653721665129 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 29, 307, 3581, 118488113911]
  · decide
  · simp [certP2, certP17, certP29, certP307, certP3581, certP118488113911]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1838 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1838*q^2) := by
  apply repeatCertificate 1838 2 919 241127 918 919 1 [(2,4), (13,1), (41,1), (53,1), (101,1), (410353,1), (513753021653721665129,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP41, certP53, certP101, certP410353, certP513753021653721665129]
  · decide +kernel
private theorem certP1409 : Nat.Prime 1409 := by norm_num
private theorem certP601 : Nat.Prime 601 := by norm_num
private theorem certP1559 : Nat.Prime 1559 := by norm_num
private theorem certP69473 : Nat.Prime 69473 := by norm_num
private theorem certP5647 : Nat.Prime 5647 := by norm_num
private theorem certP7487923 : Nat.Prime 7487923 := by
  apply prime_of_lucas_residues _ 28 [2, 3, 13, 17, 5647]
  · decide
  · simp [certP2, certP3, certP13, certP17, certP5647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4161667796633 : Nat.Prime 4161667796633 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 69473, 7487923]
  · decide
  · simp [certP2, certP69473, certP7487923]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2012045042085776868253 : Nat.Prime 2012045042085776868253 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 43, 601, 1559, 4161667796633]
  · decide
  · simp [certP2, certP3, certP43, certP601, certP1559, certP4161667796633]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1839 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1839*q^2) := by
  apply repeatCertificate 1839 1 1839 482254 1224 148959 5 [(2,4), (5,1), (53,1), (61,1), (1409,1), (5009,1), (2012045042085776868253,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP53, certP61, certP1409, certP5009, certP2012045042085776868253]
  · decide +kernel
private theorem certP23357 : Nat.Prime 23357 := by norm_num
private theorem certP86654471 : Nat.Prime 86654471 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 7, 53, 23357]
  · decide
  · simp [certP2, certP5, certP7, certP53, certP23357]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP173308943 : Nat.Prime 173308943 := by
  apply prime_of_lucas_residues _ 5 [2, 86654471]
  · decide
  · simp [certP2, certP86654471]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24229 : Nat.Prime 24229 := by norm_num
private theorem certP7121 : Nat.Prime 7121 := by norm_num
private theorem certP28640663 : Nat.Prime 28640663 := by
  apply prime_of_lucas_residues _ 5 [2, 2011, 7121]
  · decide
  · simp [certP2, certP2011, certP7121]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP57281327 : Nat.Prime 57281327 := by
  apply prime_of_lucas_residues _ 5 [2, 28640663]
  · decide
  · simp [certP2, certP28640663]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP139651875227 : Nat.Prime 139651875227 := by
  apply prime_of_lucas_residues _ 2 [2, 23, 53, 57281327]
  · decide
  · simp [certP2, certP23, certP53, certP57281327]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP656423305265746703 : Nat.Prime 656423305265746703 := by
  apply prime_of_lucas_residues _ 5 [2, 97, 24229, 139651875227]
  · decide
  · simp [certP2, certP97, certP24229, certP139651875227]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5460673401416298969727916593 : Nat.Prime 5460673401416298969727916593 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 173308943, 656423305265746703]
  · decide
  · simp [certP2, certP3, certP173308943, certP656423305265746703]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1840 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1840*q^2) := by
  apply repeatCertificate 1840 2 920 241127 704 60293120 7 [(17,1), (5460673401416298969727916593,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP5460673401416298969727916593]
  · decide +kernel
private theorem certP14653 : Nat.Prime 14653 := by norm_num
private theorem certP95177 : Nat.Prime 95177 := by norm_num
private theorem certP1459 : Nat.Prime 1459 := by norm_num
private theorem certP23557 : Nat.Prime 23557 := by norm_num
private theorem certP412435957 : Nat.Prime 412435957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1459, 23557]
  · decide
  · simp [certP2, certP3, certP1459, certP23557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3460201 : Nat.Prime 3460201 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 5, 73, 79]
  · decide
  · simp [certP2, certP3, certP5, certP73, certP79]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP9035093 : Nat.Prime 9035093 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 17, 47, 257]
  · decide
  · simp [certP2, certP11, certP17, certP47, certP257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP375158854004317 : Nat.Prime 375158854004317 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3460201, 9035093]
  · decide
  · simp [certP2, certP3, certP3460201, certP9035093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1841 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1841*q^2) := by
  apply repeatCertificate 1841 1 1841 482254 1572 1841 1 [(2,4), (173,1), (14653,1), (95177,1), (412435957,1), (375158854004317,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP173, certP14653, certP95177, certP412435957, certP375158854004317]
  · decide +kernel
private theorem certP23117 : Nat.Prime 23117 := by norm_num
private theorem certP169428654061 : Nat.Prime 169428654061 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 23, 47, 113, 23117]
  · decide
  · simp [certP2, certP3, certP5, certP23, certP47, certP113, certP23117]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15901 : Nat.Prime 15901 := by norm_num
private theorem certP16931 : Nat.Prime 16931 := by norm_num
private theorem certP942311737 : Nat.Prime 942311737 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 773, 16931]
  · decide
  · simp [certP2, certP3, certP773, certP16931]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP433927921013871521 : Nat.Prime 433927921013871521 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 181, 15901, 942311737]
  · decide
  · simp [certP2, certP5, certP181, certP15901, certP942311737]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1842 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1842*q^2) := by
  apply repeatCertificate 1842 2 921 241127 612 74601 5 [(2,4), (53,1), (169428654061,1), (433927921013871521,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP169428654061, certP433927921013871521]
  · decide +kernel
private theorem certP81421 : Nat.Prime 81421 := by norm_num
private theorem certP115292137 : Nat.Prime 115292137 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 59, 81421]
  · decide
  · simp [certP2, certP3, certP59, certP81421]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP350411 : Nat.Prime 350411 := by norm_num
private theorem certP2963075417 : Nat.Prime 2963075417 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 151, 350411]
  · decide
  · simp [certP2, certP7, certP151, certP350411]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP122029 : Nat.Prime 122029 := by norm_num
private theorem certP13911307 : Nat.Prime 13911307 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 19, 122029]
  · decide
  · simp [certP2, certP3, certP19, certP122029]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP599 : Nat.Prime 599 := by norm_num
private theorem certP17974793 : Nat.Prime 17974793 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 11, 31, 599]
  · decide
  · simp [certP2, certP11, certP31, certP599]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2000422909475609 : Nat.Prime 2000422909475609 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13911307, 17974793]
  · decide
  · simp [certP2, certP13911307, certP17974793]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1843 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1843*q^2) := by
  apply repeatCertificate 1843 1 1843 482254 1728 1843 1 [(2,4), (73,1), (115292137,1), (2963075417,1), (2000422909475609,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP115292137, certP2963075417, certP2000422909475609]
  · decide +kernel
private theorem certP1997 : Nat.Prime 1997 := by norm_num
private theorem certP6203 : Nat.Prime 6203 := by norm_num
private theorem certP27763 : Nat.Prime 27763 := by norm_num
private theorem certP2066566669 : Nat.Prime 2066566669 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 6203, 27763]
  · decide
  · simp [certP2, certP3, certP6203, certP27763]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP383 : Nat.Prime 383 := by norm_num
private theorem certP211501 : Nat.Prime 211501 := by norm_num
private theorem certP13564267658351 : Nat.Prime 13564267658351 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 5, 17, 197, 383, 211501]
  · decide
  · simp [certP2, certP5, certP17, certP197, certP383, certP211501]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2604339390403393 : Nat.Prime 2604339390403393 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 3, 13564267658351]
  · decide
  · simp [certP2, certP3, certP13564267658351]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP86112655663542887012926673 : Nat.Prime 86112655663542887012926673 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2066566669, 2604339390403393]
  · decide
  · simp [certP2, certP2066566669, certP2604339390403393]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1844 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1844*q^2) := by
  apply repeatCertificate 1844 2 922 241127 920 236032 9 [(13,1), (17,1), (1997,1), (86112655663542887012926673,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP17, certP1997, certP86112655663542887012926673]
  · decide +kernel
private theorem certP433877 : Nat.Prime 433877 := by norm_num
private theorem certP293 : Nat.Prime 293 := by norm_num
private theorem certP275521 : Nat.Prime 275521 := by norm_num
private theorem certP456611 : Nat.Prime 456611 := by norm_num
private theorem certP19177663 : Nat.Prime 19177663 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 456611]
  · decide
  · simp [certP2, certP3, certP7, certP456611]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP151720436953464023 : Nat.Prime 151720436953464023 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 7, 293, 275521, 19177663]
  · decide
  · simp [certP2, certP7, certP293, certP275521, certP19177663]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1585782007037605968397 : Nat.Prime 1585782007037605968397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 67, 151720436953464023]
  · decide
  · simp [certP2, certP3, certP13, certP67, certP151720436953464023]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1845 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1845*q^2) := by
  apply repeatCertificate 1845 1 1845 482254 960 467015625 6 [(2,4), (61,1), (433877,1), (1585782007037605968397,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP433877, certP1585782007037605968397]
  · decide +kernel
private theorem certP30881 : Nat.Prime 30881 := by norm_num
private theorem certP12309509 : Nat.Prime 12309509 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 67, 1997]
  · decide
  · simp [certP2, certP23, certP67, certP1997]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP819473 : Nat.Prime 819473 := by norm_num
private theorem certP975901 : Nat.Prime 975901 := by norm_num
private theorem certP36429876658625314537 : Nat.Prime 36429876658625314537 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 2, 3, 3, 7, 19, 67, 71, 819473, 975901]
  · decide
  · simp [certP2, certP3, certP7, certP19, certP67, certP71, certP819473, certP975901]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1846 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1846*q^2) := by
  apply repeatCertificate 1846 2 923 241127 840 923 1 [(2,4), (37,1), (30881,1), (12309509,1), (36429876658625314537,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP30881, certP12309509, certP36429876658625314537]
  · decide +kernel
private theorem certP7393 : Nat.Prime 7393 := by norm_num
private theorem certP1931 : Nat.Prime 1931 := by norm_num
private theorem certP19823647 : Nat.Prime 19823647 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 29, 59, 1931]
  · decide
  · simp [certP2, certP3, certP29, certP59, certP1931]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP61730836759 : Nat.Prime 61730836759 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 173, 19823647]
  · decide
  · simp [certP2, certP3, certP173, certP19823647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP38335590397380109 : Nat.Prime 38335590397380109 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 7393, 61730836759]
  · decide
  · simp [certP2, certP3, certP7, certP7393, certP61730836759]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1669 : Nat.Prime 1669 := by norm_num
private theorem certP4993 : Nat.Prime 4993 := by norm_num
private theorem certP37963 : Nat.Prime 37963 := by norm_num
private theorem certP799518774463 : Nat.Prime 799518774463 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 19, 37, 4993, 37963]
  · decide
  · simp [certP2, certP3, certP19, certP37, certP4993, certP37963]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1606613788832811389 : Nat.Prime 1606613788832811389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 43, 1669, 799518774463]
  · decide
  · simp [certP2, certP7, certP43, certP1669, certP799518774463]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1847 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1847*q^2) := by
  apply repeatCertificate 1847 1 1847 482254 1846 1847 1 [(2,4), (38335590397380109,1), (1606613788832811389,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP38335590397380109, certP1606613788832811389]
  · decide +kernel
private theorem certP29879 : Nat.Prime 29879 := by norm_num
private theorem certP3107417 : Nat.Prime 3107417 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 29879]
  · decide
  · simp [certP2, certP13, certP29879]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5903 : Nat.Prime 5903 := by norm_num
private theorem certP899491 : Nat.Prime 899491 := by norm_num
private theorem certP52170479 : Nat.Prime 52170479 := by
  apply prime_of_lucas_residues _ 7 [2, 29, 899491]
  · decide
  · simp [certP2, certP29, certP899491]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP104340959 : Nat.Prime 104340959 := by
  apply prime_of_lucas_residues _ 7 [2, 52170479]
  · decide
  · simp [certP2, certP52170479]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12520915081 : Nat.Prime 12520915081 := by
  apply prime_of_lucas_residues _ 21 [2, 2, 2, 3, 5, 104340959]
  · decide
  · simp [certP2, certP3, certP5, certP104340959]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP48485590890381809 : Nat.Prime 48485590890381809 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 41, 5903, 12520915081]
  · decide
  · simp [certP2, certP41, certP5903, certP12520915081]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1848 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1848*q^2) := by
  apply repeatCertificate 1848 2 924 241127 480 306561024 7 [(13,1), (41,1), (149,1), (3107417,1), (48485590890381809,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP41, certP149, certP3107417, certP48485590890381809]
  · decide +kernel
private theorem certP167381 : Nat.Prime 167381 := by norm_num
private theorem certP65656201537 : Nat.Prime 65656201537 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 3, 3, 3, 227, 167381]
  · decide
  · simp [certP2, certP3, certP227, certP167381]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP857 : Nat.Prime 857 := by norm_num
private theorem certP1481 : Nat.Prime 1481 := by norm_num
private theorem certP1473869 : Nat.Prime 1473869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 19, 41, 43]
  · decide
  · simp [certP2, certP11, certP19, certP41, certP43]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37413191811461 : Nat.Prime 37413191811461 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 857, 1481, 1473869]
  · decide
  · simp [certP2, certP5, certP857, certP1481, certP1473869]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1849 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1849*q^2) := by
  apply repeatCertificate 1849 1 1849 482254 1806 6321363049 3 [(2,4), (5,1), (37,2), (65656201537,1), (37413191811461,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP37, certP65656201537, certP37413191811461]
  · decide +kernel
private theorem certP4021 : Nat.Prime 4021 := by norm_num
private theorem certP18869 : Nat.Prime 18869 := by norm_num
private theorem certP542068633 : Nat.Prime 542068633 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 3, 3, 7, 19, 18869]
  · decide
  · simp [certP2, certP3, certP7, certP19, certP18869]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP761 : Nat.Prime 761 := by norm_num
private theorem certP21163411 : Nat.Prime 21163411 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 5, 103, 761]
  · decide
  · simp [certP2, certP3, certP5, certP103, certP761]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6047 : Nat.Prime 6047 := by norm_num
private theorem certP1427093 : Nat.Prime 1427093 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 59, 6047]
  · decide
  · simp [certP2, certP59, certP6047]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1691320718876489 : Nat.Prime 1691320718876489 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 21163411, 1427093]
  · decide
  · simp [certP2, certP7, certP21163411, certP1427093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1850 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1850*q^2) := by
  apply repeatCertificate 1850 2 925 241127 720 578125 3 [(2,4), (173,1), (4021,1), (542068633,1), (1691320718876489,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP173, certP4021, certP542068633, certP1691320718876489]
  · decide +kernel
private theorem certP139 : Nat.Prime 139 := by norm_num
private theorem certP15991 : Nat.Prime 15991 := by norm_num
private theorem certP8890997 : Nat.Prime 8890997 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 139, 15991]
  · decide
  · simp [certP2, certP139, certP15991]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP78259 : Nat.Prime 78259 := by norm_num
private theorem certP1408663 : Nat.Prime 1408663 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 78259]
  · decide
  · simp [certP2, certP3, certP78259]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP165811 : Nat.Prime 165811 := by norm_num
private theorem certP4647871 : Nat.Prime 4647871 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5, 43, 1201]
  · decide
  · simp [certP2, certP3, certP5, certP43, certP1201]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31140735701 : Nat.Prime 31140735701 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 5, 5, 67, 4647871]
  · decide
  · simp [certP2, certP5, certP67, certP4647871]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP74016136661051521924229569 : Nat.Prime 74016136661051521924229569 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 2, 3, 53, 1408663, 165811, 31140735701]
  · decide
  · simp [certP2, certP3, certP53, certP1408663, certP165811, certP31140735701]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1851 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1851*q^2) := by
  apply repeatCertificate 1851 1 1851 482254 1232 1851 1 [(2,4), (29,1), (8890997,1), (74016136661051521924229569,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP8890997, certP74016136661051521924229569]
  · decide +kernel
private theorem certP4657 : Nat.Prime 4657 := by norm_num
private theorem certP6361 : Nat.Prime 6361 := by norm_num
private theorem certP15361 : Nat.Prime 15361 := by norm_num
private theorem certP51349 : Nat.Prime 51349 := by norm_num
private theorem certP32041777 : Nat.Prime 32041777 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 3, 13, 51349]
  · decide
  · simp [certP2, certP3, certP13, certP51349]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP190297 : Nat.Prime 190297 := by norm_num
private theorem certP26260987 : Nat.Prime 26260987 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 23, 190297]
  · decide
  · simp [certP2, certP3, certP23, certP190297]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP157565923 : Nat.Prime 157565923 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 26260987]
  · decide
  · simp [certP2, certP3, certP26260987]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP331518701993 : Nat.Prime 331518701993 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 263, 157565923]
  · decide
  · simp [certP2, certP263, certP157565923]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1852 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1852*q^2) := by
  apply repeatCertificate 1852 2 926 241127 924 1896448 12 [(4657,1), (6361,1), (15361,1), (32041777,1), (331518701993,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP4657, certP6361, certP15361, certP32041777, certP331518701993]
  · decide +kernel
private theorem certP3929 : Nat.Prime 3929 := by norm_num
private theorem certP149953 : Nat.Prime 149953 := by norm_num
private theorem certP213481 : Nat.Prime 213481 := by norm_num
private theorem certP415860989 : Nat.Prime 415860989 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 487, 213481]
  · decide
  · simp [certP2, certP487, certP213481]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3527 : Nat.Prime 3527 := by norm_num
private theorem certP797 : Nat.Prime 797 := by norm_num
private theorem certP983 : Nat.Prime 983 := by norm_num
private theorem certP45440159 : Nat.Prime 45440159 := by
  apply prime_of_lucas_residues _ 7 [2, 29, 797, 983]
  · decide
  · simp [certP2, certP29, certP797, certP983]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP189436115017327 : Nat.Prime 189436115017327 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 197, 3527, 45440159]
  · decide
  · simp [certP2, certP3, certP197, certP3527, certP45440159]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1136616690103963 : Nat.Prime 1136616690103963 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 189436115017327]
  · decide
  · simp [certP2, certP3, certP189436115017327]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP204591004218713341 : Nat.Prime 204591004218713341 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 1136616690103963]
  · decide
  · simp [certP2, certP3, certP5, certP1136616690103963]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1853 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1853*q^2) := by
  apply repeatCertificate 1853 1 1853 482254 1728 1853 1 [(2,4), (3929,1), (149953,1), (415860989,1), (204591004218713341,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP3929, certP149953, certP415860989, certP204591004218713341]
  · decide +kernel
private theorem certP32009 : Nat.Prime 32009 := by norm_num
private theorem certP45757 : Nat.Prime 45757 := by norm_num
private theorem certP8228293 : Nat.Prime 8228293 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 19, 151, 239]
  · decide
  · simp [certP2, certP3, certP19, certP151, certP239]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP587 : Nat.Prime 587 := by norm_num
private theorem certP5933370173 : Nat.Prime 5933370173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 37, 163, 419, 587]
  · decide
  · simp [certP2, certP37, certP163, certP419, certP587]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1854 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1854*q^2) := by
  apply repeatCertificate 1854 2 927 241127 612 6082047 5 [(2,4), (5,1), (137,1), (32009,1), (45757,1), (8228293,1), (5933370173,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP137, certP32009, certP45757, certP8228293, certP5933370173]
  · decide +kernel
private theorem certP1031 : Nat.Prime 1031 := by norm_num
private theorem certP6359 : Nat.Prime 6359 := by norm_num
private theorem certP2014357522993 : Nat.Prime 2014357522993 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 37, 173, 1031, 6359]
  · decide
  · simp [certP2, certP3, certP37, certP173, certP1031, certP6359]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8057430091973 : Nat.Prime 8057430091973 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2014357522993]
  · decide
  · simp [certP2, certP2014357522993]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP32887 : Nat.Prime 32887 := by norm_num
private theorem certP1183933 : Nat.Prime 1183933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 32887]
  · decide
  · simp [certP2, certP3, certP32887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP947 : Nat.Prime 947 := by norm_num
private theorem certP872041 : Nat.Prime 872041 := by norm_num
private theorem certP41291141351 : Nat.Prime 41291141351 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 5, 947, 872041]
  · decide
  · simp [certP2, certP5, certP947, certP872041]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15643502352996314561 : Nat.Prime 15643502352996314561 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 5, 1183933, 41291141351]
  · decide
  · simp [certP2, certP5, certP1183933, certP41291141351]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1855 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1855*q^2) := by
  apply repeatCertificate 1855 1 1855 482254 1248 1855 1 [(2,4), (157,1), (8057430091973,1), (15643502352996314561,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP157, certP8057430091973, certP15643502352996314561]
  · decide +kernel
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP58477 : Nat.Prime 58477 := by norm_num
private theorem certP6917 : Nat.Prime 6917 := by norm_num
private theorem certP86201 : Nat.Prime 86201 := by norm_num
private theorem certP4827257 : Nat.Prime 4827257 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 86201]
  · decide
  · simp [certP2, certP7, certP86201]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4217 : Nat.Prime 4217 := by norm_num
private theorem certP45062863 : Nat.Prime 45062863 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 13, 137, 4217]
  · decide
  · simp [certP2, certP3, certP13, certP137, certP4217]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6018620617065693389 : Nat.Prime 6018620617065693389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 6917, 4827257, 45062863]
  · decide
  · simp [certP2, certP6917, certP4827257, certP45062863]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1856 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1856*q^2) := by
  apply repeatCertificate 1856 2 928 241127 896 15569256448 6 [(5,1), (317,1), (58477,1), (6018620617065693389,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP317, certP58477, certP6018620617065693389]
  · decide +kernel
theorem range1793_1856 (s : ℕ) (lo : 1793 ≤ s) (hi : s ≤ 1856) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row1793
  · exact row1794
  · exact row1795
  · exact row1796
  · exact row1797
  · exact row1798
  · exact row1799
  · exact row1800
  · exact row1801
  · exact row1802
  · exact row1803
  · exact row1804
  · exact row1805
  · exact row1806
  · exact row1807
  · exact row1808
  · exact row1809
  · exact row1810
  · exact row1811
  · exact row1812
  · exact row1813
  · exact row1814
  · exact row1815
  · exact row1816
  · exact row1817
  · exact row1818
  · exact row1819
  · exact row1820
  · exact row1821
  · exact row1822
  · exact row1823
  · exact row1824
  · exact row1825
  · exact row1826
  · exact row1827
  · exact row1828
  · exact row1829
  · exact row1830
  · exact row1831
  · exact row1832
  · exact row1833
  · exact row1834
  · exact row1835
  · exact row1836
  · exact row1837
  · exact row1838
  · exact row1839
  · exact row1840
  · exact row1841
  · exact row1842
  · exact row1843
  · exact row1844
  · exact row1845
  · exact row1846
  · exact row1847
  · exact row1848
  · exact row1849
  · exact row1850
  · exact row1851
  · exact row1852
  · exact row1853
  · exact row1854
  · exact row1855
  · exact row1856
end TotientCounterexample.RepeatedRange_1793_1856
#print axioms TotientCounterexample.RepeatedRange_1793_1856.range1793_1856
