import Repeated
namespace TotientCounterexample.RepeatedRange_1601_1664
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
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP449 : Nat.Prime 449 := by norm_num
private theorem certP1679261 : Nat.Prime 1679261 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 11, 17, 449]
  · decide
  · simp [certP2, certP5, certP11, certP17, certP449]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP937 : Nat.Prime 937 := by norm_num
private theorem certP14723 : Nat.Prime 14723 := by norm_num
private theorem certP82772707 : Nat.Prime 82772707 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 937, 14723]
  · decide
  · simp [certP2, certP3, certP937, certP14723]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP331090829 : Nat.Prime 331090829 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 82772707]
  · decide
  · simp [certP2, certP82772707]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP38923 : Nat.Prime 38923 := by norm_num
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP643 : Nat.Prime 643 := by norm_num
private theorem certP17519 : Nat.Prime 17519 := by norm_num
private theorem certP90117737 : Nat.Prime 90117737 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 643, 17519]
  · decide
  · simp [certP2, certP643, certP17519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3424474007 : Nat.Prime 3424474007 := by
  apply prime_of_lucas_residues _ 5 [2, 19, 90117737]
  · decide
  · simp [certP2, certP19, certP90117737]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1066326414195689 : Nat.Prime 1066326414195689 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 38923, 3424474007]
  · decide
  · simp [certP2, certP38923, certP3424474007]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4806999475194166013 : Nat.Prime 4806999475194166013 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 7, 23, 1066326414195689]
  · decide
  · simp [certP2, certP7, certP23, certP1066326414195689]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1601 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1601*q^2) := by
  apply repeatCertificate 1601 1 1601 482254 1600 1601 1 [(2,4), (13,1), (1679261,1), (331090829,1), (4806999475194166013,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP1679261, certP331090829, certP4806999475194166013]
  · decide +kernel
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP593 : Nat.Prime 593 := by norm_num
private theorem certP73961 : Nat.Prime 73961 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP22651 : Nat.Prime 22651 := by norm_num
private theorem certP31666099 : Nat.Prime 31666099 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 233, 22651]
  · decide
  · simp [certP2, certP3, certP233, certP22651]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP247799 : Nat.Prime 247799 := by norm_num
private theorem certP7433971 : Nat.Prime 7433971 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 247799]
  · decide
  · simp [certP2, certP3, certP5, certP247799]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4291901437586919929 : Nat.Prime 4291901437586919929 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 43, 53, 31666099, 7433971]
  · decide
  · simp [certP2, certP43, certP53, certP31666099, certP7433971]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1602 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1602*q^2) := by
  apply repeatCertificate 1602 2 801 241127 528 64881 3 [(2,4), (37,1), (317,1), (593,1), (73961,1), (4291901437586919929,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP317, certP593, certP73961, certP4291901437586919929]
  · decide +kernel
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP8681 : Nat.Prime 8681 := by norm_num
private theorem certP1481 : Nat.Prime 1481 := by norm_num
private theorem certP57593 : Nat.Prime 57593 := by norm_num
private theorem certP341180933 : Nat.Prime 341180933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1481, 57593]
  · decide
  · simp [certP2, certP1481, certP57593]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1113633671444249 : Nat.Prime 1113633671444249 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 47, 8681, 341180933]
  · decide
  · simp [certP2, certP47, certP8681, certP341180933]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP23813 : Nat.Prime 23813 := by norm_num
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP87083 : Nat.Prime 87083 := by norm_num
private theorem certP33614039 : Nat.Prime 33614039 := by
  apply prime_of_lucas_residues _ 7 [2, 193, 87083]
  · decide
  · simp [certP2, certP193, certP87083]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP67228079 : Nat.Prime 67228079 := by
  apply prime_of_lucas_residues _ 7 [2, 33614039]
  · decide
  · simp [certP2, certP33614039]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP941193107 : Nat.Prime 941193107 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 67228079]
  · decide
  · simp [certP2, certP7, certP67228079]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP362815678025770309 : Nat.Prime 362815678025770309 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 19, 71, 23813, 941193107]
  · decide
  · simp [certP2, certP3, certP19, certP71, certP23813, certP941193107]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1603 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1603*q^2) := by
  apply repeatCertificate 1603 1 1603 482254 1368 1603 1 [(2,4), (53,1), (1113633671444249,1), (362815678025770309,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP1113633671444249, certP362815678025770309]
  · decide +kernel
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP467 : Nat.Prime 467 := by norm_num
private theorem certP1555111 : Nat.Prime 1555111 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 5, 37, 467]
  · decide
  · simp [certP2, certP3, certP5, certP37, certP467]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15551111 : Nat.Prime 15551111 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 1555111]
  · decide
  · simp [certP2, certP5, certP1555111]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP746453329 : Nat.Prime 746453329 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 15551111]
  · decide
  · simp [certP2, certP3, certP15551111]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP41737 : Nat.Prime 41737 := by norm_num
private theorem certP234847 : Nat.Prime 234847 := by norm_num
private theorem certP576179 : Nat.Prime 576179 := by norm_num
private theorem certP12379531846974975953 : Nat.Prime 12379531846974975953 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 137, 41737, 234847, 576179]
  · decide
  · simp [certP2, certP137, certP41737, certP234847, certP576179]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1604 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1604*q^2) := by
  apply repeatCertificate 1604 2 802 241127 800 205312 9 [(13,1), (181,1), (746453329,1), (12379531846974975953,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP181, certP746453329, certP12379531846974975953]
  · decide +kernel
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP6547 : Nat.Prime 6547 := by norm_num
private theorem certP677 : Nat.Prime 677 := by norm_num
private theorem certP8217427 : Nat.Prime 8217427 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 17, 17, 677]
  · decide
  · simp [certP2, certP3, certP7, certP17, certP677]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP32869709 : Nat.Prime 32869709 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 8217427]
  · decide
  · simp [certP2, certP8217427]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP65739419 : Nat.Prime 65739419 := by
  apply prime_of_lucas_residues _ 2 [2, 32869709]
  · decide
  · simp [certP2, certP32869709]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP131478839 : Nat.Prime 131478839 := by
  apply prime_of_lucas_residues _ 7 [2, 65739419]
  · decide
  · simp [certP2, certP65739419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP262957679 : Nat.Prime 262957679 := by
  apply prime_of_lucas_residues _ 19 [2, 131478839]
  · decide
  · simp [certP2, certP131478839]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP117917 : Nat.Prime 117917 := by norm_num
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP3607 : Nat.Prime 3607 := by norm_num
private theorem certP2546543 : Nat.Prime 2546543 := by
  apply prime_of_lucas_residues _ 5 [2, 353, 3607]
  · decide
  · simp [certP2, certP353, certP3607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15415210576353817 : Nat.Prime 15415210576353817 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 23, 31, 117917, 2546543]
  · decide
  · simp [certP2, certP3, certP23, certP31, certP117917, certP2546543]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26963195979207059656892386971737 : Nat.Prime 26963195979207059656892386971737 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 127, 6547, 262957679, 15415210576353817]
  · decide
  · simp [certP2, certP127, certP6547, certP262957679, certP15415210576353817]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1605 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1605*q^2) := by
  apply repeatCertificate 1605 1 1605 482254 848 1605 1 [(2,4), (233,1), (26963195979207059656892386971737,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP233, certP26963195979207059656892386971737]
  · decide +kernel
private theorem certP337 : Nat.Prime 337 := by norm_num
private theorem certP1213 : Nat.Prime 1213 := by norm_num
private theorem certP11719 : Nat.Prime 11719 := by norm_num
private theorem certP523 : Nat.Prime 523 := by norm_num
private theorem certP2347 : Nat.Prime 2347 := by norm_num
private theorem certP424549 : Nat.Prime 424549 := by norm_num
private theorem certP94079 : Nat.Prime 94079 := by norm_num
private theorem certP2812256045572111 : Nat.Prime 2812256045572111 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 2347, 424549, 94079]
  · decide
  · simp [certP2, certP3, certP5, certP2347, certP424549, certP94079]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP191205288538447826891 : Nat.Prime 191205288538447826891 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 13, 523, 2812256045572111]
  · decide
  · simp [certP2, certP5, certP13, certP523, certP2812256045572111]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53777634633169682000055097 : Nat.Prime 53777634633169682000055097 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 11719, 191205288538447826891]
  · decide
  · simp [certP2, certP3, certP11719, certP191205288538447826891]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1606 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1606*q^2) := by
  apply repeatCertificate 1606 2 803 241127 720 803 1 [(2,4), (13,1), (337,1), (1213,1), (53777634633169682000055097,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP337, certP1213, certP53777634633169682000055097]
  · decide +kernel
private theorem certP243137 : Nat.Prime 243137 := by norm_num
private theorem certP410093 : Nat.Prime 410093 := by norm_num
private theorem certP8201861 : Nat.Prime 8201861 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 410093]
  · decide
  · simp [certP2, certP5, certP410093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP589751 : Nat.Prime 589751 := by norm_num
private theorem certP761958293 : Nat.Prime 761958293 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 19, 589751]
  · decide
  · simp [certP2, certP17, certP19, certP589751]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP251 : Nat.Prime 251 := by norm_num
private theorem certP30493 : Nat.Prime 30493 := by norm_num
private theorem certP229612291 : Nat.Prime 229612291 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 251, 30493]
  · decide
  · simp [certP2, certP3, certP5, certP251, certP30493]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1377673747 : Nat.Prime 1377673747 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 229612291]
  · decide
  · simp [certP2, certP3, certP229612291]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5510694989 : Nat.Prime 5510694989 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1377673747]
  · decide
  · simp [certP2, certP1377673747]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1785465176437 : Nat.Prime 1785465176437 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 3, 3, 5510694989]
  · decide
  · simp [certP2, certP3, certP5510694989]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1607 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1607*q^2) := by
  apply repeatCertificate 1607 1 1607 482254 1606 1607 1 [(2,4), (13,1), (243137,1), (8201861,1), (761958293,1), (1785465176437,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP243137, certP8201861, certP761958293, certP1785465176437]
  · decide +kernel
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP3001 : Nat.Prime 3001 := by norm_num
private theorem certP7417 : Nat.Prime 7417 := by norm_num
private theorem certP958541 : Nat.Prime 958541 := by norm_num
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP1088641 : Nat.Prime 1088641 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 7]
  · decide
  · simp [certP2, certP3, certP5, certP7]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP230900756101 : Nat.Prime 230900756101 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 5, 5, 7, 101, 1088641]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP101, certP1088641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1608 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1608*q^2) := by
  apply repeatCertificate 1608 2 804 241127 528 266747904 7 [(29,1), (61,1), (3001,1), (7417,1), (958541,1), (230900756101,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP29, certP61, certP3001, certP7417, certP958541, certP230900756101]
  · decide +kernel
private theorem certP1753 : Nat.Prime 1753 := by norm_num
private theorem certP90749 : Nat.Prime 90749 := by norm_num
private theorem certP1637 : Nat.Prime 1637 := by norm_num
private theorem certP2399 : Nat.Prime 2399 := by norm_num
private theorem certP141377869 : Nat.Prime 141377869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 1637, 2399]
  · decide
  · simp [certP2, certP3, certP1637, certP2399]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1696534429 : Nat.Prime 1696534429 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 141377869]
  · decide
  · simp [certP2, certP3, certP141377869]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP163 : Nat.Prime 163 := by norm_num
private theorem certP541 : Nat.Prime 541 := by norm_num
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP54919 : Nat.Prime 54919 := by norm_num
private theorem certP258558653 : Nat.Prime 258558653 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 11, 107, 54919]
  · decide
  · simp [certP2, certP11, certP107, certP54919]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP547211464739977 : Nat.Prime 547211464739977 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 163, 541, 258558653]
  · decide
  · simp [certP2, certP3, certP163, certP541, certP258558653]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2188845858959909 : Nat.Prime 2188845858959909 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 547211464739977]
  · decide
  · simp [certP2, certP547211464739977]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26266150307518909 : Nat.Prime 26266150307518909 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 2188845858959909]
  · decide
  · simp [certP2, certP3, certP2188845858959909]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1609 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1609*q^2) := by
  apply repeatCertificate 1609 1 1609 482254 1608 1609 1 [(2,4), (5,1), (1753,1), (90749,1), (1696534429,1), (26266150307518909,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP1753, certP90749, certP1696534429, certP26266150307518909]
  · decide +kernel
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP9629 : Nat.Prime 9629 := by norm_num
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP422911 : Nat.Prime 422911 := by norm_num
private theorem certP658895339 : Nat.Prime 658895339 := by
  apply prime_of_lucas_residues _ 2 [2, 19, 41, 422911]
  · decide
  · simp [certP2, certP19, certP41, certP422911]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP60618371189 : Nat.Prime 60618371189 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 658895339]
  · decide
  · simp [certP2, certP23, certP658895339]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1109 : Nat.Prime 1109 := by norm_num
private theorem certP9049 : Nat.Prime 9049 := by norm_num
private theorem certP1565513197 : Nat.Prime 1565513197 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 3, 13, 1109, 9049]
  · decide
  · simp [certP2, certP3, certP13, certP1109, certP9049]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27221143469437 : Nat.Prime 27221143469437 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 3, 7, 23, 1565513197]
  · decide
  · simp [certP2, certP3, certP7, certP23, certP1565513197]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1610 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1610*q^2) := by
  apply repeatCertificate 1610 2 805 241127 528 805 1 [(2,4), (101,1), (113,1), (9629,1), (60618371189,1), (27221143469437,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP101, certP113, certP9629, certP60618371189, certP27221143469437]
  · decide +kernel
private theorem certP569 : Nat.Prime 569 := by norm_num
private theorem certP5521 : Nat.Prime 5521 := by norm_num
private theorem certP881 : Nat.Prime 881 := by norm_num
private theorem certP1733 : Nat.Prime 1733 := by norm_num
private theorem certP2259624041 : Nat.Prime 2259624041 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 37, 881, 1733]
  · decide
  · simp [certP2, certP5, certP37, certP881, certP1733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP439 : Nat.Prime 439 := by norm_num
private theorem certP863 : Nat.Prime 863 := by norm_num
private theorem certP7459 : Nat.Prime 7459 := by norm_num
private theorem certP378669844643 : Nat.Prime 378669844643 := by
  apply prime_of_lucas_residues _ 2 [2, 67, 439, 863, 7459]
  · decide
  · simp [certP2, certP67, certP439, certP863, certP7459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4544038135717 : Nat.Prime 4544038135717 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 378669844643]
  · decide
  · simp [certP2, certP3, certP378669844643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18176152542869 : Nat.Prime 18176152542869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 4544038135717]
  · decide
  · simp [certP2, certP4544038135717]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1611 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1611*q^2) := by
  apply repeatCertificate 1611 1 1611 482254 1068 130491 3 [(2,4), (17,1), (61,1), (569,1), (5521,1), (2259624041,1), (18176152542869,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP61, certP569, certP5521, certP2259624041, certP18176152542869]
  · decide +kernel
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP1553 : Nat.Prime 1553 := by norm_num
private theorem certP59369 : Nat.Prime 59369 := by norm_num
private theorem certP211 : Nat.Prime 211 := by norm_num
private theorem certP7573 : Nat.Prime 7573 := by norm_num
private theorem certP92009 : Nat.Prime 92009 := by norm_num
private theorem certP1657 : Nat.Prime 1657 := by norm_num
private theorem certP3337199 : Nat.Prime 3337199 := by
  apply prime_of_lucas_residues _ 13 [2, 19, 53, 1657]
  · decide
  · simp [certP2, certP19, certP53, certP1657]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19625594388110690921 : Nat.Prime 19625594388110690921 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 211, 7573, 92009, 3337199]
  · decide
  · simp [certP2, certP5, certP211, certP7573, certP92009, certP3337199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1612 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1612*q^2) := by
  apply repeatCertificate 1612 2 806 241127 720 206336 9 [(37,1), (269,1), (1553,1), (59369,1), (19625594388110690921,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP37, certP269, certP1553, certP59369, certP19625594388110690921]
  · decide +kernel
private theorem certP888721 : Nat.Prime 888721 := by norm_num
private theorem certP1511 : Nat.Prime 1511 := by norm_num
private theorem certP15638851 : Nat.Prime 15638851 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5, 5, 23, 1511]
  · decide
  · simp [certP2, certP3, certP5, certP23, certP1511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP156388511 : Nat.Prime 156388511 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 15638851]
  · decide
  · simp [certP2, certP5, certP15638851]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26273269849 : Nat.Prime 26273269849 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 7, 156388511]
  · decide
  · simp [certP2, certP3, certP7, certP156388511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1050930793961 : Nat.Prime 1050930793961 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 26273269849]
  · decide
  · simp [certP2, certP5, certP26273269849]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP463 : Nat.Prime 463 := by norm_num
private theorem certP13099 : Nat.Prime 13099 := by norm_num
private theorem certP52807 : Nat.Prime 52807 := by norm_num
private theorem certP281833945763921 : Nat.Prime 281833945763921 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 11, 463, 13099, 52807]
  · decide
  · simp [certP2, certP5, certP11, certP463, certP13099, certP52807]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2254671566111369 : Nat.Prime 2254671566111369 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 281833945763921]
  · decide
  · simp [certP2, certP281833945763921]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1613 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1613*q^2) := by
  apply repeatCertificate 1613 1 1613 482254 1612 1613 1 [(2,4), (17,1), (888721,1), (1050930793961,1), (2254671566111369,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP888721, certP1050930793961, certP2254671566111369]
  · decide +kernel
private theorem certP268297 : Nat.Prime 268297 := by norm_num
private theorem certP106245613 : Nat.Prime 106245613 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 11, 268297]
  · decide
  · simp [certP2, certP3, certP11, certP268297]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP6908393 : Nat.Prime 6908393 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 79, 643]
  · decide
  · simp [certP2, certP17, certP79, certP643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3481830073 : Nat.Prime 3481830073 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 7, 6908393]
  · decide
  · simp [certP2, certP3, certP7, certP6908393]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2351 : Nat.Prime 2351 := by norm_num
private theorem certP685591 : Nat.Prime 685591 := by norm_num
private theorem certP889727091433 : Nat.Prime 889727091433 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 23, 2351, 685591]
  · decide
  · simp [certP2, certP3, certP23, certP2351, certP685591]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1614 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1614*q^2) := by
  apply repeatCertificate 1614 2 807 241127 536 807 1 [(2,4), (5,1), (113,1), (106245613,1), (3481830073,1), (889727091433,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP113, certP106245613, certP3481830073, certP889727091433]
  · decide +kernel
private theorem certP3061 : Nat.Prime 3061 := by norm_num
private theorem certP5926097 : Nat.Prime 5926097 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 11, 11, 3061]
  · decide
  · simp [certP2, certP11, certP3061]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP587 : Nat.Prime 587 := by norm_num
private theorem certP1289053 : Nat.Prime 1289053 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 61, 587]
  · decide
  · simp [certP2, certP3, certP61, certP587]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP170063 : Nat.Prime 170063 := by norm_num
private theorem certP162821 : Nat.Prime 162821 := by norm_num
private theorem certP23459 : Nat.Prime 23459 := by norm_num
private theorem certP4081867 : Nat.Prime 4081867 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 29, 23459]
  · decide
  · simp [certP2, certP3, certP29, certP23459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP40818671 : Nat.Prime 40818671 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 4081867]
  · decide
  · simp [certP2, certP5, certP4081867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP39876820985347 : Nat.Prime 39876820985347 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 162821, 40818671]
  · decide
  · simp [certP2, certP3, certP162821, certP40818671]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13563143614462133723 : Nat.Prime 13563143614462133723 := by
  apply prime_of_lucas_residues _ 2 [2, 170063, 39876820985347]
  · decide
  · simp [certP2, certP170063, certP39876820985347]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2237902203603616878340392833 : Nat.Prime 2237902203603616878340392833 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 1289053, 13563143614462133723]
  · decide
  · simp [certP2, certP1289053, certP13563143614462133723]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1615 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1615*q^2) := by
  apply repeatCertificate 1615 1 1615 482254 1152 1615 1 [(2,4), (5926097,1), (2237902203603616878340392833,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5926097, certP2237902203603616878340392833]
  · decide +kernel
private theorem certP4219 : Nat.Prime 4219 := by norm_num
private theorem certP10581253 : Nat.Prime 10581253 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 19, 4219]
  · decide
  · simp [certP2, certP3, certP11, certP19, certP4219]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP521 : Nat.Prime 521 := by norm_num
private theorem certP743 : Nat.Prime 743 := by norm_num
private theorem certP10853 : Nat.Prime 10853 := by norm_num
private theorem certP16223 : Nat.Prime 16223 := by norm_num
private theorem certP2173883 : Nat.Prime 2173883 := by
  apply prime_of_lucas_residues _ 2 [2, 67, 16223]
  · decide
  · simp [certP2, certP67, certP16223]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1509961740737 : Nat.Prime 1509961740737 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 10853, 2173883]
  · decide
  · simp [certP2, certP10853, certP2173883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11690214394490298221 : Nat.Prime 11690214394490298221 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 521, 743, 1509961740737]
  · decide
  · simp [certP2, certP5, certP521, certP743, certP1509961740737]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1616 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1616*q^2) := by
  apply repeatCertificate 1616 2 808 241127 800 52953088 7 [(17,1), (41,1), (10581253,1), (11690214394490298221,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP41, certP10581253, certP11690214394490298221]
  · decide +kernel
private theorem certP45341 : Nat.Prime 45341 := by norm_num
private theorem certP70969 : Nat.Prime 70969 := by norm_num
private theorem certP1381 : Nat.Prime 1381 := by norm_num
private theorem certP13879 : Nat.Prime 13879 := by norm_num
private theorem certP461 : Nat.Prime 461 := by norm_num
private theorem certP857 : Nat.Prime 857 := by norm_num
private theorem certP30816007 : Nat.Prime 30816007 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 13, 461, 857]
  · decide
  · simp [certP2, certP3, certP13, certP461, certP857]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP59064729375229301 : Nat.Prime 59064729375229301 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 1381, 13879, 30816007]
  · decide
  · simp [certP2, certP5, certP1381, certP13879, certP30816007]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1617 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1617*q^2) := by
  apply repeatCertificate 1617 1 1617 482254 840 314475777 5 [(2,4), (13,2), (45341,1), (70969,1), (59064729375229301,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP45341, certP70969, certP59064729375229301]
  · decide +kernel
private theorem certP20333 : Nat.Prime 20333 := by norm_num
private theorem certP56809 : Nat.Prime 56809 := by norm_num
private theorem certP14537 : Nat.Prime 14537 := by norm_num
private theorem certP26166601 : Nat.Prime 26166601 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 5, 5, 14537]
  · decide
  · simp [certP2, certP3, certP5, certP14537]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP883 : Nat.Prime 883 := by norm_num
private theorem certP718087 : Nat.Prime 718087 := by norm_num
private theorem certP5903 : Nat.Prime 5903 := by norm_num
private theorem certP1570199 : Nat.Prime 1570199 := by
  apply prime_of_lucas_residues _ 7 [2, 7, 19, 5903]
  · decide
  · simp [certP2, certP7, certP19, certP5903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11947408428760549 : Nat.Prime 11947408428760549 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 3, 883, 718087, 1570199]
  · decide
  · simp [certP2, certP3, certP883, certP718087, certP1570199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1618 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1618*q^2) := by
  apply repeatCertificate 1618 2 809 241127 808 809 1 [(2,4), (20333,1), (56809,1), (26166601,1), (11947408428760549,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP20333, certP56809, certP26166601, certP11947408428760549]
  · decide +kernel
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP140227 : Nat.Prime 140227 := by norm_num
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP3583 : Nat.Prime 3583 := by norm_num
private theorem certP60144239 : Nat.Prime 60144239 := by
  apply prime_of_lucas_residues _ 11 [2, 7, 11, 109, 3583]
  · decide
  · simp [certP2, certP7, certP11, certP109, certP3583]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP120288479 : Nat.Prime 120288479 := by
  apply prime_of_lucas_residues _ 11 [2, 60144239]
  · decide
  · simp [certP2, certP60144239]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP66763 : Nat.Prime 66763 := by norm_num
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP21173263 : Nat.Prime 21173263 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 11, 17, 113, 167]
  · decide
  · simp [certP2, certP3, certP11, certP17, certP113, certP167]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP254079157 : Nat.Prime 254079157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 21173263]
  · decide
  · simp [certP2, certP3, certP21173263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP138751545564480630284453 : Nat.Prime 138751545564480630284453 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 120288479, 66763, 254079157]
  · decide
  · simp [certP2, certP17, certP120288479, certP66763, certP254079157]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7267082297981603865572399575378501 : Nat.Prime 7267082297981603865572399575378501 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 5, 5, 83, 140227, 138751545564480630284453]
  · decide
  · simp [certP2, certP3, certP5, certP83, certP140227, certP138751545564480630284453]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1619 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1619*q^2) := by
  apply repeatCertificate 1619 1 1619 482254 1618 1619 1 [(2,4), (5,1), (7267082297981603865572399575378501,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP7267082297981603865572399575378501]
  · decide +kernel
private theorem certP2939 : Nat.Prime 2939 := by norm_num
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP4723 : Nat.Prime 4723 := by norm_num
private theorem certP6473 : Nat.Prime 6473 := by norm_num
private theorem certP1284267693833 : Nat.Prime 1284267693833 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 59, 89, 4723, 6473]
  · decide
  · simp [certP2, certP59, certP89, certP4723, certP6473]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33390960039659 : Nat.Prime 33390960039659 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 1284267693833]
  · decide
  · simp [certP2, certP13, certP1284267693833]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1356282743421387469021237 : Nat.Prime 1356282743421387469021237 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 3, 7, 101, 181, 2939, 33390960039659]
  · decide
  · simp [certP2, certP3, certP7, certP101, certP181, certP2939, certP33390960039659]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1620 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1620*q^2) := by
  apply repeatCertificate 1620 2 810 241127 432 110199605760 9 [(13,1), (1356282743421387469021237,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP1356282743421387469021237]
  · decide +kernel
private theorem certP13877 : Nat.Prime 13877 := by norm_num
private theorem certP405277 : Nat.Prime 405277 := by norm_num
private theorem certP689219 : Nat.Prime 689219 := by norm_num
private theorem certP1378439 : Nat.Prime 1378439 := by
  apply prime_of_lucas_residues _ 17 [2, 689219]
  · decide
  · simp [certP2, certP689219]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33518977356181 : Nat.Prime 33518977356181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 405277, 1378439]
  · decide
  · simp [certP2, certP3, certP5, certP405277, certP1378439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP877 : Nat.Prime 877 := by norm_num
private theorem certP1427 : Nat.Prime 1427 := by norm_num
private theorem certP7933 : Nat.Prime 7933 := by norm_num
private theorem certP1047157 : Nat.Prime 1047157 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 11, 7933]
  · decide
  · simp [certP2, certP3, certP11, certP7933]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3920555809 : Nat.Prime 3920555809 := by
  apply prime_of_lucas_residues _ 29 [2, 2, 2, 2, 2, 3, 3, 13, 1047157]
  · decide
  · simp [certP2, certP3, certP13, certP1047157]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11189266278887 : Nat.Prime 11189266278887 := by
  apply prime_of_lucas_residues _ 5 [2, 1427, 3920555809]
  · decide
  · simp [certP2, certP1427, certP3920555809]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP78503892212671193 : Nat.Prime 78503892212671193 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 877, 11189266278887]
  · decide
  · simp [certP2, certP877, certP11189266278887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1621 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1621*q^2) := by
  apply repeatCertificate 1621 1 1621 482254 1620 1621 1 [(2,4), (13877,1), (33518977356181,1), (78503892212671193,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13877, certP33518977356181, certP78503892212671193]
  · decide +kernel
private theorem certP2693 : Nat.Prime 2693 := by norm_num
private theorem certP3617 : Nat.Prime 3617 := by norm_num
private theorem certP1289 : Nat.Prime 1289 := by norm_num
private theorem certP17257 : Nat.Prime 17257 := by norm_num
private theorem certP126792356101 : Nat.Prime 126792356101 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 5, 19, 1289, 17257]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP1289, certP17257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP557 : Nat.Prime 557 := by norm_num
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP15447251 : Nat.Prime 15447251 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 5, 5, 7, 7, 13, 97]
  · decide
  · simp [certP2, certP5, certP7, certP13, certP97]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP34416475229 : Nat.Prime 34416475229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 557, 15447251]
  · decide
  · simp [certP2, certP557, certP15447251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP295293357464821 : Nat.Prime 295293357464821 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 11, 13, 34416475229]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP13, certP34416475229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1622 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1622*q^2) := by
  apply repeatCertificate 1622 2 811 241127 810 811 1 [(2,4), (2693,1), (3617,1), (126792356101,1), (295293357464821,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2693, certP3617, certP126792356101, certP295293357464821]
  · decide +kernel
private theorem certP619 : Nat.Prime 619 := by norm_num
private theorem certP1042868917 : Nat.Prime 1042868917 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 3, 53, 619, 883]
  · decide
  · simp [certP2, certP3, certP53, certP619, certP883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP705631 : Nat.Prime 705631 := by norm_num
private theorem certP661049233421 : Nat.Prime 661049233421 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 31, 1511, 705631]
  · decide
  · simp [certP2, certP5, certP31, certP1511, certP705631]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5288393867369 : Nat.Prime 5288393867369 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 661049233421]
  · decide
  · simp [certP2, certP661049233421]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP158651816021071 : Nat.Prime 158651816021071 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 5288393867369]
  · decide
  · simp [certP2, certP3, certP5, certP5288393867369]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16182485234149243 : Nat.Prime 16182485234149243 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 17, 158651816021071]
  · decide
  · simp [certP2, certP3, certP17, certP158651816021071]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6796643798342682061 : Nat.Prime 6796643798342682061 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 7, 16182485234149243]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP16182485234149243]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1623 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1623*q^2) := by
  apply repeatCertificate 1623 1 1623 482254 1080 131463 5 [(2,4), (29,1), (677,1), (1042868917,1), (6796643798342682061,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP677, certP1042868917, certP6796643798342682061]
  · decide +kernel
private theorem certP401 : Nat.Prime 401 := by norm_num
private theorem certP2309 : Nat.Prime 2309 := by norm_num
private theorem certP43313 : Nat.Prime 43313 := by norm_num
private theorem certP1063 : Nat.Prime 1063 := by norm_num
private theorem certP251609 : Nat.Prime 251609 := by norm_num
private theorem certP3744445139 : Nat.Prime 3744445139 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 1063, 251609]
  · decide
  · simp [certP2, certP7, certP1063, certP251609]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP44933341669 : Nat.Prime 44933341669 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3744445139]
  · decide
  · simp [certP2, certP3, certP3744445139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP233676080777411878997 : Nat.Prime 233676080777411878997 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 2309, 43313, 44933341669]
  · decide
  · simp [certP2, certP13, certP2309, certP43313, certP44933341669]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1624 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1624*q^2) := by
  apply repeatCertificate 1624 2 812 241127 672 7985610752 7 [(5,2), (181,1), (401,1), (233676080777411878997,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP181, certP401, certP233676080777411878997]
  · decide +kernel
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP7177 : Nat.Prime 7177 := by norm_num
private theorem certP823 : Nat.Prime 823 := by norm_num
private theorem certP10231537 : Nat.Prime 10231537 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 7, 37, 823]
  · decide
  · simp [certP2, certP3, certP7, certP37, certP823]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2143 : Nat.Prime 2143 := by norm_num
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP12161 : Nat.Prime 12161 := by norm_num
private theorem certP3672623 : Nat.Prime 3672623 := by
  apply prime_of_lucas_residues _ 5 [2, 151, 12161]
  · decide
  · simp [certP2, certP151, certP12161]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3494628812137781 : Nat.Prime 3494628812137781 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 149, 149, 2143, 3672623]
  · decide
  · simp [certP2, certP5, certP149, certP2143, certP3672623]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1625 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1625*q^2) := by
  apply repeatCertificate 1625 1 1625 482254 1200 634765625 4 [(2,4), (149,1), (7177,1), (10231537,1), (3494628812137781,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP149, certP7177, certP10231537, certP3494628812137781]
  · decide +kernel
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP773 : Nat.Prime 773 := by norm_num
private theorem certP307 : Nat.Prime 307 := by norm_num
private theorem certP174049 : Nat.Prime 174049 := by norm_num
private theorem certP213732173 : Nat.Prime 213732173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 307, 174049]
  · decide
  · simp [certP2, certP307, certP174049]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5087 : Nat.Prime 5087 := by norm_num
private theorem certP18130069 : Nat.Prime 18130069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 11, 5087]
  · decide
  · simp [certP2, certP3, certP11, certP5087]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23931691081 : Nat.Prime 23931691081 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 5, 11, 18130069]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP18130069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1626 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1626*q^2) := by
  apply repeatCertificate 1626 2 813 241127 540 65853 5 [(2,4), (97,1), (113,1), (197,1), (277,1), (773,1), (213732173,1), (23931691081,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP97, certP113, certP197, certP277, certP773, certP213732173, certP23931691081]
  · decide +kernel
private theorem certP125287 : Nat.Prime 125287 := by norm_num
private theorem certP49363079 : Nat.Prime 49363079 := by
  apply prime_of_lucas_residues _ 41 [2, 197, 125287]
  · decide
  · simp [certP2, certP197, certP125287]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP283 : Nat.Prime 283 := by norm_num
private theorem certP1787 : Nat.Prime 1787 := by norm_num
private theorem certP8556157 : Nat.Prime 8556157 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 3, 3, 7, 19, 1787]
  · decide
  · simp [certP2, certP3, certP7, certP19, certP1787]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3461 : Nat.Prime 3461 := by norm_num
private theorem certP7019 : Nat.Prime 7019 := by norm_num
private theorem certP124719024707 : Nat.Prime 124719024707 := by
  apply prime_of_lucas_residues _ 2 [2, 17, 151, 3461, 7019]
  · decide
  · simp [certP2, certP17, certP151, certP3461, certP7019]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP997752197657 : Nat.Prime 997752197657 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 124719024707]
  · decide
  · simp [certP2, certP124719024707]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP57982790866086617620009 : Nat.Prime 57982790866086617620009 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 283, 8556157, 997752197657]
  · decide
  · simp [certP2, certP3, certP283, certP8556157, certP997752197657]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2850760249818459677913619062720157 : Nat.Prime 2850760249818459677913619062720157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 83, 49363079, 57982790866086617620009]
  · decide
  · simp [certP2, certP3, certP83, certP49363079, certP57982790866086617620009]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1627 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1627*q^2) := by
  apply repeatCertificate 1627 1 1627 482254 1626 1627 1 [(2,4), (13,1), (2850760249818459677913619062720157,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP2850760249818459677913619062720157]
  · decide +kernel
private theorem certP2221 : Nat.Prime 2221 := by norm_num
private theorem certP200789 : Nat.Prime 200789 := by norm_num
private theorem certP531229 : Nat.Prime 531229 := by norm_num
private theorem certP239 : Nat.Prime 239 := by norm_num
private theorem certP211219 : Nat.Prime 211219 := by norm_num
private theorem certP337609 : Nat.Prime 337609 := by norm_num
private theorem certP76974853 : Nat.Prime 76974853 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 19, 337609]
  · decide
  · simp [certP2, certP3, certP19, certP337609]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP77715876054357461 : Nat.Prime 77715876054357461 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 239, 211219, 76974853]
  · decide
  · simp [certP2, certP5, certP239, certP211219, certP76974853]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1628 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1628*q^2) := by
  apply repeatCertificate 1628 2 814 241127 720 208384 9 [(2221,1), (200789,1), (531229,1), (77715876054357461,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2221, certP200789, certP531229, certP77715876054357461]
  · decide +kernel
private theorem certP313 : Nat.Prime 313 := by norm_num
private theorem certP1697 : Nat.Prime 1697 := by norm_num
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP10726153 : Nat.Prime 10726153 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 37, 47, 257]
  · decide
  · simp [certP2, certP3, certP37, certP47, certP257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP362459 : Nat.Prime 362459 := by norm_num
private theorem certP17398033 : Nat.Prime 17398033 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 362459]
  · decide
  · simp [certP2, certP3, certP362459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8037891247 : Nat.Prime 8037891247 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 7, 11, 17398033]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP17398033]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP83079643928993 : Nat.Prime 83079643928993 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 17, 19, 8037891247]
  · decide
  · simp [certP2, certP17, certP19, certP8037891247]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1629 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1629*q^2) := by
  apply repeatCertificate 1629 1 1629 482254 1080 10687869 5 [(2,4), (41,1), (89,1), (313,1), (1697,1), (10726153,1), (83079643928993,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP89, certP313, certP1697, certP10726153, certP83079643928993]
  · decide +kernel
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP3003281 : Nat.Prime 3003281 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 7, 31, 173]
  · decide
  · simp [certP2, certP5, certP7, certP31, certP173]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP288314977 : Nat.Prime 288314977 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 3003281]
  · decide
  · simp [certP2, certP3, certP3003281]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1153259909 : Nat.Prime 1153259909 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 288314977]
  · decide
  · simp [certP2, certP288314977]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP81401 : Nat.Prime 81401 := by norm_num
private theorem certP599 : Nat.Prime 599 := by norm_num
private theorem certP25303 : Nat.Prime 25303 := by norm_num
private theorem certP4655753 : Nat.Prime 4655753 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 23, 25303]
  · decide
  · simp [certP2, certP23, certP25303]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16732776283 : Nat.Prime 16732776283 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 599, 4655753]
  · decide
  · simp [certP2, certP3, certP599, certP4655753]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP702776603887 : Nat.Prime 702776603887 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 16732776283]
  · decide
  · simp [certP2, certP3, certP7, certP16732776283]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9725142116610966791 : Nat.Prime 9725142116610966791 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 17, 81401, 702776603887]
  · decide
  · simp [certP2, certP5, certP17, certP81401, certP702776603887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP466806821597326405969 : Nat.Prime 466806821597326405969 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 9725142116610966791]
  · decide
  · simp [certP2, certP3, certP9725142116610966791]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1630 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1630*q^2) := by
  apply repeatCertificate 1630 2 815 241127 648 815 1 [(2,4), (461,1), (1153259909,1), (466806821597326405969,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP461, certP1153259909, certP466806821597326405969]
  · decide +kernel
private theorem certP571 : Nat.Prime 571 := by norm_num
private theorem certP983 : Nat.Prime 983 := by norm_num
private theorem certP1122587 : Nat.Prime 1122587 := by
  apply prime_of_lucas_residues _ 2 [2, 571, 983]
  · decide
  · simp [certP2, certP571, certP983]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP332285753 : Nat.Prime 332285753 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 37, 1122587]
  · decide
  · simp [certP2, certP37, certP1122587]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP664571507 : Nat.Prime 664571507 := by
  apply prime_of_lucas_residues _ 2 [2, 332285753]
  · decide
  · simp [certP2, certP332285753]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP90731 : Nat.Prime 90731 := by norm_num
private theorem certP45184039 : Nat.Prime 45184039 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 83, 90731]
  · decide
  · simp [certP2, certP3, certP83, certP90731]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP946607 : Nat.Prime 946607 := by norm_num
private theorem certP18932141 : Nat.Prime 18932141 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 946607]
  · decide
  · simp [certP2, certP5, certP946607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP113592847 : Nat.Prime 113592847 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 18932141]
  · decide
  · simp [certP2, certP3, certP18932141]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP468214808969071066393 : Nat.Prime 468214808969071066393 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 7, 181, 45184039, 113592847]
  · decide
  · simp [certP2, certP3, certP7, certP181, certP45184039, certP113592847]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22956304030977688389537918708181777 : Nat.Prime 22956304030977688389537918708181777 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 3, 29, 53, 664571507, 468214808969071066393]
  · decide
  · simp [certP2, certP3, certP29, certP53, certP664571507, certP468214808969071066393]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1631 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1631*q^2) := by
  apply repeatCertificate 1631 1 1631 482254 1392 1631 1 [(2,4), (22956304030977688389537918708181777,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP22956304030977688389537918708181777]
  · decide +kernel
private theorem certP4217 : Nat.Prime 4217 := by norm_num
private theorem certP11415433 : Nat.Prime 11415433 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 7, 7, 17, 571]
  · decide
  · simp [certP2, certP3, certP7, certP17, certP571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1549 : Nat.Prime 1549 := by norm_num
private theorem certP5427679 : Nat.Prime 5427679 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 23, 37, 1063]
  · decide
  · simp [certP2, certP3, certP23, certP37, certP1063]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31662549987587 : Nat.Prime 31662549987587 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 269, 1549, 5427679]
  · decide
  · simp [certP2, certP7, certP269, certP1549, certP5427679]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4432756998262181 : Nat.Prime 4432756998262181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 31662549987587]
  · decide
  · simp [certP2, certP5, certP7, certP31662549987587]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1632 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1632*q^2) := by
  apply repeatCertificate 1632 2 816 241127 512 855638016 6 [(13,1), (4217,1), (11415433,1), (4432756998262181,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP4217, certP11415433, certP4432756998262181]
  · decide +kernel
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP1390841 : Nat.Prime 1390841 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 11, 29, 109]
  · decide
  · simp [certP2, certP5, certP11, certP29, certP109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP339103 : Nat.Prime 339103 := by norm_num
private theorem certP10173091 : Nat.Prime 10173091 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 339103]
  · decide
  · simp [certP2, certP3, certP5, certP339103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP305192731 : Nat.Prime 305192731 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 10173091]
  · decide
  · simp [certP2, certP3, certP5, certP10173091]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP316179669317 : Nat.Prime 316179669317 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 37, 305192731]
  · decide
  · simp [certP2, certP7, certP37, certP305192731]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP397 : Nat.Prime 397 := by norm_num
private theorem certP138683 : Nat.Prime 138683 := by norm_num
private theorem certP74997529720577 : Nat.Prime 74997529720577 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 17, 313, 397, 138683]
  · decide
  · simp [certP2, certP17, certP313, certP397, certP138683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1633 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1633*q^2) := by
  apply repeatCertificate 1633 1 1633 482254 1540 1633 1 [(2,4), (13,1), (73,1), (1390841,1), (316179669317,1), (74997529720577,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP73, certP1390841, certP316179669317, certP74997529720577]
  · decide +kernel
private theorem certP220169 : Nat.Prime 220169 := by norm_num
private theorem certP8209 : Nat.Prime 8209 := by norm_num
private theorem certP17567261 : Nat.Prime 17567261 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 107, 8209]
  · decide
  · simp [certP2, certP5, certP107, certP8209]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP50459 : Nat.Prime 50459 := by norm_num
private theorem certP33908449 : Nat.Prime 33908449 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 2, 3, 7, 50459]
  · decide
  · simp [certP2, certP3, certP7, certP50459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1607 : Nat.Prime 1607 := by norm_num
private theorem certP699373 : Nat.Prime 699373 := by norm_num
private theorem certP494512660841 : Nat.Prime 494512660841 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 5, 11, 1607, 699373]
  · decide
  · simp [certP2, certP5, certP11, certP1607, certP699373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1634 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1634*q^2) := by
  apply repeatCertificate 1634 2 817 241127 756 817 1 [(2,4), (5,1), (220169,1), (17567261,1), (33908449,1), (494512660841,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP220169, certP17567261, certP33908449, certP494512660841]
  · decide +kernel
private theorem certP415517 : Nat.Prime 415517 := by norm_num
private theorem certP829 : Nat.Prime 829 := by norm_num
private theorem certP578209 : Nat.Prime 578209 := by norm_num
private theorem certP6938509 : Nat.Prime 6938509 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 578209]
  · decide
  · simp [certP2, certP3, certP578209]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP57520239611 : Nat.Prime 57520239611 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 829, 6938509]
  · decide
  · simp [certP2, certP5, certP829, certP6938509]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP347 : Nat.Prime 347 := by norm_num
private theorem certP720779 : Nat.Prime 720779 := by norm_num
private theorem certP14566424629121 : Nat.Prime 14566424629121 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 5, 7, 13, 347, 720779]
  · decide
  · simp [certP2, certP5, certP7, certP13, certP347, certP720779]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP83555239994555807403117271998481 : Nat.Prime 83555239994555807403117271998481 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 3, 5, 415517, 57520239611, 14566424629121]
  · decide
  · simp [certP2, certP3, certP5, certP415517, certP57520239611, certP14566424629121]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1635 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1635*q^2) := by
  apply repeatCertificate 1635 1 1635 482254 864 132435 5 [(2,4), (83555239994555807403117271998481,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP83555239994555807403117271998481]
  · decide +kernel
private theorem certP345853 : Nat.Prime 345853 := by norm_num
private theorem certP142319201207 : Nat.Prime 142319201207 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 7, 13, 17, 19, 345853]
  · decide
  · simp [certP2, certP7, certP13, certP17, certP19, certP345853]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2039 : Nat.Prime 2039 := by norm_num
private theorem certP21061 : Nat.Prime 21061 := by norm_num
private theorem certP4828639421519 : Nat.Prime 4828639421519 := by
  apply prime_of_lucas_residues _ 7 [2, 11, 19, 269, 2039, 21061]
  · decide
  · simp [certP2, certP11, certP19, certP269, certP2039, certP21061]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP134692788655894070728392869 : Nat.Prime 134692788655894070728392869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 7, 142319201207, 4828639421519]
  · decide
  · simp [certP2, certP7, certP142319201207, certP4828639421519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22628388494190203882370001993 : Nat.Prime 22628388494190203882370001993 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 7, 134692788655894070728392869]
  · decide
  · simp [certP2, certP3, certP7, certP134692788655894070728392869]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP362054215907043262117920031889 : Nat.Prime 362054215907043262117920031889 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 22628388494190203882370001993]
  · decide
  · simp [certP2, certP22628388494190203882370001993]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1636 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1636*q^2) := by
  apply repeatCertificate 1636 2 818 241127 816 209408 9 [(5,1), (13,1), (362054215907043262117920031889,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP13, certP362054215907043262117920031889]
  · decide +kernel
private theorem certP33329 : Nat.Prime 33329 := by norm_num
private theorem certP142619 : Nat.Prime 142619 := by norm_num
private theorem certP5989999 : Nat.Prime 5989999 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 142619]
  · decide
  · simp [certP2, certP3, certP7, certP142619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP191 : Nat.Prime 191 := by norm_num
private theorem certP16594616711 : Nat.Prime 16594616711 := by
  apply prime_of_lucas_residues _ 14 [2, 5, 7, 59, 109, 191, 193]
  · decide
  · simp [certP2, certP5, certP7, certP59, certP109, certP191, certP193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1427137037147 : Nat.Prime 1427137037147 := by
  apply prime_of_lucas_residues _ 2 [2, 43, 16594616711]
  · decide
  · simp [certP2, certP43, certP16594616711]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP137005155566113 : Nat.Prime 137005155566113 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 1427137037147]
  · decide
  · simp [certP2, certP3, certP1427137037147]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37980653128199113941870886158182321 : Nat.Prime 37980653128199113941870886158182321 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 7, 41, 197, 307, 33329, 5989999, 137005155566113]
  · decide
  · simp [certP2, certP5, certP7, certP41, certP197, certP307, certP33329, certP5989999, certP137005155566113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1637 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1637*q^2) := by
  apply repeatCertificate 1637 1 1637 482254 1636 1637 1 [(2,4), (37980653128199113941870886158182321,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37980653128199113941870886158182321]
  · decide +kernel
private theorem certP263 : Nat.Prime 263 := by norm_num
private theorem certP23803079 : Nat.Prime 23803079 := by
  apply prime_of_lucas_residues _ 11 [2, 13, 59, 59, 263]
  · decide
  · simp [certP2, certP13, certP59, certP263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11615902553 : Nat.Prime 11615902553 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 61, 23803079]
  · decide
  · simp [certP2, certP61, certP23803079]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP85303 : Nat.Prime 85303 := by norm_num
private theorem certP579053 : Nat.Prime 579053 := by norm_num
private theorem certP41691817 : Nat.Prime 41691817 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 579053]
  · decide
  · simp [certP2, certP3, certP579053]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23652494801845507074927042433 : Nat.Prime 23652494801845507074927042433 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 71, 11615902553, 85303, 41691817]
  · decide
  · simp [certP2, certP3, certP7, certP71, certP11615902553, certP85303, certP41691817]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1638 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1638*q^2) := by
  apply repeatCertificate 1638 2 819 241127 432 5373459 5 [(2,4), (23652494801845507074927042433,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP23652494801845507074927042433]
  · decide +kernel
private theorem certP914657 : Nat.Prime 914657 := by norm_num
private theorem certP953 : Nat.Prime 953 := by norm_num
private theorem certP204509 : Nat.Prime 204509 := by norm_num
private theorem certP42877356941 : Nat.Prime 42877356941 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 11, 953, 204509]
  · decide
  · simp [certP2, certP5, certP11, certP953, certP204509]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9181 : Nat.Prime 9181 := by norm_num
private theorem certP148718024537 : Nat.Prime 148718024537 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 47, 67, 643, 9181]
  · decide
  · simp [certP2, certP47, certP67, certP643, certP9181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2974360490741 : Nat.Prime 2974360490741 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 148718024537]
  · decide
  · simp [certP2, certP5, certP148718024537]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30356867557910774967863542993 : Nat.Prime 30356867557910774967863542993 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 3, 19, 29, 42877356941, 2974360490741]
  · decide
  · simp [certP2, certP3, certP19, certP29, certP42877356941, certP2974360490741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1639 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1639*q^2) := by
  apply repeatCertificate 1639 1 1639 482254 1480 1639 1 [(2,4), (914657,1), (30356867557910774967863542993,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP914657, certP30356867557910774967863542993]
  · decide +kernel
private theorem certP262819 : Nat.Prime 262819 := by norm_num
private theorem certP1051277 : Nat.Prime 1051277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 262819]
  · decide
  · simp [certP2, certP262819]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP84223 : Nat.Prime 84223 := by norm_num
private theorem certP548797069 : Nat.Prime 548797069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 181, 84223]
  · decide
  · simp [certP2, certP3, certP181, certP84223]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18329 : Nat.Prime 18329 := by norm_num
private theorem certP15939851509 : Nat.Prime 15939851509 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 3, 7, 7, 17, 29, 18329]
  · decide
  · simp [certP2, certP3, certP7, certP17, certP29, certP18329]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2677895053513 : Nat.Prime 2677895053513 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 2, 3, 7, 15939851509]
  · decide
  · simp [certP2, certP3, certP7, certP15939851509]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1640 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1640*q^2) := by
  apply repeatCertificate 1640 2 820 241127 640 2099200000 7 [(1051277,1), (548797069,1), (2677895053513,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP1051277, certP548797069, certP2677895053513]
  · decide +kernel
private theorem certP787 : Nat.Prime 787 := by norm_num
private theorem certP3116521 : Nat.Prime 3116521 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 3, 3, 5, 11, 787]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP787]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1659613 : Nat.Prime 1659613 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 19, 29, 251]
  · decide
  · simp [certP2, certP3, certP19, certP29, certP251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP303709179001 : Nat.Prime 303709179001 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 5, 5, 5, 61, 1659613]
  · decide
  · simp [certP2, certP3, certP5, certP61, certP1659613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9039047092001 : Nat.Prime 9039047092001 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 5, 5, 59, 449, 85303]
  · decide
  · simp [certP2, certP5, certP59, certP449, certP85303]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1641 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1641*q^2) := by
  apply repeatCertificate 1641 1 1641 482254 1092 132921 5 [(2,4), (17,1), (3116521,1), (303709179001,1), (9039047092001,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP3116521, certP303709179001, certP9039047092001]
  · decide +kernel
private theorem certP8923 : Nat.Prime 8923 := by norm_num
private theorem certP23203 : Nat.Prime 23203 := by norm_num
private theorem certP162059 : Nat.Prime 162059 := by norm_num
private theorem certP3803 : Nat.Prime 3803 := by norm_num
private theorem certP6143 : Nat.Prime 6143 := by norm_num
private theorem certP29015391619 : Nat.Prime 29015391619 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 3, 3, 23, 3803, 6143]
  · decide
  · simp [certP2, certP3, certP23, certP3803, certP6143]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2727446812187 : Nat.Prime 2727446812187 := by
  apply prime_of_lucas_residues _ 2 [2, 47, 29015391619]
  · decide
  · simp [certP2, certP47, certP29015391619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP383030978040698176606982368917041 : Nat.Prime 383030978040698176606982368917041 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 113, 463, 8923, 23203, 162059, 2727446812187]
  · decide
  · simp [certP2, certP5, certP113, certP463, certP8923, certP23203, certP162059, certP2727446812187]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1642 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1642*q^2) := by
  apply repeatCertificate 1642 2 821 241127 820 821 1 [(2,4), (383030978040698176606982368917041,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP383030978040698176606982368917041]
  · decide +kernel
private theorem certP539141 : Nat.Prime 539141 := by norm_num
private theorem certP4957 : Nat.Prime 4957 := by norm_num
private theorem certP3089 : Nat.Prime 3089 := by norm_num
private theorem certP43721707 : Nat.Prime 43721707 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 337, 3089]
  · decide
  · simp [certP2, certP3, certP7, certP337, certP3089]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP205423 : Nat.Prime 205423 := by norm_num
private theorem certP152834713 : Nat.Prime 152834713 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 31, 205423]
  · decide
  · simp [certP2, certP3, certP31, certP205423]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10864553375783451596537 : Nat.Prime 10864553375783451596537 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 41, 4957, 43721707, 152834713]
  · decide
  · simp [certP2, certP41, certP4957, certP43721707, certP152834713]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1643 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1643*q^2) := by
  apply repeatCertificate 1643 1 1643 482254 1560 1643 1 [(2,4), (73,1), (193,1), (397,1), (539141,1), (10864553375783451596537,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP193, certP397, certP539141, certP10864553375783451596537]
  · decide +kernel
private theorem certP1049 : Nat.Prime 1049 := by norm_num
private theorem certP2521 : Nat.Prime 2521 := by norm_num
private theorem certP130128671 : Nat.Prime 130128671 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 7, 41, 45341]
  · decide
  · simp [certP2, certP5, certP7, certP41, certP45341]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP260257343 : Nat.Prime 260257343 := by
  apply prime_of_lucas_residues _ 5 [2, 130128671]
  · decide
  · simp [certP2, certP130128671]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP159277493917 : Nat.Prime 159277493917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 17, 260257343]
  · decide
  · simp [certP2, certP3, certP17, certP260257343]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5881 : Nat.Prime 5881 := by norm_num
private theorem certP41243 : Nat.Prime 41243 := by norm_num
private theorem certP5914341223873 : Nat.Prime 5914341223873 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 2, 2, 3, 127, 5881, 41243]
  · decide
  · simp [certP2, certP3, certP127, certP5881, certP41243]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1644 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1644*q^2) := by
  apply repeatCertificate 1644 2 822 241127 544 210432 9 [(5,1), (1049,1), (2521,1), (159277493917,1), (5914341223873,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP1049, certP2521, certP159277493917, certP5914341223873]
  · decide +kernel
private theorem certP38153 : Nat.Prime 38153 := by norm_num
private theorem certP473839 : Nat.Prime 473839 := by norm_num
private theorem certP152576159 : Nat.Prime 152576159 := by
  apply prime_of_lucas_residues _ 7 [2, 7, 23, 473839]
  · decide
  · simp [certP2, certP7, certP23, certP473839]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23284952777309 : Nat.Prime 23284952777309 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 38153, 152576159]
  · decide
  · simp [certP2, certP38153, certP152576159]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11321 : Nat.Prime 11321 := by norm_num
private theorem certP13449349 : Nat.Prime 13449349 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 3, 3, 11, 11321]
  · decide
  · simp [certP2, certP3, certP11, certP11321]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5333 : Nat.Prime 5333 := by norm_num
private theorem certP201557 : Nat.Prime 201557 := by norm_num
private theorem certP225729731011 : Nat.Prime 225729731011 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 7, 5333, 201557]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP5333, certP201557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP522177884311406636309 : Nat.Prime 522177884311406636309 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 43, 13449349, 225729731011]
  · decide
  · simp [certP2, certP43, certP13449349, certP225729731011]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1645 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1645*q^2) := by
  apply repeatCertificate 1645 1 1645 482254 1104 1645 1 [(2,4), (23284952777309,1), (522177884311406636309,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP23284952777309, certP522177884311406636309]
  · decide +kernel
private theorem certP63601 : Nat.Prime 63601 := by norm_num
private theorem certP90187 : Nat.Prime 90187 := by norm_num
private theorem certP540577 : Nat.Prime 540577 := by norm_num
private theorem certP19891231302793 : Nat.Prime 19891231302793 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 2, 3, 17, 90187, 540577]
  · decide
  · simp [certP2, certP3, certP17, certP90187, certP540577]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1613 : Nat.Prime 1613 := by norm_num
private theorem certP4691 : Nat.Prime 4691 := by norm_num
private theorem certP2300241233 : Nat.Prime 2300241233 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 19, 1613, 4691]
  · decide
  · simp [certP2, certP19, certP1613, certP4691]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23517666366193 : Nat.Prime 23517666366193 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 71, 2300241233]
  · decide
  · simp [certP2, certP3, certP71, certP2300241233]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1646 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1646*q^2) := by
  apply repeatCertificate 1646 2 823 241127 822 823 1 [(2,4), (13,1), (63601,1), (19891231302793,1), (23517666366193,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP63601, certP19891231302793, certP23517666366193]
  · decide +kernel
private theorem certP2308609 : Nat.Prime 2308609 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 167]
  · decide
  · simp [certP2, certP3, certP167]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7846921 : Nat.Prime 7846921 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 5, 71, 307]
  · decide
  · simp [certP2, certP3, certP5, certP71, certP307]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP683 : Nat.Prime 683 := by norm_num
private theorem certP14653 : Nat.Prime 14653 := by norm_num
private theorem certP12930334709 : Nat.Prime 12930334709 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 19, 683, 14653]
  · decide
  · simp [certP2, certP17, certP19, certP683, certP14653]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1647 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1647*q^2) := by
  apply repeatCertificate 1647 1 1647 482254 1080 875283327 5 [(2,4), (233,1), (397,1), (2308609,1), (7846921,1), (12930334709,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP233, certP397, certP2308609, certP7846921, certP12930334709]
  · decide +kernel
private theorem certP221713 : Nat.Prime 221713 := by norm_num
private theorem certP4679761 : Nat.Prime 4679761 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 5, 17, 31, 37]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP31, certP37]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP191699 : Nat.Prime 191699 := by norm_num
private theorem certP7043 : Nat.Prime 7043 := by norm_num
private theorem certP43948321 : Nat.Prime 43948321 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 5, 13, 7043]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP7043]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP775086125238869 : Nat.Prime 775086125238869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 191699, 43948321]
  · decide
  · simp [certP2, certP23, certP191699, certP43948321]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1648 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1648*q^2) := by
  apply repeatCertificate 1648 2 824 241127 816 216006656 7 [(29,1), (221713,1), (4679761,1), (775086125238869,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP29, certP221713, certP4679761, certP775086125238869]
  · decide +kernel
private theorem certP17981 : Nat.Prime 17981 := by norm_num
private theorem certP7529 : Nat.Prime 7529 := by norm_num
private theorem certP494849 : Nat.Prime 494849 := by norm_num
private theorem certP941 : Nat.Prime 941 := by norm_num
private theorem certP5801 : Nat.Prime 5801 := by norm_num
private theorem certP431 : Nat.Prime 431 := by norm_num
private theorem certP3733 : Nat.Prime 3733 := by norm_num
private theorem certP57921229 : Nat.Prime 57921229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 431, 3733]
  · decide
  · simp [certP2, certP3, certP431, certP3733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP486912560769541061 : Nat.Prime 486912560769541061 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 11, 941, 5801, 57921229]
  · decide
  · simp [certP2, certP5, certP7, certP11, certP941, certP5801, certP57921229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3628197902003185671642532763 : Nat.Prime 3628197902003185671642532763 := by
  apply prime_of_lucas_residues _ 2 [2, 7529, 494849, 486912560769541061]
  · decide
  · simp [certP2, certP7529, certP494849, certP486912560769541061]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP348306998592305824477683145249 : Nat.Prime 348306998592305824477683145249 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 3628197902003185671642532763]
  · decide
  · simp [certP2, certP3, certP3628197902003185671642532763]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1649 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1649*q^2) := by
  apply repeatCertificate 1649 1 1649 482254 1536 1649 1 [(2,4), (5,1), (17981,1), (348306998592305824477683145249,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP17981, certP348306998592305824477683145249]
  · decide +kernel
private theorem certP66571 : Nat.Prime 66571 := by norm_num
private theorem certP17136673534501 : Nat.Prime 17136673534501 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 5, 5, 5, 13, 43, 307, 66571]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP43, certP307, certP66571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP139 : Nat.Prime 139 := by norm_num
private theorem certP219799 : Nat.Prime 219799 := by norm_num
private theorem certP672145343 : Nat.Prime 672145343 := by
  apply prime_of_lucas_residues _ 5 [2, 11, 139, 219799]
  · decide
  · simp [certP2, certP11, certP139, certP219799]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22285650992509 : Nat.Prime 22285650992509 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 3, 3, 307, 672145343]
  · decide
  · simp [certP2, certP3, certP307, certP672145343]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1650 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1650*q^2) := by
  apply repeatCertificate 1650 2 825 241127 400 322265625 5 [(2,4), (17136673534501,1), (22285650992509,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17136673534501, certP22285650992509]
  · decide +kernel
private theorem certP2381 : Nat.Prime 2381 := by norm_num
private theorem certP761 : Nat.Prime 761 := by norm_num
private theorem certP1248041 : Nat.Prime 1248041 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 41, 761]
  · decide
  · simp [certP2, certP5, certP41, certP761]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8329 : Nat.Prime 8329 := by norm_num
private theorem certP19823021 : Nat.Prime 19823021 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 17, 8329]
  · decide
  · simp [certP2, certP5, certP7, certP17, certP8329]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3330267529 : Nat.Prime 3330267529 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 7, 19823021]
  · decide
  · simp [certP2, certP3, certP7, certP19823021]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13321070117 : Nat.Prime 13321070117 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3330267529]
  · decide
  · simp [certP2, certP3330267529]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33587 : Nat.Prime 33587 := by norm_num
private theorem certP81943 : Nat.Prime 81943 := by norm_num
private theorem certP1354092014173 : Nat.Prime 1354092014173 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 41, 33587, 81943]
  · decide
  · simp [certP2, certP3, certP41, certP33587, certP81943]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1651 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1651*q^2) := by
  apply repeatCertificate 1651 1 1651 482254 1512 1651 1 [(2,4), (557,1), (2381,1), (1248041,1), (13321070117,1), (1354092014173,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP557, certP2381, certP1248041, certP13321070117, certP1354092014173]
  · decide +kernel
private theorem certP7789 : Nat.Prime 7789 := by norm_num
private theorem certP34513 : Nat.Prime 34513 := by norm_num
private theorem certP7717 : Nat.Prime 7717 := by norm_num
private theorem certP349 : Nat.Prime 349 := by norm_num
private theorem certP412039 : Nat.Prime 412039 := by norm_num
private theorem certP56945437957 : Nat.Prime 56945437957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 11, 349, 412039]
  · decide
  · simp [certP2, certP3, certP11, certP349, certP412039]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP68562307300229 : Nat.Prime 68562307300229 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 43, 56945437957]
  · decide
  · simp [certP2, certP7, certP43, certP56945437957]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP241267468398755440009 : Nat.Prime 241267468398755440009 := by
  apply prime_of_lucas_residues _ 41 [2, 2, 2, 3, 19, 7717, 68562307300229]
  · decide
  · simp [certP2, certP3, certP19, certP7717, certP68562307300229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1652 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1652*q^2) := by
  apply repeatCertificate 1652 2 826 241127 696 211456 9 [(277,1), (7789,1), (34513,1), (241267468398755440009,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP277, certP7789, certP34513, certP241267468398755440009]
  · decide +kernel
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP20393 : Nat.Prime 20393 := by norm_num
private theorem certP29488279 : Nat.Prime 29488279 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 241, 20393]
  · decide
  · simp [certP2, certP3, certP241, certP20393]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP353859349 : Nat.Prime 353859349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 29488279]
  · decide
  · simp [certP2, certP3, certP29488279]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP443 : Nat.Prime 443 := by norm_num
private theorem certP127607 : Nat.Prime 127607 := by norm_num
private theorem certP6037 : Nat.Prime 6037 := by norm_num
private theorem certP6882181 : Nat.Prime 6882181 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 5, 19, 6037]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP6037]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2156894740449353 : Nat.Prime 2156894740449353 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 307, 127607, 6882181]
  · decide
  · simp [certP2, certP307, certP127607, certP6882181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20046481682999949691421 : Nat.Prime 20046481682999949691421 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 443, 1049, 2156894740449353]
  · decide
  · simp [certP2, certP5, certP443, certP1049, certP2156894740449353]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1653 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1653*q^2) := by
  apply repeatCertificate 1653 1 1653 482254 1008 133893 5 [(2,4), (17,1), (353859349,1), (20046481682999949691421,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP353859349, certP20046481682999949691421]
  · decide +kernel
private theorem certP46559 : Nat.Prime 46559 := by norm_num
private theorem certP6704497 : Nat.Prime 6704497 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 46559]
  · decide
  · simp [certP2, certP3, certP46559]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP82549 : Nat.Prime 82549 := by norm_num
private theorem certP4153 : Nat.Prime 4153 := by norm_num
private theorem certP2068690989511 : Nat.Prime 2068690989511 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5, 71, 137, 569, 4153]
  · decide
  · simp [certP2, certP3, certP5, certP71, certP137, certP569, certP4153]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP375690419484915785801 : Nat.Prime 375690419484915785801 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 5, 11, 82549, 2068690989511]
  · decide
  · simp [certP2, certP5, certP11, certP82549, certP2068690989511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1654 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1654*q^2) := by
  apply repeatCertificate 1654 2 827 241127 826 827 1 [(2,4), (5,1), (173,1), (181,1), (6704497,1), (375690419484915785801,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP173, certP181, certP6704497, certP375690419484915785801]
  · decide +kernel
private theorem certP7559731 : Nat.Prime 7559731 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 3, 3, 3, 5, 17, 61]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP61]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3491 : Nat.Prime 3491 := by norm_num
private theorem certP4271 : Nat.Prime 4271 := by norm_num
private theorem certP194027 : Nat.Prime 194027 := by norm_num
private theorem certP15593024246437331 : Nat.Prime 15593024246437331 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 7, 7, 11, 3491, 4271, 194027]
  · decide
  · simp [certP2, certP5, certP7, certP11, certP3491, certP4271, certP194027]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP99018417774816901803087241 : Nat.Prime 99018417774816901803087241 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 5, 7, 7559731, 15593024246437331]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP7559731, certP15593024246437331]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1655 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1655*q^2) := by
  apply repeatCertificate 1655 1 1655 482254 1320 1034375 5 [(2,4), (197,1), (1637,1), (99018417774816901803087241,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP197, certP1637, certP99018417774816901803087241]
  · decide +kernel
private theorem certP827 : Nat.Prime 827 := by norm_num
private theorem certP241013 : Nat.Prime 241013 := by norm_num
private theorem certP23918130121 : Nat.Prime 23918130121 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 5, 827, 241013]
  · decide
  · simp [certP2, certP3, certP5, certP827, certP241013]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1429 : Nat.Prime 1429 := by norm_num
private theorem certP5659 : Nat.Prime 5659 := by norm_num
private theorem certP239204911381 : Nat.Prime 239204911381 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 5, 17, 29, 1429, 5659]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP29, certP1429, certP5659]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2870458936573 : Nat.Prime 2870458936573 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 239204911381]
  · decide
  · simp [certP2, certP3, certP239204911381]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP97595603843483 : Nat.Prime 97595603843483 := by
  apply prime_of_lucas_residues _ 2 [2, 17, 2870458936573]
  · decide
  · simp [certP2, certP17, certP2870458936573]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2342294492243593 : Nat.Prime 2342294492243593 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 97595603843483]
  · decide
  · simp [certP2, certP3, certP97595603843483]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1656 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1656*q^2) := by
  apply repeatCertificate 1656 2 828 241127 528 274710528 7 [(13,2), (23918130121,1), (2342294492243593,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP23918130121, certP2342294492243593]
  · decide +kernel
private theorem certP409 : Nat.Prime 409 := by norm_num
private theorem certP12262937 : Nat.Prime 12262937 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 7, 7, 41, 109]
  · decide
  · simp [certP2, certP7, certP41, certP109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13997 : Nat.Prime 13997 := by norm_num
private theorem certP2053492871501 : Nat.Prime 2053492871501 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 5, 7, 167, 251, 13997]
  · decide
  · simp [certP2, certP5, certP7, certP167, certP251, certP13997]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP451793 : Nat.Prime 451793 := by norm_num
private theorem certP102013 : Nat.Prime 102013 := by norm_num
private theorem certP3871455781957 : Nat.Prime 3871455781957 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 7, 451793, 102013]
  · decide
  · simp [certP2, certP3, certP7, certP451793, certP102013]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1657 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1657*q^2) := by
  apply repeatCertificate 1657 1 1657 482254 1656 1657 1 [(2,4), (409,1), (12262937,1), (2053492871501,1), (3871455781957,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP409, certP12262937, certP2053492871501, certP3871455781957]
  · decide +kernel
private theorem certP10103 : Nat.Prime 10103 := by norm_num
private theorem certP12569 : Nat.Prime 12569 := by norm_num
private theorem certP23365167689 : Nat.Prime 23365167689 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 23, 10103, 12569]
  · decide
  · simp [certP2, certP23, certP10103, certP12569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2137 : Nat.Prime 2137 := by norm_num
private theorem certP1043183 : Nat.Prime 1043183 := by
  apply prime_of_lucas_residues _ 7 [2, 7, 269, 277]
  · decide
  · simp [certP2, certP7, certP269, certP277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP83454641 : Nat.Prime 83454641 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 1043183]
  · decide
  · simp [certP2, certP5, certP1043183]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP166909283 : Nat.Prime 166909283 := by
  apply prime_of_lucas_residues _ 2 [2, 83454641]
  · decide
  · simp [certP2, certP83454641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14201643253339 : Nat.Prime 14201643253339 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 29, 163, 166909283]
  · decide
  · simp [certP2, certP3, certP29, certP163, certP166909283]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2130250805300399015057 : Nat.Prime 2130250805300399015057 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 41, 107, 2137, 14201643253339]
  · decide
  · simp [certP2, certP41, certP107, certP2137, certP14201643253339]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17042006442403192120457 : Nat.Prime 17042006442403192120457 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2130250805300399015057]
  · decide
  · simp [certP2, certP2130250805300399015057]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1658 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1658*q^2) := by
  apply repeatCertificate 1658 2 829 241127 828 829 1 [(2,4), (23365167689,1), (17042006442403192120457,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP23365167689, certP17042006442403192120457]
  · decide +kernel
private theorem certP223 : Nat.Prime 223 := by norm_num
private theorem certP379 : Nat.Prime 379 := by norm_num
private theorem certP120539 : Nat.Prime 120539 := by norm_num
private theorem certP366753407869 : Nat.Prime 366753407869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 223, 379, 120539]
  · decide
  · simp [certP2, certP3, certP223, certP379, certP120539]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP39827 : Nat.Prime 39827 := by norm_num
private theorem certP536947 : Nat.Prime 536947 := by norm_num
private theorem certP5369471 : Nat.Prime 5369471 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 536947]
  · decide
  · simp [certP2, certP5, certP536947]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16942901581948877 : Nat.Prime 16942901581948877 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 29, 683, 39827, 5369471]
  · decide
  · simp [certP2, certP29, certP683, certP39827, certP5369471]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP406629637966773049 : Nat.Prime 406629637966773049 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 16942901581948877]
  · decide
  · simp [certP2, certP3, certP16942901581948877]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1659 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1659*q^2) := by
  apply repeatCertificate 1659 1 1659 482254 936 134379 5 [(2,4), (5,1), (137,1), (366753407869,1), (406629637966773049,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP137, certP366753407869, certP406629637966773049]
  · decide +kernel
private theorem certP6269 : Nat.Prime 6269 := by norm_num
private theorem certP31721141 : Nat.Prime 31721141 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 11, 23, 6269]
  · decide
  · simp [certP2, certP5, certP11, certP23, certP6269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP65101 : Nat.Prime 65101 := by norm_num
private theorem certP207509 : Nat.Prime 207509 := by norm_num
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP4943 : Nat.Prime 4943 := by norm_num
private theorem certP4073033 : Nat.Prime 4073033 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 103, 4943]
  · decide
  · simp [certP2, certP103, certP4943]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP521157060657292997155021 : Nat.Prime 521157060657292997155021 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 11, 113, 127, 65101, 207509, 4073033]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP113, certP127, certP65101, certP207509, certP4073033]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1660 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1660*q^2) := by
  apply repeatCertificate 1660 2 830 241127 656 212480 9 [(31721141,1), (521157060657292997155021,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP31721141, certP521157060657292997155021]
  · decide +kernel
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP4931 : Nat.Prime 4931 := by norm_num
private theorem certP7781119 : Nat.Prime 7781119 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 263, 4931]
  · decide
  · simp [certP2, certP3, certP263, certP4931]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31124477 : Nat.Prime 31124477 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7781119]
  · decide
  · simp [certP2, certP7781119]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1710601255921 : Nat.Prime 1710601255921 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 3, 5, 229, 31124477]
  · decide
  · simp [certP2, certP3, certP5, certP229, certP31124477]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP659 : Nat.Prime 659 := by norm_num
private theorem certP3499 : Nat.Prime 3499 := by norm_num
private theorem certP4611683 : Nat.Prime 4611683 := by
  apply prime_of_lucas_residues _ 2 [2, 659, 3499]
  · decide
  · simp [certP2, certP659, certP3499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6277 : Nat.Prime 6277 := by norm_num
private theorem certP2729 : Nat.Prime 2729 := by norm_num
private theorem certP1342669 : Nat.Prime 1342669 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 41, 2729]
  · decide
  · simp [certP2, certP3, certP41, certP2729]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2578947593779 : Nat.Prime 2578947593779 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 17, 6277, 1342669]
  · decide
  · simp [certP2, certP3, certP17, certP6277, certP1342669]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17126335837614988882081 : Nat.Prime 17126335837614988882081 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 3, 5, 4611683, 2578947593779]
  · decide
  · simp [certP2, certP3, certP5, certP4611683, certP2578947593779]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1661 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1661*q^2) := by
  apply repeatCertificate 1661 1 1661 482254 1500 1661 1 [(2,4), (1710601255921,1), (17126335837614988882081,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1710601255921, certP17126335837614988882081]
  · decide +kernel
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP146904193 : Nat.Prime 146904193 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4723]
  · decide
  · simp [certP2, certP3, certP4723]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP387827069521 : Nat.Prime 387827069521 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 5, 11, 146904193]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP146904193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP499 : Nat.Prime 499 := by norm_num
private theorem certP1291 : Nat.Prime 1291 := by norm_num
private theorem certP1373 : Nat.Prime 1373 := by norm_num
private theorem certP79548298196753 : Nat.Prime 79548298196753 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 7, 11, 73, 499, 1291, 1373]
  · decide
  · simp [certP2, certP7, certP11, certP73, certP499, certP1291, certP1373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1662 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1662*q^2) := by
  apply repeatCertificate 1662 2 831 241127 552 67311 5 [(2,4), (13,1), (41,1), (157,1), (387827069521,1), (79548298196753,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP41, certP157, certP387827069521, certP79548298196753]
  · decide +kernel
private theorem certP438001 : Nat.Prime 438001 := by norm_num
private theorem certP313639 : Nat.Prime 313639 := by norm_num
private theorem certP214219 : Nat.Prime 214219 := by norm_num
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP77617 : Nat.Prime 77617 := by norm_num
private theorem certP9212051263 : Nat.Prime 9212051263 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 131, 151, 77617]
  · decide
  · simp [certP2, certP3, certP131, certP151, certP77617]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP848560456088696711 : Nat.Prime 848560456088696711 := by
  apply prime_of_lucas_residues _ 17 [2, 5, 43, 214219, 9212051263]
  · decide
  · simp [certP2, certP5, certP43, certP214219, certP9212051263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP56422030412086982521161749 : Nat.Prime 56422030412086982521161749 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 53, 313639, 848560456088696711]
  · decide
  · simp [certP2, certP53, certP313639, certP848560456088696711]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1663 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1663*q^2) := by
  apply repeatCertificate 1663 1 1663 482254 1662 1663 1 [(2,4), (1637,1), (438001,1), (56422030412086982521161749,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1637, certP438001, certP56422030412086982521161749]
  · decide +kernel
private theorem certP2713 : Nat.Prime 2713 := by norm_num
private theorem certP359 : Nat.Prime 359 := by norm_num
private theorem certP1120081 : Nat.Prime 1120081 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 5, 13, 359]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP359]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2801 : Nat.Prime 2801 := by norm_num
private theorem certP28041917 : Nat.Prime 28041917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 7, 173, 827]
  · decide
  · simp [certP2, certP7, certP173, certP827]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP80116317707341 : Nat.Prime 80116317707341 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 17, 2801, 28041917]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP2801, certP28041917]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1664 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1664*q^2) := by
  apply repeatCertificate 1664 2 832 241127 768 223338299392 6 [(5,1), (17,1), (2713,1), (1120081,1), (80116317707341,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP17, certP2713, certP1120081, certP80116317707341]
  · decide +kernel
theorem range1601_1664 (s : ℕ) (lo : 1601 ≤ s) (hi : s ≤ 1664) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row1601
  · exact row1602
  · exact row1603
  · exact row1604
  · exact row1605
  · exact row1606
  · exact row1607
  · exact row1608
  · exact row1609
  · exact row1610
  · exact row1611
  · exact row1612
  · exact row1613
  · exact row1614
  · exact row1615
  · exact row1616
  · exact row1617
  · exact row1618
  · exact row1619
  · exact row1620
  · exact row1621
  · exact row1622
  · exact row1623
  · exact row1624
  · exact row1625
  · exact row1626
  · exact row1627
  · exact row1628
  · exact row1629
  · exact row1630
  · exact row1631
  · exact row1632
  · exact row1633
  · exact row1634
  · exact row1635
  · exact row1636
  · exact row1637
  · exact row1638
  · exact row1639
  · exact row1640
  · exact row1641
  · exact row1642
  · exact row1643
  · exact row1644
  · exact row1645
  · exact row1646
  · exact row1647
  · exact row1648
  · exact row1649
  · exact row1650
  · exact row1651
  · exact row1652
  · exact row1653
  · exact row1654
  · exact row1655
  · exact row1656
  · exact row1657
  · exact row1658
  · exact row1659
  · exact row1660
  · exact row1661
  · exact row1662
  · exact row1663
  · exact row1664
end TotientCounterexample.RepeatedRange_1601_1664
#print axioms TotientCounterexample.RepeatedRange_1601_1664.range1601_1664
