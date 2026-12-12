import Repeated
namespace TotientCounterexample.RepeatedRange_1473_1536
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
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP2099 : Nat.Prime 2099 := by norm_num
private theorem certP2434841 : Nat.Prime 2434841 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 29, 2099]
  · decide
  · simp [certP2, certP5, certP29, certP2099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP883 : Nat.Prime 883 := by norm_num
private theorem certP633569 : Nat.Prime 633569 := by norm_num
private theorem certP111888285401 : Nat.Prime 111888285401 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 883, 633569]
  · decide
  · simp [certP2, certP5, certP883, certP633569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP2621 : Nat.Prime 2621 := by norm_num
private theorem certP20019199 : Nat.Prime 20019199 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 19, 67, 2621]
  · decide
  · simp [certP2, certP3, certP19, certP67, certP2621]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12430481196673 : Nat.Prime 12430481196673 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 7, 11, 20019199]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP20019199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1473 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1473*q^2) := by
  apply repeatCertificate 1473 1 1473 482254 980 1473 1 [(2,4), (37,1), (61,1), (2434841,1), (111888285401,1), (12430481196673,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP61, certP2434841, certP111888285401, certP12430481196673]
  · decide +kernel
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP5857 : Nat.Prime 5857 := by norm_num
private theorem certP4275611 : Nat.Prime 4275611 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 73, 5857]
  · decide
  · simp [certP2, certP5, certP73, certP5857]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5541191857 : Nat.Prime 5541191857 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 3, 3, 4275611]
  · decide
  · simp [certP2, certP3, certP4275611]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP601 : Nat.Prime 601 := by norm_num
private theorem certP1748911 : Nat.Prime 1748911 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 97, 601]
  · decide
  · simp [certP2, certP3, certP5, certP97, certP601]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP130657 : Nat.Prime 130657 := by norm_num
private theorem certP914029858109 : Nat.Prime 914029858109 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1748911, 130657]
  · decide
  · simp [certP2, certP1748911, certP130657]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP341847166932767 : Nat.Prime 341847166932767 := by
  apply prime_of_lucas_residues _ 5 [2, 11, 17, 914029858109]
  · decide
  · simp [certP2, certP11, certP17, certP914029858109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2494116929941468033 : Nat.Prime 2494116929941468033 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 2, 2, 3, 19, 341847166932767]
  · decide
  · simp [certP2, certP3, certP19, certP341847166932767]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1474 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1474*q^2) := by
  apply repeatCertificate 1474 2 737 241127 660 10790417 5 [(2,4), (5541191857,1), (2494116929941468033,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5541191857, certP2494116929941468033]
  · decide +kernel
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP1193 : Nat.Prime 1193 := by norm_num
private theorem certP2861 : Nat.Prime 2861 := by norm_num
private theorem certP2383 : Nat.Prime 2383 := by norm_num
private theorem certP142841 : Nat.Prime 142841 := by norm_num
private theorem certP2571139 : Nat.Prime 2571139 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 142841]
  · decide
  · simp [certP2, certP3, certP142841]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP98032387793 : Nat.Prime 98032387793 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2383, 2571139]
  · decide
  · simp [certP2, certP2383, certP2571139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP919 : Nat.Prime 919 := by norm_num
private theorem certP508171 : Nat.Prime 508171 := by norm_num
private theorem certP136366671509 : Nat.Prime 136366671509 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 73, 919, 508171]
  · decide
  · simp [certP2, certP73, certP919, certP508171]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1090933372073 : Nat.Prime 1090933372073 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 136366671509]
  · decide
  · simp [certP2, certP136366671509]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1475 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1475*q^2) := by
  apply repeatCertificate 1475 1 1475 482254 1160 921875 3 [(2,4), (53,1), (1193,1), (2861,1), (98032387793,1), (1090933372073,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP1193, certP2861, certP98032387793, certP1090933372073]
  · decide +kernel
private theorem certP53197 : Nat.Prime 53197 := by norm_num
private theorem certP567097 : Nat.Prime 567097 := by norm_num
private theorem certP4517 : Nat.Prime 4517 := by norm_num
private theorem certP331 : Nat.Prime 331 := by norm_num
private theorem certP14477941 : Nat.Prime 14477941 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 3, 3, 3, 3, 3, 3, 5, 331]
  · decide
  · simp [certP2, certP3, certP5, certP331]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP915556032959 : Nat.Prime 915556032959 := by
  apply prime_of_lucas_residues _ 7 [2, 7, 4517, 14477941]
  · decide
  · simp [certP2, certP7, certP4517, certP14477941]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP100711163625491 : Nat.Prime 100711163625491 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 11, 915556032959]
  · decide
  · simp [certP2, certP5, certP11, certP915556032959]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53175494394259249 : Nat.Prime 53175494394259249 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 11, 100711163625491]
  · decide
  · simp [certP2, certP3, certP11, certP100711163625491]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1476 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1476*q^2) := by
  apply repeatCertificate 1476 2 738 241127 480 15303168 9 [(61,1), (53197,1), (567097,1), (53175494394259249,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP61, certP53197, certP567097, certP53175494394259249]
  · decide +kernel
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP395321 : Nat.Prime 395321 := by norm_num
private theorem certP12650273 : Nat.Prime 12650273 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 395321]
  · decide
  · simp [certP2, certP395321]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP251 : Nat.Prime 251 := by norm_num
private theorem certP659 : Nat.Prime 659 := by norm_num
private theorem certP8237 : Nat.Prime 8237 := by norm_num
private theorem certP18637 : Nat.Prime 18637 := by norm_num
private theorem certP4491115036705713152449 : Nat.Prime 4491115036705713152449 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 2, 3, 3, 37, 43, 193, 251, 659, 8237, 18637]
  · decide
  · simp [certP2, certP3, certP37, certP43, certP193, certP251, certP659, certP8237, certP18637]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1477 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1477*q^2) := by
  apply repeatCertificate 1477 1 1477 482254 1260 3546277 5 [(2,4), (113,1), (12650273,1), (4491115036705713152449,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP12650273, certP4491115036705713152449]
  · decide +kernel
private theorem certP1129 : Nat.Prime 1129 := by norm_num
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP1889 : Nat.Prime 1889 := by norm_num
private theorem certP5399 : Nat.Prime 5399 := by norm_num
private theorem certP1081063367 : Nat.Prime 1081063367 := by
  apply prime_of_lucas_residues _ 5 [2, 53, 1889, 5399]
  · decide
  · simp [certP2, certP53, certP1889, certP5399]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP119101 : Nat.Prime 119101 := by norm_num
private theorem certP383 : Nat.Prime 383 := by norm_num
private theorem certP2371 : Nat.Prime 2371 := by norm_num
private theorem certP1816187 : Nat.Prime 1816187 := by
  apply prime_of_lucas_residues _ 2 [2, 383, 2371]
  · decide
  · simp [certP2, certP383, certP2371]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2967336298433867 : Nat.Prime 2967336298433867 := by
  apply prime_of_lucas_residues _ 2 [2, 19, 19, 19, 119101, 1816187]
  · decide
  · simp [certP2, certP19, certP119101, certP1816187]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP71216071162412809 : Nat.Prime 71216071162412809 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 2967336298433867]
  · decide
  · simp [certP2, certP3, certP2967336298433867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP222652435773111029149125175477 : Nat.Prime 222652435773111029149125175477 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 241, 1081063367, 71216071162412809]
  · decide
  · simp [certP2, certP3, certP241, certP1081063367, certP71216071162412809]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1478 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1478*q^2) := by
  apply repeatCertificate 1478 2 739 241127 738 739 1 [(2,4), (1129,1), (222652435773111029149125175477,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1129, certP222652435773111029149125175477]
  · decide +kernel
private theorem certP382541 : Nat.Prime 382541 := by norm_num
private theorem certP271367 : Nat.Prime 271367 := by norm_num
private theorem certP1628203 : Nat.Prime 1628203 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 271367]
  · decide
  · simp [certP2, certP3, certP271367]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6512813 : Nat.Prime 6512813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1628203]
  · decide
  · simp [certP2, certP1628203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2687 : Nat.Prime 2687 := by norm_num
private theorem certP24697 : Nat.Prime 24697 := by norm_num
private theorem certP15130271293 : Nat.Prime 15130271293 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 19, 2687, 24697]
  · decide
  · simp [certP2, certP3, certP19, certP2687, certP24697]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP62094633386473 : Nat.Prime 62094633386473 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 19, 15130271293]
  · decide
  · simp [certP2, certP3, certP19, certP15130271293]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP248378533545893 : Nat.Prime 248378533545893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 62094633386473]
  · decide
  · simp [certP2, certP62094633386473]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP246491241240729461463278104219033 : Nat.Prime 246491241240729461463278104219033 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 7, 2371, 382541, 6512813, 248378533545893]
  · decide
  · simp [certP2, certP3, certP7, certP2371, certP382541, certP6512813, certP248378533545893]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1479 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1479*q^2) := by
  apply repeatCertificate 1479 1 1479 482254 896 1479 1 [(2,4), (5,2), (246491241240729461463278104219033,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP246491241240729461463278104219033]
  · decide +kernel
private theorem certP69557 : Nat.Prime 69557 := by norm_num
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP1213 : Nat.Prime 1213 := by norm_num
private theorem certP6271 : Nat.Prime 6271 := by norm_num
private theorem certP43651 : Nat.Prime 43651 := by norm_num
private theorem certP1833343 : Nat.Prime 1833343 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 43651]
  · decide
  · simp [certP2, certP3, certP7, certP43651]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP109417576927 : Nat.Prime 109417576927 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 7, 7, 29, 1833343]
  · decide
  · simp [certP2, certP3, certP7, certP29, certP1833343]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP539426250355135990271869 : Nat.Prime 539426250355135990271869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 17, 353, 1213, 6271, 109417576927]
  · decide
  · simp [certP2, certP3, certP17, certP353, certP1213, certP6271, certP109417576927]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1480 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1480*q^2) := by
  apply repeatCertificate 1480 2 740 241127 576 3031040 7 [(17,1), (69557,1), (539426250355135990271869,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP69557, certP539426250355135990271869]
  · decide +kernel
private theorem certP643 : Nat.Prime 643 := by norm_num
private theorem certP5407631 : Nat.Prime 5407631 := by
  apply prime_of_lucas_residues _ 13 [2, 5, 29, 29, 643]
  · decide
  · simp [certP2, certP5, certP29, certP643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP175333 : Nat.Prime 175333 := by norm_num
private theorem certP631900133 : Nat.Prime 631900133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 53, 175333]
  · decide
  · simp [certP2, certP17, certP53, certP175333]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP367 : Nat.Prime 367 := by norm_num
private theorem certP206369 : Nat.Prime 206369 := by norm_num
private theorem certP1347176833 : Nat.Prime 1347176833 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 2, 2, 3, 17, 206369]
  · decide
  · simp [certP2, certP3, certP17, certP206369]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP40415304991 : Nat.Prime 40415304991 := by
  apply prime_of_lucas_residues _ 15 [2, 3, 5, 1347176833]
  · decide
  · simp [certP2, certP3, certP5, certP1347176833]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4526514158993 : Nat.Prime 4526514158993 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 40415304991]
  · decide
  · simp [certP2, certP7, certP40415304991]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP93028918995624137 : Nat.Prime 93028918995624137 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 7, 367, 4526514158993]
  · decide
  · simp [certP2, certP7, certP367, certP4526514158993]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP25431001134058231079425807095716081 : Nat.Prime 25431001134058231079425807095716081 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 5407631, 631900133, 93028918995624137]
  · decide
  · simp [certP2, certP5, certP5407631, certP631900133, certP93028918995624137]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1481 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1481*q^2) := by
  apply repeatCertificate 1481 1 1481 482254 1480 1481 1 [(2,4), (25431001134058231079425807095716081,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP25431001134058231079425807095716081]
  · decide +kernel
private theorem certP2269 : Nat.Prime 2269 := by norm_num
private theorem certP809 : Nat.Prime 809 := by norm_num
private theorem certP41443 : Nat.Prime 41443 := by norm_num
private theorem certP4894998503 : Nat.Prime 4894998503 := by
  apply prime_of_lucas_residues _ 5 [2, 73, 809, 41443]
  · decide
  · simp [certP2, certP73, certP809, certP41443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP88854012826457 : Nat.Prime 88854012826457 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2269, 4894998503]
  · decide
  · simp [certP2, certP2269, certP4894998503]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP281 : Nat.Prime 281 := by norm_num
private theorem certP593 : Nat.Prime 593 := by norm_num
private theorem certP409 : Nat.Prime 409 := by norm_num
private theorem certP3217 : Nat.Prime 3217 := by norm_num
private theorem certP384199877 : Nat.Prime 384199877 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 73, 409, 3217]
  · decide
  · simp [certP2, certP73, certP409, certP3217]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15877053769826969 : Nat.Prime 15877053769826969 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 31, 281, 593, 384199877]
  · decide
  · simp [certP2, certP31, certP281, certP593, certP384199877]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1482 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1482*q^2) := by
  apply repeatCertificate 1482 2 741 241127 432 60021 5 [(2,4), (88854012826457,1), (15877053769826969,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP88854012826457, certP15877053769826969]
  · decide +kernel
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP911707 : Nat.Prime 911707 := by norm_num
private theorem certP2259209947 : Nat.Prime 2259209947 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 59, 911707]
  · decide
  · simp [certP2, certP3, certP7, certP59, certP911707]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP149107856503 : Nat.Prime 149107856503 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 11, 2259209947]
  · decide
  · simp [certP2, certP3, certP11, certP2259209947]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP199 : Nat.Prime 199 := by norm_num
private theorem certP311 : Nat.Prime 311 := by norm_num
private theorem certP61393889 : Nat.Prime 61393889 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 31, 199, 311]
  · decide
  · simp [certP2, certP31, certP199, certP311]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2011062677259637 : Nat.Prime 2011062677259637 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 7, 11, 13, 101, 61393889]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP13, certP101, certP61393889]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP48578169706097770721318844583 : Nat.Prime 48578169706097770721318844583 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 3, 149107856503, 2011062677259637]
  · decide
  · simp [certP2, certP3, certP149107856503, certP2011062677259637]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP25568828155786325032541845933194553 : Nat.Prime 25568828155786325032541845933194553 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 7, 13, 241, 48578169706097770721318844583]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP241, certP48578169706097770721318844583]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1483 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1483*q^2) := by
  apply repeatCertificate 1483 1 1483 482254 1482 1483 1 [(2,4), (25568828155786325032541845933194553,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP25568828155786325032541845933194553]
  · decide +kernel
private theorem certP215771 : Nat.Prime 215771 := by norm_num
private theorem certP7767757 : Nat.Prime 7767757 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 215771]
  · decide
  · simp [certP2, certP3, certP215771]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10799 : Nat.Prime 10799 := by norm_num
private theorem certP17494381 : Nat.Prime 17494381 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 3, 3, 3, 5, 10799]
  · decide
  · simp [certP2, certP3, certP5, certP10799]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6247 : Nat.Prime 6247 := by norm_num
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP457 : Nat.Prime 457 := by norm_num
private theorem certP4542581 : Nat.Prime 4542581 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 71, 457]
  · decide
  · simp [certP2, certP5, certP7, certP71, certP457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9085163 : Nat.Prime 9085163 := by
  apply prime_of_lucas_residues _ 2 [2, 4542581]
  · decide
  · simp [certP2, certP4542581]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP54510979 : Nat.Prime 54510979 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 9085163]
  · decide
  · simp [certP2, certP3, certP9085163]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3432543264995041 : Nat.Prime 3432543264995041 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 3, 5, 7, 6247, 54510979]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP6247, certP54510979]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1484 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1484*q^2) := by
  apply repeatCertificate 1484 2 742 241127 624 189952 9 [(5,2), (7767757,1), (17494381,1), (3432543264995041,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP7767757, certP17494381, certP3432543264995041]
  · decide +kernel
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP521 : Nat.Prime 521 := by norm_num
private theorem certP48049 : Nat.Prime 48049 := by norm_num
private theorem certP3541 : Nat.Prime 3541 := by norm_num
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP2411 : Nat.Prime 2411 := by norm_num
private theorem certP96623237 : Nat.Prime 96623237 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 43, 233, 2411]
  · decide
  · simp [certP2, certP43, certP233, certP2411]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP772985897 : Nat.Prime 772985897 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 96623237]
  · decide
  · simp [certP2, certP96623237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP350354311843457 : Nat.Prime 350354311843457 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 3541, 772985897]
  · decide
  · simp [certP2, certP3541, certP772985897]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1485 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1485*q^2) := by
  apply repeatCertificate 1485 1 1485 482254 720 30447140625 6 [(2,4), (137,1), (157,1), (521,1), (48049,1), (350354311843457,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP137, certP157, certP521, certP48049, certP350354311843457]
  · decide +kernel
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP1821997 : Nat.Prime 1821997 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 11, 43, 107]
  · decide
  · simp [certP2, certP3, certP11, certP43, certP107]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP1117 : Nat.Prime 1117 := by norm_num
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP7687 : Nat.Prime 7687 := by norm_num
private theorem certP1289 : Nat.Prime 1289 := by norm_num
private theorem certP1611251 : Nat.Prime 1611251 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 5, 5, 5, 1289]
  · decide
  · simp [certP2, certP5, certP1289]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP106342567 : Nat.Prime 106342567 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 11, 1611251]
  · decide
  · simp [certP2, certP3, certP11, certP1611251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP91029237353 : Nat.Prime 91029237353 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 107, 106342567]
  · decide
  · simp [certP2, certP107, certP106342567]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5064730768640314619 : Nat.Prime 5064730768640314619 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 11, 47, 7687, 91029237353]
  · decide
  · simp [certP2, certP7, certP11, certP47, certP7687, certP91029237353]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP140980022372795087221221161 : Nat.Prime 140980022372795087221221161 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 7, 89, 1117, 5064730768640314619]
  · decide
  · simp [certP2, certP5, certP7, certP89, certP1117, certP5064730768640314619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1486 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1486*q^2) := by
  apply repeatCertificate 1486 2 743 241127 742 743 1 [(2,4), (1821997,1), (140980022372795087221221161,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1821997, certP140980022372795087221221161]
  · decide +kernel
private theorem certP25457 : Nat.Prime 25457 := by norm_num
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP7577 : Nat.Prime 7577 := by norm_num
private theorem certP63374029 : Nat.Prime 63374029 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 17, 41, 7577]
  · decide
  · simp [certP2, certP3, certP17, certP41, certP7577]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP760488349 : Nat.Prime 760488349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 63374029]
  · decide
  · simp [certP2, certP3, certP63374029]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP10909 : Nat.Prime 10909 := by norm_num
private theorem certP5934497 : Nat.Prime 5934497 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 17, 10909]
  · decide
  · simp [certP2, certP17, certP10909]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP419 : Nat.Prime 419 := by norm_num
private theorem certP4317377 : Nat.Prime 4317377 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 7, 23, 419]
  · decide
  · simp [certP2, certP7, certP23, certP419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26851290975378713 : Nat.Prime 26851290975378713 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 131, 5934497, 4317377]
  · decide
  · simp [certP2, certP131, certP5934497, certP4317377]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8984841334649117123610528281 : Nat.Prime 8984841334649117123610528281 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 11, 760488349, 26851290975378713]
  · decide
  · simp [certP2, certP5, certP11, certP760488349, certP26851290975378713]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1487 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1487*q^2) := by
  apply repeatCertificate 1487 1 1487 482254 1486 1487 1 [(2,4), (113,1), (25457,1), (8984841334649117123610528281,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP25457, certP8984841334649117123610528281]
  · decide +kernel
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP349 : Nat.Prime 349 := by norm_num
private theorem certP4273 : Nat.Prime 4273 := by norm_num
private theorem certP701 : Nat.Prime 701 := by norm_num
private theorem certP39199921 : Nat.Prime 39199921 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 5, 233, 701]
  · decide
  · simp [certP2, certP3, certP5, certP233, certP701]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6637 : Nat.Prime 6637 := by norm_num
private theorem certP1393771 : Nat.Prime 1393771 := by
  apply prime_of_lucas_residues _ 13 [2, 3, 5, 7, 6637]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP6637]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2274634273 : Nat.Prime 2274634273 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 17, 1393771]
  · decide
  · simp [certP2, certP3, certP17, certP1393771]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1488 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1488*q^2) := by
  apply repeatCertificate 1488 2 744 241127 480 3949461504 7 [(17,1), (173,1), (349,1), (4273,1), (39199921,1), (2274634273,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP173, certP349, certP4273, certP39199921, certP2274634273]
  · decide +kernel
private theorem certP673 : Nat.Prime 673 := by norm_num
private theorem certP953 : Nat.Prime 953 := by norm_num
private theorem certP563 : Nat.Prime 563 := by norm_num
private theorem certP2472697 : Nat.Prime 2472697 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 61, 563]
  · decide
  · simp [certP2, certP3, certP61, certP563]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP41687 : Nat.Prime 41687 := by norm_num
private theorem certP7253539 : Nat.Prime 7253539 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 29, 41687]
  · decide
  · simp [certP2, certP3, certP29, certP41687]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29014157 : Nat.Prime 29014157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7253539]
  · decide
  · simp [certP2, certP7253539]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6899 : Nat.Prime 6899 := by norm_num
private theorem certP462329587 : Nat.Prime 462329587 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 17, 73, 6899]
  · decide
  · simp [certP2, certP3, certP17, certP73, certP6899]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP323630710901 : Nat.Prime 323630710901 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 5, 7, 462329587]
  · decide
  · simp [certP2, certP5, certP7, certP462329587]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1489 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1489*q^2) := by
  apply repeatCertificate 1489 1 1489 482254 1488 1489 1 [(2,4), (5,1), (349,1), (673,1), (953,1), (2472697,1), (29014157,1), (323630710901,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP349, certP673, certP953, certP2472697, certP29014157, certP323630710901]
  · decide +kernel
private theorem certP25469 : Nat.Prime 25469 := by norm_num
private theorem certP347 : Nat.Prime 347 := by norm_num
private theorem certP2609 : Nat.Prime 2609 := by norm_num
private theorem certP416448581 : Nat.Prime 416448581 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 23, 347, 2609]
  · decide
  · simp [certP2, certP5, certP23, certP347, certP2609]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP587 : Nat.Prime 587 := by norm_num
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP3701 : Nat.Prime 3701 := by norm_num
private theorem certP167507261 : Nat.Prime 167507261 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 31, 73, 3701]
  · decide
  · simp [certP2, certP5, certP31, certP73, certP3701]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP241545470363 : Nat.Prime 241545470363 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 103, 167507261]
  · decide
  · simp [certP2, certP7, certP103, certP167507261]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP483090940727 : Nat.Prime 483090940727 := by
  apply prime_of_lucas_residues _ 5 [2, 241545470363]
  · decide
  · simp [certP2, certP241545470363]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30626033278328893 : Nat.Prime 30626033278328893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 587, 483090940727]
  · decide
  · simp [certP2, certP3, certP587, certP483090940727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1490 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1490*q^2) := by
  apply repeatCertificate 1490 2 745 241127 592 745 1 [(2,4), (13,1), (41,1), (25469,1), (416448581,1), (30626033278328893,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP41, certP25469, certP416448581, certP30626033278328893]
  · decide +kernel
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP49261 : Nat.Prime 49261 := by norm_num
private theorem certP806205527 : Nat.Prime 806205527 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 7, 167, 49261]
  · decide
  · simp [certP2, certP7, certP167, certP49261]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP907 : Nat.Prime 907 := by norm_num
private theorem certP45631171 : Nat.Prime 45631171 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5, 13, 43, 907]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP43, certP907]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP273787027 : Nat.Prime 273787027 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 45631171]
  · decide
  · simp [certP2, certP3, certP45631171]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP78265854686329 : Nat.Prime 78265854686329 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 43, 277, 273787027]
  · decide
  · simp [certP2, certP3, certP43, certP277, certP273787027]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27667370920111092219235137841 : Nat.Prime 27667370920111092219235137841 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 2, 3, 3, 3, 5, 7, 29, 806205527, 78265854686329]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP29, certP806205527, certP78265854686329]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1491 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1491*q^2) := by
  apply repeatCertificate 1491 1 1491 482254 840 289971171 5 [(2,4), (27667370920111092219235137841,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP27667370920111092219235137841]
  · decide +kernel
private theorem certP5527 : Nat.Prime 5527 := by norm_num
private theorem certP2984581 : Nat.Prime 2984581 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 3, 5, 5527]
  · decide
  · simp [certP2, certP3, certP5, certP5527]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP109313 : Nat.Prime 109313 := by norm_num
private theorem certP19239089 : Nat.Prime 19239089 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 11, 109313]
  · decide
  · simp [certP2, certP11, certP109313]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP923476273 : Nat.Prime 923476273 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 19239089]
  · decide
  · simp [certP2, certP3, certP19239089]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP605411 : Nat.Prime 605411 := by norm_num
private theorem certP1271363101 : Nat.Prime 1271363101 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 5, 7, 605411]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP605411]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4643497 : Nat.Prime 4643497 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 11, 11, 13, 41]
  · decide
  · simp [certP2, certP3, certP11, certP13, certP41]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1492 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1492*q^2) := by
  apply repeatCertificate 1492 2 746 241127 744 190976 9 [(2984581,1), (923476273,1), (1271363101,1), (4643497,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2984581, certP923476273, certP1271363101, certP4643497]
  · decide +kernel
private theorem certP559513 : Nat.Prime 559513 := by norm_num
private theorem certP7070006269 : Nat.Prime 7070006269 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 3, 13, 559513]
  · decide
  · simp [certP2, certP3, certP13, certP559513]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14083 : Nat.Prime 14083 := by norm_num
private theorem certP421 : Nat.Prime 421 := by norm_num
private theorem certP1489 : Nat.Prime 1489 := by norm_num
private theorem certP45779 : Nat.Prime 45779 := by norm_num
private theorem certP3112973 : Nat.Prime 3112973 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 45779]
  · decide
  · simp [certP2, certP17, certP45779]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1287941339214421 : Nat.Prime 1287941339214421 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 11, 421, 1489, 3112973]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP421, certP1489, certP3112973]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2829540149304443787109 : Nat.Prime 2829540149304443787109 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 13, 14083, 1287941339214421]
  · decide
  · simp [certP2, certP3, certP13, certP14083, certP1287941339214421]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1493 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1493*q^2) := by
  apply repeatCertificate 1493 1 1493 482254 1492 1493 1 [(2,4), (13,1), (101,1), (7070006269,1), (2829540149304443787109,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP101, certP7070006269, certP2829540149304443787109]
  · decide +kernel
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP3643 : Nat.Prime 3643 := by norm_num
private theorem certP2418953 : Nat.Prime 2418953 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 83, 3643]
  · decide
  · simp [certP2, certP83, certP3643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP657955217 : Nat.Prime 657955217 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 17, 2418953]
  · decide
  · simp [certP2, certP17, certP2418953]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1609 : Nat.Prime 1609 := by norm_num
private theorem certP27107 : Nat.Prime 27107 := by norm_num
private theorem certP87230327 : Nat.Prime 87230327 := by
  apply prime_of_lucas_residues _ 5 [2, 1609, 27107]
  · decide
  · simp [certP2, certP1609, certP27107]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP208609 : Nat.Prime 208609 := by norm_num
private theorem certP27536389 : Nat.Prime 27536389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 208609]
  · decide
  · simp [certP2, certP3, certP11, certP208609]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP507160014909763521421 : Nat.Prime 507160014909763521421 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 5, 17, 23, 87230327, 27536389]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP23, certP87230327, certP27536389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1494 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1494*q^2) := by
  apply repeatCertificate 1494 2 747 241127 492 60507 3 [(2,4), (5,1), (657955217,1), (507160014909763521421,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP657955217, certP507160014909763521421]
  · decide +kernel
private theorem certP191 : Nat.Prime 191 := by norm_num
private theorem certP1931 : Nat.Prime 1931 := by norm_num
private theorem certP31181 : Nat.Prime 31181 := by norm_num
private theorem certP3404061449897 : Nat.Prime 3404061449897 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 37, 191, 1931, 31181]
  · decide
  · simp [certP2, certP37, certP191, certP1931, certP31181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1549 : Nat.Prime 1549 := by norm_num
private theorem certP866623 : Nat.Prime 866623 := by norm_num
private theorem certP6469 : Nat.Prime 6469 := by norm_num
private theorem certP756433109 : Nat.Prime 756433109 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 31, 41, 6469]
  · decide
  · simp [certP2, certP23, certP31, certP41, certP6469]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2786353830741435483593 : Nat.Prime 2786353830741435483593 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 7, 7, 1549, 866623, 756433109]
  · decide
  · simp [certP2, certP7, certP1549, certP866623, certP756433109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1495 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1495*q^2) := by
  apply repeatCertificate 1495 1 1495 482254 1056 1495 1 [(2,4), (3404061449897,1), (2786353830741435483593,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP3404061449897, certP2786353830741435483593]
  · decide +kernel
private theorem certP3049 : Nat.Prime 3049 := by norm_num
private theorem certP71411 : Nat.Prime 71411 := by norm_num
private theorem certP82129 : Nat.Prime 82129 := by norm_num
private theorem certP1806839 : Nat.Prime 1806839 := by
  apply prime_of_lucas_residues _ 11 [2, 11, 82129]
  · decide
  · simp [certP2, certP11, certP82129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7741690789741 : Nat.Prime 7741690789741 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 5, 71411, 1806839]
  · decide
  · simp [certP2, certP3, certP5, certP71411, certP1806839]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP115499 : Nat.Prime 115499 := by norm_num
private theorem certP119425967 : Nat.Prime 119425967 := by
  apply prime_of_lucas_residues _ 5 [2, 11, 47, 115499]
  · decide
  · simp [certP2, certP11, certP47, certP115499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2866223209 : Nat.Prime 2866223209 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 119425967]
  · decide
  · simp [certP2, certP3, certP119425967]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP32823988189469 : Nat.Prime 32823988189469 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 409, 2866223209]
  · decide
  · simp [certP2, certP7, certP409, certP2866223209]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1496 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1496*q^2) := by
  apply repeatCertificate 1496 2 748 241127 640 3063808 7 [(3049,1), (7741690789741,1), (32823988189469,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP3049, certP7741690789741, certP32823988189469]
  · decide +kernel
private theorem certP881 : Nat.Prime 881 := by norm_num
private theorem certP10459 : Nat.Prime 10459 := by norm_num
private theorem certP3167 : Nat.Prime 3167 := by norm_num
private theorem certP1301 : Nat.Prime 1301 := by norm_num
private theorem certP8731 : Nat.Prime 8731 := by norm_num
private theorem certP29881 : Nat.Prime 29881 := by norm_num
private theorem certP678838410623 : Nat.Prime 678838410623 := by
  apply prime_of_lucas_residues _ 5 [2, 1301, 8731, 29881]
  · decide
  · simp [certP2, certP1301, certP8731, certP29881]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP166955477836273677979 : Nat.Prime 166955477836273677979 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 43, 43, 3167, 678838410623]
  · decide
  · simp [certP2, certP3, certP7, certP43, certP3167, certP678838410623]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP114270499705606533883965703841 : Nat.Prime 114270499705606533883965703841 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 2, 5, 409, 10459, 166955477836273677979]
  · decide
  · simp [certP2, certP5, certP409, certP10459, certP166955477836273677979]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1497 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1497*q^2) := by
  apply repeatCertificate 1497 1 1497 482254 996 121257 5 [(2,4), (881,1), (114270499705606533883965703841,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP881, certP114270499705606533883965703841]
  · decide +kernel
private theorem certP4673 : Nat.Prime 4673 := by norm_num
private theorem certP10061 : Nat.Prime 10061 := by norm_num
private theorem certP863 : Nat.Prime 863 := by norm_num
private theorem certP1283 : Nat.Prime 1283 := by norm_num
private theorem certP4428917 : Nat.Prime 4428917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 863, 1283]
  · decide
  · simp [certP2, certP863, certP1283]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP8747 : Nat.Prime 8747 := by norm_num
private theorem certP2097451 : Nat.Prime 2097451 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 5, 5, 59, 79]
  · decide
  · simp [certP2, certP3, certP5, certP59, certP79]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12951533752663769 : Nat.Prime 12951533752663769 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 79, 1117, 8747, 2097451]
  · decide
  · simp [certP2, certP79, certP1117, certP8747, certP2097451]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1498 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1498*q^2) := by
  apply repeatCertificate 1498 2 749 241127 636 749 1 [(2,4), (73,1), (4673,1), (10061,1), (4428917,1), (12951533752663769,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP4673, certP10061, certP4428917, certP12951533752663769]
  · decide +kernel
private theorem certP2917 : Nat.Prime 2917 := by norm_num
private theorem certP205519 : Nat.Prime 205519 := by norm_num
private theorem certP68643347 : Nat.Prime 68643347 := by
  apply prime_of_lucas_residues _ 2 [2, 167, 205519]
  · decide
  · simp [certP2, certP167, certP205519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP113673382633 : Nat.Prime 113673382633 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 23, 68643347]
  · decide
  · simp [certP2, certP3, certP23, certP68643347]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6551 : Nat.Prime 6551 := by norm_num
private theorem certP1627 : Nat.Prime 1627 := by norm_num
private theorem certP5076241 : Nat.Prime 5076241 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 3, 5, 13, 1627]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP1627]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP112067 : Nat.Prime 112067 := by norm_num
private theorem certP6724021 : Nat.Prime 6724021 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 112067]
  · decide
  · simp [certP2, certP3, certP5, certP112067]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16099462969792891993 : Nat.Prime 16099462969792891993 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 3, 6551, 5076241, 6724021]
  · decide
  · simp [certP2, certP3, certP6551, certP5076241, certP6724021]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1499 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1499*q^2) := by
  apply repeatCertificate 1499 1 1499 482254 1498 1499 1 [(2,4), (5,1), (2917,1), (113673382633,1), (16099462969792891993,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP2917, certP113673382633, certP16099462969792891993]
  · decide +kernel
private theorem certP859 : Nat.Prime 859 := by norm_num
private theorem certP6332549 : Nat.Prime 6332549 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 19, 97, 859]
  · decide
  · simp [certP2, certP19, certP97, certP859]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5197 : Nat.Prime 5197 := by norm_num
private theorem certP11353 : Nat.Prime 11353 := by norm_num
private theorem certP17909 : Nat.Prime 17909 := by norm_num
private theorem certP464929783018361 : Nat.Prime 464929783018361 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 11, 5197, 11353, 17909]
  · decide
  · simp [certP2, certP5, certP11, certP5197, certP11353, certP17909]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1500 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1500*q^2) := by
  apply repeatCertificate 1500 2 750 241127 400 75000000000 9 [(53,1), (113,1), (6332549,1), (464929783018361,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP53, certP113, certP6332549, certP464929783018361]
  · decide +kernel
private theorem certP1741 : Nat.Prime 1741 := by norm_num
private theorem certP2113 : Nat.Prime 2113 := by norm_num
private theorem certP557551 : Nat.Prime 557551 := by norm_num
private theorem certP42251214781 : Nat.Prime 42251214781 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 421, 557551]
  · decide
  · simp [certP2, certP3, certP5, certP421, certP557551]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP3446371 : Nat.Prime 3446371 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 5, 149, 257]
  · decide
  · simp [certP2, certP3, certP5, certP149, certP257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP293 : Nat.Prime 293 := by norm_num
private theorem certP2129 : Nat.Prime 2129 := by norm_num
private theorem certP2032330627 : Nat.Prime 2032330627 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 181, 293, 2129]
  · decide
  · simp [certP2, certP3, certP181, certP293, certP2129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28016661341218469 : Nat.Prime 28016661341218469 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3446371, 2032330627]
  · decide
  · simp [certP2, certP3446371, certP2032330627]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1501 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1501*q^2) := by
  apply repeatCertificate 1501 1 1501 482254 1404 1501 1 [(2,4), (5,1), (1741,1), (2113,1), (42251214781,1), (28016661341218469,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP1741, certP2113, certP42251214781, certP28016661341218469]
  · decide +kernel
private theorem certP359 : Nat.Prime 359 := by norm_num
private theorem certP1415179 : Nat.Prime 1415179 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 73, 359]
  · decide
  · simp [certP2, certP3, certP73, certP359]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5660717 : Nat.Prime 5660717 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1415179]
  · decide
  · simp [certP2, certP1415179]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5531 : Nat.Prime 5531 := by norm_num
private theorem certP11814217 : Nat.Prime 11814217 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 89, 5531]
  · decide
  · simp [certP2, certP3, certP89, certP5531]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12071 : Nat.Prime 12071 := by norm_num
private theorem certP1367 : Nat.Prime 1367 := by norm_num
private theorem certP192684119 : Nat.Prime 192684119 := by
  apply prime_of_lucas_residues _ 11 [2, 11, 43, 149, 1367]
  · decide
  · simp [certP2, certP11, certP43, certP149, certP1367]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1883970900363691 : Nat.Prime 1883970900363691 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 3, 5, 12071, 192684119]
  · decide
  · simp [certP2, certP3, certP5, certP12071, certP192684119]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4009090075973934449 : Nat.Prime 4009090075973934449 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 19, 1883970900363691]
  · decide
  · simp [certP2, certP7, certP19, certP1883970900363691]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1502 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1502*q^2) := by
  apply repeatCertificate 1502 2 751 241127 750 751 1 [(2,4), (5660717,1), (11814217,1), (4009090075973934449,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5660717, certP11814217, certP4009090075973934449]
  · decide +kernel
private theorem certP5861 : Nat.Prime 5861 := by norm_num
private theorem certP118037 : Nat.Prime 118037 := by norm_num
private theorem certP681809 : Nat.Prime 681809 := by norm_num
private theorem certP433 : Nat.Prime 433 := by norm_num
private theorem certP3943 : Nat.Prime 3943 := by norm_num
private theorem certP772073554267 : Nat.Prime 772073554267 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 7, 37, 97, 433, 3943]
  · decide
  · simp [certP2, certP3, certP7, certP37, certP97, certP433, certP3943]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP146362118301140111994121 : Nat.Prime 146362118301140111994121 := by
  apply prime_of_lucas_residues _ 41 [2, 2, 2, 3, 5, 7, 331, 681809, 772073554267]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP331, certP681809, certP772073554267]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1503 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1503*q^2) := by
  apply repeatCertificate 1503 1 1503 482254 996 121743 3 [(2,4), (5861,1), (118037,1), (146362118301140111994121,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5861, certP118037, certP146362118301140111994121]
  · decide +kernel
private theorem certP69493 : Nat.Prime 69493 := by norm_num
private theorem certP2278519 : Nat.Prime 2278519 := by
  apply prime_of_lucas_residues _ 21 [2, 3, 11, 19, 23, 79]
  · decide
  · simp [certP2, certP3, certP11, certP19, certP23, certP79]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP307259 : Nat.Prime 307259 := by norm_num
private theorem certP129048781 : Nat.Prime 129048781 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 7, 307259]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP307259]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP67186099735637323161577 : Nat.Prime 67186099735637323161577 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 137, 69493, 2278519, 129048781]
  · decide
  · simp [certP2, certP3, certP137, certP69493, certP2278519, certP129048781]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1504 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1504*q^2) := by
  apply repeatCertificate 1504 2 752 241127 736 3154116608 7 [(5,1), (17,1), (173,1), (67186099735637323161577,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP17, certP173, certP67186099735637323161577]
  · decide +kernel
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP439763 : Nat.Prime 439763 := by norm_num
private theorem certP14072417 : Nat.Prime 14072417 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 439763]
  · decide
  · simp [certP2, certP439763]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP284957 : Nat.Prime 284957 := by norm_num
private theorem certP2279657 : Nat.Prime 2279657 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 284957]
  · decide
  · simp [certP2, certP284957]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5434702289 : Nat.Prime 5434702289 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 149, 2279657]
  · decide
  · simp [certP2, certP149, certP2279657]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP91309 : Nat.Prime 91309 := by norm_num
private theorem certP6940214473 : Nat.Prime 6940214473 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3167, 91309]
  · decide
  · simp [certP2, certP3, certP3167, certP91309]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1505 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1505*q^2) := by
  apply repeatCertificate 1505 1 1505 482254 1008 3613505 5 [(2,4), (61,1), (109,1), (14072417,1), (5434702289,1), (6940214473,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP109, certP14072417, certP5434702289, certP6940214473]
  · decide +kernel
private theorem certP401101 : Nat.Prime 401101 := by norm_num
private theorem certP2939 : Nat.Prime 2939 := by norm_num
private theorem certP211049 : Nat.Prime 211049 := by norm_num
private theorem certP97157 : Nat.Prime 97157 := by norm_num
private theorem certP24094937 : Nat.Prime 24094937 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 31, 97157]
  · decide
  · simp [certP2, certP31, certP97157]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP874656525733037 : Nat.Prime 874656525733037 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 43, 211049, 24094937]
  · decide
  · simp [certP2, certP43, certP211049, certP24094937]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP659188081365709209168977 : Nat.Prime 659188081365709209168977 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 11, 31, 47, 2939, 874656525733037]
  · decide
  · simp [certP2, certP11, certP31, certP47, certP2939, certP874656525733037]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1506 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1506*q^2) := by
  apply repeatCertificate 1506 2 753 241127 500 753 1 [(2,4), (13,1), (41,1), (401101,1), (659188081365709209168977,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP41, certP401101, certP659188081365709209168977]
  · decide +kernel
private theorem certP797 : Nat.Prime 797 := by norm_num
private theorem certP599 : Nat.Prime 599 := by norm_num
private theorem certP162079 : Nat.Prime 162079 := by norm_num
private theorem certP6807319 : Nat.Prime 6807319 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 162079]
  · decide
  · simp [certP2, certP3, certP7, certP162079]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2001351787 : Nat.Prime 2001351787 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 7, 7, 6807319]
  · decide
  · simp [certP2, certP3, certP7, certP6807319]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP51133 : Nat.Prime 51133 := by norm_num
private theorem certP445321 : Nat.Prime 445321 := by norm_num
private theorem certP2671927 : Nat.Prime 2671927 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 445321]
  · decide
  · simp [certP2, certP3, certP445321]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP176347183 : Nat.Prime 176347183 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 11, 2671927]
  · decide
  · simp [certP2, certP3, certP11, certP2671927]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1902535301554099791924225233 : Nat.Prime 1902535301554099791924225233 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 11, 599, 2001351787, 51133, 176347183]
  · decide
  · simp [certP2, certP11, certP599, certP2001351787, certP51133, certP176347183]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1507 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1507*q^2) := by
  apply repeatCertificate 1507 1 1507 482254 1360 1507 1 [(2,4), (37,1), (353,1), (797,1), (1902535301554099791924225233,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP353, certP797, certP1902535301554099791924225233]
  · decide +kernel
private theorem certP7333 : Nat.Prime 7333 := by norm_num
private theorem certP496609 : Nat.Prime 496609 := by norm_num
private theorem certP2267 : Nat.Prime 2267 := by norm_num
private theorem certP409337 : Nat.Prime 409337 := by norm_num
private theorem certP163 : Nat.Prime 163 := by norm_num
private theorem certP2699 : Nat.Prime 2699 := by norm_num
private theorem certP60711307 : Nat.Prime 60711307 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 23, 163, 2699]
  · decide
  · simp [certP2, certP3, certP23, certP163, certP2699]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4281694699242798029 : Nat.Prime 4281694699242798029 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 19, 2267, 409337, 60711307]
  · decide
  · simp [certP2, certP19, certP2267, certP409337, certP60711307]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1508 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1508*q^2) := by
  apply repeatCertificate 1508 2 754 241127 672 193024 9 [(881,1), (7333,1), (496609,1), (4281694699242798029,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP881, certP7333, certP496609, certP4281694699242798029]
  · decide +kernel
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP99149 : Nat.Prime 99149 := by norm_num
private theorem certP4721 : Nat.Prime 4721 := by norm_num
private theorem certP30252169 : Nat.Prime 30252169 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 89, 4721]
  · decide
  · simp [certP2, certP3, certP89, certP4721]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9491 : Nat.Prime 9491 := by norm_num
private theorem certP15233 : Nat.Prime 15233 := by norm_num
private theorem certP9257 : Nat.Prime 9257 := by norm_num
private theorem certP88721 : Nat.Prime 88721 := by norm_num
private theorem certP4927741783 : Nat.Prime 4927741783 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 9257, 88721]
  · decide
  · simp [certP2, certP3, certP9257, certP88721]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2849740727595786197 : Nat.Prime 2849740727595786197 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 9491, 15233, 4927741783]
  · decide
  · simp [certP2, certP9491, certP15233, certP4927741783]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1509 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1509*q^2) := by
  apply repeatCertificate 1509 1 1509 482254 1004 1509 1 [(2,4), (5,1), (197,1), (99149,1), (30252169,1), (2849740727595786197,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP197, certP99149, certP30252169, certP2849740727595786197]
  · decide +kernel
private theorem certP2879 : Nat.Prime 2879 := by norm_num
private theorem certP9040061 : Nat.Prime 9040061 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 157, 2879]
  · decide
  · simp [certP2, certP5, certP157, certP2879]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP138289 : Nat.Prime 138289 := by norm_num
private theorem certP1382891 : Nat.Prime 1382891 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 138289]
  · decide
  · simp [certP2, certP5, certP138289]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2765783 : Nat.Prime 2765783 := by
  apply prime_of_lucas_residues _ 5 [2, 1382891]
  · decide
  · simp [certP2, certP1382891]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP179 : Nat.Prime 179 := by norm_num
private theorem certP6311 : Nat.Prime 6311 := by norm_num
private theorem certP39191 : Nat.Prime 39191 := by norm_num
private theorem certP4702921 : Nat.Prime 4702921 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 39191]
  · decide
  · simp [certP2, certP3, certP5, certP39191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP116880369389279 : Nat.Prime 116880369389279 := by
  apply prime_of_lucas_residues _ 11 [2, 11, 179, 6311, 4702921]
  · decide
  · simp [certP2, certP11, certP179, certP6311, certP4702921]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP32326573869058824045701 : Nat.Prime 32326573869058824045701 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 2765783, 116880369389279]
  · decide
  · simp [certP2, certP5, certP2765783, certP116880369389279]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1510 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1510*q^2) := by
  apply repeatCertificate 1510 2 755 241127 600 471875 5 [(2,4), (9040061,1), (32326573869058824045701,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP9040061, certP32326573869058824045701]
  · decide +kernel
private theorem certP53353 : Nat.Prime 53353 := by norm_num
private theorem certP3100301 : Nat.Prime 3100301 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 7, 43, 103]
  · decide
  · simp [certP2, certP5, certP7, certP43, certP103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37203613 : Nat.Prime 37203613 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3100301]
  · decide
  · simp [certP2, certP3, certP3100301]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP324977 : Nat.Prime 324977 := by norm_num
private theorem certP1109 : Nat.Prime 1109 := by norm_num
private theorem certP14593 : Nat.Prime 14593 := by norm_num
private theorem certP209420373423799 : Nat.Prime 209420373423799 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 19, 157, 241, 1109, 14593]
  · decide
  · simp [certP2, certP3, certP19, certP157, certP241, certP1109, certP14593]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP816681656329751131477 : Nat.Prime 816681656329751131477 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 324977, 209420373423799]
  · decide
  · simp [certP2, certP3, certP324977, certP209420373423799]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1511 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1511*q^2) := by
  apply repeatCertificate 1511 1 1511 482254 1510 1511 1 [(2,4), (17,1), (53353,1), (37203613,1), (816681656329751131477,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP53353, certP37203613, certP816681656329751131477]
  · decide +kernel
private theorem certP11551 : Nat.Prime 11551 := by norm_num
private theorem certP1487 : Nat.Prime 1487 := by norm_num
private theorem certP211 : Nat.Prime 211 := by norm_num
private theorem certP175625851 : Nat.Prime 175625851 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 5, 31, 179, 211]
  · decide
  · simp [certP2, certP3, certP5, certP31, certP179, certP211]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3055520993112901 : Nat.Prime 3055520993112901 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 5, 13, 1487, 175625851]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP1487, certP175625851]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP891958130639851602765673 : Nat.Prime 891958130639851602765673 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 3, 3, 13, 11551, 3055520993112901]
  · decide
  · simp [certP2, certP3, certP13, certP11551, certP3055520993112901]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1512 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1512*q^2) := by
  apply repeatCertificate 1512 2 756 241127 432 1645647446016 7 [(891958130639851602765673,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP891958130639851602765673]
  · decide +kernel
private theorem certP1069 : Nat.Prime 1069 := by norm_num
private theorem certP272009 : Nat.Prime 272009 := by norm_num
private theorem certP227 : Nat.Prime 227 := by norm_num
private theorem certP6321983 : Nat.Prime 6321983 := by
  apply prime_of_lucas_residues _ 5 [2, 71, 211, 211]
  · decide
  · simp [certP2, certP71, certP211]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5955307987 : Nat.Prime 5955307987 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 157, 6321983]
  · decide
  · simp [certP2, certP3, certP157, certP6321983]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1703218084283 : Nat.Prime 1703218084283 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 13, 5955307987]
  · decide
  · simp [certP2, certP11, certP13, certP5955307987]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1618435294483560827 : Nat.Prime 1618435294483560827 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 13, 23, 227, 1703218084283]
  · decide
  · simp [certP2, certP7, certP13, certP23, certP227, certP1703218084283]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29028255441857146993073 : Nat.Prime 29028255441857146993073 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 19, 59, 1618435294483560827]
  · decide
  · simp [certP2, certP19, certP59, certP1618435294483560827]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1513 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1513*q^2) := by
  apply repeatCertificate 1513 1 1513 482254 1408 1513 1 [(2,4), (1069,1), (2621,1), (272009,1), (29028255441857146993073,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1069, certP2621, certP272009, certP29028255441857146993073]
  · decide +kernel
private theorem certP9421 : Nat.Prime 9421 := by norm_num
private theorem certP9733 : Nat.Prime 9733 := by norm_num
private theorem certP1576747 : Nat.Prime 1576747 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 3, 9733]
  · decide
  · simp [certP2, certP3, certP9733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP157649 : Nat.Prime 157649 := by norm_num
private theorem certP139 : Nat.Prime 139 := by norm_num
private theorem certP1362479 : Nat.Prime 1362479 := by
  apply prime_of_lucas_residues _ 17 [2, 13, 13, 29, 139]
  · decide
  · simp [certP2, certP13, certP29, certP139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP107826312839243 : Nat.Prime 107826312839243 := by
  apply prime_of_lucas_residues _ 2 [2, 251, 157649, 1362479]
  · decide
  · simp [certP2, certP251, certP157649, certP1362479]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP368981642535889547 : Nat.Prime 368981642535889547 := by
  apply prime_of_lucas_residues _ 2 [2, 29, 59, 107826312839243]
  · decide
  · simp [certP2, certP29, certP59, certP107826312839243]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP109621003302752697504895207781 : Nat.Prime 109621003302752697504895207781 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 9421, 1576747, 368981642535889547]
  · decide
  · simp [certP2, certP5, certP9421, certP1576747, certP368981642535889547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1514 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1514*q^2) := by
  apply repeatCertificate 1514 2 757 241127 756 757 1 [(2,4), (5,2), (101,1), (109621003302752697504895207781,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP101, certP109621003302752697504895207781]
  · decide +kernel
private theorem certP1303 : Nat.Prime 1303 := by norm_num
private theorem certP295937 : Nat.Prime 295937 := by norm_num
private theorem certP254505821 : Nat.Prime 254505821 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 43, 295937]
  · decide
  · simp [certP2, certP5, certP43, certP295937]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26529686781041 : Nat.Prime 26529686781041 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 1303, 254505821]
  · decide
  · simp [certP2, certP5, certP1303, certP254505821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12073 : Nat.Prime 12073 := by norm_num
private theorem certP27751 : Nat.Prime 27751 := by norm_num
private theorem certP14071588567 : Nat.Prime 14071588567 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 12073, 27751]
  · decide
  · simp [certP2, certP3, certP7, certP12073, certP27751]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2335883702123 : Nat.Prime 2335883702123 := by
  apply prime_of_lucas_residues _ 2 [2, 83, 14071588567]
  · decide
  · simp [certP2, certP83, certP14071588567]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1289407803571897 : Nat.Prime 1289407803571897 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 23, 2335883702123]
  · decide
  · simp [certP2, certP3, certP23, certP2335883702123]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1515 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1515*q^2) := by
  apply repeatCertificate 1515 1 1515 482254 800 946875 5 [(2,4), (233,1), (26529686781041,1), (1289407803571897,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP233, certP26529686781041, certP1289407803571897]
  · decide +kernel
private theorem certP2969 : Nat.Prime 2969 := by norm_num
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP1003909 : Nat.Prime 1003909 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 269, 311]
  · decide
  · simp [certP2, certP3, certP269, certP311]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13173293899 : Nat.Prime 13173293899 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 3, 3, 3, 3, 3, 1003909]
  · decide
  · simp [certP2, certP3, certP1003909]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13633 : Nat.Prime 13633 := by norm_num
private theorem certP34939 : Nat.Prime 34939 := by norm_num
private theorem certP56950571 : Nat.Prime 56950571 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 163, 34939]
  · decide
  · simp [certP2, certP5, certP163, certP34939]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10869699882203 : Nat.Prime 10869699882203 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 13633, 56950571]
  · decide
  · simp [certP2, certP7, certP13633, certP56950571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29210709233005902910217389 : Nat.Prime 29210709233005902910217389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 17, 13173293899, 10869699882203]
  · decide
  · simp [certP2, certP3, certP17, certP13173293899, certP10869699882203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1516 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1516*q^2) := by
  apply repeatCertificate 1516 2 758 241127 756 1552384 12 [(5,2), (2969,1), (29210709233005902910217389,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP2969, certP29210709233005902910217389]
  · decide +kernel
private theorem certP1381 : Nat.Prime 1381 := by norm_num
private theorem certP6079 : Nat.Prime 6079 := by norm_num
private theorem certP45817909321 : Nat.Prime 45817909321 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 5, 107, 587, 6079]
  · decide
  · simp [certP2, certP3, certP5, certP107, certP587, certP6079]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP443 : Nat.Prime 443 := by norm_num
private theorem certP647 : Nat.Prime 647 := by norm_num
private theorem certP111871 : Nat.Prime 111871 := by norm_num
private theorem certP1249 : Nat.Prime 1249 := by norm_num
private theorem certP2463029 : Nat.Prime 2463029 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 29, 1249]
  · decide
  · simp [certP2, certP17, certP29, certP1249]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12479275316660111 : Nat.Prime 12479275316660111 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 7, 647, 111871, 2463029]
  · decide
  · simp [certP2, certP5, certP7, certP647, certP111871, certP2463029]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22113275861121716693 : Nat.Prime 22113275861121716693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 443, 12479275316660111]
  · decide
  · simp [certP2, certP443, certP12479275316660111]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1517 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1517*q^2) := by
  apply repeatCertificate 1517 1 1517 482254 1440 1517 1 [(2,4), (17,1), (1381,1), (45817909321,1), (22113275861121716693,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP1381, certP45817909321, certP22113275861121716693]
  · decide +kernel
private theorem certP945929 : Nat.Prime 945929 := by norm_num
private theorem certP7567433 : Nat.Prime 7567433 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 945929]
  · decide
  · simp [certP2, certP945929]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28571 : Nat.Prime 28571 := by norm_num
private theorem certP3314237 : Nat.Prime 3314237 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 29, 28571]
  · decide
  · simp [certP2, certP29, certP28571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19885423 : Nat.Prime 19885423 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3314237]
  · decide
  · simp [certP2, certP3, certP3314237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7541 : Nat.Prime 7541 := by norm_num
private theorem certP221087 : Nat.Prime 221087 := by norm_num
private theorem certP58809143 : Nat.Prime 58809143 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 19, 221087]
  · decide
  · simp [certP2, certP7, certP19, certP221087]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7095675957809 : Nat.Prime 7095675957809 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7541, 58809143]
  · decide
  · simp [certP2, certP7541, certP58809143]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1128804143135696945657 : Nat.Prime 1128804143135696945657 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 19885423, 7095675957809]
  · decide
  · simp [certP2, certP19885423, certP7095675957809]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1518 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1518*q^2) := by
  apply repeatCertificate 1518 2 759 241127 440 11112519 5 [(2,4), (7567433,1), (1128804143135696945657,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP7567433, certP1128804143135696945657]
  · decide +kernel
private theorem certP1597 : Nat.Prime 1597 := by norm_num
private theorem certP853 : Nat.Prime 853 := by norm_num
private theorem certP15803 : Nat.Prime 15803 := by norm_num
private theorem certP2212421 : Nat.Prime 2212421 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 15803]
  · decide
  · simp [certP2, certP5, certP7, certP15803]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP653 : Nat.Prime 653 := by norm_num
private theorem certP87602563 : Nat.Prime 87602563 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 3, 29, 257, 653]
  · decide
  · simp [certP2, certP3, certP29, certP257, certP653]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP134894370024376009 : Nat.Prime 134894370024376009 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 29, 2212421, 87602563]
  · decide
  · simp [certP2, certP3, certP29, certP2212421, certP87602563]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP222305921800171662833 : Nat.Prime 222305921800171662833 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 103, 134894370024376009]
  · decide
  · simp [certP2, certP103, certP134894370024376009]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4139177092879187439039871573 : Nat.Prime 4139177092879187439039871573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 17, 107, 853, 222305921800171662833]
  · decide
  · simp [certP2, certP3, certP17, certP107, certP853, certP222305921800171662833]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1519 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1519*q^2) := by
  apply repeatCertificate 1519 1 1519 482254 1260 3647119 3 [(2,4), (1597,1), (4139177092879187439039871573,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1597, certP4139177092879187439039871573]
  · decide +kernel
private theorem certP96137 : Nat.Prime 96137 := by norm_num
private theorem certP445657 : Nat.Prime 445657 := by norm_num
private theorem certP105361 : Nat.Prime 105361 := by norm_num
private theorem certP5057329 : Nat.Prime 5057329 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 105361]
  · decide
  · simp [certP2, certP3, certP105361]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26449 : Nat.Prime 26449 := by norm_num
private theorem certP4549229 : Nat.Prime 4549229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 43, 26449]
  · decide
  · simp [certP2, certP43, certP26449]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP309347573 : Nat.Prime 309347573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 4549229]
  · decide
  · simp [certP2, certP17, certP4549229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3712170877 : Nat.Prime 3712170877 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 309347573]
  · decide
  · simp [certP2, certP3, certP309347573]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1520 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1520*q^2) := by
  apply repeatCertificate 1520 2 760 241127 576 49807360 7 [(53,1), (96137,1), (445657,1), (5057329,1), (3712170877,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP53, certP96137, certP445657, certP5057329, certP3712170877]
  · decide +kernel
private theorem certP329309 : Nat.Prime 329309 := by norm_num
private theorem certP672977 : Nat.Prime 672977 := by norm_num
private theorem certP127247 : Nat.Prime 127247 := by norm_num
private theorem certP56497669 : Nat.Prime 56497669 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 37, 127247]
  · decide
  · simp [certP2, certP3, certP37, certP127247]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1521 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1521*q^2) := by
  apply repeatCertificate 1521 1 1521 482254 936 285018244641 5 [(2,4), (5,1), (61,1), (73,1), (137,1), (329309,1), (672977,1), (56497669,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP61, certP73, certP137, certP329309, certP672977, certP56497669]
  · decide +kernel
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP11251 : Nat.Prime 11251 := by norm_num
private theorem certP19727 : Nat.Prime 19727 := by norm_num
private theorem certP80249437 : Nat.Prime 80249437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 113, 19727]
  · decide
  · simp [certP2, certP3, certP113, certP19727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP147353 : Nat.Prime 147353 := by norm_num
private theorem certP19745303 : Nat.Prime 19745303 := by
  apply prime_of_lucas_residues _ 5 [2, 67, 147353]
  · decide
  · simp [certP2, certP67, certP147353]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3475173329 : Nat.Prime 3475173329 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 11, 19745303]
  · decide
  · simp [certP2, certP11, certP19745303]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP700435085153267 : Nat.Prime 700435085153267 := by
  apply prime_of_lucas_residues _ 2 [2, 179, 563, 3475173329]
  · decide
  · simp [certP2, certP179, certP563, certP3475173329]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20237226350574459861379181729 : Nat.Prime 20237226350574459861379181729 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 11251, 80249437, 700435085153267]
  · decide
  · simp [certP2, certP11251, certP80249437, certP700435085153267]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1522 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1522*q^2) := by
  apply repeatCertificate 1522 2 761 241127 760 761 1 [(2,4), (61,1), (229,1), (20237226350574459861379181729,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP229, certP20237226350574459861379181729]
  · decide +kernel
private theorem certP1481 : Nat.Prime 1481 := by norm_num
private theorem certP347563 : Nat.Prime 347563 := by norm_num
private theorem certP4170757 : Nat.Prime 4170757 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 347563]
  · decide
  · simp [certP2, certP3, certP347563]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18713 : Nat.Prime 18713 := by norm_num
private theorem certP1571893 : Nat.Prime 1571893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 18713]
  · decide
  · simp [certP2, certP3, certP7, certP18713]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP188627161 : Nat.Prime 188627161 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 5, 1571893]
  · decide
  · simp [certP2, certP3, certP5, certP1571893]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1980814446016164728141 : Nat.Prime 1980814446016164728141 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 31, 31, 131, 4170757, 188627161]
  · decide
  · simp [certP2, certP5, certP31, certP131, certP4170757, certP188627161]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP128237927235086504499848341 : Nat.Prime 128237927235086504499848341 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 13, 83, 1980814446016164728141]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP83, certP1980814446016164728141]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1523 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1523*q^2) := by
  apply repeatCertificate 1523 1 1523 482254 1522 1523 1 [(2,4), (13,1), (41,1), (281,1), (1481,1), (128237927235086504499848341,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP41, certP281, certP1481, certP128237927235086504499848341]
  · decide +kernel
private theorem certP22283 : Nat.Prime 22283 := by norm_num
private theorem certP3476149 : Nat.Prime 3476149 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 22283]
  · decide
  · simp [certP2, certP3, certP13, certP22283]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2017 : Nat.Prime 2017 := by norm_num
private theorem certP370853689 : Nat.Prime 370853689 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 47, 163, 2017]
  · decide
  · simp [certP2, certP3, certP47, certP163, certP2017]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP36277 : Nat.Prime 36277 := by norm_num
private theorem certP57641 : Nat.Prime 57641 := by norm_num
private theorem certP41820851141 : Nat.Prime 41820851141 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 36277, 57641]
  · decide
  · simp [certP2, certP5, certP36277, certP57641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1524 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1524*q^2) := by
  apply repeatCertificate 1524 2 762 241127 504 15800832 9 [(5,1), (421,1), (3476149,1), (370853689,1), (41820851141,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP421, certP3476149, certP370853689, certP41820851141]
  · decide +kernel
private theorem certP929 : Nat.Prime 929 := by norm_num
private theorem certP905909 : Nat.Prime 905909 := by norm_num
private theorem certP214433 : Nat.Prime 214433 := by norm_num
private theorem certP827 : Nat.Prime 827 := by norm_num
private theorem certP15193 : Nat.Prime 15193 := by norm_num
private theorem certP15705763751 : Nat.Prime 15705763751 := by
  apply prime_of_lucas_residues _ 13 [2, 5, 5, 5, 5, 827, 15193]
  · decide
  · simp [certP2, certP5, certP827, certP15193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP314115275021 : Nat.Prime 314115275021 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 15705763751]
  · decide
  · simp [certP2, certP5, certP15705763751]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1525 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1525*q^2) := by
  apply repeatCertificate 1525 1 1525 482254 1200 372314453125 7 [(2,4), (929,1), (905909,1), (214433,1), (314115275021,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP929, certP905909, certP214433, certP314115275021]
  · decide +kernel
private theorem certP46049 : Nat.Prime 46049 := by norm_num
private theorem certP91545413 : Nat.Prime 91545413 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 71, 46049]
  · decide
  · simp [certP2, certP7, certP71, certP46049]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP751 : Nat.Prime 751 := by norm_num
private theorem certP13219 : Nat.Prime 13219 := by norm_num
private theorem certP21379 : Nat.Prime 21379 := by norm_num
private theorem certP499 : Nat.Prime 499 := by norm_num
private theorem certP1419157 : Nat.Prime 1419157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 79, 499]
  · decide
  · simp [certP2, certP3, certP79, certP499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26505685629821191817 : Nat.Prime 26505685629821191817 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 751, 13219, 21379, 1419157]
  · decide
  · simp [certP2, certP11, certP751, certP13219, certP21379, certP1419157]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1526 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1526*q^2) := by
  apply repeatCertificate 1526 2 763 241127 648 763 1 [(2,4), (17,1), (53,1), (97,1), (91545413,1), (26505685629821191817,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP53, certP97, certP91545413, certP26505685629821191817]
  · decide +kernel
private theorem certP2797 : Nat.Prime 2797 := by norm_num
private theorem certP24133 : Nat.Prime 24133 := by norm_num
private theorem certP757 : Nat.Prime 757 := by norm_num
private theorem certP4678561 : Nat.Prime 4678561 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 19, 19]
  · decide
  · simp [certP2, certP3, certP5, certP19]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP56666730833 : Nat.Prime 56666730833 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 757, 4678561]
  · decide
  · simp [certP2, certP757, certP4678561]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP103357 : Nat.Prime 103357 := by norm_num
private theorem certP504795589 : Nat.Prime 504795589 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 37, 103357]
  · decide
  · simp [certP2, certP3, certP11, certP37, certP103357]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12115094137 : Nat.Prime 12115094137 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 504795589]
  · decide
  · simp [certP2, certP3, certP504795589]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2308264655734337 : Nat.Prime 2308264655734337 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 13, 229, 12115094137]
  · decide
  · simp [certP2, certP13, certP229, certP12115094137]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1527 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1527*q^2) := by
  apply repeatCertificate 1527 1 1527 482254 1016 1527 1 [(2,4), (2797,1), (24133,1), (56666730833,1), (2308264655734337,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2797, certP24133, certP56666730833, certP2308264655734337]
  · decide +kernel
private theorem certP19571 : Nat.Prime 19571 := by norm_num
private theorem certP2113669 : Nat.Prime 2113669 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 19571]
  · decide
  · simp [certP2, certP3, certP19571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11827 : Nat.Prime 11827 := by norm_num
private theorem certP13903 : Nat.Prime 13903 := by norm_num
private theorem certP630111767 : Nat.Prime 630111767 := by
  apply prime_of_lucas_residues _ 5 [2, 17, 31, 43, 13903]
  · decide
  · simp [certP2, certP17, certP31, certP43, certP13903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP625995876937957 : Nat.Prime 625995876937957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 11827, 630111767]
  · decide
  · simp [certP2, certP3, certP7, certP11827, certP630111767]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22535851569766453 : Nat.Prime 22535851569766453 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 625995876937957]
  · decide
  · simp [certP2, certP3, certP625995876937957]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1528 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1528*q^2) := by
  apply repeatCertificate 1528 2 764 241127 760 12517376 8 [(17,3), (29,1), (41,1), (2113669,1), (22535851569766453,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP29, certP41, certP2113669, certP22535851569766453]
  · decide +kernel
private theorem certP155557 : Nat.Prime 155557 := by norm_num
private theorem certP36913 : Nat.Prime 36913 := by norm_num
private theorem certP161678941 : Nat.Prime 161678941 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 73, 36913]
  · decide
  · simp [certP2, certP3, certP5, certP73, certP36913]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3067703 : Nat.Prime 3067703 := by
  apply prime_of_lucas_residues _ 5 [2, 11, 19, 41, 179]
  · decide
  · simp [certP2, certP11, certP19, certP41, certP179]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1840621801 : Nat.Prime 1840621801 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 5, 5, 3067703]
  · decide
  · simp [certP2, certP3, certP5, certP3067703]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1901 : Nat.Prime 1901 := by norm_num
private theorem certP8748403 : Nat.Prime 8748403 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 13, 59, 1901]
  · decide
  · simp [certP2, certP3, certP13, certP59, certP1901]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6298850161 : Nat.Prime 6298850161 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 3, 5, 8748403]
  · decide
  · simp [certP2, certP3, certP5, certP8748403]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP453517211593 : Nat.Prime 453517211593 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 6298850161]
  · decide
  · simp [certP2, certP3, certP6298850161]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1529 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1529*q^2) := by
  apply repeatCertificate 1529 1 1529 482254 1380 1529 1 [(2,4), (155557,1), (161678941,1), (1840621801,1), (453517211593,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP155557, certP161678941, certP1840621801, certP453517211593]
  · decide +kernel
private theorem certP6701 : Nat.Prime 6701 := by norm_num
private theorem certP100333 : Nat.Prime 100333 := by norm_num
private theorem certP227233 : Nat.Prime 227233 := by norm_num
private theorem certP503 : Nat.Prime 503 := by norm_num
private theorem certP18639169 : Nat.Prime 18639169 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 2, 3, 193, 503]
  · decide
  · simp [certP2, certP3, certP193, certP503]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1023643 : Nat.Prime 1023643 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 29, 37, 53]
  · decide
  · simp [certP2, certP3, certP29, certP37, certP53]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12283717 : Nat.Prime 12283717 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1023643]
  · decide
  · simp [certP2, certP3, certP1023643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP491348681 : Nat.Prime 491348681 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 12283717]
  · decide
  · simp [certP2, certP5, certP12283717]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1530 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1530*q^2) := by
  apply repeatCertificate 1530 2 765 241127 384 61965 3 [(2,4), (6701,1), (100333,1), (227233,1), (18639169,1), (491348681,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP6701, certP100333, certP227233, certP18639169, certP491348681]
  · decide +kernel
private theorem certP111127 : Nat.Prime 111127 := by norm_num
private theorem certP1778033 : Nat.Prime 1778033 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 111127]
  · decide
  · simp [certP2, certP111127]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3533 : Nat.Prime 3533 := by norm_num
private theorem certP176509 : Nat.Prime 176509 := by norm_num
private theorem certP32477657 : Nat.Prime 32477657 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 23, 176509]
  · decide
  · simp [certP2, certP23, certP176509]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1031 : Nat.Prime 1031 := by norm_num
private theorem certP3373 : Nat.Prime 3373 := by norm_num
private theorem certP6955127 : Nat.Prime 6955127 := by
  apply prime_of_lucas_residues _ 5 [2, 1031, 3373]
  · decide
  · simp [certP2, certP1031, certP3373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP250384573 : Nat.Prime 250384573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 6955127]
  · decide
  · simp [certP2, certP3, certP6955127]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP936712223742863 : Nat.Prime 936712223742863 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 353, 757, 250384573]
  · decide
  · simp [certP2, certP7, certP353, certP757, certP250384573]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16337217988192781749710558857 : Nat.Prime 16337217988192781749710558857 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 19, 3533, 32477657, 936712223742863]
  · decide
  · simp [certP2, certP19, certP3533, certP32477657, certP936712223742863]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1531 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1531*q^2) := by
  apply repeatCertificate 1531 1 1531 482254 1530 1531 1 [(2,4), (1778033,1), (16337217988192781749710558857,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1778033, certP16337217988192781749710558857]
  · decide +kernel
private theorem certP304631 : Nat.Prime 304631 := by norm_num
private theorem certP2437049 : Nat.Prime 2437049 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 304631]
  · decide
  · simp [certP2, certP304631]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP560521271 : Nat.Prime 560521271 := by
  apply prime_of_lucas_residues _ 13 [2, 5, 23, 2437049]
  · decide
  · simp [certP2, certP5, certP23, certP2437049]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5959462153273 : Nat.Prime 5959462153273 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 443, 560521271]
  · decide
  · simp [certP2, certP3, certP443, certP560521271]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2837 : Nat.Prime 2837 := by norm_num
private theorem certP145969 : Nat.Prime 145969 := by norm_num
private theorem certP782977717 : Nat.Prime 782977717 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 149, 145969]
  · decide
  · simp [certP2, certP3, certP149, certP145969]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP399835400963221 : Nat.Prime 399835400963221 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 2837, 782977717]
  · decide
  · simp [certP2, certP3, certP5, certP2837, certP782977717]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1532 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1532*q^2) := by
  apply repeatCertificate 1532 2 766 241127 764 1568768 12 [(13,1), (73,1), (5959462153273,1), (399835400963221,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP73, certP5959462153273, certP399835400963221]
  · decide +kernel
private theorem certP2069 : Nat.Prime 2069 := by norm_num
private theorem certP4021 : Nat.Prime 4021 := by norm_num
private theorem certP811 : Nat.Prime 811 := by norm_num
private theorem certP1831 : Nat.Prime 1831 := by norm_num
private theorem certP347183 : Nat.Prime 347183 := by norm_num
private theorem certP13911500582141753 : Nat.Prime 13911500582141753 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 811, 1831, 3373, 347183]
  · decide
  · simp [certP2, certP811, certP1831, certP3373, certP347183]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18795216330506108241169 : Nat.Prime 18795216330506108241169 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 3, 7, 4021, 13911500582141753]
  · decide
  · simp [certP2, certP3, certP7, certP4021, certP13911500582141753]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1533 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1533*q^2) := by
  apply repeatCertificate 1533 1 1533 482254 864 124173 5 [(2,4), (37,1), (113,1), (457,1), (2069,1), (18795216330506108241169,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP113, certP457, certP2069, certP18795216330506108241169]
  · decide +kernel
private theorem certP178513 : Nat.Prime 178513 := by norm_num
private theorem certP4049 : Nat.Prime 4049 := by norm_num
private theorem certP548963 : Nat.Prime 548963 := by norm_num
private theorem certP684157 : Nat.Prime 684157 := by norm_num
private theorem certP188459 : Nat.Prime 188459 := by norm_num
private theorem certP41837899 : Nat.Prime 41837899 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 37, 188459]
  · decide
  · simp [certP2, certP3, certP37, certP188459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP418378991 : Nat.Prime 418378991 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 41837899]
  · decide
  · simp [certP2, certP5, certP41837899]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP272307913752782224329637133 : Nat.Prime 272307913752782224329637133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 107, 4049, 548963, 684157, 418378991]
  · decide
  · simp [certP2, certP107, certP4049, certP548963, certP684157, certP418378991]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1534 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1534*q^2) := by
  apply repeatCertificate 1534 2 767 241127 696 767 1 [(2,4), (5,1), (178513,1), (272307913752782224329637133,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP178513, certP272307913752782224329637133]
  · decide +kernel
private theorem certP841913 : Nat.Prime 841913 := by norm_num
private theorem certP126949 : Nat.Prime 126949 := by norm_num
private theorem certP25643699 : Nat.Prime 25643699 := by
  apply prime_of_lucas_residues _ 2 [2, 101, 126949]
  · decide
  · simp [certP2, certP101, certP126949]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP461 : Nat.Prime 461 := by norm_num
private theorem certP2633 : Nat.Prime 2633 := by norm_num
private theorem certP232303 : Nat.Prime 232303 := by norm_num
private theorem certP11944350920720041 : Nat.Prime 11944350920720041 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 353, 461, 2633, 232303]
  · decide
  · simp [certP2, certP3, certP5, certP353, certP461, certP2633, certP232303]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17527558970501638037491014617 : Nat.Prime 17527558970501638037491014617 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 23, 311, 25643699, 11944350920720041]
  · decide
  · simp [certP2, certP23, certP311, certP25643699, certP11944350920720041]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1535 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1535*q^2) := by
  apply repeatCertificate 1535 1 1535 482254 1224 1535 1 [(2,4), (841913,1), (17527558970501638037491014617,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP841913, certP17527558970501638037491014617]
  · decide +kernel
private theorem certP1061 : Nat.Prime 1061 := by norm_num
private theorem certP1697 : Nat.Prime 1697 := by norm_num
private theorem certP30941 : Nat.Prime 30941 := by norm_num
private theorem certP2111 : Nat.Prime 2111 := by norm_num
private theorem certP22017731 : Nat.Prime 22017731 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 7, 149, 2111]
  · decide
  · simp [certP2, certP5, certP7, certP149, certP2111]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP44035463 : Nat.Prime 44035463 := by
  apply prime_of_lucas_residues _ 5 [2, 22017731]
  · decide
  · simp [certP2, certP22017731]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1585276669 : Nat.Prime 1585276669 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 44035463]
  · decide
  · simp [certP2, certP3, certP44035463]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1536 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1536*q^2) := by
  apply repeatCertificate 1536 2 768 241127 512 211106232532992 6 [(101,1), (1061,1), (1697,1), (30941,1), (1585276669,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP101, certP1061, certP1697, certP30941, certP1585276669]
  · decide +kernel
theorem range1473_1536 (s : ℕ) (lo : 1473 ≤ s) (hi : s ≤ 1536) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row1473
  · exact row1474
  · exact row1475
  · exact row1476
  · exact row1477
  · exact row1478
  · exact row1479
  · exact row1480
  · exact row1481
  · exact row1482
  · exact row1483
  · exact row1484
  · exact row1485
  · exact row1486
  · exact row1487
  · exact row1488
  · exact row1489
  · exact row1490
  · exact row1491
  · exact row1492
  · exact row1493
  · exact row1494
  · exact row1495
  · exact row1496
  · exact row1497
  · exact row1498
  · exact row1499
  · exact row1500
  · exact row1501
  · exact row1502
  · exact row1503
  · exact row1504
  · exact row1505
  · exact row1506
  · exact row1507
  · exact row1508
  · exact row1509
  · exact row1510
  · exact row1511
  · exact row1512
  · exact row1513
  · exact row1514
  · exact row1515
  · exact row1516
  · exact row1517
  · exact row1518
  · exact row1519
  · exact row1520
  · exact row1521
  · exact row1522
  · exact row1523
  · exact row1524
  · exact row1525
  · exact row1526
  · exact row1527
  · exact row1528
  · exact row1529
  · exact row1530
  · exact row1531
  · exact row1532
  · exact row1533
  · exact row1534
  · exact row1535
  · exact row1536
end TotientCounterexample.RepeatedRange_1473_1536
#print axioms TotientCounterexample.RepeatedRange_1473_1536.range1473_1536
