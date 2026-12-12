import Repeated
namespace TotientCounterexample.RepeatedRange_833_896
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
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP881 : Nat.Prime 881 := by norm_num
private theorem certP15313 : Nat.Prime 15313 := by norm_num
private theorem certP84857 : Nat.Prime 84857 := by norm_num
private theorem certP110921 : Nat.Prime 110921 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP463 : Nat.Prime 463 := by norm_num
private theorem certP151537 : Nat.Prime 151537 := by norm_num
private theorem certP42938918173 : Nat.Prime 42938918173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 17, 463, 151537]
  · decide
  · simp [certP2, certP3, certP17, certP463, certP151537]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row833 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (833*q^2) := by
  apply repeatCertificate 833 1 833 482254 672 2000033 3 [(2,4), (101,1), (881,1), (15313,1), (84857,1), (110921,1), (42938918173,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP101, certP881, certP15313, certP84857, certP110921, certP42938918173]
  · decide +kernel
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP102811 : Nat.Prime 102811 := by norm_num
private theorem certP54695453 : Nat.Prime 54695453 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 19, 102811]
  · decide
  · simp [certP2, certP7, certP19, certP102811]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP765736343 : Nat.Prime 765736343 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 54695453]
  · decide
  · simp [certP2, certP7, certP54695453]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP47807 : Nat.Prime 47807 := by norm_num
private theorem certP211 : Nat.Prime 211 := by norm_num
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP3740609 : Nat.Prime 3740609 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 211, 277]
  · decide
  · simp [certP2, certP211, certP277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP717537086491172468559161 : Nat.Prime 717537086491172468559161 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 131, 765736343, 47807, 3740609]
  · decide
  · simp [certP2, certP5, certP131, certP765736343, certP47807, certP3740609]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row834 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (834*q^2) := by
  apply repeatCertificate 834 2 417 241127 276 33777 5 [(2,4), (5,2), (61,1), (149,1), (717537086491172468559161,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP61, certP149, certP717537086491172468559161]
  · decide +kernel
private theorem certP4441 : Nat.Prime 4441 := by norm_num
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP863 : Nat.Prime 863 := by norm_num
private theorem certP28001 : Nat.Prime 28001 := by norm_num
private theorem certP2319826849 : Nat.Prime 2319826849 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 863, 28001]
  · decide
  · simp [certP2, certP3, certP863, certP28001]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP329415412559 : Nat.Prime 329415412559 := by
  apply prime_of_lucas_residues _ 7 [2, 71, 2319826849]
  · decide
  · simp [certP2, certP71, certP2319826849]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP179 : Nat.Prime 179 := by norm_num
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP331 : Nat.Prime 331 := by norm_num
private theorem certP2347453 : Nat.Prime 2347453 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 197, 331]
  · decide
  · simp [certP2, certP3, certP197, certP331]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8811470004391 : Nat.Prime 8811470004391 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5, 179, 233, 2347453]
  · decide
  · simp [certP2, certP3, certP5, certP179, certP233, certP2347453]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP951638760474229 : Nat.Prime 951638760474229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 8811470004391]
  · decide
  · simp [certP2, certP3, certP8811470004391]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP288405716897653246240646650121 : Nat.Prime 288405716897653246240646650121 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 23, 329415412559, 951638760474229]
  · decide
  · simp [certP2, certP5, certP23, certP329415412559, certP951638760474229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row835 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (835*q^2) := by
  apply repeatCertificate 835 1 835 482254 664 835 1 [(2,4), (4441,1), (288405716897653246240646650121,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP4441, certP288405716897653246240646650121]
  · decide +kernel
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP11351 : Nat.Prime 11351 := by norm_num
private theorem certP16573 : Nat.Prime 16573 := by norm_num
private theorem certP24831856237 : Nat.Prime 24831856237 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 11, 11351, 16573]
  · decide
  · simp [certP2, certP3, certP11, certP11351, certP16573]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP2713 : Nat.Prime 2713 := by norm_num
private theorem certP406559 : Nat.Prime 406559 := by norm_num
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP2741 : Nat.Prime 2741 := by norm_num
private theorem certP3206971 : Nat.Prime 3206971 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 5, 13, 2741]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP2741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP410323504385080613 : Nat.Prime 410323504385080613 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 29, 2713, 406559, 3206971]
  · decide
  · simp [certP2, certP29, certP2713, certP406559, certP3206971]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1222691312586283304360619993721 : Nat.Prime 1222691312586283304360619993721 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 24831856237, 410323504385080613]
  · decide
  · simp [certP2, certP3, certP5, certP24831856237, certP410323504385080613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row836 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (836*q^2) := by
  apply repeatCertificate 836 2 418 241127 360 107008 9 [(1222691312586283304360619993721,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP1222691312586283304360619993721]
  · decide +kernel
private theorem certP313 : Nat.Prime 313 := by norm_num
private theorem certP1231 : Nat.Prime 1231 := by norm_num
private theorem certP2311819 : Nat.Prime 2311819 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 313, 1231]
  · decide
  · simp [certP2, certP3, certP313, certP1231]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP64730933 : Nat.Prime 64730933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 2311819]
  · decide
  · simp [certP2, certP7, certP2311819]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP347 : Nat.Prime 347 := by norm_num
private theorem certP42641 : Nat.Prime 42641 := by norm_num
private theorem certP127297 : Nat.Prime 127297 := by norm_num
private theorem certP4328099 : Nat.Prime 4328099 := by
  apply prime_of_lucas_residues _ 2 [2, 17, 127297]
  · decide
  · simp [certP2, certP17, certP127297]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP103874377 : Nat.Prime 103874377 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 4328099]
  · decide
  · simp [certP2, certP3, certP4328099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1647631450275449489 : Nat.Prime 1647631450275449489 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 67, 347, 42641, 103874377]
  · decide
  · simp [certP2, certP67, certP347, certP42641, certP103874377]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row837 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (837*q^2) := by
  apply repeatCertificate 837 1 837 482254 540 444816117 5 [(2,4), (13,1), (64730933,1), (1647631450275449489,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP64730933, certP1647631450275449489]
  · decide +kernel
private theorem certP343253 : Nat.Prime 343253 := by norm_num
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP367 : Nat.Prime 367 := by norm_num
private theorem certP2797 : Nat.Prime 2797 := by norm_num
private theorem certP4621 : Nat.Prime 4621 := by norm_num
private theorem certP121469 : Nat.Prime 121469 := by norm_num
private theorem certP9419875034719 : Nat.Prime 9419875034719 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 2797, 4621, 121469]
  · decide
  · simp [certP2, certP3, certP2797, certP4621, certP121469]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP320275751180447 : Nat.Prime 320275751180447 := by
  apply prime_of_lucas_residues _ 5 [2, 17, 9419875034719]
  · decide
  · simp [certP2, certP17, certP9419875034719]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3785659378952883541 : Nat.Prime 3785659378952883541 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 197, 320275751180447]
  · decide
  · simp [certP2, certP3, certP5, certP197, certP320275751180447]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP75524358889235500988974921 : Nat.Prime 75524358889235500988974921 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 5, 151, 367, 3785659378952883541]
  · decide
  · simp [certP2, certP3, certP5, certP151, certP367, certP3785659378952883541]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row838 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (838*q^2) := by
  apply repeatCertificate 838 2 419 241127 418 419 1 [(2,4), (343253,1), (75524358889235500988974921,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP343253, certP75524358889235500988974921]
  · decide +kernel
private theorem certP409 : Nat.Prime 409 := by norm_num
private theorem certP685669 : Nat.Prime 685669 := by norm_num
private theorem certP1733 : Nat.Prime 1733 := by norm_num
private theorem certP18719 : Nat.Prime 18719 := by norm_num
private theorem certP519040433 : Nat.Prime 519040433 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 1733, 18719]
  · decide
  · simp [certP2, certP1733, certP18719]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17569 : Nat.Prime 17569 := by norm_num
private theorem certP210071 : Nat.Prime 210071 := by norm_num
private theorem certP708621580609 : Nat.Prime 708621580609 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 3, 17569, 210071]
  · decide
  · simp [certP2, certP3, certP17569, certP210071]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1862555668292274963361609 : Nat.Prime 1862555668292274963361609 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 211, 519040433, 708621580609]
  · decide
  · simp [certP2, certP3, certP211, certP519040433, certP708621580609]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row839 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (839*q^2) := by
  apply repeatCertificate 839 1 839 482254 838 839 1 [(2,4), (5,1), (409,1), (685669,1), (1862555668292274963361609,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP409, certP685669, certP1862555668292274963361609]
  · decide +kernel
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP469879 : Nat.Prime 469879 := by norm_num
private theorem certP33831289 : Nat.Prime 33831289 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 469879]
  · decide
  · simp [certP2, certP3, certP469879]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP1709 : Nat.Prime 1709 := by norm_num
private theorem certP102611 : Nat.Prime 102611 := by norm_num
private theorem certP282683864789 : Nat.Prime 282683864789 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 13, 31, 1709, 102611]
  · decide
  · simp [certP2, certP13, certP31, certP1709, certP102611]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16831864764551906116961 : Nat.Prime 16831864764551906116961 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 11, 33831289, 282683864789]
  · decide
  · simp [certP2, certP5, certP11, certP33831289, certP282683864789]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row840 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (840*q^2) := by
  apply repeatCertificate 840 2 420 241127 192 139345920 7 [(13,1), (29,1), (73,1), (16831864764551906116961,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP29, certP73, certP16831864764551906116961]
  · decide +kernel
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP769 : Nat.Prime 769 := by norm_num
private theorem certP1894817 : Nat.Prime 1894817 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 7, 11, 769]
  · decide
  · simp [certP2, certP7, certP11, certP769]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP827 : Nat.Prime 827 := by norm_num
private theorem certP13327 : Nat.Prime 13327 := by norm_num
private theorem certP41669 : Nat.Prime 41669 := by norm_num
private theorem certP39085523 : Nat.Prime 39085523 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 67, 41669]
  · decide
  · simp [certP2, certP7, certP67, certP41669]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP54278067900718243 : Nat.Prime 54278067900718243 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 7, 827, 13327, 39085523]
  · decide
  · simp [certP2, certP3, certP7, certP827, certP13327, certP39085523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29619937666205348845400929 : Nat.Prime 29619937666205348845400929 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 3, 1894817, 54278067900718243]
  · decide
  · simp [certP2, certP3, certP1894817, certP54278067900718243]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row841 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (841*q^2) := by
  apply repeatCertificate 841 1 841 482254 812 594823321 3 [(2,4), (113,1), (29619937666205348845400929,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP29619937666205348845400929]
  · decide +kernel
private theorem certP809 : Nat.Prime 809 := by norm_num
private theorem certP5009 : Nat.Prime 5009 := by norm_num
private theorem certP34613 : Nat.Prime 34613 := by norm_num
private theorem certP1038391 : Nat.Prime 1038391 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 34613]
  · decide
  · simp [certP2, certP3, certP5, certP34613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP104026010381 : Nat.Prime 104026010381 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5009, 1038391]
  · decide
  · simp [certP2, certP5, certP5009, certP1038391]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP76847 : Nat.Prime 76847 := by norm_num
private theorem certP18097 : Nat.Prime 18097 := by norm_num
private theorem certP10966783 : Nat.Prime 10966783 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 101, 18097]
  · decide
  · simp [certP2, certP3, certP101, certP18097]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1685528746403 : Nat.Prime 1685528746403 := by
  apply prime_of_lucas_residues _ 2 [2, 76847, 10966783]
  · decide
  · simp [certP2, certP76847, certP10966783]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP313973552764965229 : Nat.Prime 313973552764965229 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 19, 19, 43, 1685528746403]
  · decide
  · simp [certP2, certP3, certP19, certP43, certP1685528746403]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row842 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (842*q^2) := by
  apply repeatCertificate 842 2 421 241127 420 421 1 [(2,4), (809,1), (104026010381,1), (313973552764965229,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP809, certP104026010381, certP313973552764965229]
  · decide +kernel
private theorem certP18481 : Nat.Prime 18481 := by norm_num
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP7253 : Nat.Prime 7253 := by norm_num
private theorem certP443 : Nat.Prime 443 := by norm_num
private theorem certP6257 : Nat.Prime 6257 := by norm_num
private theorem certP138679 : Nat.Prime 138679 := by norm_num
private theorem certP8875457 : Nat.Prime 8875457 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 138679]
  · decide
  · simp [certP2, certP138679]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP337267367 : Nat.Prime 337267367 := by
  apply prime_of_lucas_residues _ 5 [2, 19, 8875457]
  · decide
  · simp [certP2, certP19, certP8875457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP736665652127217797 : Nat.Prime 736665652127217797 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 197, 443, 6257, 337267367]
  · decide
  · simp [certP2, certP197, certP443, certP6257, certP337267367]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP44172374454395267244117006481 : Nat.Prime 44172374454395267244117006481 := by
  apply prime_of_lucas_residues _ 23 [2, 2, 2, 2, 3, 5, 7, 7, 19, 37, 7253, 736665652127217797]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP19, certP37, certP7253, certP736665652127217797]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row843 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (843*q^2) := by
  apply repeatCertificate 843 1 843 482254 560 843 1 [(2,4), (18481,1), (44172374454395267244117006481,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP18481, certP44172374454395267244117006481]
  · decide +kernel
private theorem certP2549 : Nat.Prime 2549 := by norm_num
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP1061 : Nat.Prime 1061 := by norm_num
private theorem certP88742041 : Nat.Prime 88742041 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 17, 41, 1061]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP41, certP1061]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP457 : Nat.Prime 457 := by norm_num
private theorem certP3529 : Nat.Prime 3529 := by norm_num
private theorem certP532403 : Nat.Prime 532403 := by norm_num
private theorem certP20607228851017 : Nat.Prime 20607228851017 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 457, 3529, 532403]
  · decide
  · simp [certP2, certP3, certP457, certP3529, certP532403]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP916939254954852433 : Nat.Prime 916939254954852433 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 3, 103, 20607228851017]
  · decide
  · simp [certP2, certP3, certP103, certP20607228851017]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row844 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (844*q^2) := by
  apply repeatCertificate 844 2 422 241127 420 864256 12 [(2549,1), (88742041,1), (916939254954852433,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2549, certP88742041, certP916939254954852433]
  · decide +kernel
private theorem certP21773 : Nat.Prime 21773 := by norm_num
private theorem certP137209 : Nat.Prime 137209 := by norm_num
private theorem certP201847 : Nat.Prime 201847 := by norm_num
private theorem certP9689 : Nat.Prime 9689 := by norm_num
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP1692283 : Nat.Prime 1692283 := by
  apply prime_of_lucas_residues _ 13 [2, 3, 17, 47, 353]
  · decide
  · simp [certP2, certP3, certP17, certP47, certP353]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2262721138207 : Nat.Prime 2262721138207 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 23, 9689, 1692283]
  · decide
  · simp [certP2, certP3, certP23, certP9689, certP1692283]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12788257260342713213 : Nat.Prime 12788257260342713213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 201847, 2262721138207]
  · decide
  · simp [certP2, certP7, certP201847, certP2262721138207]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row845 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (845*q^2) := by
  apply repeatCertificate 845 1 845 482254 624 24134045 3 [(2,4), (21773,1), (137209,1), (12788257260342713213,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP21773, certP137209, certP12788257260342713213]
  · decide +kernel
private theorem certP24691 : Nat.Prime 24691 := by norm_num
private theorem certP281 : Nat.Prime 281 := by norm_num
private theorem certP1481 : Nat.Prime 1481 := by norm_num
private theorem certP4161611 : Nat.Prime 4161611 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 281, 1481]
  · decide
  · simp [certP2, certP5, certP281, certP1481]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP128113 : Nat.Prime 128113 := by norm_num
private theorem certP18448273 : Nat.Prime 18448273 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 128113]
  · decide
  · simp [certP2, certP3, certP128113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31288271009 : Nat.Prime 31288271009 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 53, 18448273]
  · decide
  · simp [certP2, certP53, certP18448273]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP438035794127 : Nat.Prime 438035794127 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 31288271009]
  · decide
  · simp [certP2, certP7, certP31288271009]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16513073366999647 : Nat.Prime 16513073366999647 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 61, 103, 438035794127]
  · decide
  · simp [certP2, certP3, certP61, certP103, certP438035794127]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33935798179550683069719360941 : Nat.Prime 33935798179550683069719360941 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 24691, 4161611, 16513073366999647]
  · decide
  · simp [certP2, certP5, certP24691, certP4161611, certP16513073366999647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row846 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (846*q^2) := by
  apply repeatCertificate 846 2 423 241127 276 34263 3 [(2,4), (5,1), (33935798179550683069719360941,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP33935798179550683069719360941]
  · decide +kernel
private theorem certP499 : Nat.Prime 499 := by norm_num
private theorem certP3564857 : Nat.Prime 3564857 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 19, 47, 499]
  · decide
  · simp [certP2, certP19, certP47, certP499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP467 : Nat.Prime 467 := by norm_num
private theorem certP6871 : Nat.Prime 6871 := by norm_num
private theorem certP325681 : Nat.Prime 325681 := by norm_num
private theorem certP133888110463 : Nat.Prime 133888110463 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 23, 331, 325681]
  · decide
  · simp [certP2, certP3, certP23, certP331, certP325681]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP598023261037574891473 : Nat.Prime 598023261037574891473 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 29, 467, 6871, 133888110463]
  · decide
  · simp [certP2, certP3, certP29, certP467, certP6871, certP133888110463]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row847 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (847*q^2) := by
  apply repeatCertificate 847 1 847 482254 660 12400927 3 [(2,4), (41,1), (3564857,1), (598023261037574891473,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP3564857, certP598023261037574891473]
  · decide +kernel
private theorem certP4909 : Nat.Prime 4909 := by norm_num
private theorem certP12157 : Nat.Prime 12157 := by norm_num
private theorem certP16547 : Nat.Prime 16547 := by norm_num
private theorem certP248351 : Nat.Prime 248351 := by norm_num
private theorem certP3089 : Nat.Prime 3089 := by norm_num
private theorem certP5844389 : Nat.Prime 5844389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 43, 3089]
  · decide
  · simp [certP2, certP11, certP43, certP3089]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP116887781 : Nat.Prime 116887781 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5844389]
  · decide
  · simp [certP2, certP5, certP5844389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP107597532606753427169 : Nat.Prime 107597532606753427169 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 7, 16547, 248351, 116887781]
  · decide
  · simp [certP2, certP7, certP16547, certP248351, certP116887781]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row848 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (848*q^2) := by
  apply repeatCertificate 848 2 424 241127 416 27787264 7 [(4909,1), (12157,1), (107597532606753427169,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP4909, certP12157, certP107597532606753427169]
  · decide +kernel
private theorem certP15467 : Nat.Prime 15467 := by norm_num
private theorem certP10888769 : Nat.Prime 10888769 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 11, 15467]
  · decide
  · simp [certP2, certP11, certP15467]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP419 : Nat.Prime 419 := by norm_num
private theorem certP6079 : Nat.Prime 6079 := by norm_num
private theorem certP3063817 : Nat.Prime 3063817 := by
  apply prime_of_lucas_residues _ 23 [2, 2, 2, 3, 3, 7, 6079]
  · decide
  · simp [certP2, certP3, certP7, certP6079]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP16921 : Nat.Prime 16921 := by norm_num
private theorem certP55331671 : Nat.Prime 55331671 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 5, 109, 16921]
  · decide
  · simp [certP2, certP3, certP5, certP109, certP16921]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP824220571217 : Nat.Prime 824220571217 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 7, 7, 19, 55331671]
  · decide
  · simp [certP2, certP7, certP19, certP55331671]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP190455184457421275896381 : Nat.Prime 190455184457421275896381 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 3, 5, 419, 3063817, 824220571217]
  · decide
  · simp [certP2, certP3, certP5, certP419, certP3063817, certP824220571217]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row849 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (849*q^2) := by
  apply repeatCertificate 849 1 849 482254 564 68769 5 [(2,4), (5,1), (10888769,1), (190455184457421275896381,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP10888769, certP190455184457421275896381]
  · decide +kernel
private theorem certP23677 : Nat.Prime 23677 := by norm_num
private theorem certP302273 : Nat.Prime 302273 := by norm_num
private theorem certP2860711673 : Nat.Prime 2860711673 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 13, 13, 302273]
  · decide
  · simp [certP2, certP7, certP13, certP302273]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP373 : Nat.Prime 373 := by norm_num
private theorem certP12757 : Nat.Prime 12757 := by norm_num
private theorem certP19697 : Nat.Prime 19697 := by norm_num
private theorem certP749803492937 : Nat.Prime 749803492937 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 373, 12757, 19697]
  · decide
  · simp [certP2, certP373, certP12757, certP19697]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row850 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (850*q^2) := by
  apply repeatCertificate 850 2 425 241127 320 265625 3 [(2,4), (13,1), (41,1), (23677,1), (2860711673,1), (749803492937,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP41, certP23677, certP2860711673, certP749803492937]
  · decide +kernel
private theorem certP398681 : Nat.Prime 398681 := by norm_num
private theorem certP8699 : Nat.Prime 8699 := by norm_num
private theorem certP135252053 : Nat.Prime 135252053 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 13, 23, 8699]
  · decide
  · simp [certP2, certP13, certP23, certP8699]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP694763 : Nat.Prime 694763 := by norm_num
private theorem certP9726683 : Nat.Prime 9726683 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 694763]
  · decide
  · simp [certP2, certP7, certP694763]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10459 : Nat.Prime 10459 := by norm_num
private theorem certP32945851 : Nat.Prime 32945851 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 5, 5, 7, 10459]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP10459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP640907697684467 : Nat.Prime 640907697684467 := by
  apply prime_of_lucas_residues _ 2 [2, 9726683, 32945851]
  · decide
  · simp [certP2, certP9726683, certP32945851]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3418601659448946979 : Nat.Prime 3418601659448946979 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 127, 640907697684467]
  · decide
  · simp [certP2, certP3, certP7, certP127, certP640907697684467]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP41023219913387363749 : Nat.Prime 41023219913387363749 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3418601659448946979]
  · decide
  · simp [certP2, certP3, certP3418601659448946979]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row851 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (851*q^2) := by
  apply repeatCertificate 851 1 851 482254 792 851 1 [(2,4), (398681,1), (135252053,1), (41023219913387363749,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP398681, certP135252053, certP41023219913387363749]
  · decide +kernel
private theorem certP709 : Nat.Prime 709 := by norm_num
private theorem certP9461 : Nat.Prime 9461 := by norm_num
private theorem certP1871 : Nat.Prime 1871 := by norm_num
private theorem certP10866769 : Nat.Prime 10866769 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 3, 11, 11, 1871]
  · decide
  · simp [certP2, certP3, certP11, certP1871]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP41981 : Nat.Prime 41981 := by norm_num
private theorem certP15616933 : Nat.Prime 15616933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 31, 41981]
  · decide
  · simp [certP2, certP3, certP31, certP41981]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP2719 : Nat.Prime 2719 := by norm_num
private theorem certP783082877 : Nat.Prime 783082877 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 89, 809, 2719]
  · decide
  · simp [certP2, certP89, certP809, certP2719]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row852 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (852*q^2) := by
  apply repeatCertificate 852 2 426 241127 280 109056 9 [(709,1), (9461,1), (10866769,1), (15616933,1), (783082877,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP709, certP9461, certP10866769, certP15616933, certP783082877]
  · decide +kernel
private theorem certP397 : Nat.Prime 397 := by norm_num
private theorem certP35171 : Nat.Prime 35171 := by norm_num
private theorem certP511327 : Nat.Prime 511327 := by norm_num
private theorem certP3067963 : Nat.Prime 3067963 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 511327]
  · decide
  · simp [certP2, certP3, certP511327]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP342700965513449 : Nat.Prime 342700965513449 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 397, 35171, 3067963]
  · decide
  · simp [certP2, certP397, certP35171, certP3067963]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9013 : Nat.Prime 9013 := by norm_num
private theorem certP39089 : Nat.Prime 39089 := by norm_num
private theorem certP28671077899 : Nat.Prime 28671077899 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 17, 17, 47, 39089]
  · decide
  · simp [certP2, certP3, certP17, certP47, certP39089]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6201898202488489 : Nat.Prime 6201898202488489 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 9013, 28671077899]
  · decide
  · simp [certP2, certP3, certP9013, certP28671077899]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row853 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (853*q^2) := by
  apply repeatCertificate 853 1 853 482254 852 853 1 [(2,4), (13,1), (101,1), (342700965513449,1), (6201898202488489,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP101, certP342700965513449, certP6201898202488489]
  · decide +kernel
private theorem certP2237 : Nat.Prime 2237 := by norm_num
private theorem certP337 : Nat.Prime 337 := by norm_num
private theorem certP1091 : Nat.Prime 1091 := by norm_num
private theorem certP7353341 : Nat.Prime 7353341 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 337, 1091]
  · decide
  · simp [certP2, certP5, certP337, certP1091]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP601 : Nat.Prime 601 := by norm_num
private theorem certP65701 : Nat.Prime 65701 := by norm_num
private theorem certP1421506837 : Nat.Prime 1421506837 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 601, 65701]
  · decide
  · simp [certP2, certP3, certP601, certP65701]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP523 : Nat.Prime 523 := by norm_num
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP2029697 : Nat.Prime 2029697 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 101, 157]
  · decide
  · simp [certP2, certP101, certP157]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP878948107669 : Nat.Prime 878948107669 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 23, 523, 2029697]
  · decide
  · simp [certP2, certP3, certP23, certP523, certP2029697]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row854 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (854*q^2) := by
  apply repeatCertificate 854 2 427 241127 360 427 1 [(2,4), (2237,1), (7353341,1), (1421506837,1), (878948107669,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2237, certP7353341, certP1421506837, certP878948107669]
  · decide +kernel
private theorem certP1237 : Nat.Prime 1237 := by norm_num
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP6077051 : Nat.Prime 6077051 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 5, 7, 97, 179]
  · decide
  · simp [certP2, certP5, certP7, certP97, certP179]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7481 : Nat.Prime 7481 := by norm_num
private theorem certP49681934443 : Nat.Prime 49681934443 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 3, 7, 7481, 17569]
  · decide
  · simp [certP2, certP3, certP7, certP7481, certP17569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP596183213317 : Nat.Prime 596183213317 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 49681934443]
  · decide
  · simp [certP2, certP3, certP49681934443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12463243126789231294481 : Nat.Prime 12463243126789231294481 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 5, 43, 6077051, 596183213317]
  · decide
  · simp [certP2, certP5, certP43, certP6077051, certP596183213317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP70301664770142552747404866321 : Nat.Prime 70301664770142552747404866321 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 5, 19, 1237, 12463243126789231294481]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP1237, certP12463243126789231294481]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row855 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (855*q^2) := by
  apply repeatCertificate 855 1 855 482254 432 5609655 5 [(2,4), (70301664770142552747404866321,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP70301664770142552747404866321]
  · decide +kernel
private theorem certP464383 : Nat.Prime 464383 := by norm_num
private theorem certP1857533 : Nat.Prime 1857533 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 464383]
  · decide
  · simp [certP2, certP464383]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP6811031 : Nat.Prime 6811031 := by
  apply prime_of_lucas_residues _ 13 [2, 5, 53, 71, 181]
  · decide
  · simp [certP2, certP5, certP53, certP71, certP181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP54488249 : Nat.Prime 54488249 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 6811031]
  · decide
  · simp [certP2, certP6811031]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP540851 : Nat.Prime 540851 := by norm_num
private theorem certP1998985297 : Nat.Prime 1998985297 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 7, 11, 540851]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP540851]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row856 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (856*q^2) := by
  apply repeatCertificate 856 2 428 241127 424 7012352 8 [(5,1), (97,1), (277,1), (1857533,1), (54488249,1), (1998985297,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP97, certP277, certP1857533, certP54488249, certP1998985297]
  · decide +kernel
private theorem certP641 : Nat.Prime 641 := by norm_num
private theorem certP97159 : Nat.Prime 97159 := by norm_num
private theorem certP1137148937 : Nat.Prime 1137148937 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 7, 11, 19, 97159]
  · decide
  · simp [certP2, certP7, certP11, certP19, certP97159]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP2939 : Nat.Prime 2939 := by norm_num
private theorem certP21277 : Nat.Prime 21277 := by norm_num
private theorem certP728113 : Nat.Prime 728113 := by norm_num
private theorem certP8540765491 : Nat.Prime 8540765491 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 17, 23, 728113]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP23, certP728113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3900924469749694777193 : Nat.Prime 3900924469749694777193 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 11, 83, 2939, 21277, 8540765491]
  · decide
  · simp [certP2, certP11, certP83, certP2939, certP21277, certP8540765491]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row857 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (857*q^2) := by
  apply repeatCertificate 857 1 857 482254 856 857 1 [(2,4), (641,1), (1137148937,1), (3900924469749694777193,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP641, certP1137148937, certP3900924469749694777193]
  · decide +kernel
private theorem certP701 : Nat.Prime 701 := by norm_num
private theorem certP619 : Nat.Prime 619 := by norm_num
private theorem certP1123 : Nat.Prime 1123 := by norm_num
private theorem certP3583 : Nat.Prime 3583 := by norm_num
private theorem certP1411703 : Nat.Prime 1411703 := by
  apply prime_of_lucas_residues _ 5 [2, 197, 3583]
  · decide
  · simp [certP2, certP197, certP3583]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP509 : Nat.Prime 509 := by norm_num
private theorem certP2473 : Nat.Prime 2473 := by norm_num
private theorem certP32727683 : Nat.Prime 32727683 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 509, 2473]
  · decide
  · simp [certP2, certP13, certP509, certP2473]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12774810812101373379608533 : Nat.Prime 12774810812101373379608533 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 29, 127, 619, 1123, 1411703, 32727683]
  · decide
  · simp [certP2, certP3, certP29, certP127, certP619, certP1123, certP1411703, certP32727683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row858 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (858*q^2) := by
  apply repeatCertificate 858 2 429 241127 240 34749 5 [(2,4), (17,1), (701,1), (12774810812101373379608533,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP701, certP12774810812101373379608533]
  · decide +kernel
private theorem certP11801 : Nat.Prime 11801 := by norm_num
private theorem certP359 : Nat.Prime 359 := by norm_num
private theorem certP479 : Nat.Prime 479 := by norm_num
private theorem certP1019 : Nat.Prime 1019 := by norm_num
private theorem certP18223738937 : Nat.Prime 18223738937 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 359, 479, 1019]
  · decide
  · simp [certP2, certP13, certP359, certP479, certP1019]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP271 : Nat.Prime 271 := by norm_num
private theorem certP1181 : Nat.Prime 1181 := by norm_num
private theorem certP1277 : Nat.Prime 1277 := by norm_num
private theorem certP1251461 : Nat.Prime 1251461 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 7, 7, 1277]
  · decide
  · simp [certP2, certP5, certP7, certP1277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP351758154959 : Nat.Prime 351758154959 := by
  apply prime_of_lucas_residues _ 14 [2, 7, 17, 1181, 1251461]
  · decide
  · simp [certP2, certP7, certP17, certP1181, certP1251461]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP70351630991801 : Nat.Prime 70351630991801 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 351758154959]
  · decide
  · simp [certP2, certP5, certP351758154959]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2669140879828929941 : Nat.Prime 2669140879828929941 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 271, 70351630991801]
  · decide
  · simp [certP2, certP5, certP7, certP271, certP70351630991801]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row859 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (859*q^2) := by
  apply repeatCertificate 859 1 859 482254 858 859 1 [(2,4), (5,1), (11801,1), (18223738937,1), (2669140879828929941,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP11801, certP18223738937, certP2669140879828929941]
  · decide +kernel
private theorem certP1531 : Nat.Prime 1531 := by norm_num
private theorem certP992923 : Nat.Prime 992923 := by norm_num
private theorem certP11069 : Nat.Prime 11069 := by norm_num
private theorem certP328721 : Nat.Prime 328721 := by norm_num
private theorem certP2270494355377 : Nat.Prime 2270494355377 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 13, 11069, 328721]
  · decide
  · simp [certP2, certP3, certP13, certP11069, certP328721]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9081977421509 : Nat.Prime 9081977421509 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2270494355377]
  · decide
  · simp [certP2, certP2270494355377]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10740100607456519577373446709 : Nat.Prime 10740100607456519577373446709 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 7, 7, 7, 7, 1531, 992923, 9081977421509]
  · decide
  · simp [certP2, certP3, certP7, certP1531, certP992923, certP9081977421509]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row860 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (860*q^2) := by
  apply repeatCertificate 860 2 430 241127 336 110080 9 [(109,1), (10740100607456519577373446709,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP109, certP10740100607456519577373446709]
  · decide +kernel
private theorem certP4591 : Nat.Prime 4591 := by norm_num
private theorem certP118043 : Nat.Prime 118043 := by norm_num
private theorem certP105530443 : Nat.Prime 105530443 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 149, 118043]
  · decide
  · simp [certP2, certP3, certP149, certP118043]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1937961055253 : Nat.Prime 1937961055253 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 4591, 105530443]
  · decide
  · simp [certP2, certP4591, certP105530443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP283 : Nat.Prime 283 := by norm_num
private theorem certP526739 : Nat.Prime 526739 := by norm_num
private theorem certP1327 : Nat.Prime 1327 := by norm_num
private theorem certP17012141 : Nat.Prime 17012141 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 641, 1327]
  · decide
  · simp [certP2, certP5, certP641, certP1327]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3722776292765945357 : Nat.Prime 3722776292765945357 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 283, 367, 526739, 17012141]
  · decide
  · simp [certP2, certP283, certP367, certP526739, certP17012141]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row861 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (861*q^2) := by
  apply repeatCertificate 861 1 861 482254 480 69741 5 [(2,4), (1937961055253,1), (3722776292765945357,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1937961055253, certP3722776292765945357]
  · decide +kernel
private theorem certP43628413 : Nat.Prime 43628413 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 29, 283, 443]
  · decide
  · simp [certP2, certP3, certP29, certP283, certP443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP281926804807 : Nat.Prime 281926804807 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 359, 43628413]
  · decide
  · simp [certP2, certP3, certP359, certP43628413]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19559 : Nat.Prime 19559 := by norm_num
private theorem certP20903 : Nat.Prime 20903 := by norm_num
private theorem certP149939 : Nat.Prime 149939 := by norm_num
private theorem certP331365191 : Nat.Prime 331365191 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 13, 17, 149939]
  · decide
  · simp [certP2, certP5, certP13, certP17, certP149939]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5148085473926607467 : Nat.Prime 5148085473926607467 := by
  apply prime_of_lucas_residues _ 2 [2, 19, 19559, 20903, 331365191]
  · decide
  · simp [certP2, certP19, certP19559, certP20903, certP331365191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29027665770749175023852353877381 : Nat.Prime 29027665770749175023852353877381 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 281926804807, 5148085473926607467]
  · decide
  · simp [certP2, certP5, certP281926804807, certP5148085473926607467]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row862 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (862*q^2) := by
  apply repeatCertificate 862 2 431 241127 430 431 1 [(2,4), (29027665770749175023852353877381,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29027665770749175023852353877381]
  · decide +kernel
private theorem certP161611 : Nat.Prime 161611 := by norm_num
private theorem certP1721 : Nat.Prime 1721 := by norm_num
private theorem certP482441 : Nat.Prime 482441 := by norm_num
private theorem certP24646987 : Nat.Prime 24646987 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 7, 13, 41, 367]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP41, certP367]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP215887858855427653 : Nat.Prime 215887858855427653 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 17, 89, 482441, 24646987]
  · decide
  · simp [certP2, certP3, certP17, certP89, certP482441, certP24646987]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4458516061082291889757 : Nat.Prime 4458516061082291889757 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1721, 215887858855427653]
  · decide
  · simp [certP2, certP3, certP1721, certP215887858855427653]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2924012930994232438243991531603513 : Nat.Prime 2924012930994232438243991531603513 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 67, 67, 113, 161611, 4458516061082291889757]
  · decide
  · simp [certP2, certP67, certP113, certP161611, certP4458516061082291889757]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row863 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (863*q^2) := by
  apply repeatCertificate 863 1 863 482254 862 863 1 [(2,4), (2924012930994232438243991531603513,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2924012930994232438243991531603513]
  · decide +kernel
private theorem certP1873 : Nat.Prime 1873 := by norm_num
private theorem certP2900838719 : Nat.Prime 2900838719 := by
  apply prime_of_lucas_residues _ 7 [2, 19, 53, 769, 1873]
  · decide
  · simp [certP2, certP19, certP53, certP769, certP1873]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP667192905371 : Nat.Prime 667192905371 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 23, 2900838719]
  · decide
  · simp [certP2, certP5, certP23, certP2900838719]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1334385810743 : Nat.Prime 1334385810743 := by
  apply prime_of_lucas_residues _ 5 [2, 667192905371]
  · decide
  · simp [certP2, certP667192905371]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4875845752454923 : Nat.Prime 4875845752454923 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 7, 29, 1334385810743]
  · decide
  · simp [certP2, certP3, certP7, certP29, certP1334385810743]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP48758457524549231 : Nat.Prime 48758457524549231 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 4875845752454923]
  · decide
  · simp [certP2, certP5, certP4875845752454923]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17845595453985018547 : Nat.Prime 17845595453985018547 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 61, 48758457524549231]
  · decide
  · simp [certP2, certP3, certP61, certP48758457524549231]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1784559545398501854701 : Nat.Prime 1784559545398501854701 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 17845595453985018547]
  · decide
  · simp [certP2, certP5, certP17845595453985018547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row864 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (864*q^2) := by
  apply repeatCertificate 864 2 432 241127 288 11888133931008 7 [(5,1), (1784559545398501854701,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP1784559545398501854701]
  · decide +kernel
private theorem certP401 : Nat.Prime 401 := by norm_num
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP29881 : Nat.Prime 29881 := by norm_num
private theorem certP4622471177 : Nat.Prime 4622471177 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 61, 317, 29881]
  · decide
  · simp [certP2, certP61, certP317, certP29881]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP139 : Nat.Prime 139 := by norm_num
private theorem certP577 : Nat.Prime 577 := by norm_num
private theorem certP7487 : Nat.Prime 7487 := by norm_num
private theorem certP272601671 : Nat.Prime 272601671 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 11, 331, 7487]
  · decide
  · simp [certP2, certP5, certP11, certP331, certP7487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1258329313337 : Nat.Prime 1258329313337 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 577, 272601671]
  · decide
  · simp [certP2, certP577, certP272601671]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5151600208801679 : Nat.Prime 5151600208801679 := by
  apply prime_of_lucas_residues _ 19 [2, 23, 89, 1258329313337]
  · decide
  · simp [certP2, certP23, certP89, certP1258329313337]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP796272541074057919673 : Nat.Prime 796272541074057919673 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 139, 139, 5151600208801679]
  · decide
  · simp [certP2, certP139, certP5151600208801679]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row865 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (865*q^2) := by
  apply repeatCertificate 865 1 865 482254 688 865 1 [(2,4), (401,1), (4622471177,1), (796272541074057919673,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP401, certP4622471177, certP796272541074057919673]
  · decide +kernel
private theorem certP17683 : Nat.Prime 17683 := by norm_num
private theorem certP97241 : Nat.Prime 97241 := by norm_num
private theorem certP143527717 : Nat.Prime 143527717 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 41, 97241]
  · decide
  · simp [certP2, certP3, certP41, certP97241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1933 : Nat.Prime 1933 := by norm_num
private theorem certP537569 : Nat.Prime 537569 := by norm_num
private theorem certP4300553 : Nat.Prime 4300553 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 537569]
  · decide
  · simp [certP2, certP537569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8601107 : Nat.Prime 8601107 := by
  apply prime_of_lucas_residues _ 2 [2, 4300553]
  · decide
  · simp [certP2, certP4300553]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33251879663 : Nat.Prime 33251879663 := by
  apply prime_of_lucas_residues _ 5 [2, 1933, 8601107]
  · decide
  · simp [certP2, certP1933, certP8601107]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP188604661448537 : Nat.Prime 188604661448537 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 709, 33251879663]
  · decide
  · simp [certP2, certP709, certP33251879663]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1131627968691223 : Nat.Prime 1131627968691223 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 188604661448537]
  · decide
  · simp [certP2, certP3, certP188604661448537]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6789767812147339 : Nat.Prime 6789767812147339 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 1131627968691223]
  · decide
  · simp [certP2, certP3, certP1131627968691223]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2274681408769934606064427071829 : Nat.Prime 2274681408769934606064427071829 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 17683, 143527717, 6789767812147339]
  · decide
  · simp [certP2, certP3, certP11, certP17683, certP143527717, certP6789767812147339]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row866 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (866*q^2) := by
  apply repeatCertificate 866 2 433 241127 432 433 1 [(2,4), (13,1), (2274681408769934606064427071829,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP2274681408769934606064427071829]
  · decide +kernel
private theorem certP7573 : Nat.Prime 7573 := by norm_num
private theorem certP81197 : Nat.Prime 81197 := by norm_num
private theorem certP541 : Nat.Prime 541 := by norm_num
private theorem certP1469357 : Nat.Prime 1469357 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 97, 541]
  · decide
  · simp [certP2, certP7, certP97, certP541]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP563933 : Nat.Prime 563933 := by norm_num
private theorem certP13534393 : Nat.Prime 13534393 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 563933]
  · decide
  · simp [certP2, certP3, certP563933]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10492998342613 : Nat.Prime 10492998342613 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 23, 53, 53, 13534393]
  · decide
  · simp [certP2, certP3, certP23, certP53, certP13534393]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row867 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (867*q^2) := by
  apply repeatCertificate 867 1 867 482254 544 72412707 3 [(2,4), (7573,1), (81197,1), (1469357,1), (10492998342613,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP7573, certP81197, certP1469357, certP10492998342613]
  · decide +kernel
private theorem certP11317 : Nat.Prime 11317 := by norm_num
private theorem certP3331 : Nat.Prime 3331 := by norm_num
private theorem certP74573 : Nat.Prime 74573 := by norm_num
private theorem certP146312227 : Nat.Prime 146312227 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 109, 74573]
  · decide
  · simp [certP2, certP3, certP109, certP74573]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP219463 : Nat.Prime 219463 := by norm_num
private theorem certP1316779 : Nat.Prime 1316779 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 219463]
  · decide
  · simp [certP2, certP3, certP219463]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP638063 : Nat.Prime 638063 := by norm_num
private theorem certP3828379 : Nat.Prime 3828379 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 638063]
  · decide
  · simp [certP2, certP3, certP638063]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15313517 : Nat.Prime 15313517 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3828379]
  · decide
  · simp [certP2, certP3828379]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP117930010234321328378913493 : Nat.Prime 117930010234321328378913493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3331, 146312227, 1316779, 15313517]
  · decide
  · simp [certP2, certP3, certP3331, certP146312227, certP1316779, certP15313517]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row868 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (868*q^2) := by
  apply repeatCertificate 868 2 434 241127 360 111104 9 [(11317,1), (117930010234321328378913493,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP11317, certP117930010234321328378913493]
  · decide +kernel
private theorem certP255173 : Nat.Prime 255173 := by norm_num
private theorem certP476599 : Nat.Prime 476599 := by norm_num
private theorem certP9677 : Nat.Prime 9677 := by norm_num
private theorem certP54365387 : Nat.Prime 54365387 := by
  apply prime_of_lucas_residues _ 2 [2, 53, 53, 9677]
  · decide
  · simp [certP2, certP53, certP9677]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17070731519 : Nat.Prime 17070731519 := by
  apply prime_of_lucas_residues _ 7 [2, 157, 54365387]
  · decide
  · simp [certP2, certP157, certP54365387]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP106482575060178154529 : Nat.Prime 106482575060178154529 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 409, 476599, 17070731519]
  · decide
  · simp [certP2, certP409, certP476599, certP17070731519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP34996863826070122210609529897 : Nat.Prime 34996863826070122210609529897 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 23, 255173, 106482575060178154529]
  · decide
  · simp [certP2, certP7, certP23, certP255173, certP106482575060178154529]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19738231197903548926783774861909 : Nat.Prime 19738231197903548926783774861909 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 47, 34996863826070122210609529897]
  · decide
  · simp [certP2, certP3, certP47, certP34996863826070122210609529897]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row869 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (869*q^2) := by
  apply repeatCertificate 869 1 869 482254 780 869 1 [(2,4), (109,1), (19738231197903548926783774861909,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP109, certP19738231197903548926783774861909]
  · decide +kernel
private theorem certP673 : Nat.Prime 673 := by norm_num
private theorem certP4597 : Nat.Prime 4597 := by norm_num
private theorem certP431 : Nat.Prime 431 := by norm_num
private theorem certP1069 : Nat.Prime 1069 := by norm_num
private theorem certP3521888917 : Nat.Prime 3521888917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 7, 13, 431, 1069]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP431, certP1069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP2801 : Nat.Prime 2801 := by norm_num
private theorem certP165133 : Nat.Prime 165133 := by norm_num
private theorem certP1981597 : Nat.Prime 1981597 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 165133]
  · decide
  · simp [certP2, certP3, certP165133]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1110845501034793 : Nat.Prime 1110845501034793 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 31, 269, 2801, 1981597]
  · decide
  · simp [certP2, certP3, certP31, certP269, certP2801, certP1981597]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row870 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (870*q^2) := by
  apply repeatCertificate 870 2 435 241127 224 435 1 [(2,4), (673,1), (4597,1), (3521888917,1), (1110845501034793,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP673, certP4597, certP3521888917, certP1110845501034793]
  · decide +kernel
private theorem certP25033 : Nat.Prime 25033 := by norm_num
private theorem certP342037 : Nat.Prime 342037 := by norm_num
private theorem certP541759 : Nat.Prime 541759 := by norm_num
private theorem certP6501109 : Nat.Prime 6501109 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 541759]
  · decide
  · simp [certP2, certP3, certP541759]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP757 : Nat.Prime 757 := by norm_num
private theorem certP6991 : Nat.Prime 6991 := by norm_num
private theorem certP8941 : Nat.Prime 8941 := by norm_num
private theorem certP82332352502581 : Nat.Prime 82332352502581 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 5, 29, 757, 6991, 8941]
  · decide
  · simp [certP2, certP3, certP5, certP29, certP757, certP6991, certP8941]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row871 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (871*q^2) := by
  apply repeatCertificate 871 1 871 482254 792 871 1 [(2,4), (17,1), (29,1), (25033,1), (342037,1), (6501109,1), (82332352502581,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP29, certP25033, certP342037, certP6501109, certP82332352502581]
  · decide +kernel
private theorem certP911 : Nat.Prime 911 := by norm_num
private theorem certP983329 : Nat.Prime 983329 := by norm_num
private theorem certP7137835744993 : Nat.Prime 7137835744993 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 83, 911, 983329]
  · decide
  · simp [certP2, certP3, certP83, certP911, certP983329]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP355651 : Nat.Prime 355651 := by norm_num
private theorem certP468883 : Nat.Prime 468883 := by norm_num
private theorem certP2813299 : Nat.Prime 2813299 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 468883]
  · decide
  · simp [certP2, certP3, certP468883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP400221041059601 : Nat.Prime 400221041059601 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 5, 5, 355651, 2813299]
  · decide
  · simp [certP2, certP5, certP355651, certP2813299]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row872 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (872*q^2) := by
  apply repeatCertificate 872 2 436 241127 432 1785856 7 [(41,1), (7137835744993,1), (400221041059601,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP41, certP7137835744993, certP400221041059601]
  · decide +kernel
private theorem certP829 : Nat.Prime 829 := by norm_num
private theorem certP931097 : Nat.Prime 931097 := by norm_num
private theorem certP18050246443 : Nat.Prime 18050246443 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 359, 931097]
  · decide
  · simp [certP2, certP3, certP359, certP931097]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP58217 : Nat.Prime 58217 := by norm_num
private theorem certP1716586463 : Nat.Prime 1716586463 := by
  apply prime_of_lucas_residues _ 5 [2, 23, 641, 58217]
  · decide
  · simp [certP2, certP23, certP641, certP58217]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6025218485131 : Nat.Prime 6025218485131 := by
  apply prime_of_lucas_residues _ 17 [2, 3, 3, 3, 5, 13, 1716586463]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP1716586463]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13050801423544041736683961 : Nat.Prime 13050801423544041736683961 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 5, 18050246443, 6025218485131]
  · decide
  · simp [certP2, certP3, certP5, certP18050246443, certP6025218485131]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row873 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (873*q^2) := by
  apply repeatCertificate 873 1 873 482254 576 5727753 5 [(2,4), (13,1), (829,1), (13050801423544041736683961,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP829, certP13050801423544041736683961]
  · decide +kernel
private theorem certP22349 : Nat.Prime 22349 := by norm_num
private theorem certP25609 : Nat.Prime 25609 := by norm_num
private theorem certP168713 : Nat.Prime 168713 := by norm_num
private theorem certP389 : Nat.Prime 389 := by norm_num
private theorem certP2393 : Nat.Prime 2393 := by norm_num
private theorem certP2608574276053 : Nat.Prime 2608574276053 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 3, 3, 3, 3, 31, 31, 389, 2393]
  · decide
  · simp [certP2, certP3, certP31, certP389, certP2393]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1653836091017603 : Nat.Prime 1653836091017603 := by
  apply prime_of_lucas_residues _ 2 [2, 317, 2608574276053]
  · decide
  · simp [certP2, certP317, certP2608574276053]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP52922754912563297 : Nat.Prime 52922754912563297 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 1653836091017603]
  · decide
  · simp [certP2, certP1653836091017603]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row874 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (874*q^2) := by
  apply repeatCertificate 874 2 437 241127 396 437 1 [(2,4), (5,1), (22349,1), (25609,1), (168713,1), (52922754912563297,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP22349, certP25609, certP168713, certP52922754912563297]
  · decide +kernel
private theorem certP1153 : Nat.Prime 1153 := by norm_num
private theorem certP853733 : Nat.Prime 853733 := by norm_num
private theorem certP44641 : Nat.Prime 44641 := by norm_num
private theorem certP997 : Nat.Prime 997 := by norm_num
private theorem certP6779 : Nat.Prime 6779 := by norm_num
private theorem certP121547795393 : Nat.Prime 121547795393 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 281, 997, 6779]
  · decide
  · simp [certP2, certP281, certP997, certP6779]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row875 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (875*q^2) := by
  apply repeatCertificate 875 1 875 482254 600 341796875 4 [(2,4), (17,1), (29,1), (1153,1), (853733,1), (44641,1), (121547795393,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP29, certP1153, certP853733, certP44641, certP121547795393]
  · decide +kernel
private theorem certP5237 : Nat.Prime 5237 := by norm_num
private theorem certP41341 : Nat.Prime 41341 := by norm_num
private theorem certP2029 : Nat.Prime 2029 := by norm_num
private theorem certP4860088049 : Nat.Prime 4860088049 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 23, 23, 283, 2029]
  · decide
  · simp [certP2, certP23, certP283, certP2029]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1523 : Nat.Prime 1523 := by norm_num
private theorem certP40603181 : Nat.Prime 40603181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 31, 43, 1523]
  · decide
  · simp [certP2, certP5, certP31, certP43, certP1523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11693716129 : Nat.Prime 11693716129 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 2, 3, 3, 40603181]
  · decide
  · simp [certP2, certP3, certP40603181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row876 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (876*q^2) := by
  apply repeatCertificate 876 2 438 241127 288 9082368 9 [(5237,1), (41341,1), (4860088049,1), (11693716129,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5237, certP41341, certP4860088049, certP11693716129]
  · decide +kernel
private theorem certP1074877 : Nat.Prime 1074877 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 17, 479]
  · decide
  · simp [certP2, certP3, certP11, certP17, certP479]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4493 : Nat.Prime 4493 := by norm_num
private theorem certP82114069 : Nat.Prime 82114069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1523, 4493]
  · decide
  · simp [certP2, certP3, certP1523, certP4493]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1009 : Nat.Prime 1009 := by norm_num
private theorem certP2377 : Nat.Prime 2377 := by norm_num
private theorem certP14083 : Nat.Prime 14083 := by norm_num
private theorem certP6252853 : Nat.Prime 6252853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 37, 14083]
  · decide
  · simp [certP2, certP3, certP37, certP14083]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP683699452727 : Nat.Prime 683699452727 := by
  apply prime_of_lucas_residues _ 5 [2, 23, 2377, 6252853]
  · decide
  · simp [certP2, certP23, certP2377, certP6252853]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP179361714428401181 : Nat.Prime 179361714428401181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 13, 1009, 683699452727]
  · decide
  · simp [certP2, certP5, certP13, certP1009, certP683699452727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row877 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (877*q^2) := by
  apply repeatCertificate 877 1 877 482254 876 877 1 [(2,4), (197,1), (1074877,1), (82114069,1), (179361714428401181,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP197, certP1074877, certP82114069, certP179361714428401181]
  · decide +kernel
private theorem certP66293 : Nat.Prime 66293 := by norm_num
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP3463 : Nat.Prime 3463 := by norm_num
private theorem certP4973 : Nat.Prime 4973 := by norm_num
private theorem certP34442999 : Nat.Prime 34442999 := by
  apply prime_of_lucas_residues _ 13 [2, 3463, 4973]
  · decide
  · simp [certP2, certP3463, certP4973]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP491 : Nat.Prime 491 := by norm_num
private theorem certP6101 : Nat.Prime 6101 := by norm_num
private theorem certP107841277 : Nat.Prime 107841277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 491, 6101]
  · decide
  · simp [certP2, certP3, certP491, certP6101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP471335530734006796105418081 : Nat.Prime 471335530734006796105418081 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 31, 47, 229, 2377, 34442999, 107841277]
  · decide
  · simp [certP2, certP5, certP31, certP47, certP229, certP2377, certP34442999, certP107841277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row878 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (878*q^2) := by
  apply repeatCertificate 878 2 439 241127 438 439 1 [(2,4), (66293,1), (471335530734006796105418081,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP66293, certP471335530734006796105418081]
  · decide +kernel
private theorem certP1109 : Nat.Prime 1109 := by norm_num
private theorem certP607861 : Nat.Prime 607861 := by norm_num
private theorem certP26783 : Nat.Prime 26783 := by norm_num
private theorem certP165887 : Nat.Prime 165887 := by norm_num
private theorem certP53315418253 : Nat.Prime 53315418253 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 26783, 165887]
  · decide
  · simp [certP2, certP3, certP26783, certP165887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1861 : Nat.Prime 1861 := by norm_num
private theorem certP70709 : Nat.Prime 70709 := by norm_num
private theorem certP5372007665977 : Nat.Prime 5372007665977 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 3, 3, 3, 7, 1861, 70709]
  · decide
  · simp [certP2, certP3, certP7, certP1861, certP70709]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row879 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (879*q^2) := by
  apply repeatCertificate 879 1 879 482254 584 879 1 [(2,4), (5,1), (1109,1), (607861,1), (53315418253,1), (5372007665977,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP1109, certP607861, certP53315418253, certP5372007665977]
  · decide +kernel
private theorem certP15649 : Nat.Prime 15649 := by norm_num
private theorem certP773 : Nat.Prime 773 := by norm_num
private theorem certP839 : Nat.Prime 839 := by norm_num
private theorem certP10992871651 : Nat.Prime 10992871651 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 5, 113, 773, 839]
  · decide
  · simp [certP2, certP3, certP5, certP113, certP773, certP839]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1187230138309 : Nat.Prime 1187230138309 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 10992871651]
  · decide
  · simp [certP2, certP3, certP10992871651]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1196727979415473 : Nat.Prime 1196727979415473 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 7, 1187230138309]
  · decide
  · simp [certP2, certP3, certP7, certP1187230138309]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27170512044648898993 : Nat.Prime 27170512044648898993 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 11, 43, 1196727979415473]
  · decide
  · simp [certP2, certP3, certP11, certP43, certP1196727979415473]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row880 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (880*q^2) := by
  apply repeatCertificate 880 2 440 241127 320 18022400000 7 [(17,1), (15649,1), (27170512044648898993,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP15649, certP27170512044648898993]
  · decide +kernel
private theorem certP157901 : Nat.Prime 157901 := by norm_num
private theorem certP72869 : Nat.Prime 72869 := by norm_num
private theorem certP322459 : Nat.Prime 322459 := by norm_num
private theorem certP46434097 : Nat.Prime 46434097 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 322459]
  · decide
  · simp [certP2, certP3, certP322459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6315037193 : Nat.Prime 6315037193 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 46434097]
  · decide
  · simp [certP2, certP17, certP46434097]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP802019 : Nat.Prime 802019 := by norm_num
private theorem certP401012708077 : Nat.Prime 401012708077 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 17, 19, 43, 802019]
  · decide
  · simp [certP2, certP3, certP17, certP19, certP43, certP802019]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row881 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (881*q^2) := by
  apply repeatCertificate 881 1 881 482254 880 881 1 [(2,4), (109,1), (157901,1), (72869,1), (6315037193,1), (401012708077,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP109, certP157901, certP72869, certP6315037193, certP401012708077]
  · decide +kernel
private theorem certP2897 : Nat.Prime 2897 := by norm_num
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP14087 : Nat.Prime 14087 := by norm_num
private theorem certP2225747 : Nat.Prime 2225747 := by
  apply prime_of_lucas_residues _ 2 [2, 79, 14087]
  · decide
  · simp [certP2, certP79, certP14087]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP186962749 : Nat.Prime 186962749 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 7, 2225747]
  · decide
  · simp [certP2, certP3, certP7, certP2225747]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP59611 : Nat.Prime 59611 := by norm_num
private theorem certP305685209 : Nat.Prime 305685209 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 641, 59611]
  · decide
  · simp [certP2, certP641, certP59611]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row882 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (882*q^2) := by
  apply repeatCertificate 882 2 441 241127 252 6947055801 5 [(2,4), (17,1), (317,1), (2897,1), (186962749,1), (305685209,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP317, certP2897, certP186962749, certP305685209]
  · decide +kernel
private theorem certP40847 : Nat.Prime 40847 := by norm_num
private theorem certP1777661441 : Nat.Prime 1777661441 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 17, 40847]
  · decide
  · simp [certP2, certP5, certP17, certP40847]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP14533 : Nat.Prime 14533 := by norm_num
private theorem certP90547 : Nat.Prime 90547 := by norm_num
private theorem certP1553 : Nat.Prime 1553 := by norm_num
private theorem certP39632561 : Nat.Prime 39632561 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 11, 29, 1553]
  · decide
  · simp [certP2, certP5, certP11, certP29, certP1553]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP713386099 : Nat.Prime 713386099 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 39632561]
  · decide
  · simp [certP2, certP3, certP39632561]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1802949947914754063919833 : Nat.Prime 1802949947914754063919833 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 59, 313, 14533, 90547, 713386099]
  · decide
  · simp [certP2, certP13, certP59, certP313, certP14533, certP90547, certP713386099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row883 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (883*q^2) := by
  apply repeatCertificate 883 1 883 482254 882 883 1 [(2,4), (1777661441,1), (1802949947914754063919833,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1777661441, certP1802949947914754063919833]
  · decide +kernel
private theorem certP191 : Nat.Prime 191 := by norm_num
private theorem certP1003133 : Nat.Prime 1003133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 101, 191]
  · decide
  · simp [certP2, certP13, certP101, certP191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30803 : Nat.Prime 30803 := by norm_num
private theorem certP1156873 : Nat.Prime 1156873 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 19, 43, 59]
  · decide
  · simp [certP2, certP3, certP19, certP43, certP59]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP427621908229 : Nat.Prime 427621908229 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 30803, 1156873]
  · decide
  · simp [certP2, certP3, certP30803, certP1156873]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP199 : Nat.Prime 199 := by norm_num
private theorem certP36107 : Nat.Prime 36107 := by norm_num
private theorem certP302937731 : Nat.Prime 302937731 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 839, 36107]
  · decide
  · simp [certP2, certP5, certP839, certP36107]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP723415301629 : Nat.Prime 723415301629 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 199, 302937731]
  · decide
  · simp [certP2, certP3, certP199, certP302937731]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row884 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (884*q^2) := by
  apply repeatCertificate 884 2 442 241127 384 113152 9 [(5,1), (1003133,1), (427621908229,1), (723415301629,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP1003133, certP427621908229, certP723415301629]
  · decide +kernel
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP1350511 : Nat.Prime 1350511 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 7, 59, 109]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP59, certP109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP891337261 : Nat.Prime 891337261 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 5, 11, 1350511]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP1350511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1448767 : Nat.Prime 1448767 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 3, 3, 11, 271]
  · decide
  · simp [certP2, certP3, certP11, certP271]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP40941981567961 : Nat.Prime 40941981567961 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 5, 11, 79, 271, 1448767]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP79, certP271, certP1448767]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP42252124978135753 : Nat.Prime 42252124978135753 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 43, 40941981567961]
  · decide
  · simp [certP2, certP3, certP43, certP40941981567961]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row885 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (885*q^2) := by
  apply repeatCertificate 885 1 885 482254 464 885 1 [(2,4), (37,1), (41,1), (73,1), (137,1), (891337261,1), (42252124978135753,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP41, certP73, certP137, certP891337261, certP42252124978135753]
  · decide +kernel
private theorem certP161879 : Nat.Prime 161879 := by norm_num
private theorem certP1295033 : Nat.Prime 1295033 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 161879]
  · decide
  · simp [certP2, certP161879]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP56737 : Nat.Prime 56737 := by norm_num
private theorem certP351996349 : Nat.Prime 351996349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 47, 56737]
  · decide
  · simp [certP2, certP3, certP11, certP47, certP56737]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4099 : Nat.Prime 4099 := by norm_num
private theorem certP3931 : Nat.Prime 3931 := by norm_num
private theorem certP35992237 : Nat.Prime 35992237 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 109, 3931]
  · decide
  · simp [certP2, certP3, certP7, certP109, certP3931]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP71081004065273401 : Nat.Prime 71081004065273401 := by
  apply prime_of_lucas_residues _ 23 [2, 2, 2, 3, 5, 5, 11, 73, 4099, 35992237]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP73, certP4099, certP35992237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row886 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (886*q^2) := by
  apply repeatCertificate 886 2 443 241127 442 443 1 [(2,4), (1295033,1), (351996349,1), (71081004065273401,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1295033, certP351996349, certP71081004065273401]
  · decide +kernel
private theorem certP15041921 : Nat.Prime 15041921 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 5, 19, 1237]
  · decide
  · simp [certP2, certP5, certP19, certP1237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP77029 : Nat.Prime 77029 := by norm_num
private theorem certP563 : Nat.Prime 563 := by norm_num
private theorem certP1263373 : Nat.Prime 1263373 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 11, 17, 563]
  · decide
  · simp [certP2, certP3, certP11, certP17, certP563]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1001969230379833 : Nat.Prime 1001969230379833 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 11, 13, 77029, 1263373]
  · decide
  · simp [certP2, certP3, certP11, certP13, certP77029, certP1263373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2148178043485148277331301 : Nat.Prime 2148178043485148277331301 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 5, 11, 13, 313, 479, 1001969230379833]
  · decide
  · simp [certP2, certP5, certP11, certP13, certP313, certP479, certP1001969230379833]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row887 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (887*q^2) := by
  apply repeatCertificate 887 1 887 482254 886 887 1 [(2,4), (101,1), (15041921,1), (2148178043485148277331301,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP101, certP15041921, certP2148178043485148277331301]
  · decide +kernel
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP32561 : Nat.Prime 32561 := by norm_num
private theorem certP12703 : Nat.Prime 12703 := by norm_num
private theorem certP458363 : Nat.Prime 458363 := by norm_num
private theorem certP5633161 : Nat.Prime 5633161 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 5, 13, 23, 157]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP23, certP157]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1049585913787277729 : Nat.Prime 1049585913787277729 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 12703, 458363, 5633161]
  · decide
  · simp [certP2, certP12703, certP458363, certP5633161]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row888 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (888*q^2) := by
  apply repeatCertificate 888 2 444 241127 288 147308544 7 [(97,1), (241,1), (32561,1), (1049585913787277729,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP97, certP241, certP32561, certP1049585913787277729]
  · decide +kernel
private theorem certP4729 : Nat.Prime 4729 := by norm_num
private theorem certP9306673 : Nat.Prime 9306673 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 41, 4729]
  · decide
  · simp [certP2, certP3, certP41, certP4729]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP547 : Nat.Prime 547 := by norm_num
private theorem certP11473873 : Nat.Prime 11473873 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 19, 23, 547]
  · decide
  · simp [certP2, certP3, certP19, certP23, certP547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP821 : Nat.Prime 821 := by norm_num
private theorem certP32099 : Nat.Prime 32099 := by norm_num
private theorem certP22716526499 : Nat.Prime 22716526499 := by
  apply prime_of_lucas_residues _ 2 [2, 431, 821, 32099]
  · decide
  · simp [certP2, certP431, certP821, certP32099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP312397672414249 : Nat.Prime 312397672414249 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 3, 191, 22716526499]
  · decide
  · simp [certP2, certP3, certP191, certP22716526499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row889 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (889*q^2) := by
  apply repeatCertificate 889 1 889 482254 756 2134489 5 [(2,4), (5,2), (9306673,1), (11473873,1), (312397672414249,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP9306673, certP11473873, certP312397672414249]
  · decide +kernel
private theorem certP12809 : Nat.Prime 12809 := by norm_num
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP1367 : Nat.Prime 1367 := by norm_num
private theorem certP521 : Nat.Prime 521 := by norm_num
private theorem certP452521 : Nat.Prime 452521 := by norm_num
private theorem certP114035293 : Nat.Prime 114035293 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 7, 452521]
  · decide
  · simp [certP2, certP3, certP7, certP452521]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP674092950310939 : Nat.Prime 674092950310939 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 31, 61, 521, 114035293]
  · decide
  · simp [certP2, certP3, certP31, certP61, certP521, certP114035293]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1708921377033717479098447129 : Nat.Prime 1708921377033717479098447129 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 7, 7, 7, 19, 71, 167, 1367, 674092950310939]
  · decide
  · simp [certP2, certP3, certP7, certP19, certP71, certP167, certP1367, certP674092950310939]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row890 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (890*q^2) := by
  apply repeatCertificate 890 2 445 241127 352 445 1 [(2,4), (12809,1), (1708921377033717479098447129,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP12809, certP1708921377033717479098447129]
  · decide +kernel
private theorem certP7229 : Nat.Prime 7229 := by norm_num
private theorem certP29989 : Nat.Prime 29989 := by norm_num
private theorem certP2818967 : Nat.Prime 2818967 := by
  apply prime_of_lucas_residues _ 5 [2, 47, 29989]
  · decide
  · simp [certP2, certP47, certP29989]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8919211589 : Nat.Prime 8919211589 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 113, 2818967]
  · decide
  · simp [certP2, certP7, certP113, certP2818967]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP293 : Nat.Prime 293 := by norm_num
private theorem certP797 : Nat.Prime 797 := by norm_num
private theorem certP977 : Nat.Prime 977 := by norm_num
private theorem certP17795701327 : Nat.Prime 17795701327 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 13, 293, 797, 977]
  · decide
  · simp [certP2, certP3, certP13, certP293, certP797, certP977]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP640645247773 : Nat.Prime 640645247773 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 17795701327]
  · decide
  · simp [certP2, certP3, certP17795701327]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row891 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (891*q^2) := by
  apply repeatCertificate 891 1 891 482254 540 473513931 4 [(2,4), (37,1), (7229,1), (8919211589,1), (640645247773,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP7229, certP8919211589, certP640645247773]
  · decide +kernel
private theorem certP1097 : Nat.Prime 1097 := by norm_num
private theorem certP128761 : Nat.Prime 128761 := by norm_num
private theorem certP141079 : Nat.Prime 141079 := by norm_num
private theorem certP8464741 : Nat.Prime 8464741 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 141079]
  · decide
  · simp [certP2, certP3, certP5, certP141079]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP74551 : Nat.Prime 74551 := by norm_num
private theorem certP267041683 : Nat.Prime 267041683 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 199, 74551]
  · decide
  · simp [certP2, certP3, certP199, certP74551]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2034394814519192701 : Nat.Prime 2034394814519192701 := by
  apply prime_of_lucas_residues _ 22 [2, 2, 3, 3, 5, 5, 8464741, 267041683]
  · decide
  · simp [certP2, certP3, certP5, certP8464741, certP267041683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row892 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (892*q^2) := by
  apply repeatCertificate 892 2 446 241127 444 913408 12 [(17,1), (53,1), (1097,1), (128761,1), (2034394814519192701,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP53, certP1097, certP128761, certP2034394814519192701]
  · decide +kernel
private theorem certP31769 : Nat.Prime 31769 := by norm_num
private theorem certP1962577 : Nat.Prime 1962577 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 3, 7, 11, 59]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP59]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP1787 : Nat.Prime 1787 := by norm_num
private theorem certP4589017 : Nat.Prime 4589017 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 107, 1787]
  · decide
  · simp [certP2, certP3, certP107, certP1787]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP937 : Nat.Prime 937 := by norm_num
private theorem certP7753 : Nat.Prime 7753 := by norm_num
private theorem certP1193963 : Nat.Prime 1193963 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 11, 7753]
  · decide
  · simp [certP2, certP7, certP11, certP7753]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2387927 : Nat.Prime 2387927 := by
  apply prime_of_lucas_residues _ 5 [2, 1193963]
  · decide
  · simp [certP2, certP1193963]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9267244037438993 : Nat.Prime 9267244037438993 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 11, 101, 233, 937, 2387927]
  · decide
  · simp [certP2, certP11, certP101, certP233, certP937, certP2387927]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row893 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (893*q^2) := by
  apply repeatCertificate 893 1 893 482254 828 893 1 [(2,4), (31769,1), (1962577,1), (4589017,1), (9267244037438993,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP31769, certP1962577, certP4589017, certP9267244037438993]
  · decide +kernel
private theorem certP5783 : Nat.Prime 5783 := by norm_num
private theorem certP1112834257 : Nat.Prime 1112834257 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 19, 211, 5783]
  · decide
  · simp [certP2, certP3, certP19, certP211, certP5783]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1353206456513 : Nat.Prime 1353206456513 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 19, 1112834257]
  · decide
  · simp [certP2, certP19, certP1112834257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP383767 : Nat.Prime 383767 := by norm_num
private theorem certP10570478249 : Nat.Prime 10570478249 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 313, 383767]
  · decide
  · simp [certP2, certP11, certP313, certP383767]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP443960086459 : Nat.Prime 443960086459 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 10570478249]
  · decide
  · simp [certP2, certP3, certP7, certP10570478249]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP422650002308969 : Nat.Prime 422650002308969 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 17, 443960086459]
  · decide
  · simp [certP2, certP7, certP17, certP443960086459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row894 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (894*q^2) := by
  apply repeatCertificate 894 2 447 241127 296 447 1 [(2,4), (5,1), (6101,1), (1353206456513,1), (422650002308969,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP6101, certP1353206456513, certP422650002308969]
  · decide +kernel
private theorem certP1877 : Nat.Prime 1877 := by norm_num
private theorem certP1087 : Nat.Prime 1087 := by norm_num
private theorem certP13967 : Nat.Prime 13967 := by norm_num
private theorem certP30364259 : Nat.Prime 30364259 := by
  apply prime_of_lucas_residues _ 2 [2, 1087, 13967]
  · decide
  · simp [certP2, certP1087, certP13967]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11626717685173 : Nat.Prime 11626717685173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 17, 1877, 30364259]
  · decide
  · simp [certP2, certP3, certP17, certP1877, certP30364259]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP69760306111039 : Nat.Prime 69760306111039 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 11626717685173]
  · decide
  · simp [certP2, certP3, certP11626717685173]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2671 : Nat.Prime 2671 := by norm_num
private theorem certP15112519 : Nat.Prime 15112519 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 23, 41, 2671]
  · decide
  · simp [certP2, certP3, certP23, certP41, certP2671]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP270393189949 : Nat.Prime 270393189949 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 7, 71, 15112519]
  · decide
  · simp [certP2, certP3, certP7, certP71, certP15112519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP630556918961069 : Nat.Prime 630556918961069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 53, 270393189949]
  · decide
  · simp [certP2, certP11, certP53, certP270393189949]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3519027494972622820130571255281 : Nat.Prime 3519027494972622820130571255281 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 69760306111039, 630556918961069]
  · decide
  · simp [certP2, certP5, certP69760306111039, certP630556918961069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row895 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (895*q^2) := by
  apply repeatCertificate 895 1 895 482254 712 895 1 [(2,4), (13,1), (37,1), (3519027494972622820130571255281,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP37, certP3519027494972622820130571255281]
  · decide +kernel
private theorem certP58921 : Nat.Prime 58921 := by norm_num
private theorem certP202289 : Nat.Prime 202289 := by norm_num
private theorem certP239 : Nat.Prime 239 := by norm_num
private theorem certP1625419 : Nat.Prime 1625419 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 73, 1237]
  · decide
  · simp [certP2, certP3, certP73, certP1237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1280414064737 : Nat.Prime 1280414064737 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 103, 239, 1625419]
  · decide
  · simp [certP2, certP103, certP239, certP1625419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row896 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (896*q^2) := by
  apply repeatCertificate 896 2 448 241127 384 481036337152 6 [(5,2), (58921,1), (202289,1), (1280414064737,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP58921, certP202289, certP1280414064737]
  · decide +kernel
theorem range833_896 (s : ℕ) (lo : 833 ≤ s) (hi : s ≤ 896) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row833
  · exact row834
  · exact row835
  · exact row836
  · exact row837
  · exact row838
  · exact row839
  · exact row840
  · exact row841
  · exact row842
  · exact row843
  · exact row844
  · exact row845
  · exact row846
  · exact row847
  · exact row848
  · exact row849
  · exact row850
  · exact row851
  · exact row852
  · exact row853
  · exact row854
  · exact row855
  · exact row856
  · exact row857
  · exact row858
  · exact row859
  · exact row860
  · exact row861
  · exact row862
  · exact row863
  · exact row864
  · exact row865
  · exact row866
  · exact row867
  · exact row868
  · exact row869
  · exact row870
  · exact row871
  · exact row872
  · exact row873
  · exact row874
  · exact row875
  · exact row876
  · exact row877
  · exact row878
  · exact row879
  · exact row880
  · exact row881
  · exact row882
  · exact row883
  · exact row884
  · exact row885
  · exact row886
  · exact row887
  · exact row888
  · exact row889
  · exact row890
  · exact row891
  · exact row892
  · exact row893
  · exact row894
  · exact row895
  · exact row896
end TotientCounterexample.RepeatedRange_833_896
#print axioms TotientCounterexample.RepeatedRange_833_896.range833_896
