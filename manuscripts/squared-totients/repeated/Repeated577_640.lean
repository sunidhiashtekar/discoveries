import Repeated
namespace TotientCounterexample.RepeatedRange_577_640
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
private theorem certP733 : Nat.Prime 733 := by norm_num
private theorem certP26141 : Nat.Prime 26141 := by norm_num
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP227 : Nat.Prime 227 := by norm_num
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP3181 : Nat.Prime 3181 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP1019 : Nat.Prime 1019 := by norm_num
private theorem certP5039 : Nat.Prime 5039 := by norm_num
private theorem certP2011489354561633 : Nat.Prime 2011489354561633 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 3, 11, 23, 127, 127, 1019, 5039]
  · decide
  · simp [certP2, certP3, certP11, certP23, certP127, certP1019, certP5039]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP985376336076525404243 : Nat.Prime 985376336076525404243 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 11, 3181, 2011489354561633]
  · decide
  · simp [certP2, certP7, certP11, certP3181, certP2011489354561633]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30420538247354492279789897 : Nat.Prime 30420538247354492279789897 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 227, 985376336076525404243]
  · decide
  · simp [certP2, certP17, certP227, certP985376336076525404243]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row577 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (577*q^2) := by
  apply repeatCertificate 577 1 577 482254 576 577 1 [(2,4), (733,1), (26141,1), (30420538247354492279789897,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP733, certP26141, certP30420538247354492279789897]
  · decide +kernel
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP19889 : Nat.Prime 19889 := by norm_num
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP4241 : Nat.Prime 4241 := by norm_num
private theorem certP16619 : Nat.Prime 16619 := by norm_num
private theorem certP3665021309 : Nat.Prime 3665021309 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 4241, 16619]
  · decide
  · simp [certP2, certP13, certP4241, certP16619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP75989 : Nat.Prime 75989 := by norm_num
private theorem certP1823737 : Nat.Prime 1823737 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 75989]
  · decide
  · simp [certP2, certP3, certP75989]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5777598817 : Nat.Prime 5777598817 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 3, 11, 1823737]
  · decide
  · simp [certP2, certP3, certP11, certP1823737]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row578 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (578*q^2) := by
  apply repeatCertificate 578 2 289 241127 272 24137569 3 [(2,4), (149,1), (19889,1), (3665021309,1), (5777598817,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP149, certP19889, certP3665021309, certP5777598817]
  · decide +kernel
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP14537 : Nat.Prime 14537 := by norm_num
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP607 : Nat.Prime 607 := by norm_num
private theorem certP2857 : Nat.Prime 2857 := by norm_num
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP65929 : Nat.Prime 65929 := by norm_num
private theorem certP5669 : Nat.Prime 5669 := by norm_num
private theorem certP1371899 : Nat.Prime 1371899 := by
  apply prime_of_lucas_residues _ 6 [2, 11, 11, 5669]
  · decide
  · simp [certP2, certP11, certP5669]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP144897582531943 : Nat.Prime 144897582531943 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 89, 65929, 1371899]
  · decide
  · simp [certP2, certP3, certP89, certP65929, certP1371899]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1059401719346783686657913 : Nat.Prime 1059401719346783686657913 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 31, 607, 2857, 144897582531943]
  · decide
  · simp [certP2, certP17, certP31, certP607, certP2857, certP144897582531943]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row579 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (579*q^2) := by
  apply repeatCertificate 579 1 579 482254 384 46899 5 [(2,4), (5,1), (29,1), (14537,1), (1059401719346783686657913,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP29, certP14537, certP1059401719346783686657913]
  · decide +kernel
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP30859 : Nat.Prime 30859 := by norm_num
private theorem certP2549317 : Nat.Prime 2549317 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 7, 11, 31, 89]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP31, certP89]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP211 : Nat.Prime 211 := by norm_num
private theorem certP488417 : Nat.Prime 488417 := by norm_num
private theorem certP10351767782177 : Nat.Prime 10351767782177 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 43, 73, 211, 488417]
  · decide
  · simp [certP2, certP43, certP73, certP211, certP488417]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP250825061872631647330354349 : Nat.Prime 250825061872631647330354349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 11, 30859, 2549317, 10351767782177]
  · decide
  · simp [certP2, certP7, certP11, certP30859, certP2549317, certP10351767782177]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row580 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (580*q^2) := by
  apply repeatCertificate 580 2 290 241127 224 74240 9 [(13,1), (73,1), (250825061872631647330354349,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP73, certP250825061872631647330354349]
  · decide +kernel
private theorem certP11657 : Nat.Prime 11657 := by norm_num
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP3271 : Nat.Prime 3271 := by norm_num
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP1459 : Nat.Prime 1459 := by norm_num
private theorem certP15450811 : Nat.Prime 15450811 := by
  apply prime_of_lucas_residues _ 10 [2, 3, 5, 353, 1459]
  · decide
  · simp [certP2, certP3, certP5, certP353, certP1459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19609365879029 : Nat.Prime 19609365879029 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 97, 3271, 15450811]
  · decide
  · simp [certP2, certP97, certP3271, certP15450811]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP191 : Nat.Prime 191 := by norm_num
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP73079 : Nat.Prime 73079 := by norm_num
private theorem certP3475929557 : Nat.Prime 3475929557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 23, 47, 73079]
  · decide
  · simp [certP2, certP11, certP23, certP47, certP73079]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3983415272323 : Nat.Prime 3983415272323 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 191, 3475929557]
  · decide
  · simp [certP2, certP3, certP191, certP3475929557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1577432447839909 : Nat.Prime 1577432447839909 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 11, 3983415272323]
  · decide
  · simp [certP2, certP3, certP11, certP3983415272323]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row581 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (581*q^2) := by
  apply repeatCertificate 581 1 581 482254 492 581 1 [(2,4), (11657,1), (19609365879029,1), (1577432447839909,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP11657, certP19609365879029, certP1577432447839909]
  · decide +kernel
private theorem certP613 : Nat.Prime 613 := by norm_num
private theorem certP76333 : Nat.Prime 76333 := by norm_num
private theorem certP565597 : Nat.Prime 565597 := by norm_num
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP100769 : Nat.Prime 100769 := by norm_num
private theorem certP931691 : Nat.Prime 931691 := by norm_num
private theorem certP21405910046413 : Nat.Prime 21405910046413 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 19, 100769, 931691]
  · decide
  · simp [certP2, certP3, certP19, certP100769, certP931691]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP85623640185653 : Nat.Prime 85623640185653 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 21405910046413]
  · decide
  · simp [certP2, certP21405910046413]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row582 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (582*q^2) := by
  apply repeatCertificate 582 2 291 241127 192 23571 5 [(2,4), (17,1), (613,1), (76333,1), (565597,1), (85623640185653,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP613, certP76333, certP565597, certP85623640185653]
  · decide +kernel
private theorem certP48353 : Nat.Prime 48353 := by norm_num
private theorem certP9391 : Nat.Prime 9391 := by norm_num
private theorem certP37201 : Nat.Prime 37201 := by norm_num
private theorem certP2096127547 : Nat.Prime 2096127547 := by
  apply prime_of_lucas_residues _ 13 [2, 3, 9391, 37201]
  · decide
  · simp [certP2, certP3, certP9391, certP37201]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2777 : Nat.Prime 2777 := by norm_num
private theorem certP2471531 : Nat.Prime 2471531 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 89, 2777]
  · decide
  · simp [certP2, certP5, certP89, certP2777]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP545195023291 : Nat.Prime 545195023291 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 5, 19, 43, 2471531]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP43, certP2471531]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10042911520224940074791477 : Nat.Prime 10042911520224940074791477 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 13, 13, 2096127547, 545195023291]
  · decide
  · simp [certP2, certP13, certP2096127547, certP545195023291]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP427332312648944144144025212895281 : Nat.Prime 427332312648944144144025212895281 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 5, 11, 48353, 10042911520224940074791477]
  · decide
  · simp [certP2, certP5, certP11, certP48353, certP10042911520224940074791477]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row583 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (583*q^2) := by
  apply repeatCertificate 583 1 583 482254 520 583 1 [(2,4), (427332312648944144144025212895281,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP427332312648944144144025212895281]
  · decide +kernel
private theorem certP1877 : Nat.Prime 1877 := by norm_num
private theorem certP2389 : Nat.Prime 2389 := by norm_num
private theorem certP163 : Nat.Prime 163 := by norm_num
private theorem certP17483 : Nat.Prime 17483 := by norm_num
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP894893 : Nat.Prime 894893 := by norm_num
private theorem certP140999341081 : Nat.Prime 140999341081 := by
  apply prime_of_lucas_residues _ 38 [2, 2, 2, 3, 5, 13, 101, 894893]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP101, certP894893]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10151952557833 : Nat.Prime 10151952557833 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 140999341081]
  · decide
  · simp [certP2, certP3, certP140999341081]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1041491289984511581253 : Nat.Prime 1041491289984511581253 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 163, 17483, 10151952557833]
  · decide
  · simp [certP2, certP3, certP163, certP17483, certP10151952557833]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row584 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (584*q^2) := by
  apply repeatCertificate 584 2 292 241127 288 1196032 7 [(5,1), (1877,1), (2389,1), (1041491289984511581253,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP1877, certP2389, certP1041491289984511581253]
  · decide +kernel
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP60917 : Nat.Prime 60917 := by norm_num
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP82261 : Nat.Prime 82261 := by norm_num
private theorem certP12174629 : Nat.Prime 12174629 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 37, 82261]
  · decide
  · simp [certP2, certP37, certP82261]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1801 : Nat.Prime 1801 := by norm_num
private theorem certP12613 : Nat.Prime 12613 := by norm_num
private theorem certP2816785613 : Nat.Prime 2816785613 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 31, 1801, 12613]
  · decide
  · simp [certP2, certP31, certP1801, certP12613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33801427357 : Nat.Prime 33801427357 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 2816785613]
  · decide
  · simp [certP2, certP3, certP2816785613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1326739956879967982873 : Nat.Prime 1326739956879967982873 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 31, 12174629, 33801427357]
  · decide
  · simp [certP2, certP13, certP31, certP12174629, certP33801427357]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row585 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (585*q^2) := by
  apply repeatCertificate 585 1 585 482254 288 3838185 5 [(2,4), (181,1), (60917,1), (1326739956879967982873,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP181, certP60917, certP1326739956879967982873]
  · decide +kernel
private theorem certP19183 : Nat.Prime 19183 := by norm_num
private theorem certP32633 : Nat.Prime 32633 := by norm_num
private theorem certP141023 : Nat.Prime 141023 := by norm_num
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP193073 : Nat.Prime 193073 := by norm_num
private theorem certP2316877 : Nat.Prime 2316877 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 193073]
  · decide
  · simp [certP2, certP3, certP193073]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP1567 : Nat.Prime 1567 := by norm_num
private theorem certP1529393 : Nat.Prime 1529393 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 61, 1567]
  · decide
  · simp [certP2, certP61, certP1567]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3058787 : Nat.Prime 3058787 := by
  apply prime_of_lucas_residues _ 2 [2, 1529393]
  · decide
  · simp [certP2, certP1529393]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4379662947386983 : Nat.Prime 4379662947386983 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 103, 2316877, 3058787]
  · decide
  · simp [certP2, certP3, certP103, certP2316877, certP3058787]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6186202736464346070058484959217 : Nat.Prime 6186202736464346070058484959217 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 19183, 32633, 141023, 4379662947386983]
  · decide
  · simp [certP2, certP19183, certP32633, certP141023, certP4379662947386983]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row586 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (586*q^2) := by
  apply repeatCertificate 586 2 293 241127 292 293 1 [(2,4), (6186202736464346070058484959217,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP6186202736464346070058484959217]
  · decide +kernel
private theorem certP6373 : Nat.Prime 6373 := by norm_num
private theorem certP311 : Nat.Prime 311 := by norm_num
private theorem certP577 : Nat.Prime 577 := by norm_num
private theorem certP709 : Nat.Prime 709 := by norm_num
private theorem certP262089521381 : Nat.Prime 262089521381 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 103, 311, 577, 709]
  · decide
  · simp [certP2, certP5, certP103, certP311, certP577, certP709]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP499 : Nat.Prime 499 := by norm_num
private theorem certP2099 : Nat.Prime 2099 := by norm_num
private theorem certP6961 : Nat.Prime 6961 := by norm_num
private theorem certP29222279 : Nat.Prime 29222279 := by
  apply prime_of_lucas_residues _ 7 [2, 2099, 6961]
  · decide
  · simp [certP2, certP2099, certP6961]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2279337763 : Nat.Prime 2279337763 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 13, 29222279]
  · decide
  · simp [certP2, certP3, certP13, certP29222279]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28757757223846309 : Nat.Prime 28757757223846309 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 7, 43, 499, 2279337763]
  · decide
  · simp [certP2, certP3, certP7, certP43, certP499, certP2279337763]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row587 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (587*q^2) := by
  apply repeatCertificate 587 1 587 482254 586 587 1 [(2,4), (13,1), (6373,1), (262089521381,1), (28757757223846309,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP6373, certP262089521381, certP28757757223846309]
  · decide +kernel
private theorem certP141773 : Nat.Prime 141773 := by norm_num
private theorem certP616289 : Nat.Prime 616289 := by norm_num
private theorem certP2447 : Nat.Prime 2447 := by norm_num
private theorem certP645313 : Nat.Prime 645313 := by norm_num
private theorem certP10213495332349 : Nat.Prime 10213495332349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 7, 11, 2447, 645313]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP2447, certP645313]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row588 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (588*q^2) := by
  apply repeatCertificate 588 2 294 241127 168 14637417984 9 [(141773,1), (616289,1), (10213495332349,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP141773, certP616289, certP10213495332349]
  · decide +kernel
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP829 : Nat.Prime 829 := by norm_num
private theorem certP311183 : Nat.Prime 311183 := by norm_num
private theorem certP7468393 : Nat.Prime 7468393 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 311183]
  · decide
  · simp [certP2, certP3, certP311183]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP34275024604193 : Nat.Prime 34275024604193 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 173, 829, 7468393]
  · decide
  · simp [certP2, certP173, certP829, certP7468393]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2939 : Nat.Prime 2939 := by norm_num
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP597301 : Nat.Prime 597301 := by norm_num
private theorem certP493460221151 : Nat.Prime 493460221151 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 5, 13, 31, 41, 597301]
  · decide
  · simp [certP2, certP5, certP13, certP31, certP41, certP597301]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP986920442303 : Nat.Prime 986920442303 := by
  apply prime_of_lucas_residues _ 5 [2, 493460221151]
  · decide
  · simp [certP2, certP493460221151]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1973840884607 : Nat.Prime 1973840884607 := by
  apply prime_of_lucas_residues _ 5 [2, 986920442303]
  · decide
  · simp [certP2, certP986920442303]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP487293942228237733 : Nat.Prime 487293942228237733 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 2939, 1973840884607]
  · decide
  · simp [certP2, certP3, certP7, certP2939, certP1973840884607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row589 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (589*q^2) := by
  apply repeatCertificate 589 1 589 482254 540 589 1 [(2,4), (29,1), (34275024604193,1), (487293942228237733,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP34275024604193, certP487293942228237733]
  · decide +kernel
private theorem certP3877 : Nat.Prime 3877 := by norm_num
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP5231 : Nat.Prime 5231 := by norm_num
private theorem certP2999 : Nat.Prime 2999 := by norm_num
private theorem certP189859 : Nat.Prime 189859 := by norm_num
private theorem certP9721 : Nat.Prime 9721 := by norm_num
private theorem certP1438709 : Nat.Prime 1438709 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 37, 9721]
  · decide
  · simp [certP2, certP37, certP9721]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2877419 : Nat.Prime 2877419 := by
  apply prime_of_lucas_residues _ 2 [2, 1438709]
  · decide
  · simp [certP2, certP1438709]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16383653778690791 : Nat.Prime 16383653778690791 := by
  apply prime_of_lucas_residues _ 17 [2, 5, 2999, 189859, 2877419]
  · decide
  · simp [certP2, certP5, certP2999, certP189859, certP2877419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17719244516237376019372193 : Nat.Prime 17719244516237376019372193 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 7, 13, 71, 5231, 16383653778690791]
  · decide
  · simp [certP2, certP7, certP13, certP71, certP5231, certP16383653778690791]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row590 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (590*q^2) := by
  apply repeatCertificate 590 2 295 241127 232 295 1 [(2,4), (61,1), (3877,1), (17719244516237376019372193,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP3877, certP17719244516237376019372193]
  · decide +kernel
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP4969 : Nat.Prime 4969 := by norm_num
private theorem certP917659 : Nat.Prime 917659 := by norm_num
private theorem certP3670637 : Nat.Prime 3670637 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 917659]
  · decide
  · simp [certP2, certP917659]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP223 : Nat.Prime 223 := by norm_num
private theorem certP10195561 : Nat.Prime 10195561 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 3, 5, 127, 223]
  · decide
  · simp [certP2, certP3, certP5, certP127, certP223]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP373 : Nat.Prime 373 := by norm_num
private theorem certP66239 : Nat.Prime 66239 := by norm_num
private theorem certP252605870929 : Nat.Prime 252605870929 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 3, 3, 71, 373, 66239]
  · decide
  · simp [certP2, certP3, certP71, certP373, certP66239]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row591 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (591*q^2) := by
  apply repeatCertificate 591 1 591 482254 392 591 1 [(2,4), (37,1), (113,1), (4969,1), (3670637,1), (10195561,1), (252605870929,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP113, certP4969, certP3670637, certP10195561, certP252605870929]
  · decide +kernel
private theorem certP1061 : Nat.Prime 1061 := by norm_num
private theorem certP1373 : Nat.Prime 1373 := by norm_num
private theorem certP1733 : Nat.Prime 1733 := by norm_num
private theorem certP673 : Nat.Prime 673 := by norm_num
private theorem certP125921 : Nat.Prime 125921 := by norm_num
private theorem certP563553139451 : Nat.Prime 563553139451 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 5, 7, 19, 673, 125921]
  · decide
  · simp [certP2, certP5, certP7, certP19, certP673, certP125921]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1030040134126341118441 : Nat.Prime 1030040134126341118441 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 5, 11, 17, 47, 1733, 563553139451]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP17, certP47, certP1733, certP563553139451]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row592 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (592*q^2) := by
  apply repeatCertificate 592 2 296 241127 288 19398656 7 [(1061,1), (1373,1), (1030040134126341118441,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP1061, certP1373, certP1030040134126341118441]
  · decide +kernel
private theorem certP743 : Nat.Prime 743 := by norm_num
private theorem certP65687 : Nat.Prime 65687 := by norm_num
private theorem certP366270713 : Nat.Prime 366270713 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 41, 65687]
  · decide
  · simp [certP2, certP17, certP41, certP65687]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP39188036125297 : Nat.Prime 39188036125297 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 2, 2, 3, 3, 743, 366270713]
  · decide
  · simp [certP2, certP3, certP743, certP366270713]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP347 : Nat.Prime 347 := by norm_num
private theorem certP4283 : Nat.Prime 4283 := by norm_num
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP1289 : Nat.Prime 1289 := by norm_num
private theorem certP350914783 : Nat.Prime 350914783 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 17, 17, 157, 1289]
  · decide
  · simp [certP2, certP3, certP17, certP157, certP1289]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3005936031179 : Nat.Prime 3005936031179 := by
  apply prime_of_lucas_residues _ 2 [2, 4283, 350914783]
  · decide
  · simp [certP2, certP4283, certP350914783]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6011872062359 : Nat.Prime 6011872062359 := by
  apply prime_of_lucas_residues _ 7 [2, 3005936031179]
  · decide
  · simp [certP2, certP3005936031179]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP75100305802988629 : Nat.Prime 75100305802988629 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 347, 6011872062359]
  · decide
  · simp [certP2, certP3, certP347, certP6011872062359]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row593 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (593*q^2) := by
  apply repeatCertificate 593 1 593 482254 592 593 1 [(2,4), (13,1), (17,1), (39188036125297,1), (75100305802988629,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP17, certP39188036125297, certP75100305802988629]
  · decide +kernel
private theorem certP518153 : Nat.Prime 518153 := by norm_num
private theorem certP1753429753 : Nat.Prime 1753429753 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 47, 518153]
  · decide
  · simp [certP2, certP3, certP47, certP518153]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15391 : Nat.Prime 15391 := by norm_num
private theorem certP1087 : Nat.Prime 1087 := by norm_num
private theorem certP1891381 : Nat.Prime 1891381 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 29, 1087]
  · decide
  · simp [certP2, certP3, certP5, certP29, certP1087]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP127423 : Nat.Prime 127423 := by norm_num
private theorem certP267070661635660777 : Nat.Prime 267070661635660777 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 15391, 1891381, 127423]
  · decide
  · simp [certP2, certP3, certP15391, certP1891381, certP127423]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row594 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (594*q^2) := by
  apply repeatCertificate 594 2 297 241127 180 1948617 4 [(2,4), (1753429753,1), (267070661635660777,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1753429753, certP267070661635660777]
  · decide +kernel
private theorem certP557 : Nat.Prime 557 := by norm_num
private theorem certP1237 : Nat.Prime 1237 := by norm_num
private theorem certP4703 : Nat.Prime 4703 := by norm_num
private theorem certP72911 : Nat.Prime 72911 := by norm_num
private theorem certP10350106669673 : Nat.Prime 10350106669673 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 7, 7, 11, 4703, 72911]
  · decide
  · simp [certP2, certP7, certP11, certP4703, certP72911]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP136849 : Nat.Prime 136849 := by norm_num
private theorem certP6749392681 : Nat.Prime 6749392681 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 3, 5, 137, 136849]
  · decide
  · simp [certP2, certP3, certP5, certP137, certP136849]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26403624168073 : Nat.Prime 26403624168073 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 163, 6749392681]
  · decide
  · simp [certP2, certP3, certP163, certP6749392681]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row595 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (595*q^2) := by
  apply repeatCertificate 595 1 595 482254 384 595 1 [(2,4), (557,1), (1237,1), (10350106669673,1), (26403624168073,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP557, certP1237, certP10350106669673, certP26403624168073]
  · decide +kernel
private theorem certP136753 : Nat.Prime 136753 := by norm_num
private theorem certP487 : Nat.Prime 487 := by norm_num
private theorem certP247067 : Nat.Prime 247067 := by norm_num
private theorem certP349 : Nat.Prime 349 := by norm_num
private theorem certP2069 : Nat.Prime 2069 := by norm_num
private theorem certP3379339081 : Nat.Prime 3379339081 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 5, 13, 349, 2069]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP349, certP2069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP155449597727 : Nat.Prime 155449597727 := by
  apply prime_of_lucas_residues _ 5 [2, 23, 3379339081]
  · decide
  · simp [certP2, certP23, certP3379339081]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP46236161497642937763577 : Nat.Prime 46236161497642937763577 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 103, 487, 247067, 155449597727]
  · decide
  · simp [certP2, certP3, certP103, certP487, certP247067, certP155449597727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row596 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (596*q^2) := by
  apply repeatCertificate 596 2 298 241127 296 76288 9 [(5,1), (13,1), (136753,1), (46236161497642937763577,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP13, certP136753, certP46236161497642937763577]
  · decide +kernel
private theorem certP1499 : Nat.Prime 1499 := by norm_num
private theorem certP139 : Nat.Prime 139 := by norm_num
private theorem certP4130803 : Nat.Prime 4130803 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 13, 127, 139]
  · decide
  · simp [certP2, certP3, certP13, certP127, certP139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2111 : Nat.Prime 2111 := by norm_num
private theorem certP8287 : Nat.Prime 8287 := by norm_num
private theorem certP1044091 : Nat.Prime 1044091 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 3, 3, 3, 5, 1289]
  · decide
  · simp [certP2, certP3, certP5, certP1289]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP283183329773894449 : Nat.Prime 283183329773894449 := by
  apply prime_of_lucas_residues _ 43 [2, 2, 2, 2, 3, 17, 19, 2111, 8287, 1044091]
  · decide
  · simp [certP2, certP3, certP17, certP19, certP2111, certP8287, certP1044091]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2525028548719404635866379452321 : Nat.Prime 2525028548719404635866379452321 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 3, 5, 1499, 4130803, 283183329773894449]
  · decide
  · simp [certP2, certP3, certP5, certP1499, certP4130803, certP283183329773894449]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row597 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (597*q^2) := by
  apply repeatCertificate 597 1 597 482254 396 48357 5 [(2,4), (2525028548719404635866379452321,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2525028548719404635866379452321]
  · decide +kernel
private theorem certP8161 : Nat.Prime 8161 := by norm_num
private theorem certP197221 : Nat.Prime 197221 := by norm_num
private theorem certP2366653 : Nat.Prime 2366653 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 197221]
  · decide
  · simp [certP2, certP3, certP197221]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP695689 : Nat.Prime 695689 := by norm_num
private theorem certP119658509 : Nat.Prime 119658509 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 43, 695689]
  · decide
  · simp [certP2, certP43, certP695689]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9157 : Nat.Prime 9157 := by norm_num
private theorem certP511876301 : Nat.Prime 511876301 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 5, 5, 13, 43, 9157]
  · decide
  · simp [certP2, certP5, certP13, certP43, certP9157]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2313680880521 : Nat.Prime 2313680880521 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 113, 511876301]
  · decide
  · simp [certP2, certP5, certP113, certP511876301]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row598 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (598*q^2) := by
  apply repeatCertificate 598 2 299 241127 264 299 1 [(2,4), (8161,1), (2366653,1), (119658509,1), (2313680880521,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP8161, certP2366653, certP119658509, certP2313680880521]
  · decide +kernel
private theorem certP39877 : Nat.Prime 39877 := by norm_num
private theorem certP47129 : Nat.Prime 47129 := by norm_num
private theorem certP7729157 : Nat.Prime 7729157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 41, 47129]
  · decide
  · simp [certP2, certP41, certP47129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP439 : Nat.Prime 439 := by norm_num
private theorem certP10723 : Nat.Prime 10723 := by norm_num
private theorem certP169466293 : Nat.Prime 169466293 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 439, 10723]
  · decide
  · simp [certP2, certP3, certP439, certP10723]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP7089409 : Nat.Prime 7089409 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 17, 181]
  · decide
  · simp [certP2, certP3, certP17, certP181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2592965520569 : Nat.Prime 2592965520569 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 131, 349, 7089409]
  · decide
  · simp [certP2, certP131, certP349, certP7089409]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row599 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (599*q^2) := by
  apply repeatCertificate 599 1 599 482254 598 599 1 [(2,4), (5,1), (39877,1), (7729157,1), (169466293,1), (2592965520569,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP39877, certP7729157, certP169466293, certP2592965520569]
  · decide +kernel
private theorem certP225697 : Nat.Prime 225697 := by norm_num
private theorem certP68611889 : Nat.Prime 68611889 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 19, 225697]
  · decide
  · simp [certP2, certP19, certP225697]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8233 : Nat.Prime 8233 := by norm_num
private theorem certP3210871 : Nat.Prime 3210871 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 13, 8233]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP8233]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP139991573 : Nat.Prime 139991573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 37, 163, 829]
  · decide
  · simp [certP2, certP7, certP37, certP163, certP829]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19777774807563653 : Nat.Prime 19777774807563653 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 3210871, 139991573]
  · decide
  · simp [certP2, certP11, certP3210871, certP139991573]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row600 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (600*q^2) := by
  apply repeatCertificate 600 2 300 241127 160 768000000 7 [(13,1), (68611889,1), (19777774807563653,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP68611889, certP19777774807563653]
  · decide +kernel
private theorem certP22973 : Nat.Prime 22973 := by norm_num
private theorem certP397 : Nat.Prime 397 := by norm_num
private theorem certP8489449 : Nat.Prime 8489449 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 3, 3, 3, 11, 397]
  · decide
  · simp [certP2, certP3, certP11, certP397]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33957797 : Nat.Prime 33957797 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 8489449]
  · decide
  · simp [certP2, certP8489449]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP751 : Nat.Prime 751 := by norm_num
private theorem certP6451 : Nat.Prime 6451 := by norm_num
private theorem certP13679 : Nat.Prime 13679 := by norm_num
private theorem certP879726186529135152481 : Nat.Prime 879726186529135152481 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 59, 101, 751, 6451, 13679]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP13, certP17, certP59, certP101, certP751, certP6451, certP13679]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row601 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (601*q^2) := by
  apply repeatCertificate 601 1 601 482254 600 601 1 [(2,4), (22973,1), (33957797,1), (879726186529135152481,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP22973, certP33957797, certP879726186529135152481]
  · decide +kernel
private theorem certP984701 : Nat.Prime 984701 := by norm_num
private theorem certP97931 : Nat.Prime 97931 := by norm_num
private theorem certP1175173 : Nat.Prime 1175173 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 97931]
  · decide
  · simp [certP2, certP3, certP97931]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP607129 : Nat.Prime 607129 := by norm_num
private theorem certP29142193 : Nat.Prime 29142193 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 607129]
  · decide
  · simp [certP2, certP3, certP607129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP199 : Nat.Prime 199 := by norm_num
private theorem certP61957457 : Nat.Prime 61957457 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 11, 29, 61, 199]
  · decide
  · simp [certP2, certP11, certP29, certP61, certP199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row602 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (602*q^2) := by
  apply repeatCertificate 602 2 301 241127 252 722701 5 [(2,4), (984701,1), (1175173,1), (29142193,1), (61957457,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP984701, certP1175173, certP29142193, certP61957457]
  · decide +kernel
private theorem certP293 : Nat.Prime 293 := by norm_num
private theorem certP29473 : Nat.Prime 29473 := by norm_num
private theorem certP14264933 : Nat.Prime 14264933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 11, 29473]
  · decide
  · simp [certP2, certP11, certP29473]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9029 : Nat.Prime 9029 := by norm_num
private theorem certP21817 : Nat.Prime 21817 := by norm_num
private theorem certP393971387 : Nat.Prime 393971387 := by
  apply prime_of_lucas_residues _ 2 [2, 9029, 21817]
  · decide
  · simp [certP2, certP9029, certP21817]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP488483589379346770556929 : Nat.Prime 488483589379346770556929 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 43, 47, 14264933, 393971387]
  · decide
  · simp [certP2, certP3, certP7, certP43, certP47, certP14264933, certP393971387]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row603 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (603*q^2) := by
  apply repeatCertificate 603 1 603 482254 396 3956283 5 [(2,4), (13,1), (17,1), (293,1), (488483589379346770556929,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP17, certP293, certP488483589379346770556929]
  · decide +kernel
private theorem certP8893 : Nat.Prime 8893 := by norm_num
private theorem certP7993 : Nat.Prime 7993 := by norm_num
private theorem certP985121 : Nat.Prime 985121 := by norm_num
private theorem certP2153 : Nat.Prime 2153 := by norm_num
private theorem certP404951 : Nat.Prime 404951 := by norm_num
private theorem certP3487438013 : Nat.Prime 3487438013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2153, 404951]
  · decide
  · simp [certP2, certP2153, certP404951]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1994814543437 : Nat.Prime 1994814543437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 13, 3487438013]
  · decide
  · simp [certP2, certP11, certP13, certP3487438013]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6094437694988155956626069 : Nat.Prime 6094437694988155956626069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 97, 7993, 985121, 1994814543437]
  · decide
  · simp [certP2, certP97, certP7993, certP985121, certP1994814543437]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row604 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (604*q^2) := by
  apply repeatCertificate 604 2 302 241127 300 618496 12 [(8893,1), (6094437694988155956626069,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP8893, certP6094437694988155956626069]
  · decide +kernel
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP4051 : Nat.Prime 4051 := by norm_num
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP8649134407 : Nat.Prime 8649134407 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 11, 23, 29, 79, 829]
  · decide
  · simp [certP2, certP3, certP11, certP23, certP29, certP79, certP829]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP198327077169797722801 : Nat.Prime 198327077169797722801 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 5, 5, 53, 89, 4051, 8649134407]
  · decide
  · simp [certP2, certP3, certP5, certP53, certP89, certP4051, certP8649134407]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row605 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (605*q^2) := by
  apply repeatCertificate 605 1 605 482254 440 27680640625 6 [(2,4), (157,1), (193,1), (198327077169797722801,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP157, certP193, certP198327077169797722801]
  · decide +kernel
private theorem certP4111 : Nat.Prime 4111 := by norm_num
private theorem certP1183969 : Nat.Prime 1183969 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 3, 4111]
  · decide
  · simp [certP2, certP3, certP4111]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP618883 : Nat.Prime 618883 := by norm_num
private theorem certP7426597 : Nat.Prime 7426597 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 618883]
  · decide
  · simp [certP2, certP3, certP618883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26121661 : Nat.Prime 26121661 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 47, 59, 157]
  · decide
  · simp [certP2, certP3, certP5, certP47, certP59, certP157]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP213091 : Nat.Prime 213091 := by norm_num
private theorem certP15976710817 : Nat.Prime 15976710817 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 11, 71, 213091]
  · decide
  · simp [certP2, certP3, certP11, certP71, certP213091]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row606 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (606*q^2) := by
  apply repeatCertificate 606 2 303 241127 200 303 1 [(2,4), (1183969,1), (7426597,1), (26121661,1), (15976710817,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1183969, certP7426597, certP26121661, certP15976710817]
  · decide +kernel
private theorem certP401 : Nat.Prime 401 := by norm_num
private theorem certP7457 : Nat.Prime 7457 := by norm_num
private theorem certP856309 : Nat.Prime 856309 := by norm_num
private theorem certP1043597 : Nat.Prime 1043597 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 103, 149]
  · decide
  · simp [certP2, certP17, certP103, certP149]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18143 : Nat.Prime 18143 := by norm_num
private theorem certP248821 : Nat.Prime 248821 := by norm_num
private theorem certP368255081 : Nat.Prime 368255081 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 37, 248821]
  · decide
  · simp [certP2, certP5, certP37, certP248821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP267250077383321 : Nat.Prime 267250077383321 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 18143, 368255081]
  · decide
  · simp [certP2, certP5, certP18143, certP368255081]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row607 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (607*q^2) := by
  apply repeatCertificate 607 1 607 482254 606 607 1 [(2,4), (401,1), (7457,1), (856309,1), (1043597,1), (267250077383321,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP401, certP7457, certP856309, certP1043597, certP267250077383321]
  · decide +kernel
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP641 : Nat.Prime 641 := by norm_num
private theorem certP8819 : Nat.Prime 8819 := by norm_num
private theorem certP701 : Nat.Prime 701 := by norm_num
private theorem certP6131 : Nat.Prime 6131 := by norm_num
private theorem certP171913241 : Nat.Prime 171913241 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 701, 6131]
  · decide
  · simp [certP2, certP5, certP701, certP6131]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2543405737042216993729 : Nat.Prime 2543405737042216993729 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 3, 43, 317, 641, 8819, 171913241]
  · decide
  · simp [certP2, certP3, certP43, certP317, certP641, certP8819, certP171913241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24782945501739362386895377 : Nat.Prime 24782945501739362386895377 := by
  apply prime_of_lucas_residues _ 22 [2, 2, 2, 2, 3, 7, 29, 2543405737042216993729]
  · decide
  · simp [certP2, certP3, certP7, certP29, certP2543405737042216993729]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row608 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (608*q^2) := by
  apply repeatCertificate 608 2 304 241127 288 1275068416 7 [(24782945501739362386895377,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP24782945501739362386895377]
  · decide +kernel
private theorem certP342799 : Nat.Prime 342799 := by norm_num
private theorem certP4113589 : Nat.Prime 4113589 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 3, 342799]
  · decide
  · simp [certP2, certP3, certP342799]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP707537309 : Nat.Prime 707537309 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 43, 4113589]
  · decide
  · simp [certP2, certP43, certP4113589]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1723 : Nat.Prime 1723 := by norm_num
private theorem certP653 : Nat.Prime 653 := by norm_num
private theorem certP1559 : Nat.Prime 1559 := by norm_num
private theorem certP54973459 : Nat.Prime 54973459 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 653, 1559]
  · decide
  · simp [certP2, certP3, certP653, certP1559]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP618327393626497 : Nat.Prime 618327393626497 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 17, 1723, 54973459]
  · decide
  · simp [certP2, certP3, certP17, certP1723, certP54973459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP207758004258502993 : Nat.Prime 207758004258502993 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 7, 618327393626497]
  · decide
  · simp [certP2, certP3, certP7, certP618327393626497]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row609 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (609*q^2) := by
  apply repeatCertificate 609 1 609 482254 336 118438929 5 [(2,4), (5,1), (707537309,1), (207758004258502993,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP707537309, certP207758004258502993]
  · decide +kernel
private theorem certP775553 : Nat.Prime 775553 := by norm_num
private theorem certP1551107 : Nat.Prime 1551107 := by
  apply prime_of_lucas_residues _ 2 [2, 775553]
  · decide
  · simp [certP2, certP775553]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9306643 : Nat.Prime 9306643 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 1551107]
  · decide
  · simp [certP2, certP3, certP1551107]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP67231189033 : Nat.Prime 67231189033 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 7, 43, 9306643]
  · decide
  · simp [certP2, certP3, certP7, certP43, certP9306643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP491 : Nat.Prime 491 := by norm_num
private theorem certP197371 : Nat.Prime 197371 := by norm_num
private theorem certP416159 : Nat.Prime 416159 := by norm_num
private theorem certP1129229346912773 : Nat.Prime 1129229346912773 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 491, 197371, 416159]
  · decide
  · simp [certP2, certP7, certP491, certP197371, certP416159]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row610 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (610*q^2) := by
  apply repeatCertificate 610 2 305 241127 240 190625 5 [(2,4), (101,1), (67231189033,1), (1129229346912773,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP101, certP67231189033, certP1129229346912773]
  · decide +kernel
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP677 : Nat.Prime 677 := by norm_num
private theorem certP1471 : Nat.Prime 1471 := by norm_num
private theorem certP1613 : Nat.Prime 1613 := by norm_num
private theorem certP419 : Nat.Prime 419 := by norm_num
private theorem certP87649 : Nat.Prime 87649 := by norm_num
private theorem certP73449863 : Nat.Prime 73449863 := by
  apply prime_of_lucas_residues _ 5 [2, 419, 87649]
  · decide
  · simp [certP2, certP419, certP87649]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP3445217 : Nat.Prime 3445217 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 23, 31, 151]
  · decide
  · simp [certP2, certP23, certP31, certP151]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP813071213 : Nat.Prime 813071213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 59, 3445217]
  · decide
  · simp [certP2, certP59, certP3445217]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21139851539 : Nat.Prime 21139851539 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 813071213]
  · decide
  · simp [certP2, certP13, certP813071213]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29473380455281989922116089 : Nat.Prime 29473380455281989922116089 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 1471, 1613, 73449863, 21139851539]
  · decide
  · simp [certP2, certP1471, certP1613, certP73449863, certP21139851539]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row611 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (611*q^2) := by
  apply repeatCertificate 611 1 611 482254 552 611 1 [(2,4), (97,1), (277,1), (677,1), (29473380455281989922116089,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP97, certP277, certP677, certP29473380455281989922116089]
  · decide +kernel
private theorem certP43721 : Nat.Prime 43721 := by norm_num
private theorem certP81373 : Nat.Prime 81373 := by norm_num
private theorem certP741877 : Nat.Prime 741877 := by norm_num
private theorem certP43067 : Nat.Prime 43067 := by norm_num
private theorem certP25647948913 : Nat.Prime 25647948913 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 3, 19, 653, 43067]
  · decide
  · simp [certP2, certP3, certP19, certP653, certP43067]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row612 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (612*q^2) := by
  apply repeatCertificate 612 2 306 241127 192 6345216 9 [(41,1), (43721,1), (81373,1), (741877,1), (25647948913,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP41, certP43721, certP81373, certP741877, certP25647948913]
  · decide +kernel
private theorem certP661 : Nat.Prime 661 := by norm_num
private theorem certP10039 : Nat.Prime 10039 := by norm_num
private theorem certP26543117 : Nat.Prime 26543117 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 661, 10039]
  · decide
  · simp [certP2, certP661, certP10039]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP103443713 : Nat.Prime 103443713 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 37, 67, 163]
  · decide
  · simp [certP2, certP37, certP67, certP163]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2351 : Nat.Prime 2351 := by norm_num
private theorem certP23357 : Nat.Prime 23357 := by norm_num
private theorem certP12239069 : Nat.Prime 12239069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 131, 23357]
  · decide
  · simp [certP2, certP131, certP23357]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP562475153229013 : Nat.Prime 562475153229013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 181, 2351, 12239069]
  · decide
  · simp [certP2, certP3, certP181, certP2351, certP12239069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row613 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (613*q^2) := by
  apply repeatCertificate 613 1 613 482254 612 613 1 [(2,4), (13,1), (37,1), (26543117,1), (103443713,1), (562475153229013,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP37, certP26543117, certP103443713, certP562475153229013]
  · decide +kernel
private theorem certP78607 : Nat.Prime 78607 := by norm_num
private theorem certP1886569 : Nat.Prime 1886569 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 78607]
  · decide
  · simp [certP2, certP3, certP78607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23663 : Nat.Prime 23663 := by norm_num
private theorem certP570372953 : Nat.Prime 570372953 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 23, 131, 23663]
  · decide
  · simp [certP2, certP23, certP131, certP23663]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP99793 : Nat.Prime 99793 := by norm_num
private theorem certP5331720844573 : Nat.Prime 5331720844573 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 17, 23, 59, 193, 99793]
  · decide
  · simp [certP2, certP3, certP17, certP23, certP59, certP193, certP99793]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP277249483917797 : Nat.Prime 277249483917797 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 5331720844573]
  · decide
  · simp [certP2, certP13, certP5331720844573]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row614 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (614*q^2) := by
  apply repeatCertificate 614 2 307 241127 306 307 1 [(2,4), (5,2), (1886569,1), (570372953,1), (277249483917797,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP1886569, certP570372953, certP277249483917797]
  · decide +kernel
private theorem certP20521 : Nat.Prime 20521 := by norm_num
private theorem certP431 : Nat.Prime 431 := by norm_num
private theorem certP89092873 : Nat.Prime 89092873 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 3, 11, 29, 431]
  · decide
  · simp [certP2, certP3, certP11, certP29, certP431]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP331 : Nat.Prime 331 := by norm_num
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP631 : Nat.Prime 631 := by norm_num
private theorem certP3243341 : Nat.Prime 3243341 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 257, 631]
  · decide
  · simp [certP2, certP5, certP257, certP631]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP38920093 : Nat.Prime 38920093 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3243341]
  · decide
  · simp [certP2, certP3, certP3243341]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP51530203133 : Nat.Prime 51530203133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 331, 38920093]
  · decide
  · simp [certP2, certP331, certP38920093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1030604062661 : Nat.Prime 1030604062661 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 51530203133]
  · decide
  · simp [certP2, certP5, certP51530203133]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP791503920123649 : Nat.Prime 791503920123649 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 1030604062661]
  · decide
  · simp [certP2, certP3, certP1030604062661]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row615 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (615*q^2) := by
  apply repeatCertificate 615 1 615 482254 320 1921875 6 [(2,4), (29,1), (20521,1), (89092873,1), (791503920123649,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP20521, certP89092873, certP791503920123649]
  · decide +kernel
private theorem certP1693 : Nat.Prime 1693 := by norm_num
private theorem certP308773 : Nat.Prime 308773 := by norm_num
private theorem certP955711 : Nat.Prime 955711 := by norm_num
private theorem certP1460681 : Nat.Prime 1460681 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 13, 53, 53]
  · decide
  · simp [certP2, certP5, certP13, certP53]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37977707 : Nat.Prime 37977707 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 1460681]
  · decide
  · simp [certP2, certP13, certP1460681]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2903656986774161 : Nat.Prime 2903656986774161 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 955711, 37977707]
  · decide
  · simp [certP2, certP5, certP955711, certP37977707]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2822354591144484493 : Nat.Prime 2822354591144484493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 3, 2903656986774161]
  · decide
  · simp [certP2, certP3, certP2903656986774161]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row616 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (616*q^2) := by
  apply repeatCertificate 616 2 308 241127 240 1261568 7 [(13,1), (1693,1), (308773,1), (2822354591144484493,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP1693, certP308773, certP2822354591144484493]
  · decide +kernel
private theorem certP2557 : Nat.Prime 2557 := by norm_num
private theorem certP792593 : Nat.Prime 792593 := by norm_num
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP503 : Nat.Prime 503 := by norm_num
private theorem certP149795413 : Nat.Prime 149795413 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 23, 83, 503]
  · decide
  · simp [certP2, certP3, certP13, certP23, certP83, certP503]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6577 : Nat.Prime 6577 := by norm_num
private theorem certP25349 : Nat.Prime 25349 := by norm_num
private theorem certP2086005306977 : Nat.Prime 2086005306977 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 17, 23, 6577, 25349]
  · decide
  · simp [certP2, certP17, certP23, certP6577, certP25349]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP298188330186980451097245379973 : Nat.Prime 298188330186980451097245379973 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 43, 792593, 149795413, 2086005306977]
  · decide
  · simp [certP2, certP7, certP43, certP792593, certP149795413, certP2086005306977]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row617 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (617*q^2) := by
  apply repeatCertificate 617 1 617 482254 616 617 1 [(2,4), (2557,1), (298188330186980451097245379973,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2557, certP298188330186980451097245379973]
  · decide +kernel
private theorem certP181361 : Nat.Prime 181361 := by norm_num
private theorem certP125141 : Nat.Prime 125141 := by norm_num
private theorem certP6006769 : Nat.Prime 6006769 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 125141]
  · decide
  · simp [certP2, certP3, certP125141]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP768653 : Nat.Prime 768653 := by norm_num
private theorem certP594821 : Nat.Prime 594821 := by norm_num
private theorem certP16890117306069269216551 : Nat.Prime 16890117306069269216551 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 5, 5, 41, 6006769, 768653, 594821]
  · decide
  · simp [certP2, certP3, certP5, certP41, certP6006769, certP768653, certP594821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP270241876897108307464817 : Nat.Prime 270241876897108307464817 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 16890117306069269216551]
  · decide
  · simp [certP2, certP16890117306069269216551]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row618 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (618*q^2) := by
  apply repeatCertificate 618 2 309 241127 204 25029 5 [(2,4), (181361,1), (270241876897108307464817,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP181361, certP270241876897108307464817]
  · decide +kernel
private theorem certP118093 : Nat.Prime 118093 := by norm_num
private theorem certP11903 : Nat.Prime 11903 := by norm_num
private theorem certP3213811 : Nat.Prime 3213811 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 5, 11903]
  · decide
  · simp [certP2, certP3, certP5, certP11903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP212857130153 : Nat.Prime 212857130153 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 487, 3213811]
  · decide
  · simp [certP2, certP17, certP487, certP3213811]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23251 : Nat.Prime 23251 := by norm_num
private theorem certP59351 : Nat.Prime 59351 := by norm_num
private theorem certP13131795481117 : Nat.Prime 13131795481117 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 3, 13, 61, 23251, 59351]
  · decide
  · simp [certP2, certP3, certP13, certP61, certP23251, certP59351]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP472744637320213 : Nat.Prime 472744637320213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 13131795481117]
  · decide
  · simp [certP2, certP3, certP13131795481117]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row619 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (619*q^2) := by
  apply repeatCertificate 619 1 619 482254 618 619 1 [(2,4), (5,1), (13,1), (118093,1), (212857130153,1), (472744637320213,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP118093, certP212857130153, certP472744637320213]
  · decide +kernel
private theorem certP5119 : Nat.Prime 5119 := by norm_num
private theorem certP6470417 : Nat.Prime 6470417 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 79, 5119]
  · decide
  · simp [certP2, certP79, certP5119]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP359 : Nat.Prime 359 := by norm_num
private theorem certP569 : Nat.Prime 569 := by norm_num
private theorem certP39220033 : Nat.Prime 39220033 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 3, 359, 569]
  · decide
  · simp [certP2, certP3, certP359, certP569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5077 : Nat.Prime 5077 := by norm_num
private theorem certP963898913 : Nat.Prime 963898913 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 17, 349, 5077]
  · decide
  · simp [certP2, certP17, certP349, certP5077]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5783393479 : Nat.Prime 5783393479 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 963898913]
  · decide
  · simp [certP2, certP3, certP963898913]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23133573917 : Nat.Prime 23133573917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5783393479]
  · decide
  · simp [certP2, certP5783393479]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row620 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (620*q^2) := by
  apply repeatCertificate 620 2 310 241127 240 248000000 9 [(17,1), (6470417,1), (39220033,1), (23133573917,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP6470417, certP39220033, certP23133573917]
  · decide +kernel
private theorem certP389 : Nat.Prime 389 := by norm_num
private theorem certP25693 : Nat.Prime 25693 := by norm_num
private theorem certP3599473 : Nat.Prime 3599473 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 31, 41, 59]
  · decide
  · simp [certP2, certP3, certP31, certP41, certP59]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP35994731 : Nat.Prime 35994731 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 3599473]
  · decide
  · simp [certP2, certP5, certP3599473]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP40867 : Nat.Prime 40867 := by norm_num
private theorem certP6865657 : Nat.Prime 6865657 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 7, 40867]
  · decide
  · simp [certP2, certP3, certP7, certP40867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27462629 : Nat.Prime 27462629 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 6865657]
  · decide
  · simp [certP2, certP6865657]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1700237102661414281 : Nat.Prime 1700237102661414281 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 43, 35994731, 27462629]
  · decide
  · simp [certP2, certP5, certP43, certP35994731, certP27462629]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row621 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (621*q^2) := by
  apply repeatCertificate 621 1 621 482254 396 4074381 4 [(2,4), (5,1), (389,2), (25693,1), (1700237102661414281,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP389, certP25693, certP1700237102661414281]
  · decide +kernel
private theorem certP17552641 : Nat.Prime 17552641 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 653]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP653]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4397 : Nat.Prime 4397 := by norm_num
private theorem certP77711 : Nat.Prime 77711 := by norm_num
private theorem certP1366781069 : Nat.Prime 1366781069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 4397, 77711]
  · decide
  · simp [certP2, certP4397, certP77711]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3041 : Nat.Prime 3041 := by norm_num
private theorem certP19571 : Nat.Prime 19571 := by norm_num
private theorem certP229237 : Nat.Prime 229237 := by norm_num
private theorem certP327435222513769 : Nat.Prime 327435222513769 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3041, 19571, 229237]
  · decide
  · simp [certP2, certP3, certP3041, certP19571, certP229237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row622 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (622*q^2) := by
  apply repeatCertificate 622 2 311 241127 310 311 1 [(2,4), (17552641,1), (1366781069,1), (327435222513769,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17552641, certP1366781069, certP327435222513769]
  · decide +kernel
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP23831 : Nat.Prime 23831 := by norm_num
private theorem certP8483837 : Nat.Prime 8483837 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 89, 23831]
  · decide
  · simp [certP2, certP89, certP23831]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP461 : Nat.Prime 461 := by norm_num
private theorem certP5387 : Nat.Prime 5387 := by norm_num
private theorem certP69535397 : Nat.Prime 69535397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 461, 5387]
  · decide
  · simp [certP2, certP7, certP461, certP5387]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP601 : Nat.Prime 601 := by norm_num
private theorem certP643 : Nat.Prime 643 := by norm_num
private theorem certP57397 : Nat.Prime 57397 := by norm_num
private theorem certP3011513773953413 : Nat.Prime 3011513773953413 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 13, 373, 601, 643, 57397]
  · decide
  · simp [certP2, certP7, certP13, certP373, certP601, certP643, certP57397]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row623 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (623*q^2) := by
  apply repeatCertificate 623 1 623 482254 528 623 1 [(2,4), (269,1), (8483837,1), (69535397,1), (3011513773953413,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP269, certP8483837, certP69535397, certP3011513773953413]
  · decide +kernel
private theorem certP773 : Nat.Prime 773 := by norm_num
private theorem certP2218503817 : Nat.Prime 2218503817 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 3, 3, 3, 43, 103, 773]
  · decide
  · simp [certP2, certP3, certP43, certP103, certP773]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP571 : Nat.Prime 571 := by norm_num
private theorem certP78753463 : Nat.Prime 78753463 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 127, 181, 571]
  · decide
  · simp [certP2, certP3, certP127, certP181, certP571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26933684347 : Nat.Prime 26933684347 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 19, 78753463]
  · decide
  · simp [certP2, certP3, certP19, certP78753463]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1033714805237861 : Nat.Prime 1033714805237861 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 19, 101, 26933684347]
  · decide
  · simp [certP2, certP5, certP19, certP101, certP26933684347]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row624 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (624*q^2) := by
  apply repeatCertificate 624 2 312 241127 192 1656225792 7 [(5,1), (2218503817,1), (1033714805237861,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP2218503817, certP1033714805237861]
  · decide +kernel
private theorem certP617 : Nat.Prime 617 := by norm_num
private theorem certP956377 : Nat.Prime 956377 := by norm_num
private theorem certP55469867 : Nat.Prime 55469867 := by
  apply prime_of_lucas_residues _ 2 [2, 29, 956377]
  · decide
  · simp [certP2, certP29, certP956377]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6709 : Nat.Prime 6709 := by norm_num
private theorem certP3542353 : Nat.Prime 3542353 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 11, 6709]
  · decide
  · simp [certP2, certP3, certP11, certP6709]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5526070681 : Nat.Prime 5526070681 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 13, 3542353]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP3542353]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2714633272947120445513 : Nat.Prime 2714633272947120445513 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 41, 55469867, 5526070681]
  · decide
  · simp [certP2, certP3, certP41, certP55469867, certP5526070681]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row625 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (625*q^2) := by
  apply repeatCertificate 625 1 625 482254 500 152587890625 4 [(2,4), (617,1), (2714633272947120445513,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP617, certP2714633272947120445513]
  · decide +kernel
private theorem certP421 : Nat.Prime 421 := by norm_num
private theorem certP1259 : Nat.Prime 1259 := by norm_num
private theorem certP1601 : Nat.Prime 1601 := by norm_num
private theorem certP22349 : Nat.Prime 22349 := by norm_num
private theorem certP31223 : Nat.Prime 31223 := by norm_num
private theorem certP30598541 : Nat.Prime 30598541 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 7, 31223]
  · decide
  · simp [certP2, certP5, certP7, certP31223]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1095647595268127773455709 : Nat.Prime 1095647595268127773455709 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1259, 1601, 22349, 66239, 30598541]
  · decide
  · simp [certP2, certP3, certP1259, certP1601, certP22349, certP66239, certP30598541]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row626 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (626*q^2) := by
  apply repeatCertificate 626 2 313 241127 312 313 1 [(2,4), (101,1), (173,1), (421,1), (1095647595268127773455709,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP101, certP173, certP421, certP1095647595268127773455709]
  · decide +kernel
private theorem certP9461 : Nat.Prime 9461 := by norm_num
private theorem certP341507 : Nat.Prime 341507 := by norm_num
private theorem certP1039 : Nat.Prime 1039 := by norm_num
private theorem certP1621 : Nat.Prime 1621 := by norm_num
private theorem certP2053 : Nat.Prime 2053 := by norm_num
private theorem certP13311653 : Nat.Prime 13311653 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1621, 2053]
  · decide
  · simp [certP2, certP1621, certP2053]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP297611315074907 : Nat.Prime 297611315074907 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 29, 53, 1039, 13311653]
  · decide
  · simp [certP2, certP7, certP29, certP53, certP1039, certP13311653]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP127513397236200901683059072513 : Nat.Prime 127513397236200901683059072513 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 37, 9461, 341507, 297611315074907]
  · decide
  · simp [certP2, certP7, certP37, certP9461, certP341507, certP297611315074907]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row627 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (627*q^2) := by
  apply repeatCertificate 627 1 627 482254 360 50787 5 [(2,4), (17,1), (127513397236200901683059072513,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP127513397236200901683059072513]
  · decide +kernel
private theorem certP271 : Nat.Prime 271 := by norm_num
private theorem certP1871 : Nat.Prime 1871 := by norm_num
private theorem certP38165990153 : Nat.Prime 38165990153 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 97, 97, 271, 1871]
  · decide
  · simp [certP2, certP97, certP271, certP1871]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP125639 : Nat.Prime 125639 := by norm_num
private theorem certP1032793 : Nat.Prime 1032793 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 23, 1871]
  · decide
  · simp [certP2, certP3, certP23, certP1871]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13283302042210073921 : Nat.Prime 13283302042210073921 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 2, 2, 5, 19, 113, 149, 125639, 1032793]
  · decide
  · simp [certP2, certP5, certP19, certP113, certP149, certP125639, certP1032793]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row628 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (628*q^2) := by
  apply repeatCertificate 628 2 314 241127 312 80384 9 [(38165990153,1), (13283302042210073921,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP38165990153, certP13283302042210073921]
  · decide +kernel
private theorem certP275813 : Nat.Prime 275813 := by norm_num
private theorem certP20873 : Nat.Prime 20873 := by norm_num
private theorem certP26341727 : Nat.Prime 26341727 := by
  apply prime_of_lucas_residues _ 5 [2, 631, 20873]
  · decide
  · simp [certP2, certP631, certP20873]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6800405741111737 : Nat.Prime 6800405741111737 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 13, 275813, 26341727]
  · decide
  · simp [certP2, certP3, certP13, certP275813, certP26341727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP495181 : Nat.Prime 495181 := by norm_num
private theorem certP6737 : Nat.Prime 6737 := by norm_num
private theorem certP20992493 : Nat.Prime 20992493 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 19, 41, 6737]
  · decide
  · simp [certP2, certP19, certP41, certP6737]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4615417152247453 : Nat.Prime 4615417152247453 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 37, 495181, 20992493]
  · decide
  · simp [certP2, certP3, certP37, certP495181, certP20992493]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18461668608989813 : Nat.Prime 18461668608989813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 4615417152247453]
  · decide
  · simp [certP2, certP4615417152247453]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row629 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (629*q^2) := by
  apply repeatCertificate 629 1 629 482254 576 629 1 [(2,4), (5,1), (6800405741111737,1), (18461668608989813,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP6800405741111737, certP18461668608989813]
  · decide +kernel
private theorem certP1913 : Nat.Prime 1913 := by norm_num
private theorem certP11047 : Nat.Prime 11047 := by norm_num
private theorem certP1437037949 : Nat.Prime 1437037949 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 1913, 11047]
  · decide
  · simp [certP2, certP17, certP1913, certP11047]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2713 : Nat.Prime 2713 := by norm_num
private theorem certP16433 : Nat.Prime 16433 := by norm_num
private theorem certP5857 : Nat.Prime 5857 := by norm_num
private theorem certP20312077 : Nat.Prime 20312077 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 17, 17, 5857]
  · decide
  · simp [certP2, certP3, certP17, certP5857]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP322382145457255349 : Nat.Prime 322382145457255349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 89, 2713, 16433, 20312077]
  · decide
  · simp [certP2, certP89, certP2713, certP16433, certP20312077]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row630 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (630*q^2) := by
  apply repeatCertificate 630 2 315 241127 144 2066715 5 [(2,4), (1437037949,1), (322382145457255349,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1437037949, certP322382145457255349]
  · decide +kernel
private theorem certP281 : Nat.Prime 281 := by norm_num
private theorem certP56773 : Nat.Prime 56773 := by norm_num
private theorem certP9341 : Nat.Prime 9341 := by norm_num
private theorem certP239391149 : Nat.Prime 239391149 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 43, 149, 9341]
  · decide
  · simp [certP2, certP43, certP149, certP9341]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP883 : Nat.Prime 883 := by norm_num
private theorem certP12397321 : Nat.Prime 12397321 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 3, 5, 13, 883]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP218425848222945313 : Nat.Prime 218425848222945313 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 3, 3, 71, 503, 571, 12397321]
  · decide
  · simp [certP2, certP3, certP71, certP503, certP571, certP12397321]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row631 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (631*q^2) := by
  apply repeatCertificate 631 1 631 482254 630 631 1 [(2,4), (281,1), (56773,1), (239391149,1), (218425848222945313,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP281, certP56773, certP239391149, certP218425848222945313]
  · decide +kernel
private theorem certP6481 : Nat.Prime 6481 := by norm_num
private theorem certP2722021 : Nat.Prime 2722021 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 7, 6481]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP6481]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP55799 : Nat.Prime 55799 := by norm_num
private theorem certP6150612173 : Nat.Prime 6150612173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 1621, 55799]
  · decide
  · simp [certP2, certP17, certP1621, certP55799]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP36923 : Nat.Prime 36923 := by norm_num
private theorem certP405611 : Nat.Prime 405611 := by norm_num
private theorem certP3244889 : Nat.Prime 3244889 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 405611]
  · decide
  · simp [certP2, certP405611]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP479244146189 : Nat.Prime 479244146189 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 36923, 3244889]
  · decide
  · simp [certP2, certP36923, certP3244889]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row632 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (632*q^2) := by
  apply repeatCertificate 632 2 316 241127 312 5177344 8 [(2722021,1), (6150612173,1), (479244146189,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2722021, certP6150612173, certP479244146189]
  · decide +kernel
private theorem certP106129 : Nat.Prime 106129 := by norm_num
private theorem certP797581 : Nat.Prime 797581 := by norm_num
private theorem certP691 : Nat.Prime 691 := by norm_num
private theorem certP123209 : Nat.Prime 123209 := by norm_num
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP4161823 : Nat.Prime 4161823 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 7, 197, 503]
  · decide
  · simp [certP2, certP3, certP7, certP197, certP503]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP76534603607844793 : Nat.Prime 76534603607844793 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 691, 123209, 4161823]
  · decide
  · simp [certP2, certP3, certP691, certP123209, certP4161823]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row633 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (633*q^2) := by
  apply repeatCertificate 633 1 633 482254 420 51273 5 [(2,4), (17,1), (29,1), (106129,1), (797581,1), (76534603607844793,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP29, certP106129, certP797581, certP76534603607844793]
  · decide +kernel
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP739 : Nat.Prime 739 := by norm_num
private theorem certP50813641 : Nat.Prime 50813641 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 3, 5, 191, 739]
  · decide
  · simp [certP2, certP3, certP5, certP191, certP739]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP154579 : Nat.Prime 154579 := by norm_num
private theorem certP1051755517 : Nat.Prime 1051755517 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 3, 3, 3, 3, 3, 7, 154579]
  · decide
  · simp [certP2, certP3, certP7, certP154579]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP461948251 : Nat.Prime 461948251 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 5, 5, 29, 67, 317]
  · decide
  · simp [certP2, certP3, certP5, certP29, certP67, certP317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP138584475301 : Nat.Prime 138584475301 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 461948251]
  · decide
  · simp [certP2, certP3, certP5, certP461948251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row634 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (634*q^2) := by
  apply repeatCertificate 634 2 317 241127 316 317 1 [(2,4), (5,1), (229,1), (50813641,1), (1051755517,1), (138584475301,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP229, certP50813641, certP1051755517, certP138584475301]
  · decide +kernel
private theorem certP600101 : Nat.Prime 600101 := by norm_num
private theorem certP19423 : Nat.Prime 19423 := by norm_num
private theorem certP521 : Nat.Prime 521 := by norm_num
private theorem certP16831 : Nat.Prime 16831 := by norm_num
private theorem certP18191 : Nat.Prime 18191 := by norm_num
private theorem certP4511369 : Nat.Prime 4511369 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 31, 18191]
  · decide
  · simp [certP2, certP31, certP18191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1058387536474648927 : Nat.Prime 1058387536474648927 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 7, 7, 7, 13, 521, 16831, 4511369]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP521, certP16831, certP4511369]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP54599554337235513825825377 : Nat.Prime 54599554337235513825825377 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 83, 19423, 1058387536474648927]
  · decide
  · simp [certP2, certP83, certP19423, certP1058387536474648927]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row635 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (635*q^2) := by
  apply repeatCertificate 635 1 635 482254 504 635 1 [(2,4), (13,1), (600101,1), (54599554337235513825825377,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP600101, certP54599554337235513825825377]
  · decide +kernel
private theorem certP20753 : Nat.Prime 20753 := by norm_num
private theorem certP6006673 : Nat.Prime 6006673 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 3, 7, 59, 101]
  · decide
  · simp [certP2, certP3, certP7, certP59, certP101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24026693 : Nat.Prime 24026693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 6006673]
  · decide
  · simp [certP2, certP6006673]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6247 : Nat.Prime 6247 := by norm_num
private theorem certP790201 : Nat.Prime 790201 := by norm_num
private theorem certP79020101 : Nat.Prime 79020101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 790201]
  · decide
  · simp [certP2, certP5, certP790201]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP463032979548287 : Nat.Prime 463032979548287 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 67, 6247, 79020101]
  · decide
  · simp [certP2, certP7, certP67, certP6247, certP79020101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3704263836386297 : Nat.Prime 3704263836386297 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 463032979548287]
  · decide
  · simp [certP2, certP463032979548287]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row636 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (636*q^2) := by
  apply repeatCertificate 636 2 318 241127 208 81408 9 [(149,1), (20753,1), (24026693,1), (3704263836386297,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP149, certP20753, certP24026693, certP3704263836386297]
  · decide +kernel
private theorem certP299333 : Nat.Prime 299333 := by norm_num
private theorem certP1249 : Nat.Prime 1249 := by norm_num
private theorem certP15889 : Nat.Prime 15889 := by norm_num
private theorem certP74471 : Nat.Prime 74471 := by norm_num
private theorem certP10567 : Nat.Prime 10567 := by norm_num
private theorem certP3846389 : Nat.Prime 3846389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 13, 10567]
  · decide
  · simp [certP2, certP7, certP13, certP10567]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP500244203655870877193 : Nat.Prime 500244203655870877193 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 11, 1249, 15889, 74471, 3846389]
  · decide
  · simp [certP2, certP11, certP1249, certP15889, certP74471, certP3846389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row637 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (637*q^2) := by
  apply repeatCertificate 637 1 637 482254 504 1529437 3 [(2,4), (29,1), (41,1), (299333,1), (500244203655870877193,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP41, certP299333, certP500244203655870877193]
  · decide +kernel
private theorem certP76537 : Nat.Prime 76537 := by norm_num
private theorem certP1543 : Nat.Prime 1543 := by norm_num
private theorem certP18693881 : Nat.Prime 18693881 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 17, 37, 743]
  · decide
  · simp [certP2, certP5, certP17, certP37, certP743]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP929 : Nat.Prime 929 := by norm_num
private theorem certP4219 : Nat.Prime 4219 := by norm_num
private theorem certP1763752951 : Nat.Prime 1763752951 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 3, 5, 5, 929, 4219]
  · decide
  · simp [certP2, certP3, certP5, certP929, certP4219]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP65942775558785663 : Nat.Prime 65942775558785663 := by
  apply prime_of_lucas_residues _ 5 [2, 18693881, 1763752951]
  · decide
  · simp [certP2, certP18693881, certP1763752951]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP658727575196973443830267 : Nat.Prime 658727575196973443830267 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 13, 83, 1543, 65942775558785663]
  · decide
  · simp [certP2, certP3, certP13, certP83, certP1543, certP65942775558785663]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP89586950226788388360916313 : Nat.Prime 89586950226788388360916313 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 658727575196973443830267]
  · decide
  · simp [certP2, certP17, certP658727575196973443830267]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row638 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (638*q^2) := by
  apply repeatCertificate 638 2 319 241127 280 319 1 [(2,4), (76537,1), (89586950226788388360916313,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP76537, certP89586950226788388360916313]
  · decide +kernel
private theorem certP3061 : Nat.Prime 3061 := by norm_num
private theorem certP2609 : Nat.Prime 2609 := by norm_num
private theorem certP112787071 : Nat.Prime 112787071 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 11, 131, 2609]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP131, certP2609]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4511482841 : Nat.Prime 4511482841 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 112787071]
  · decide
  · simp [certP2, certP5, certP112787071]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP45197 : Nat.Prime 45197 := by norm_num
private theorem certP380201 : Nat.Prime 380201 := by norm_num
private theorem certP13687237 : Nat.Prime 13687237 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 380201]
  · decide
  · simp [certP2, certP3, certP380201]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP54748949 : Nat.Prime 54748949 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13687237]
  · decide
  · simp [certP2, certP13687237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row639 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (639*q^2) := by
  apply repeatCertificate 639 1 639 482254 420 51759 3 [(2,4), (13,1), (37,1), (197,1), (3061,1), (4511482841,1), (45197,1), (54748949,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP37, certP197, certP3061, certP4511482841, certP45197, certP54748949]
  · decide +kernel
private theorem certP1033 : Nat.Prime 1033 := by norm_num
private theorem certP7589 : Nat.Prime 7589 := by norm_num
private theorem certP310781 : Nat.Prime 310781 := by norm_num
private theorem certP1399 : Nat.Prime 1399 := by norm_num
private theorem certP45831241 : Nat.Prime 45831241 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 3, 5, 7, 13, 1399]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP13, certP1399]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2749874461 : Nat.Prime 2749874461 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 5, 45831241]
  · decide
  · simp [certP2, certP3, certP5, certP45831241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row640 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (640*q^2) := by
  apply repeatCertificate 640 2 320 241127 256 85899345920 6 [(53,1), (1033,1), (7589,1), (310781,1), (2749874461,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP53, certP1033, certP7589, certP310781, certP2749874461]
  · decide +kernel
theorem range577_640 (s : ℕ) (lo : 577 ≤ s) (hi : s ≤ 640) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row577
  · exact row578
  · exact row579
  · exact row580
  · exact row581
  · exact row582
  · exact row583
  · exact row584
  · exact row585
  · exact row586
  · exact row587
  · exact row588
  · exact row589
  · exact row590
  · exact row591
  · exact row592
  · exact row593
  · exact row594
  · exact row595
  · exact row596
  · exact row597
  · exact row598
  · exact row599
  · exact row600
  · exact row601
  · exact row602
  · exact row603
  · exact row604
  · exact row605
  · exact row606
  · exact row607
  · exact row608
  · exact row609
  · exact row610
  · exact row611
  · exact row612
  · exact row613
  · exact row614
  · exact row615
  · exact row616
  · exact row617
  · exact row618
  · exact row619
  · exact row620
  · exact row621
  · exact row622
  · exact row623
  · exact row624
  · exact row625
  · exact row626
  · exact row627
  · exact row628
  · exact row629
  · exact row630
  · exact row631
  · exact row632
  · exact row633
  · exact row634
  · exact row635
  · exact row636
  · exact row637
  · exact row638
  · exact row639
  · exact row640
end TotientCounterexample.RepeatedRange_577_640
#print axioms TotientCounterexample.RepeatedRange_577_640.range577_640
