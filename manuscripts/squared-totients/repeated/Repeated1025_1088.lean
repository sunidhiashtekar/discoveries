import Repeated
namespace TotientCounterexample.RepeatedRange_1025_1088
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
private theorem certP108421 : Nat.Prime 108421 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP47207 : Nat.Prime 47207 := by norm_num
private theorem certP7364293 : Nat.Prime 7364293 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 3, 13, 47207]
  · decide
  · simp [certP2, certP3, certP13, certP47207]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP2143 : Nat.Prime 2143 := by norm_num
private theorem certP281381 : Nat.Prime 281381 := by norm_num
private theorem certP5441467334593 : Nat.Prime 5441467334593 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 2, 3, 47, 2143, 281381]
  · decide
  · simp [certP2, certP3, certP47, certP2143, certP281381]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1025 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1025*q^2) := by
  apply repeatCertificate 1025 1 1025 482254 800 50048828125 7 [(2,4), (13,1), (108421,1), (7364293,1), (5441467334593,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP108421, certP7364293, certP5441467334593]
  · decide +kernel
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP673 : Nat.Prime 673 := by norm_num
private theorem certP4129 : Nat.Prime 4129 := by norm_num
private theorem certP2689 : Nat.Prime 2689 := by norm_num
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP433 : Nat.Prime 433 := by norm_num
private theorem certP49499 : Nat.Prime 49499 := by norm_num
private theorem certP8015967059 : Nat.Prime 8015967059 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 17, 433, 49499]
  · decide
  · simp [certP2, certP11, certP17, certP433, certP49499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20951397229844773 : Nat.Prime 20951397229844773 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 3, 3, 3, 2689, 8015967059]
  · decide
  · simp [certP2, certP3, certP2689, certP8015967059]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1026 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1026*q^2) := by
  apply repeatCertificate 1026 2 513 241127 324 272629233 5 [(2,4), (5,2), (37,1), (673,1), (4129,1), (20951397229844773,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP37, certP673, certP4129, certP20951397229844773]
  · decide +kernel
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP183738241 : Nat.Prime 183738241 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 7, 7, 31]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP31]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP349 : Nat.Prime 349 := by norm_num
private theorem certP547 : Nat.Prime 547 := by norm_num
private theorem certP13297 : Nat.Prime 13297 := by norm_num
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP647 : Nat.Prime 647 := by norm_num
private theorem certP35283499 : Nat.Prime 35283499 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 61, 149, 647]
  · decide
  · simp [certP2, certP3, certP61, certP149, certP647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2566330833530411 : Nat.Prime 2566330833530411 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 547, 13297, 35283499]
  · decide
  · simp [certP2, certP5, certP547, certP13297, certP35283499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15397985001182467 : Nat.Prime 15397985001182467 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 2566330833530411]
  · decide
  · simp [certP2, certP3, certP2566330833530411]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP64486761184952171797 : Nat.Prime 64486761184952171797 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 349, 15397985001182467]
  · decide
  · simp [certP2, certP3, certP349, certP15397985001182467]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1027 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1027*q^2) := by
  apply repeatCertificate 1027 1 1027 482254 936 381317911 6 [(2,4), (183738241,1), (64486761184952171797,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP183738241, certP64486761184952171797]
  · decide +kernel
private theorem certP1021 : Nat.Prime 1021 := by norm_num
private theorem certP164911921 : Nat.Prime 164911921 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 5, 673, 1021]
  · decide
  · simp [certP2, certP3, certP5, certP673, certP1021]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP25969 : Nat.Prime 25969 := by norm_num
private theorem certP174703 : Nat.Prime 174703 := by norm_num
private theorem certP109589 : Nat.Prime 109589 := by norm_num
private theorem certP1304873671200701801809 : Nat.Prime 1304873671200701801809 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 3, 7, 73, 107, 25969, 174703, 109589]
  · decide
  · simp [certP2, certP3, certP7, certP73, certP107, certP25969, certP174703, certP109589]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1028 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1028*q^2) := by
  apply repeatCertificate 1028 2 514 241127 512 131584 9 [(17,1), (164911921,1), (1304873671200701801809,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP164911921, certP1304873671200701801809]
  · decide +kernel
private theorem certP19249 : Nat.Prime 19249 := by norm_num
private theorem certP163 : Nat.Prime 163 := by norm_num
private theorem certP3559 : Nat.Prime 3559 := by norm_num
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP9311 : Nat.Prime 9311 := by norm_num
private theorem certP183482567 : Nat.Prime 183482567 := by
  apply prime_of_lucas_residues _ 5 [2, 59, 167, 9311]
  · decide
  · simp [certP2, certP59, certP167, certP9311]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11069901057315257 : Nat.Prime 11069901057315257 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 13, 163, 3559, 183482567]
  · decide
  · simp [certP2, certP13, certP163, certP3559, certP183482567]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1029 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1029*q^2) := by
  apply repeatCertificate 1029 1 1029 482254 588 480490398549 5 [(2,4), (5,1), (17,1), (149,1), (19249,1), (11069901057315257,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP17, certP149, certP19249, certP11069901057315257]
  · decide +kernel
private theorem certP8017 : Nat.Prime 8017 := by norm_num
private theorem certP31069 : Nat.Prime 31069 := by norm_num
private theorem certP677 : Nat.Prime 677 := by norm_num
private theorem certP941 : Nat.Prime 941 := by norm_num
private theorem certP2548229 : Nat.Prime 2548229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 677, 941]
  · decide
  · simp [certP2, certP677, certP941]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP14401 : Nat.Prime 14401 := by norm_num
private theorem certP43326128551 : Nat.Prime 43326128551 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 5, 5, 31, 647, 14401]
  · decide
  · simp [certP2, certP3, certP5, certP31, certP647, certP14401]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP62009741618304833 : Nat.Prime 62009741618304833 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 11, 19, 107, 43326128551]
  · decide
  · simp [certP2, certP11, certP19, certP107, certP43326128551]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1030 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1030*q^2) := by
  apply repeatCertificate 1030 2 515 241127 408 515 1 [(2,4), (8017,1), (31069,1), (2548229,1), (62009741618304833,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP8017, certP31069, certP2548229, certP62009741618304833]
  · decide +kernel
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP683 : Nat.Prime 683 := by norm_num
private theorem certP1300433 : Nat.Prime 1300433 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 17, 683]
  · decide
  · simp [certP2, certP7, certP17, certP683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2609 : Nat.Prime 2609 := by norm_num
private theorem certP10409911 : Nat.Prime 10409911 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 7, 19, 2609]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP19, certP2609]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP146033 : Nat.Prime 146033 := by norm_num
private theorem certP10806443 : Nat.Prime 10806443 := by
  apply prime_of_lucas_residues _ 2 [2, 37, 146033]
  · decide
  · simp [certP2, certP37, certP146033]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP389 : Nat.Prime 389 := by norm_num
private theorem certP19687 : Nat.Prime 19687 := by norm_num
private theorem certP1194685909 : Nat.Prime 1194685909 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 3, 13, 389, 19687]
  · decide
  · simp [certP2, certP3, certP13, certP389, certP19687]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP335667934641303863 : Nat.Prime 335667934641303863 := by
  apply prime_of_lucas_residues _ 5 [2, 13, 10806443, 1194685909]
  · decide
  · simp [certP2, certP13, certP10806443, certP1194685909]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP111816746405433284409158177 : Nat.Prime 111816746405433284409158177 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 10409911, 335667934641303863]
  · decide
  · simp [certP2, certP10409911, certP335667934641303863]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1031 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1031*q^2) := by
  apply repeatCertificate 1031 1 1031 482254 1030 1031 1 [(2,4), (41,1), (1300433,1), (111816746405433284409158177,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP1300433, certP111816746405433284409158177]
  · decide +kernel
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP4049 : Nat.Prime 4049 := by norm_num
private theorem certP15149 : Nat.Prime 15149 := by norm_num
private theorem certP617087 : Nat.Prime 617087 := by norm_num
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP4253 : Nat.Prime 4253 := by norm_num
private theorem certP91220470501 : Nat.Prime 91220470501 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 5, 5, 5, 79, 181, 4253]
  · decide
  · simp [certP2, certP3, certP5, certP79, certP181, certP4253]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP450327731840404697 : Nat.Prime 450327731840404697 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 617087, 91220470501]
  · decide
  · simp [certP2, certP617087, certP91220470501]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1032 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1032*q^2) := by
  apply repeatCertificate 1032 2 516 241127 336 171196416 7 [(53,1), (4049,1), (15149,1), (450327731840404697,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP53, certP4049, certP15149, certP450327731840404697]
  · decide +kernel
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP227 : Nat.Prime 227 := by norm_num
private theorem certP607 : Nat.Prime 607 := by norm_num
private theorem certP239752861 : Nat.Prime 239752861 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 29, 227, 607]
  · decide
  · simp [certP2, certP3, certP5, certP29, certP227, certP607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP641 : Nat.Prime 641 := by norm_num
private theorem certP263685607 : Nat.Prime 263685607 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 17, 37, 109, 641]
  · decide
  · simp [certP2, certP3, certP17, certP37, certP109, certP641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP44543 : Nat.Prime 44543 := by norm_num
private theorem certP61736599 : Nat.Prime 61736599 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 7, 11, 44543]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP44543]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3210303149 : Nat.Prime 3210303149 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 61736599]
  · decide
  · simp [certP2, certP13, certP61736599]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP25060276472270892626166373 : Nat.Prime 25060276472270892626166373 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 3, 3, 3, 3, 3, 7, 19, 229, 263685607, 3210303149]
  · decide
  · simp [certP2, certP3, certP7, certP19, certP229, certP263685607, certP3210303149]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1033 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1033*q^2) := by
  apply repeatCertificate 1033 1 1033 482254 1032 1033 1 [(2,4), (239752861,1), (25060276472270892626166373,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP239752861, certP25060276472270892626166373]
  · decide +kernel
private theorem certP2857 : Nat.Prime 2857 := by norm_num
private theorem certP59197 : Nat.Prime 59197 := by norm_num
private theorem certP155833 : Nat.Prime 155833 := by norm_num
private theorem certP2493329 : Nat.Prime 2493329 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 155833]
  · decide
  · simp [certP2, certP155833]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP48157 : Nat.Prime 48157 := by norm_num
private theorem certP9438773 : Nat.Prime 9438773 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 7, 48157]
  · decide
  · simp [certP2, certP7, certP48157]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP144867533922037 : Nat.Prime 144867533922037 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 47, 47, 193, 9438773]
  · decide
  · simp [certP2, certP3, certP47, certP193, certP9438773]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1034 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1034*q^2) := by
  apply repeatCertificate 1034 2 517 241127 460 517 1 [(2,4), (13,1), (61,1), (2857,1), (59197,1), (2493329,1), (144867533922037,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP61, certP2857, certP59197, certP2493329, certP144867533922037]
  · decide +kernel
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP40499 : Nat.Prime 40499 := by norm_num
private theorem certP5669861 : Nat.Prime 5669861 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 7, 40499]
  · decide
  · simp [certP2, certP5, certP7, certP40499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2426700509 : Nat.Prime 2426700509 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 107, 5669861]
  · decide
  · simp [certP2, certP107, certP5669861]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP581701 : Nat.Prime 581701 := by norm_num
private theorem certP12582452609 : Nat.Prime 12582452609 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 11, 31, 41, 79, 89]
  · decide
  · simp [certP2, certP11, certP31, certP41, certP79, certP89]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1990829272109351249 : Nat.Prime 1990829272109351249 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 17, 581701, 12582452609]
  · decide
  · simp [certP2, certP17, certP581701, certP12582452609]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1035 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1035*q^2) := by
  apply repeatCertificate 1035 1 1035 482254 528 83835 3 [(2,4), (29,1), (89,1), (2426700509,1), (1990829272109351249,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP89, certP2426700509, certP1990829272109351249]
  · decide +kernel
private theorem certP4481 : Nat.Prime 4481 := by norm_num
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP3989 : Nat.Prime 3989 := by norm_num
private theorem certP37249283 : Nat.Prime 37249283 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 23, 29, 3989]
  · decide
  · simp [certP2, certP7, certP23, certP29, certP3989]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP2683 : Nat.Prime 2683 := by norm_num
private theorem certP44773 : Nat.Prime 44773 := by norm_num
private theorem certP418518841157 : Nat.Prime 418518841157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 67, 2683, 44773]
  · decide
  · simp [certP2, certP13, certP67, certP2683, certP44773]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP91237107372227 : Nat.Prime 91237107372227 := by
  apply prime_of_lucas_residues _ 2 [2, 109, 418518841157]
  · decide
  · simp [certP2, certP109, certP418518841157]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP66641027184215198784632462297 : Nat.Prime 66641027184215198784632462297 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 547, 4481, 37249283, 91237107372227]
  · decide
  · simp [certP2, certP547, certP4481, certP37249283, certP91237107372227]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1036 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1036*q^2) := by
  apply repeatCertificate 1036 2 518 241127 432 132608 9 [(41,1), (66641027184215198784632462297,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP41, certP66641027184215198784632462297]
  · decide +kernel
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP829 : Nat.Prime 829 := by norm_num
private theorem certP509 : Nat.Prime 509 := by norm_num
private theorem certP2833 : Nat.Prime 2833 := by norm_num
private theorem certP2969 : Nat.Prime 2969 := by norm_num
private theorem certP244711 : Nat.Prime 244711 := by norm_num
private theorem certP191808397177 : Nat.Prime 191808397177 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 11, 2969, 244711]
  · decide
  · simp [certP2, certP3, certP11, certP2969, certP244711]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP193342864354417 : Nat.Prime 193342864354417 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 3, 3, 7, 191808397177]
  · decide
  · simp [certP2, certP3, certP7, certP191808397177]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6607685732176555393 : Nat.Prime 6607685732176555393 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 2, 3, 89, 193342864354417]
  · decide
  · simp [certP2, certP3, certP89, certP193342864354417]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1085735273396858522845403 : Nat.Prime 1085735273396858522845403 := by
  apply prime_of_lucas_residues _ 2 [2, 29, 2833, 6607685732176555393]
  · decide
  · simp [certP2, certP29, certP2833, certP6607685732176555393]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP59685039449172106717857493717 : Nat.Prime 59685039449172106717857493717 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 3, 509, 1085735273396858522845403]
  · decide
  · simp [certP2, certP3, certP509, certP1085735273396858522845403]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1037 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1037*q^2) := by
  apply repeatCertificate 1037 1 1037 482254 960 1037 1 [(2,4), (97,1), (829,1), (59685039449172106717857493717,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP97, certP829, certP59685039449172106717857493717]
  · decide +kernel
private theorem certP98017 : Nat.Prime 98017 := by norm_num
private theorem certP1217 : Nat.Prime 1217 := by norm_num
private theorem certP313 : Nat.Prime 313 := by norm_num
private theorem certP827 : Nat.Prime 827 := by norm_num
private theorem certP1553107 : Nat.Prime 1553107 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 313, 827]
  · decide
  · simp [certP2, certP3, certP313, certP827]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP211222553 : Nat.Prime 211222553 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 1553107]
  · decide
  · simp [certP2, certP17, certP1553107]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP337 : Nat.Prime 337 := by norm_num
private theorem certP439 : Nat.Prime 439 := by norm_num
private theorem certP6586757 : Nat.Prime 6586757 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 11, 31, 439]
  · decide
  · simp [certP2, certP11, certP31, certP439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8075403602543 : Nat.Prime 8075403602543 := by
  apply prime_of_lucas_residues _ 5 [2, 17, 107, 337, 6586757]
  · decide
  · simp [certP2, certP17, certP107, certP337, certP6586757]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24910150364805872502282517 : Nat.Prime 24910150364805872502282517 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1217, 211222553, 8075403602543]
  · decide
  · simp [certP2, certP3, certP1217, certP211222553, certP8075403602543]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1038 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1038*q^2) := by
  apply repeatCertificate 1038 2 519 241127 344 519 1 [(2,4), (13,1), (98017,1), (24910150364805872502282517,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP98017, certP24910150364805872502282517]
  · decide +kernel
private theorem certP1373 : Nat.Prime 1373 := by norm_num
private theorem certP664997 : Nat.Prime 664997 := by norm_num
private theorem certP640043 : Nat.Prime 640043 := by norm_num
private theorem certP116487827 : Nat.Prime 116487827 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 13, 640043]
  · decide
  · simp [certP2, certP7, certP13, certP640043]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1429 : Nat.Prime 1429 := by norm_num
private theorem certP2617 : Nat.Prime 2617 := by norm_num
private theorem certP647587678039 : Nat.Prime 647587678039 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 7, 19, 31, 1429, 2617]
  · decide
  · simp [certP2, certP3, certP7, certP19, certP31, certP1429, certP2617]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP481805232461017 : Nat.Prime 481805232461017 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 31, 647587678039]
  · decide
  · simp [certP2, certP3, certP31, certP647587678039]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP895742094323146375150598755753 : Nat.Prime 895742094323146375150598755753 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 664997, 116487827, 481805232461017]
  · decide
  · simp [certP2, certP3, certP664997, certP116487827, certP481805232461017]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1039 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1039*q^2) := by
  apply repeatCertificate 1039 1 1039 482254 1038 1039 1 [(2,4), (5,1), (1373,1), (895742094323146375150598755753,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP1373, certP895742094323146375150598755753]
  · decide +kernel
private theorem certP293 : Nat.Prime 293 := by norm_num
private theorem certP2557 : Nat.Prime 2557 := by norm_num
private theorem certP4297 : Nat.Prime 4297 := by norm_num
private theorem certP6133 : Nat.Prime 6133 := by norm_num
private theorem certP1471 : Nat.Prime 1471 := by norm_num
private theorem certP2383 : Nat.Prime 2383 := by norm_num
private theorem certP130421651959 : Nat.Prime 130421651959 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 3, 3, 13, 53, 1471, 2383]
  · decide
  · simp [certP2, certP3, certP13, certP53, certP1471, certP2383]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2796366466160056313 : Nat.Prime 2796366466160056313 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 19, 23, 6133, 130421651959]
  · decide
  · simp [certP2, certP19, certP23, certP6133, certP130421651959]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1040 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1040*q^2) := by
  apply repeatCertificate 1040 2 520 241127 384 34078720 7 [(293,1), (2557,1), (4297,1), (2796366466160056313,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP293, certP2557, certP4297, certP2796366466160056313]
  · decide +kernel
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP419 : Nat.Prime 419 := by norm_num
private theorem certP158129 : Nat.Prime 158129 := by norm_num
private theorem certP571 : Nat.Prime 571 := by norm_num
private theorem certP3137 : Nat.Prime 3137 := by norm_num
private theorem certP621697 : Nat.Prime 621697 := by norm_num
private theorem certP9947153 : Nat.Prime 9947153 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 621697]
  · decide
  · simp [certP2, certP621697]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP59682919 : Nat.Prime 59682919 := by
  apply prime_of_lucas_residues _ 19 [2, 3, 9947153]
  · decide
  · simp [certP2, certP3, certP9947153]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2779547054741939 : Nat.Prime 2779547054741939 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 571, 3137, 59682919]
  · decide
  · simp [certP2, certP13, certP571, certP3137, certP59682919]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP83386411642258171 : Nat.Prime 83386411642258171 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 2779547054741939]
  · decide
  · simp [certP2, certP3, certP5, certP2779547054741939]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37357112415731660609 : Nat.Prime 37357112415731660609 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 7, 83386411642258171]
  · decide
  · simp [certP2, certP7, certP83386411642258171]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP111876090493411144864631696666801 : Nat.Prime 111876090493411144864631696666801 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 5, 113, 419, 158129, 37357112415731660609]
  · decide
  · simp [certP2, certP5, certP113, certP419, certP158129, certP37357112415731660609]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1041 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1041*q^2) := by
  apply repeatCertificate 1041 1 1041 482254 692 1041 1 [(2,4), (17,1), (111876090493411144864631696666801,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP111876090493411144864631696666801]
  · decide +kernel
private theorem certP2437 : Nat.Prime 2437 := by norm_num
private theorem certP4969 : Nat.Prime 4969 := by norm_num
private theorem certP1051 : Nat.Prime 1051 := by norm_num
private theorem certP824477 : Nat.Prime 824477 := by norm_num
private theorem certP69322026161 : Nat.Prime 69322026161 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 1051, 824477]
  · decide
  · simp [certP2, certP5, certP1051, certP824477]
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
private theorem certP97742771221 : Nat.Prime 97742771221 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 5, 19, 31, 2765783]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP31, certP2765783]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP73893535043077 : Nat.Prime 73893535043077 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 7, 97742771221]
  · decide
  · simp [certP2, certP3, certP7, certP97742771221]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1042 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1042*q^2) := by
  apply repeatCertificate 1042 2 521 241127 520 521 1 [(2,4), (2437,1), (4969,1), (69322026161,1), (73893535043077,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2437, certP4969, certP69322026161, certP73893535043077]
  · decide +kernel
private theorem certP1609 : Nat.Prime 1609 := by norm_num
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP4001 : Nat.Prime 4001 := by norm_num
private theorem certP26863 : Nat.Prime 26863 := by norm_num
private theorem certP1504704083 : Nat.Prime 1504704083 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 4001, 26863]
  · decide
  · simp [certP2, certP7, certP4001, certP26863]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33547 : Nat.Prime 33547 := by norm_num
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP811 : Nat.Prime 811 := by norm_num
private theorem certP1497107 : Nat.Prime 1497107 := by
  apply prime_of_lucas_residues _ 5 [2, 13, 71, 811]
  · decide
  · simp [certP2, certP13, certP71, certP811]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP722198352292914972497245501 : Nat.Prime 722198352292914972497245501 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 5, 23, 277, 1504704083, 33547, 1497107]
  · decide
  · simp [certP2, certP3, certP5, certP23, certP277, certP1504704083, certP33547, certP1497107]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1043 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1043*q^2) := by
  apply repeatCertificate 1043 1 1043 482254 888 1043 1 [(2,4), (29,1), (113,1), (1609,1), (722198352292914972497245501,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP113, certP1609, certP722198352292914972497245501]
  · decide +kernel
private theorem certP1913 : Nat.Prime 1913 := by norm_num
private theorem certP88237 : Nat.Prime 88237 := by norm_num
private theorem certP727 : Nat.Prime 727 := by norm_num
private theorem certP1669 : Nat.Prime 1669 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP2221 : Nat.Prime 2221 := by norm_num
private theorem certP1146037 : Nat.Prime 1146037 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 43, 2221]
  · decide
  · simp [certP2, certP3, certP43, certP2221]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30603772049 : Nat.Prime 30603772049 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 1669, 1146037]
  · decide
  · simp [certP2, certP1669, certP1146037]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31682493806183153 : Nat.Prime 31682493806183153 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 89, 727, 30603772049]
  · decide
  · simp [certP2, certP89, certP727, certP30603772049]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1044 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1044*q^2) := by
  apply repeatCertificate 1044 2 522 241127 336 10824192 9 [(5,2), (181,1), (1913,1), (88237,1), (31682493806183153,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP181, certP1913, certP88237, certP31682493806183153]
  · decide +kernel
private theorem certP5573 : Nat.Prime 5573 := by norm_num
private theorem certP735809 : Nat.Prime 735809 := by norm_num
private theorem certP5886473 : Nat.Prime 5886473 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 735809]
  · decide
  · simp [certP2, certP735809]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP393663768349 : Nat.Prime 393663768349 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 5573, 5886473]
  · decide
  · simp [certP2, certP3, certP5573, certP5886473]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP287191 : Nat.Prime 287191 := by norm_num
private theorem certP479 : Nat.Prime 479 := by norm_num
private theorem certP23537 : Nat.Prime 23537 := by norm_num
private theorem certP4577334539 : Nat.Prime 4577334539 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 29, 479, 23537]
  · decide
  · simp [certP2, certP7, certP29, certP479, certP23537]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP662542918929334297 : Nat.Prime 662542918929334297 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 3, 7, 287191, 4577334539]
  · decide
  · simp [certP2, certP3, certP7, certP287191, certP4577334539]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1045 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1045*q^2) := by
  apply repeatCertificate 1045 1 1045 482254 720 653125 5 [(2,4), (13,1), (393663768349,1), (662542918929334297,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP393663768349, certP662542918929334297]
  · decide +kernel
private theorem certP10477 : Nat.Prime 10477 := by norm_num
private theorem certP53407 : Nat.Prime 53407 := by norm_num
private theorem certP719 : Nat.Prime 719 := by norm_num
private theorem certP1553 : Nat.Prime 1553 := by norm_num
private theorem certP100494631 : Nat.Prime 100494631 := by
  apply prime_of_lucas_residues _ 21 [2, 3, 3, 5, 719, 1553]
  · decide
  · simp [certP2, certP3, certP5, certP719, certP1553]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP83299 : Nat.Prime 83299 := by norm_num
private theorem certP6324393277 : Nat.Prime 6324393277 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 3, 19, 37, 83299]
  · decide
  · simp [certP2, certP3, certP19, certP37, certP83299]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6012118264638902767986250081 : Nat.Prime 6012118264638902767986250081 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 2, 2, 3, 3, 3, 5, 41, 53407, 100494631, 6324393277]
  · decide
  · simp [certP2, certP3, certP5, certP41, certP53407, certP100494631, certP6324393277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1046 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1046*q^2) := by
  apply repeatCertificate 1046 2 523 241127 522 523 1 [(2,4), (10477,1), (6012118264638902767986250081,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP10477, certP6012118264638902767986250081]
  · decide +kernel
private theorem certP180617 : Nat.Prime 180617 := by norm_num
private theorem certP16547 : Nat.Prime 16547 := by norm_num
private theorem certP6949741 : Nat.Prime 6949741 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 5, 7, 16547]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP16547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP83389 : Nat.Prime 83389 := by norm_num
private theorem certP46030729 : Nat.Prime 46030729 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 23, 83389]
  · decide
  · simp [certP2, certP3, certP23, certP83389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP16876777 : Nat.Prime 16876777 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 7, 7, 113, 127]
  · decide
  · simp [certP2, certP3, certP7, certP113, certP127]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP675071081 : Nat.Prime 675071081 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 16876777]
  · decide
  · simp [certP2, certP5, certP16876777]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP62148027970496099 : Nat.Prime 62148027970496099 := by
  apply prime_of_lucas_residues _ 2 [2, 46030729, 675071081]
  · decide
  · simp [certP2, certP46030729, certP675071081]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19141592614912798493 : Nat.Prime 19141592614912798493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 11, 62148027970496099]
  · decide
  · simp [certP2, certP7, certP11, certP62148027970496099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1047 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1047*q^2) := by
  apply repeatCertificate 1047 1 1047 482254 696 84807 5 [(2,4), (180617,1), (6949741,1), (19141592614912798493,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP180617, certP6949741, certP19141592614912798493]
  · decide +kernel
private theorem certP28181 : Nat.Prime 28181 := by norm_num
private theorem certP223529 : Nat.Prime 223529 := by norm_num
private theorem certP804833 : Nat.Prime 804833 := by norm_num
private theorem certP1993 : Nat.Prime 1993 := by norm_num
private theorem certP9929 : Nat.Prime 9929 := by norm_num
private theorem certP989424851 : Nat.Prime 989424851 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 5, 1993, 9929]
  · decide
  · simp [certP2, certP5, certP1993, certP9929]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12086813979817 : Nat.Prime 12086813979817 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 509, 989424851]
  · decide
  · simp [certP2, certP3, certP509, certP989424851]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1048 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1048*q^2) := by
  apply repeatCertificate 1048 2 524 241127 520 8585216 8 [(28181,1), (223529,1), (804833,1), (12086813979817,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP28181, certP223529, certP804833, certP12086813979817]
  · decide +kernel
private theorem certP271 : Nat.Prime 271 := by norm_num
private theorem certP7253 : Nat.Prime 7253 := by norm_num
private theorem certP5303 : Nat.Prime 5303 := by norm_num
private theorem certP133317421 : Nat.Prime 133317421 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 5, 419, 5303]
  · decide
  · simp [certP2, certP3, certP5, certP419, certP5303]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP151381 : Nat.Prime 151381 := by norm_num
private theorem certP2724859 : Nat.Prime 2724859 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 3, 151381]
  · decide
  · simp [certP2, certP3, certP151381]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3150113 : Nat.Prime 3150113 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 7, 7, 7, 7, 41]
  · decide
  · simp [certP2, certP7, certP41]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1150204243714979 : Nat.Prime 1150204243714979 := by
  apply prime_of_lucas_residues _ 2 [2, 67, 2724859, 3150113]
  · decide
  · simp [certP2, certP67, certP2724859, certP3150113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2300408487429959 : Nat.Prime 2300408487429959 := by
  apply prime_of_lucas_residues _ 7 [2, 1150204243714979]
  · decide
  · simp [certP2, certP1150204243714979]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24112310341290227845568479842281 : Nat.Prime 24112310341290227845568479842281 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 271, 7253, 133317421, 2300408487429959]
  · decide
  · simp [certP2, certP5, certP271, certP7253, certP133317421, certP2300408487429959]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1049 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1049*q^2) := by
  apply repeatCertificate 1049 1 1049 482254 1048 1049 1 [(2,4), (5,1), (53,1), (24112310341290227845568479842281,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP53, certP24112310341290227845568479842281]
  · decide +kernel
private theorem certP8513 : Nat.Prime 8513 := by norm_num
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP10324057 : Nat.Prime 10324057 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 23, 59, 317]
  · decide
  · simp [certP2, certP3, certP23, certP59, certP317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26677363289 : Nat.Prime 26677363289 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 19, 10324057]
  · decide
  · simp [certP2, certP17, certP19, certP10324057]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP14741 : Nat.Prime 14741 := by norm_num
private theorem certP119971810169 : Nat.Prime 119971810169 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 7, 17, 83, 103, 14741]
  · decide
  · simp [certP2, certP7, certP17, certP83, certP103, certP14741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1050 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1050*q^2) := by
  apply repeatCertificate 1050 2 525 241127 240 26578125 5 [(2,4), (17,1), (8513,1), (26677363289,1), (119971810169,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP8513, certP26677363289, certP119971810169]
  · decide +kernel
private theorem certP24877 : Nat.Prime 24877 := by norm_num
private theorem certP2531 : Nat.Prime 2531 := by norm_num
private theorem certP92072719 : Nat.Prime 92072719 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 43, 47, 2531]
  · decide
  · simp [certP2, certP3, certP43, certP47, certP2531]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP619 : Nat.Prime 619 := by norm_num
private theorem certP16493 : Nat.Prime 16493 := by norm_num
private theorem certP57241 : Nat.Prime 57241 := by norm_num
private theorem certP25712848842869 : Nat.Prime 25712848842869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 619, 16493, 57241]
  · decide
  · simp [certP2, certP11, certP619, certP16493, certP57241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP514256976857381 : Nat.Prime 514256976857381 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 25712848842869]
  · decide
  · simp [certP2, certP5, certP25712848842869]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3085541861144287 : Nat.Prime 3085541861144287 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 514256976857381]
  · decide
  · simp [certP2, certP3, certP514256976857381]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1136376914975499821625413 : Nat.Prime 1136376914975499821625413 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 92072719, 3085541861144287]
  · decide
  · simp [certP2, certP92072719, certP3085541861144287]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19909323550370756874877235761 : Nat.Prime 19909323550370756874877235761 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 5, 73, 1136376914975499821625413]
  · decide
  · simp [certP2, certP3, certP5, certP73, certP1136376914975499821625413]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1051 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1051*q^2) := by
  apply repeatCertificate 1051 1 1051 482254 1050 1051 1 [(2,4), (13,1), (24877,1), (19909323550370756874877235761,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP24877, certP19909323550370756874877235761]
  · decide +kernel
private theorem certP977 : Nat.Prime 977 := by norm_num
private theorem certP200869 : Nat.Prime 200869 := by norm_num
private theorem certP522763 : Nat.Prime 522763 := by norm_num
private theorem certP2091053 : Nat.Prime 2091053 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 522763]
  · decide
  · simp [certP2, certP522763]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP342932693 : Nat.Prime 342932693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 41, 2091053]
  · decide
  · simp [certP2, certP41, certP2091053]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31333 : Nat.Prime 31333 := by norm_num
private theorem certP33212981 : Nat.Prime 33212981 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 53, 31333]
  · decide
  · simp [certP2, certP5, certP53, certP31333]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4981947151 : Nat.Prime 4981947151 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 5, 33212981]
  · decide
  · simp [certP2, certP3, certP5, certP33212981]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP438411349289 : Nat.Prime 438411349289 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 4981947151]
  · decide
  · simp [certP2, certP11, certP4981947151]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1052 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1052*q^2) := by
  apply repeatCertificate 1052 2 526 241127 524 1077248 12 [(17,1), (977,1), (200869,1), (342932693,1), (438411349289,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP977, certP200869, certP342932693, certP438411349289]
  · decide +kernel
private theorem certP809 : Nat.Prime 809 := by norm_num
private theorem certP6529 : Nat.Prime 6529 := by norm_num
private theorem certP263 : Nat.Prime 263 := by norm_num
private theorem certP1384433 : Nat.Prime 1384433 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 47, 263]
  · decide
  · simp [certP2, certP7, certP47, certP263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP459649 : Nat.Prime 459649 := by norm_num
private theorem certP5515789 : Nat.Prime 5515789 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 459649]
  · decide
  · simp [certP2, certP3, certP459649]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP946669 : Nat.Prime 946669 := by norm_num
private theorem row1053 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1053*q^2) := by
  apply repeatCertificate 1053 1 1053 482254 648 45328197213 5 [(2,4), (809,1), (6529,1), (1384433,1), (5515789,1), (946669,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP809, certP6529, certP1384433, certP5515789, certP946669]
  · decide +kernel
private theorem certP409 : Nat.Prime 409 := by norm_num
private theorem certP354877 : Nat.Prime 354877 := by norm_num
private theorem certP3533 : Nat.Prime 3533 := by norm_num
private theorem certP122263 : Nat.Prime 122263 := by norm_num
private theorem certP937 : Nat.Prime 937 := by norm_num
private theorem certP144173 : Nat.Prime 144173 := by norm_num
private theorem certP270180203 : Nat.Prime 270180203 := by
  apply prime_of_lucas_residues _ 2 [2, 937, 144173]
  · decide
  · simp [certP2, certP937, certP144173]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8105406091 : Nat.Prime 8105406091 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 270180203]
  · decide
  · simp [certP2, certP3, certP5, certP270180203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1685924466929 : Nat.Prime 1685924466929 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 13, 8105406091]
  · decide
  · simp [certP2, certP13, certP8105406091]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP375773803324682620050157 : Nat.Prime 375773803324682620050157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 43, 3533, 122263, 1685924466929]
  · decide
  · simp [certP2, certP3, certP43, certP3533, certP122263, certP1685924466929]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1054 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1054*q^2) := by
  apply repeatCertificate 1054 2 527 241127 480 527 1 [(2,4), (409,1), (354877,1), (375773803324682620050157,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP409, certP354877, certP375773803324682620050157]
  · decide +kernel
private theorem certP26881 : Nat.Prime 26881 := by norm_num
private theorem certP821 : Nat.Prime 821 := by norm_num
private theorem certP44657 : Nat.Prime 44657 := by norm_num
private theorem certP3666339701 : Nat.Prime 3666339701 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 5, 821, 44657]
  · decide
  · simp [certP2, certP5, certP821, certP44657]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1223 : Nat.Prime 1223 := by norm_num
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP5023 : Nat.Prime 5023 := by norm_num
private theorem certP275642149 : Nat.Prime 275642149 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 17, 269, 5023]
  · decide
  · simp [certP2, certP3, certP17, certP269, certP5023]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10639202590044121 : Nat.Prime 10639202590044121 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 5, 263, 1223, 275642149]
  · decide
  · simp [certP2, certP3, certP5, certP263, certP1223, certP275642149]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1055 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1055*q^2) := by
  apply repeatCertificate 1055 1 1055 482254 840 3296875 6 [(2,4), (26881,1), (3666339701,1), (10639202590044121,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP26881, certP3666339701, certP10639202590044121]
  · decide +kernel
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP2482157329 : Nat.Prime 2482157329 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 7, 7, 29, 151, 241]
  · decide
  · simp [certP2, certP3, certP7, certP29, certP151, certP241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP42061 : Nat.Prime 42061 := by norm_num
private theorem certP4206101 : Nat.Prime 4206101 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 5, 42061]
  · decide
  · simp [certP2, certP5, certP42061]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2481599591 : Nat.Prime 2481599591 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 59, 4206101]
  · decide
  · simp [certP2, certP5, certP59, certP4206101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP49631991821 : Nat.Prime 49631991821 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 2481599591]
  · decide
  · simp [certP2, certP5, certP2481599591]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP63528949530881 : Nat.Prime 63528949530881 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 49631991821]
  · decide
  · simp [certP2, certP5, certP49631991821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1056 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1056*q^2) := by
  apply repeatCertificate 1056 2 528 241127 320 553648128 6 [(2969,1), (2482157329,1), (63528949530881,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2969, certP2482157329, certP63528949530881]
  · decide +kernel
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP219943 : Nat.Prime 219943 := by norm_num
private theorem certP60704269 : Nat.Prime 60704269 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 23, 219943]
  · decide
  · simp [certP2, certP3, certP23, certP219943]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP401 : Nat.Prime 401 := by norm_num
private theorem certP3119 : Nat.Prime 3119 := by norm_num
private theorem certP43366577 : Nat.Prime 43366577 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 11, 79, 3119]
  · decide
  · simp [certP2, certP11, certP79, certP3119]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP42293 : Nat.Prime 42293 := by norm_num
private theorem certP17086373 : Nat.Prime 17086373 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 101, 42293]
  · decide
  · simp [certP2, certP101, certP42293]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1127700619 : Nat.Prime 1127700619 := by
  apply prime_of_lucas_residues _ 10 [2, 3, 11, 17086373]
  · decide
  · simp [certP2, certP3, certP11, certP17086373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP257527854310318161198917 : Nat.Prime 257527854310318161198917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 7, 67, 401, 43366577, 1127700619]
  · decide
  · simp [certP2, certP7, certP67, certP401, certP43366577, certP1127700619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1057 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1057*q^2) := by
  apply repeatCertificate 1057 1 1057 482254 900 1057 1 [(2,4), (257,1), (60704269,1), (257527854310318161198917,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP257, certP60704269, certP257527854310318161198917]
  · decide +kernel
private theorem certP119359 : Nat.Prime 119359 := by norm_num
private theorem certP18381287 : Nat.Prime 18381287 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 11, 119359]
  · decide
  · simp [certP2, certP7, certP11, certP119359]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP106243838861 : Nat.Prime 106243838861 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 17, 17, 18381287]
  · decide
  · simp [certP2, certP5, certP17, certP18381287]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2063 : Nat.Prime 2063 := by norm_num
private theorem certP3323 : Nat.Prime 3323 := by norm_num
private theorem certP27421397 : Nat.Prime 27421397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2063, 3323]
  · decide
  · simp [certP2, certP2063, certP3323]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP219371177 : Nat.Prime 219371177 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 27421397]
  · decide
  · simp [certP2, certP27421397]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP918726489277 : Nat.Prime 918726489277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 349, 219371177]
  · decide
  · simp [certP2, certP3, certP349, certP219371177]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1058 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1058*q^2) := by
  apply repeatCertificate 1058 2 529 241127 506 148035889 3 [(2,4), (2221,1), (106243838861,1), (918726489277,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2221, certP106243838861, certP918726489277]
  · decide +kernel
private theorem certP393479 : Nat.Prime 393479 := by norm_num
private theorem certP132995903 : Nat.Prime 132995903 := by
  apply prime_of_lucas_residues _ 5 [2, 13, 13, 393479]
  · decide
  · simp [certP2, certP13, certP393479]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3191901673 : Nat.Prime 3191901673 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 2, 3, 132995903]
  · decide
  · simp [certP2, certP3, certP132995903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6715761119993 : Nat.Prime 6715761119993 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 263, 3191901673]
  · decide
  · simp [certP2, certP263, certP3191901673]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP521 : Nat.Prime 521 := by norm_num
private theorem certP857551 : Nat.Prime 857551 := by norm_num
private theorem certP10290613 : Nat.Prime 10290613 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 857551]
  · decide
  · simp [certP2, certP3, certP857551]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP300238924889 : Nat.Prime 300238924889 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 521, 10290613]
  · decide
  · simp [certP2, certP7, certP521, certP10290613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33026281737791 : Nat.Prime 33026281737791 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 11, 300238924889]
  · decide
  · simp [certP2, certP5, certP11, certP300238924889]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP60668354816433408853 : Nat.Prime 60668354816433408853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 73, 233, 33026281737791]
  · decide
  · simp [certP2, certP3, certP73, certP233, certP33026281737791]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1059 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1059*q^2) := by
  apply repeatCertificate 1059 1 1059 482254 704 1059 1 [(2,4), (5,1), (6715761119993,1), (60668354816433408853,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP6715761119993, certP60668354816433408853]
  · decide +kernel
private theorem certP751 : Nat.Prime 751 := by norm_num
private theorem certP6983 : Nat.Prime 6983 := by norm_num
private theorem certP206538872473 : Nat.Prime 206538872473 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 547, 751, 6983]
  · decide
  · simp [certP2, certP3, certP547, certP751, certP6983]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15287 : Nat.Prime 15287 := by norm_num
private theorem certP129023 : Nat.Prime 129023 := by norm_num
private theorem certP259213 : Nat.Prime 259213 := by norm_num
private theorem certP668888777981 : Nat.Prime 668888777981 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 129023, 259213]
  · decide
  · simp [certP2, certP5, certP129023, certP259213]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13170189940706264537 : Nat.Prime 13170189940706264537 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 23, 15287, 668888777981]
  · decide
  · simp [certP2, certP7, certP23, certP15287, certP668888777981]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1060 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1060*q^2) := by
  apply repeatCertificate 1060 2 530 241127 416 135680 9 [(206538872473,1), (13170189940706264537,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP206538872473, certP13170189940706264537]
  · decide +kernel
private theorem certP6577 : Nat.Prime 6577 := by norm_num
private theorem certP5408881 : Nat.Prime 5408881 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 2, 3, 5, 31, 727]
  · decide
  · simp [certP2, certP3, certP5, certP31, certP727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP73673 : Nat.Prime 73673 := by norm_num
private theorem certP99016513 : Nat.Prime 99016513 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 2, 3, 7, 73673]
  · decide
  · simp [certP2, certP3, certP7, certP73673]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33751 : Nat.Prime 33751 := by norm_num
private theorem certP1153 : Nat.Prime 1153 := by norm_num
private theorem certP156371 : Nat.Prime 156371 := by norm_num
private theorem certP1081774579 : Nat.Prime 1081774579 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 1153, 156371]
  · decide
  · simp [certP2, certP3, certP1153, certP156371]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP146043895263317 : Nat.Prime 146043895263317 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 33751, 1081774579]
  · decide
  · simp [certP2, certP33751, certP1081774579]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1061 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1061*q^2) := by
  apply repeatCertificate 1061 1 1061 482254 1060 1061 1 [(2,4), (13,1), (6577,1), (5408881,1), (99016513,1), (146043895263317,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP6577, certP5408881, certP99016513, certP146043895263317]
  · decide +kernel
private theorem certP563 : Nat.Prime 563 := by norm_num
private theorem certP10267 : Nat.Prime 10267 := by norm_num
private theorem certP760759 : Nat.Prime 760759 := by norm_num
private theorem certP3043037 : Nat.Prime 3043037 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 760759]
  · decide
  · simp [certP2, certP760759]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP426025181 : Nat.Prime 426025181 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 5, 7, 3043037]
  · decide
  · simp [certP2, certP5, certP7, certP3043037]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3411720415995061 : Nat.Prime 3411720415995061 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 13, 10267, 426025181]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP10267, certP426025181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP256875253561100132813 : Nat.Prime 256875253561100132813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 2689, 3411720415995061]
  · decide
  · simp [certP2, certP7, certP2689, certP3411720415995061]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4366390220055921923168124049 : Nat.Prime 4366390220055921923168124049 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 17, 37, 563, 256875253561100132813]
  · decide
  · simp [certP2, certP3, certP17, certP37, certP563, certP256875253561100132813]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1062 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1062*q^2) := by
  apply repeatCertificate 1062 2 531 241127 348 43011 3 [(2,4), (97,1), (4366390220055921923168124049,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP97, certP4366390220055921923168124049]
  · decide +kernel
private theorem certP698641 : Nat.Prime 698641 := by norm_num
private theorem certP487 : Nat.Prime 487 := by norm_num
private theorem certP1109 : Nat.Prime 1109 := by norm_num
private theorem certP42463 : Nat.Prime 42463 := by norm_num
private theorem certP5687519018393 : Nat.Prime 5687519018393 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 31, 487, 1109, 42463]
  · decide
  · simp [certP2, certP31, certP487, certP1109, certP42463]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP1321 : Nat.Prime 1321 := by norm_num
private theorem certP4685059 : Nat.Prime 4685059 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 7, 19, 19, 103]
  · decide
  · simp [certP2, certP3, certP7, certP19, certP103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1695775845286001 : Nat.Prime 1695775845286001 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 5, 5, 137, 1321, 4685059]
  · decide
  · simp [certP2, certP5, certP137, certP1321, certP4685059]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1063 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1063*q^2) := by
  apply repeatCertificate 1063 1 1063 482254 1062 1063 1 [(2,4), (698641,1), (5687519018393,1), (1695775845286001,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP698641, certP5687519018393, certP1695775845286001]
  · decide +kernel
private theorem certP1013 : Nat.Prime 1013 := by norm_num
private theorem certP2267 : Nat.Prime 2267 := by norm_num
private theorem certP29837 : Nat.Prime 29837 := by norm_num
private theorem certP5693 : Nat.Prime 5693 := by norm_num
private theorem certP42359 : Nat.Prime 42359 := by norm_num
private theorem certP1270771 : Nat.Prime 1270771 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 42359]
  · decide
  · simp [certP2, certP3, certP5, certP42359]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP434069958181 : Nat.Prime 434069958181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5693, 1270771]
  · decide
  · simp [certP2, certP3, certP5, certP5693, certP1270771]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP74693620522380425330257 : Nat.Prime 74693620522380425330257 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 53, 2267, 29837, 434069958181]
  · decide
  · simp [certP2, certP3, certP53, certP2267, certP29837, certP434069958181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1064 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1064*q^2) := by
  apply repeatCertificate 1064 2 532 241127 432 2179072 7 [(5,1), (13,1), (37,1), (1013,1), (74693620522380425330257,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP13, certP37, certP1013, certP74693620522380425330257]
  · decide +kernel
private theorem certP29669 : Nat.Prime 29669 := by norm_num
private theorem certP152617 : Nat.Prime 152617 := by norm_num
private theorem certP19507 : Nat.Prime 19507 := by norm_num
private theorem certP2652953 : Nat.Prime 2652953 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 19507]
  · decide
  · simp [certP2, certP17, certP19507]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2311 : Nat.Prime 2311 := by norm_num
private theorem certP368911 : Nat.Prime 368911 := by norm_num
private theorem certP1473212138689 : Nat.Prime 1473212138689 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 2, 3, 3, 3, 2311, 368911]
  · decide
  · simp [certP2, certP3, certP2311, certP368911]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1065 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1065*q^2) := by
  apply repeatCertificate 1065 1 1065 482254 560 665625 5 [(2,4), (109,1), (29669,1), (152617,1), (2652953,1), (1473212138689,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP109, certP29669, certP152617, certP2652953, certP1473212138689]
  · decide +kernel
private theorem certP4517 : Nat.Prime 4517 := by norm_num
private theorem certP3001 : Nat.Prime 3001 := by norm_num
private theorem certP6361 : Nat.Prime 6361 := by norm_num
private theorem certP27107 : Nat.Prime 27107 := by norm_num
private theorem certP718621 : Nat.Prime 718621 := by norm_num
private theorem certP526030573 : Nat.Prime 526030573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 61, 718621]
  · decide
  · simp [certP2, certP3, certP61, certP718621]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9977242377502429811 : Nat.Prime 9977242377502429811 := by
  apply prime_of_lucas_residues _ 10 [2, 5, 11, 6361, 27107, 526030573]
  · decide
  · simp [certP2, certP5, certP11, certP6361, certP27107, certP526030573]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP426848937568357592796233617 : Nat.Prime 426848937568357592796233617 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 3, 3, 3, 11, 3001, 9977242377502429811]
  · decide
  · simp [certP2, certP3, certP11, certP3001, certP9977242377502429811]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1066 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1066*q^2) := by
  apply repeatCertificate 1066 2 533 241127 480 533 1 [(2,4), (29,1), (4517,1), (426848937568357592796233617,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP4517, certP426848937568357592796233617]
  · decide +kernel
private theorem certP43321 : Nat.Prime 43321 := by norm_num
private theorem certP33749 : Nat.Prime 33749 := by norm_num
private theorem certP22003 : Nat.Prime 22003 := by norm_num
private theorem certP9906982769 : Nat.Prime 9906982769 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 107, 263, 22003]
  · decide
  · simp [certP2, certP107, certP263, certP22003]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8779 : Nat.Prime 8779 := by norm_num
private theorem certP28627 : Nat.Prime 28627 := by norm_num
private theorem certP1717621 : Nat.Prime 1717621 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 28627]
  · decide
  · simp [certP2, certP3, certP5, certP28627]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP645825497 : Nat.Prime 645825497 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 47, 1717621]
  · decide
  · simp [certP2, certP47, certP1717621]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP340182122289781 : Nat.Prime 340182122289781 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 8779, 645825497]
  · decide
  · simp [certP2, certP3, certP5, certP8779, certP645825497]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1067 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1067*q^2) := by
  apply repeatCertificate 1067 1 1067 482254 960 1067 1 [(2,4), (43321,1), (33749,1), (9906982769,1), (340182122289781,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP43321, certP33749, certP9906982769, certP340182122289781]
  · decide +kernel
private theorem certP307 : Nat.Prime 307 := by norm_num
private theorem certP4624649 : Nat.Prime 4624649 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 269, 307]
  · decide
  · simp [certP2, certP7, certP269, certP307]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP36997193 : Nat.Prime 36997193 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 4624649]
  · decide
  · simp [certP2, certP4624649]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP443966317 : Nat.Prime 443966317 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 36997193]
  · decide
  · simp [certP2, certP3, certP36997193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1319 : Nat.Prime 1319 := by norm_num
private theorem certP19009 : Nat.Prime 19009 := by norm_num
private theorem certP200582969 : Nat.Prime 200582969 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 1319, 19009]
  · decide
  · simp [certP2, certP1319, certP19009]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2406995629 : Nat.Prime 2406995629 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 200582969]
  · decide
  · simp [certP2, certP3, certP200582969]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP49211 : Nat.Prime 49211 := by norm_num
private theorem certP5481711713 : Nat.Prime 5481711713 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 59, 59, 49211]
  · decide
  · simp [certP2, certP59, certP49211]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1068 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1068*q^2) := by
  apply repeatCertificate 1068 2 534 241127 352 136704 9 [(13,1), (29,1), (443966317,1), (2406995629,1), (5481711713,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP29, certP443966317, certP2406995629, certP5481711713]
  · decide +kernel
private theorem certP30577 : Nat.Prime 30577 := by norm_num
private theorem certP112253 : Nat.Prime 112253 := by norm_num
private theorem certP1102553 : Nat.Prime 1102553 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 11, 17, 67]
  · decide
  · simp [certP2, certP11, certP17, certP67]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP106591 : Nat.Prime 106591 := by norm_num
private theorem certP382427 : Nat.Prime 382427 := by norm_num
private theorem certP335006053 : Nat.Prime 335006053 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 73, 382427]
  · decide
  · simp [certP2, certP3, certP73, certP382427]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21425178117193801 : Nat.Prime 21425178117193801 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 5, 106591, 335006053]
  · decide
  · simp [certP2, certP3, certP5, certP106591, certP335006053]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1069 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1069*q^2) := by
  apply repeatCertificate 1069 1 1069 482254 1068 1069 1 [(2,4), (5,1), (17,1), (30577,1), (112253,1), (1102553,1), (21425178117193801,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP17, certP30577, certP112253, certP1102553, certP21425178117193801]
  · decide +kernel
private theorem certP18691 : Nat.Prime 18691 := by norm_num
private theorem certP4112021 : Nat.Prime 4112021 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 5, 11, 18691]
  · decide
  · simp [certP2, certP5, certP11, certP18691]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4987 : Nat.Prime 4987 := by norm_num
private theorem certP2753 : Nat.Prime 2753 := by norm_num
private theorem certP61583 : Nat.Prime 61583 := by norm_num
private theorem certP3051683983 : Nat.Prime 3051683983 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 2753, 61583]
  · decide
  · simp [certP2, certP3, certP2753, certP61583]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP164790935083 : Nat.Prime 164790935083 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 3051683983]
  · decide
  · simp [certP2, certP3, certP3051683983]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2011108571752933 : Nat.Prime 2011108571752933 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 3, 3, 113, 164790935083]
  · decide
  · simp [certP2, certP3, certP113, certP164790935083]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17731976454882758307929 : Nat.Prime 17731976454882758307929 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 17, 4987, 2011108571752933]
  · decide
  · simp [certP2, certP13, certP17, certP4987, certP2011108571752933]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1070 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1070*q^2) := by
  apply repeatCertificate 1070 2 535 241127 424 535 1 [(2,4), (17,1), (37,1), (4112021,1), (17731976454882758307929,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP37, certP4112021, certP17731976454882758307929]
  · decide +kernel
private theorem certP669029 : Nat.Prime 669029 := by norm_num
private theorem certP60017 : Nat.Prime 60017 := by norm_num
private theorem certP1080307 : Nat.Prime 1080307 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 60017]
  · decide
  · simp [certP2, certP3, certP60017]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3543406961 : Nat.Prime 3543406961 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 41, 1080307]
  · decide
  · simp [certP2, certP5, certP41, certP1080307]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2909 : Nat.Prime 2909 := by norm_num
private theorem certP4339 : Nat.Prime 4339 := by norm_num
private theorem certP100977209 : Nat.Prime 100977209 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2909, 4339]
  · decide
  · simp [certP2, certP2909, certP4339]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP313837165573 : Nat.Prime 313837165573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 37, 100977209]
  · decide
  · simp [certP2, certP3, certP7, certP37, certP100977209]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1071 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1071*q^2) := by
  apply repeatCertificate 1071 1 1071 482254 576 7026831 5 [(2,4), (5,1), (53,1), (669029,1), (3543406961,1), (313837165573,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP53, certP669029, certP3543406961, certP313837165573]
  · decide +kernel
private theorem certP2251 : Nat.Prime 2251 := by norm_num
private theorem certP6067 : Nat.Prime 6067 := by norm_num
private theorem certP9887535509 : Nat.Prime 9887535509 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 181, 2251, 6067]
  · decide
  · simp [certP2, certP181, certP2251, certP6067]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP246017 : Nat.Prime 246017 := by norm_num
private theorem certP179 : Nat.Prime 179 := by norm_num
private theorem certP87043763 : Nat.Prime 87043763 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 59, 179, 317]
  · decide
  · simp [certP2, certP13, certP59, certP179, certP317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP599598872375189 : Nat.Prime 599598872375189 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 246017, 87043763]
  · decide
  · simp [certP2, certP7, certP246017, certP87043763]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1072 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1072*q^2) := by
  apply repeatCertificate 1072 2 536 241127 528 140509184 7 [(17,1), (41,1), (9887535509,1), (599598872375189,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP41, certP9887535509, certP599598872375189]
  · decide +kernel
private theorem certP57713 : Nat.Prime 57713 := by norm_num
private theorem certP2713 : Nat.Prime 2713 := by norm_num
private theorem certP291649 : Nat.Prime 291649 := by norm_num
private theorem certP38653 : Nat.Prime 38653 := by norm_num
private theorem certP1322551049 : Nat.Prime 1322551049 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 13, 47, 38653]
  · decide
  · simp [certP2, certP7, certP13, certP47, certP38653]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10028737963134827 : Nat.Prime 10028737963134827 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 291649, 1322551049]
  · decide
  · simp [certP2, certP13, certP291649, certP1322551049]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP229861381874300281243291 : Nat.Prime 229861381874300281243291 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 19, 79, 509, 10028737963134827]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP79, certP509, certP10028737963134827]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP99778228643996266082087757281 : Nat.Prime 99778228643996266082087757281 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 5, 2713, 229861381874300281243291]
  · decide
  · simp [certP2, certP5, certP2713, certP229861381874300281243291]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1073 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1073*q^2) := by
  apply repeatCertificate 1073 1 1073 482254 1008 1073 1 [(2,4), (57713,1), (99778228643996266082087757281,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP57713, certP99778228643996266082087757281]
  · decide +kernel
private theorem certP12073 : Nat.Prime 12073 := by norm_num
private theorem certP223 : Nat.Prime 223 := by norm_num
private theorem certP7187 : Nat.Prime 7187 := by norm_num
private theorem certP19232413 : Nat.Prime 19232413 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 223, 7187]
  · decide
  · simp [certP2, certP3, certP223, certP7187]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP123637 : Nat.Prime 123637 := by norm_num
private theorem certP281892361 : Nat.Prime 281892361 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 5, 19, 123637]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP123637]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP58379 : Nat.Prime 58379 := by norm_num
private theorem certP34443611 : Nat.Prime 34443611 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 59, 58379]
  · decide
  · simp [certP2, certP5, certP59, certP58379]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP413323333 : Nat.Prime 413323333 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 34443611]
  · decide
  · simp [certP2, certP3, certP34443611]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1074 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1074*q^2) := by
  apply repeatCertificate 1074 2 537 241127 356 537 1 [(2,4), (5,1), (269,1), (12073,1), (19232413,1), (281892361,1), (413323333,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP269, certP12073, certP19232413, certP281892361, certP413323333]
  · decide +kernel
private theorem certP7541 : Nat.Prime 7541 := by norm_num
private theorem certP643 : Nat.Prime 643 := by norm_num
private theorem certP138517 : Nat.Prime 138517 := by norm_num
private theorem certP22979139199 : Nat.Prime 22979139199 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 43, 643, 138517]
  · decide
  · simp [certP2, certP3, certP43, certP643, certP138517]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26879388495246271 : Nat.Prime 26879388495246271 := by
  apply prime_of_lucas_residues _ 15 [2, 3, 3, 5, 41, 317, 22979139199]
  · decide
  · simp [certP2, certP3, certP5, certP41, certP317, certP22979139199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP289451985221707241084509 : Nat.Prime 289451985221707241084509 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 7, 17, 7541, 26879388495246271]
  · decide
  · simp [certP2, certP3, certP7, certP17, certP7541, certP26879388495246271]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1075 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1075*q^2) := by
  apply repeatCertificate 1075 1 1075 482254 840 671875 3 [(2,4), (17,1), (241,1), (4517,1), (289451985221707241084509,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP241, certP4517, certP289451985221707241084509]
  · decide +kernel
private theorem certP4349 : Nat.Prime 4349 := by norm_num
private theorem certP32321 : Nat.Prime 32321 := by norm_num
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP11279 : Nat.Prime 11279 := by norm_num
private theorem certP6959255791 : Nat.Prime 6959255791 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 5, 131, 157, 11279]
  · decide
  · simp [certP2, certP3, certP5, certP131, certP157, certP11279]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP779436648593 : Nat.Prime 779436648593 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 6959255791]
  · decide
  · simp [certP2, certP7, certP6959255791]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP696816363842143 : Nat.Prime 696816363842143 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 149, 779436648593]
  · decide
  · simp [certP2, certP3, certP149, certP779436648593]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3518922637402822151 : Nat.Prime 3518922637402822151 := by
  apply prime_of_lucas_residues _ 13 [2, 5, 5, 101, 696816363842143]
  · decide
  · simp [certP2, certP5, certP101, certP696816363842143]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23742429295327045320720306193 : Nat.Prime 23742429295327045320720306193 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 4349, 32321, 3518922637402822151]
  · decide
  · simp [certP2, certP3, certP4349, certP32321, certP3518922637402822151]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1076 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1076*q^2) := by
  apply repeatCertificate 1076 2 538 241127 536 137728 9 [(5,1), (37,1), (23742429295327045320720306193,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP37, certP23742429295327045320720306193]
  · decide +kernel
private theorem certP42451 : Nat.Prime 42451 := by norm_num
private theorem certP98947 : Nat.Prime 98947 := by norm_num
private theorem certP10652212109993 : Nat.Prime 10652212109993 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 317, 42451, 98947]
  · decide
  · simp [certP2, certP317, certP42451, certP98947]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1489 : Nat.Prime 1489 := by norm_num
private theorem certP37309 : Nat.Prime 37309 := by norm_num
private theorem certP28332081511 : Nat.Prime 28332081511 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 17, 1489, 37309]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP1489, certP37309]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP275047847308789 : Nat.Prime 275047847308789 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 809, 28332081511]
  · decide
  · simp [certP2, certP3, certP809, certP28332081511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4990468141570667617 : Nat.Prime 4990468141570667617 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 3, 3, 3, 7, 275047847308789]
  · decide
  · simp [certP2, certP3, certP7, certP275047847308789]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1077 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1077*q^2) := by
  apply repeatCertificate 1077 1 1077 482254 716 1077 1 [(2,4), (41,1), (10652212109993,1), (4990468141570667617,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP10652212109993, certP4990468141570667617]
  · decide +kernel
private theorem certP1129 : Nat.Prime 1129 := by norm_num
private theorem certP467 : Nat.Prime 467 := by norm_num
private theorem certP140527 : Nat.Prime 140527 := by norm_num
private theorem certP39133 : Nat.Prime 39133 := by norm_num
private theorem certP117399001 : Nat.Prime 117399001 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 5, 5, 5, 39133]
  · decide
  · simp [certP2, certP3, certP5, certP39133]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11944356095393549 : Nat.Prime 11944356095393549 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 181, 140527, 117399001]
  · decide
  · simp [certP2, certP181, certP140527, certP117399001]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16985589022363526264823769 : Nat.Prime 16985589022363526264823769 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 3, 3, 467, 42293, 11944356095393549]
  · decide
  · simp [certP2, certP3, certP467, certP42293, certP11944356095393549]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1078 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1078*q^2) := by
  apply repeatCertificate 1078 2 539 241127 420 1294139 3 [(2,4), (1129,1), (16985589022363526264823769,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1129, certP16985589022363526264823769]
  · decide +kernel
private theorem certP463 : Nat.Prime 463 := by norm_num
private theorem certP4801 : Nat.Prime 4801 := by norm_num
private theorem certP75980627 : Nat.Prime 75980627 := by
  apply prime_of_lucas_residues _ 5 [2, 41, 193, 4801]
  · decide
  · simp [certP2, certP41, certP193, certP4801]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP455883763 : Nat.Prime 455883763 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 75980627]
  · decide
  · simp [certP2, certP3, certP75980627]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2532890187229 : Nat.Prime 2532890187229 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 463, 455883763]
  · decide
  · simp [certP2, certP3, certP463, certP455883763]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9467 : Nat.Prime 9467 := by norm_num
private theorem certP85229 : Nat.Prime 85229 := by norm_num
private theorem certP444029 : Nat.Prime 444029 := by norm_num
private theorem certP3552233 : Nat.Prime 3552233 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 444029]
  · decide
  · simp [certP2, certP444029]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1467476568372080129 : Nat.Prime 1467476568372080129 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 9467, 85229, 3552233]
  · decide
  · simp [certP2, certP9467, certP85229, certP3552233]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1079 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1079*q^2) := by
  apply repeatCertificate 1079 1 1079 482254 984 1079 1 [(2,4), (5,1), (17,2), (2532890187229,1), (1467476568372080129,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP17, certP2532890187229, certP1467476568372080129]
  · decide +kernel
private theorem certP569 : Nat.Prime 569 := by norm_num
private theorem certP1115071681 : Nat.Prime 1115071681 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 2, 2, 3, 5, 59, 19687]
  · decide
  · simp [certP2, certP3, certP5, certP59, certP19687]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26317 : Nat.Prime 26317 := by norm_num
private theorem certP144611 : Nat.Prime 144611 := by norm_num
private theorem certP27797035025849 : Nat.Prime 27797035025849 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 83, 26317, 144611]
  · decide
  · simp [certP2, certP11, certP83, certP26317, certP144611]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1080 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1080*q^2) := by
  apply repeatCertificate 1080 2 540 241127 288 14511882240 7 [(569,1), (1115071681,1), (27797035025849,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP569, certP1115071681, certP27797035025849]
  · decide +kernel
private theorem certP2237 : Nat.Prime 2237 := by norm_num
private theorem certP7867 : Nat.Prime 7867 := by norm_num
private theorem certP137056954453 : Nat.Prime 137056954453 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 59, 2237, 7867]
  · decide
  · simp [certP2, certP3, certP11, certP59, certP2237, certP7867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3911 : Nat.Prime 3911 := by norm_num
private theorem certP211 : Nat.Prime 211 := by norm_num
private theorem certP911 : Nat.Prime 911 := by norm_num
private theorem certP12364808047 : Nat.Prime 12364808047 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 71, 151, 211, 911]
  · decide
  · simp [certP2, certP3, certP71, certP151, certP211, certP911]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP153007130156028989 : Nat.Prime 153007130156028989 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 7, 113, 3911, 12364808047]
  · decide
  · simp [certP2, certP7, certP113, certP3911, certP12364808047]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1081 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1081*q^2) := by
  apply repeatCertificate 1081 1 1081 482254 1012 302508121 5 [(2,4), (137056954453,1), (153007130156028989,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP137056954453, certP153007130156028989]
  · decide +kernel
private theorem certP417173 : Nat.Prime 417173 := by norm_num
private theorem certP839 : Nat.Prime 839 := by norm_num
private theorem certP8668549 : Nat.Prime 8668549 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 7, 41, 839]
  · decide
  · simp [certP2, certP3, certP7, certP41, certP839]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1031 : Nat.Prime 1031 := by norm_num
private theorem certP21112514887 : Nat.Prime 21112514887 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 19, 263, 683, 1031]
  · decide
  · simp [certP2, certP3, certP19, certP263, certP683, certP1031]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP85764203980574336455419388681 : Nat.Prime 85764203980574336455419388681 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 11, 23, 37, 417173, 8668549, 21112514887]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP23, certP37, certP417173, certP8668549, certP21112514887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1082 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1082*q^2) := by
  apply repeatCertificate 1082 2 541 241127 540 541 1 [(2,4), (29,2), (85764203980574336455419388681,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP85764203980574336455419388681]
  · decide +kernel
private theorem certP16829 : Nat.Prime 16829 := by norm_num
private theorem certP1817533 : Nat.Prime 1817533 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 16829]
  · decide
  · simp [certP2, certP3, certP16829]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2239 : Nat.Prime 2239 := by norm_num
private theorem certP527557 : Nat.Prime 527557 := by norm_num
private theorem certP220518827 : Nat.Prime 220518827 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 19, 527557]
  · decide
  · simp [certP2, certP11, certP19, certP527557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP239483446123 : Nat.Prime 239483446123 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 181, 220518827]
  · decide
  · simp [certP2, certP3, certP181, certP220518827]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1147475352760509581 : Nat.Prime 1147475352760509581 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 107, 2239, 239483446123]
  · decide
  · simp [certP2, certP5, certP107, certP2239, certP239483446123]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1083 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1083*q^2) := by
  apply repeatCertificate 1083 1 1083 482254 684 11432149083 5 [(2,4), (89,1), (1817533,1), (1147475352760509581,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP89, certP1817533, certP1147475352760509581]
  · decide +kernel
private theorem certP29611 : Nat.Prime 29611 := by norm_num
private theorem certP1243663 : Nat.Prime 1243663 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 29611]
  · decide
  · simp [certP2, certP3, certP7, certP29611]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP381377 : Nat.Prime 381377 := by norm_num
private theorem certP5839 : Nat.Prime 5839 := by norm_num
private theorem certP627733 : Nat.Prime 627733 := by norm_num
private theorem certP62655202079779 : Nat.Prime 62655202079779 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 11, 37, 5839, 627733]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP37, certP5839, certP627733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP143371518021479254099 : Nat.Prime 143371518021479254099 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 381377, 62655202079779]
  · decide
  · simp [certP2, certP3, certP381377, certP62655202079779]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP43506627940983856676088011429 : Nat.Prime 43506627940983856676088011429 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 61, 1243663, 143371518021479254099]
  · decide
  · simp [certP2, certP61, certP1243663, certP143371518021479254099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1084 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1084*q^2) := by
  apply repeatCertificate 1084 2 542 241127 540 1110016 12 [(13,1), (43506627940983856676088011429,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP43506627940983856676088011429]
  · decide +kernel
private theorem certP32917 : Nat.Prime 32917 := by norm_num
private theorem certP4871717 : Nat.Prime 4871717 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 37, 32917]
  · decide
  · simp [certP2, certP37, certP32917]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19447 : Nat.Prime 19447 := by norm_num
private theorem certP385939 : Nat.Prime 385939 := by norm_num
private theorem certP12613 : Nat.Prime 12613 := by norm_num
private theorem certP13142747 : Nat.Prime 13142747 := by
  apply prime_of_lucas_residues _ 2 [2, 521, 12613]
  · decide
  · simp [certP2, certP521, certP12613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP105141977 : Nat.Prime 105141977 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13142747]
  · decide
  · simp [certP2, certP13142747]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5257098851 : Nat.Prime 5257098851 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 5, 105141977]
  · decide
  · simp [certP2, certP5, certP105141977]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP146777796841118093552761 : Nat.Prime 146777796841118093552761 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 5, 31, 19447, 385939, 5257098851]
  · decide
  · simp [certP2, certP3, certP5, certP31, certP19447, certP385939, certP5257098851]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1085 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1085*q^2) := by
  apply repeatCertificate 1085 1 1085 482254 720 3390625 6 [(2,4), (4871717,1), (146777796841118093552761,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP4871717, certP146777796841118093552761]
  · decide +kernel
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP1033 : Nat.Prime 1033 := by norm_num
private theorem certP1229 : Nat.Prime 1229 := by norm_num
private theorem certP229897 : Nat.Prime 229897 := by norm_num
private theorem certP631 : Nat.Prime 631 := by norm_num
private theorem certP1277 : Nat.Prime 1277 := by norm_num
private theorem certP769 : Nat.Prime 769 := by norm_num
private theorem certP2020933 : Nat.Prime 2020933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 73, 769]
  · decide
  · simp [certP2, certP3, certP73, certP769]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12125599 : Nat.Prime 12125599 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 2020933]
  · decide
  · simp [certP2, certP3, certP2020933]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP547156402319129 : Nat.Prime 547156402319129 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 631, 1277, 12125599]
  · decide
  · simp [certP2, certP7, certP631, certP1277, certP12125599]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1086 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1086*q^2) := by
  apply repeatCertificate 1086 2 543 241127 360 43983 5 [(2,4), (17,1), (173,1), (1033,1), (1229,1), (229897,1), (547156402319129,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP173, certP1033, certP1229, certP229897, certP547156402319129]
  · decide +kernel
private theorem certP1103 : Nat.Prime 1103 := by norm_num
private theorem certP5581181 : Nat.Prime 5581181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 11, 23, 1103]
  · decide
  · simp [certP2, certP5, certP11, certP23, certP1103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2957 : Nat.Prime 2957 := by norm_num
private theorem certP44875433 : Nat.Prime 44875433 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 7, 271, 2957]
  · decide
  · simp [certP2, certP7, certP271, certP2957]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6907 : Nat.Prime 6907 := by norm_num
private theorem certP51721 : Nat.Prime 51721 := by norm_num
private theorem certP1399 : Nat.Prime 1399 := by norm_num
private theorem certP1747 : Nat.Prime 1747 := by norm_num
private theorem certP9776213 : Nat.Prime 9776213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1399, 1747]
  · decide
  · simp [certP2, certP1399, certP1747]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2263091066501428729 : Nat.Prime 2263091066501428729 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 3, 3, 6907, 51721, 9776213]
  · decide
  · simp [certP2, certP3, certP6907, certP51721, certP9776213]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1087 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1087*q^2) := by
  apply repeatCertificate 1087 1 1087 482254 1086 1087 1 [(2,4), (13,1), (5581181,1), (44875433,1), (2263091066501428729,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP5581181, certP44875433, certP2263091066501428729]
  · decide +kernel
private theorem certP3389 : Nat.Prime 3389 := by norm_num
private theorem certP2423 : Nat.Prime 2423 := by norm_num
private theorem certP3797 : Nat.Prime 3797 := by norm_num
private theorem certP10627 : Nat.Prime 10627 := by norm_num
private theorem certP807578483051621 : Nat.Prime 807578483051621 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 7, 59, 2423, 3797, 10627]
  · decide
  · simp [certP2, certP5, certP7, certP59, certP2423, certP3797, certP10627]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2122316253459659989 : Nat.Prime 2122316253459659989 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 73, 807578483051621]
  · decide
  · simp [certP2, certP3, certP73, certP807578483051621]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18515086995182073744037 : Nat.Prime 18515086995182073744037 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 727, 2122316253459659989]
  · decide
  · simp [certP2, certP3, certP727, certP2122316253459659989]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1088 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1088*q^2) := by
  apply repeatCertificate 1088 2 544 241127 512 9126805504 6 [(3389,1), (18515086995182073744037,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP3389, certP18515086995182073744037]
  · decide +kernel
theorem range1025_1088 (s : ℕ) (lo : 1025 ≤ s) (hi : s ≤ 1088) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row1025
  · exact row1026
  · exact row1027
  · exact row1028
  · exact row1029
  · exact row1030
  · exact row1031
  · exact row1032
  · exact row1033
  · exact row1034
  · exact row1035
  · exact row1036
  · exact row1037
  · exact row1038
  · exact row1039
  · exact row1040
  · exact row1041
  · exact row1042
  · exact row1043
  · exact row1044
  · exact row1045
  · exact row1046
  · exact row1047
  · exact row1048
  · exact row1049
  · exact row1050
  · exact row1051
  · exact row1052
  · exact row1053
  · exact row1054
  · exact row1055
  · exact row1056
  · exact row1057
  · exact row1058
  · exact row1059
  · exact row1060
  · exact row1061
  · exact row1062
  · exact row1063
  · exact row1064
  · exact row1065
  · exact row1066
  · exact row1067
  · exact row1068
  · exact row1069
  · exact row1070
  · exact row1071
  · exact row1072
  · exact row1073
  · exact row1074
  · exact row1075
  · exact row1076
  · exact row1077
  · exact row1078
  · exact row1079
  · exact row1080
  · exact row1081
  · exact row1082
  · exact row1083
  · exact row1084
  · exact row1085
  · exact row1086
  · exact row1087
  · exact row1088
end TotientCounterexample.RepeatedRange_1025_1088
#print axioms TotientCounterexample.RepeatedRange_1025_1088.range1025_1088
