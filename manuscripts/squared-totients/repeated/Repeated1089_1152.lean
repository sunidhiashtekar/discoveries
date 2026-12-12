import Repeated
namespace TotientCounterexample.RepeatedRange_1089_1152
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
private theorem certP797 : Nat.Prime 797 := by norm_num
private theorem certP3761 : Nat.Prime 3761 := by norm_num
private theorem certP6481 : Nat.Prime 6481 := by norm_num
private theorem certP359663 : Nat.Prime 359663 := by norm_num
private theorem certP126653 : Nat.Prime 126653 := by norm_num
private theorem certP431807 : Nat.Prime 431807 := by norm_num
private theorem certP1917813044796927550206773 : Nat.Prime 1917813044796927550206773 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3761, 6481, 359663, 126653, 431807]
  · decide
  · simp [certP2, certP3761, certP6481, certP359663, certP126653, certP431807]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1089 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1089*q^2) := by
  apply repeatCertificate 1089 1 1089 482254 660 1291467969 3 [(2,4), (797,1), (1917813044796927550206773,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP797, certP1917813044796927550206773]
  · decide +kernel
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP643661 : Nat.Prime 643661 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP7369 : Nat.Prime 7369 := by norm_num
private theorem certP3448693 : Nat.Prime 3448693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 13, 7369]
  · decide
  · simp [certP2, certP3, certP13, certP7369]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP6067 : Nat.Prime 6067 := by norm_num
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP87587 : Nat.Prime 87587 := by norm_num
private theorem certP15765661 : Nat.Prime 15765661 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 87587]
  · decide
  · simp [certP2, certP3, certP5, certP87587]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3972946573 : Nat.Prime 3972946573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 7, 15765661]
  · decide
  · simp [certP2, certP3, certP7, certP15765661]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15891786293 : Nat.Prime 15891786293 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3972946573]
  · decide
  · simp [certP2, certP3972946573]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8870223004446053 : Nat.Prime 8870223004446053 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 6067, 15891786293]
  · decide
  · simp [certP2, certP23, certP6067, certP15891786293]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1090 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1090*q^2) := by
  apply repeatCertificate 1090 2 545 241127 432 545 1 [(2,4), (13,1), (193,1), (643661,1), (3448693,1), (8870223004446053,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP193, certP643661, certP3448693, certP8870223004446053]
  · decide +kernel
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP281 : Nat.Prime 281 := by norm_num
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP3947 : Nat.Prime 3947 := by norm_num
private theorem certP1373557 : Nat.Prime 1373557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 29, 3947]
  · decide
  · simp [certP2, certP3, certP29, certP3947]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP859 : Nat.Prime 859 := by norm_num
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP1669 : Nat.Prime 1669 := by norm_num
private theorem certP1018091 : Nat.Prime 1018091 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 61, 1669]
  · decide
  · simp [certP2, certP5, certP61, certP1669]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP86171 : Nat.Prime 86171 := by norm_num
private theorem certP131594879341501 : Nat.Prime 131594879341501 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 5, 1018091, 86171]
  · decide
  · simp [certP2, certP3, certP5, certP1018091, certP86171]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP340250404076591570591 : Nat.Prime 340250404076591570591 := by
  apply prime_of_lucas_residues _ 14 [2, 5, 7, 43, 859, 131594879341501]
  · decide
  · simp [certP2, certP5, certP7, certP43, certP859, certP131594879341501]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP265395315179741425060981 : Nat.Prime 265395315179741425060981 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 13, 340250404076591570591]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP340250404076591570591]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1091 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1091*q^2) := by
  apply repeatCertificate 1091 1 1091 482254 1090 1091 1 [(2,4), (73,1), (281,1), (1373557,1), (265395315179741425060981,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP281, certP1373557, certP265395315179741425060981]
  · decide +kernel
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP5737 : Nat.Prime 5737 := by norm_num
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP3163 : Nat.Prime 3163 := by norm_num
private theorem certP37861111 : Nat.Prime 37861111 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5, 7, 19, 3163]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP19, certP3163]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP163 : Nat.Prime 163 := by norm_num
private theorem certP5519 : Nat.Prime 5519 := by norm_num
private theorem certP23909 : Nat.Prime 23909 := by norm_num
private theorem certP5542058383 : Nat.Prime 5542058383 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 7, 5519, 23909]
  · decide
  · simp [certP2, certP3, certP7, certP5519, certP23909]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP57814753051457 : Nat.Prime 57814753051457 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 163, 5542058383]
  · decide
  · simp [certP2, certP163, certP5542058383]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP150694750805493217880721589 : Nat.Prime 150694750805493217880721589 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5737, 37861111, 57814753051457]
  · decide
  · simp [certP2, certP3, certP5737, certP37861111, certP57814753051457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1092 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1092*q^2) := by
  apply repeatCertificate 1092 2 546 241127 288 11321856 9 [(157,1), (150694750805493217880721589,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP157, certP150694750805493217880721589]
  · decide +kernel
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP1066721 : Nat.Prime 1066721 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 5, 59, 113]
  · decide
  · simp [certP2, certP5, certP59, certP113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP6971 : Nat.Prime 6971 := by norm_num
private theorem certP12213193 : Nat.Prime 12213193 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 73, 6971]
  · decide
  · simp [certP2, certP3, certP73, certP6971]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP73279159 : Nat.Prime 73279159 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 12213193]
  · decide
  · simp [certP2, certP3, certP12213193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP879349909 : Nat.Prime 879349909 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 73279159]
  · decide
  · simp [certP2, certP3, certP73279159]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP446709753773 : Nat.Prime 446709753773 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 127, 879349909]
  · decide
  · simp [certP2, certP127, certP879349909]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27427 : Nat.Prime 27427 := by norm_num
private theorem certP2801 : Nat.Prime 2801 := by norm_num
private theorem certP59297171 : Nat.Prime 59297171 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 29, 73, 2801]
  · decide
  · simp [certP2, certP5, certP29, certP73, certP2801]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP355783027 : Nat.Prime 355783027 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 59297171]
  · decide
  · simp [certP2, certP3, certP59297171]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15808058952076981 : Nat.Prime 15808058952076981 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 3, 3, 3, 5, 27427, 355783027]
  · decide
  · simp [certP2, certP3, certP5, certP27427, certP355783027]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1093 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1093*q^2) := by
  apply repeatCertificate 1093 1 1093 482254 1092 1093 1 [(2,4), (1066721,1), (446709753773,1), (15808058952076981,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1066721, certP446709753773, certP15808058952076981]
  · decide +kernel
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP223 : Nat.Prime 223 := by norm_num
private theorem certP34003933 : Nat.Prime 34003933 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 97, 131, 223]
  · decide
  · simp [certP2, certP3, certP97, certP131, certP223]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP70184117713 : Nat.Prime 70184117713 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 43, 34003933]
  · decide
  · simp [certP2, certP3, certP43, certP34003933]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3571 : Nat.Prime 3571 := by norm_num
private theorem certP27647 : Nat.Prime 27647 := by norm_num
private theorem certP64251421089853 : Nat.Prime 64251421089853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 193, 281, 3571, 27647]
  · decide
  · simp [certP2, certP3, certP193, certP281, certP3571, certP27647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP45094293009977737018661891 : Nat.Prime 45094293009977737018661891 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 70184117713, 64251421089853]
  · decide
  · simp [certP2, certP5, certP70184117713, certP64251421089853]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP901885860199554740373237821 : Nat.Prime 901885860199554740373237821 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 45094293009977737018661891]
  · decide
  · simp [certP2, certP5, certP45094293009977737018661891]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1094 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1094*q^2) := by
  apply repeatCertificate 1094 2 547 241127 546 547 1 [(2,4), (5,1), (73,1), (229,1), (901885860199554740373237821,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP73, certP229, certP901885860199554740373237821]
  · decide +kernel
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP95317 : Nat.Prime 95317 := by norm_num
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP1019 : Nat.Prime 1019 := by norm_num
private theorem certP161124281 : Nat.Prime 161124281 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 59, 67, 1019]
  · decide
  · simp [certP2, certP5, certP59, certP67, certP1019]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4801 : Nat.Prime 4801 := by norm_num
private theorem certP6007 : Nat.Prime 6007 := by norm_num
private theorem certP30275281 : Nat.Prime 30275281 := by
  apply prime_of_lucas_residues _ 37 [2, 2, 2, 2, 3, 3, 5, 7, 6007]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP6007]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP847707869 : Nat.Prime 847707869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 30275281]
  · decide
  · simp [certP2, certP7, certP30275281]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP911645387311457 : Nat.Prime 911645387311457 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 7, 4801, 847707869]
  · decide
  · simp [certP2, certP7, certP4801, certP847707869]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1095 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1095*q^2) := by
  apply repeatCertificate 1095 1 1095 482254 576 88695 5 [(2,4), (29,1), (41,1), (95317,1), (161124281,1), (911645387311457,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP41, certP95317, certP161124281, certP911645387311457]
  · decide +kernel
private theorem certP1433 : Nat.Prime 1433 := by norm_num
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP179 : Nat.Prime 179 := by norm_num
private theorem certP28549 : Nat.Prime 28549 := by norm_num
private theorem certP40882169 : Nat.Prime 40882169 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 179, 28549]
  · decide
  · simp [certP2, certP179, certP28549]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP470472000853 : Nat.Prime 470472000853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 137, 40882169]
  · decide
  · simp [certP2, certP3, certP7, certP137, certP40882169]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP271 : Nat.Prime 271 := by norm_num
private theorem certP13463 : Nat.Prime 13463 := by norm_num
private theorem certP40849 : Nat.Prime 40849 := by norm_num
private theorem certP1192291788617 : Nat.Prime 1192291788617 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 271, 13463, 40849]
  · decide
  · simp [certP2, certP271, certP13463, certP40849]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1096 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1096*q^2) := by
  apply repeatCertificate 1096 2 548 241127 544 2244608 7 [(5,1), (73,1), (1433,1), (470472000853,1), (1192291788617,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP73, certP1433, certP470472000853, certP1192291788617]
  · decide +kernel
private theorem certP641 : Nat.Prime 641 := by norm_num
private theorem certP3430633 : Nat.Prime 3430633 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 223, 641]
  · decide
  · simp [certP2, certP3, certP223, certP641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP419 : Nat.Prime 419 := by norm_num
private theorem certP457 : Nat.Prime 457 := by norm_num
private theorem certP1459 : Nat.Prime 1459 := by norm_num
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP311 : Nat.Prime 311 := by norm_num
private theorem certP1606814467 : Nat.Prime 1606814467 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 17, 37, 37, 37, 311]
  · decide
  · simp [certP2, certP3, certP17, certP37, certP311]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11204586383050307495041 : Nat.Prime 11204586383050307495041 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 2, 2, 2, 2, 3, 5, 13, 419, 457, 1459, 1606814467]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP419, certP457, certP1459, certP1606814467]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2228099229787851947233873097 : Nat.Prime 2228099229787851947233873097 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 53, 67, 11204586383050307495041]
  · decide
  · simp [certP2, certP7, certP53, certP67, certP11204586383050307495041]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1097 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1097*q^2) := by
  apply repeatCertificate 1097 1 1097 482254 1096 1097 1 [(2,4), (3430633,1), (2228099229787851947233873097,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP3430633, certP2228099229787851947233873097]
  · decide +kernel
private theorem certP12697 : Nat.Prime 12697 := by norm_num
private theorem certP7607 : Nat.Prime 7607 := by norm_num
private theorem certP97126177 : Nat.Prime 97126177 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 3, 7, 19, 7607]
  · decide
  · simp [certP2, certP3, certP7, certP19, certP7607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP331 : Nat.Prime 331 := by norm_num
private theorem certP2262457 : Nat.Prime 2262457 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 7, 67, 67]
  · decide
  · simp [certP2, certP3, certP7, certP67]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP242634938509 : Nat.Prime 242634938509 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 331, 2262457]
  · decide
  · simp [certP2, certP3, certP331, certP2262457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1098 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1098*q^2) := by
  apply repeatCertificate 1098 2 549 241127 360 3601989 5 [(2,4), (13,1), (29,1), (53,1), (12697,1), (97126177,1), (242634938509,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP29, certP53, certP12697, certP97126177, certP242634938509]
  · decide +kernel
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP1093 : Nat.Prime 1093 := by norm_num
private theorem certP65011 : Nat.Prime 65011 := by norm_num
private theorem certP30425149 : Nat.Prime 30425149 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 13, 65011]
  · decide
  · simp [certP2, certP3, certP13, certP65011]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP121700597 : Nat.Prime 121700597 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 30425149]
  · decide
  · simp [certP2, certP30425149]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP38309400726049 : Nat.Prime 38309400726049 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 3, 1093, 121700597]
  · decide
  · simp [certP2, certP3, certP1093, certP121700597]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP347 : Nat.Prime 347 := by norm_num
private theorem certP65323 : Nat.Prime 65323 := by norm_num
private theorem certP67021399 : Nat.Prime 67021399 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 19, 65323]
  · decide
  · simp [certP2, certP3, certP19, certP65323]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23993660843 : Nat.Prime 23993660843 := by
  apply prime_of_lucas_residues _ 2 [2, 179, 67021399]
  · decide
  · simp [certP2, certP179, certP67021399]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP275650596746945269 : Nat.Prime 275650596746945269 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 31, 89, 347, 23993660843]
  · decide
  · simp [certP2, certP3, certP31, certP89, certP347, certP23993660843]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1099 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1099*q^2) := by
  apply repeatCertificate 1099 1 1099 482254 936 1099 1 [(2,4), (5,1), (89,1), (38309400726049,1), (275650596746945269,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP89, certP38309400726049, certP275650596746945269]
  · decide +kernel
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP1531 : Nat.Prime 1531 := by norm_num
private theorem certP4108456873 : Nat.Prime 4108456873 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 13, 47, 61, 1531]
  · decide
  · simp [certP2, certP3, certP13, certP47, certP61, certP1531]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2521 : Nat.Prime 2521 := by norm_num
private theorem certP20347 : Nat.Prime 20347 := by norm_num
private theorem certP1744022759 : Nat.Prime 1744022759 := by
  apply prime_of_lucas_residues _ 13 [2, 17, 2521, 20347]
  · decide
  · simp [certP2, certP17, certP2521, certP20347]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2553249319177 : Nat.Prime 2553249319177 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 61, 1744022759]
  · decide
  · simp [certP2, certP3, certP61, certP1744022759]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1100 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1100*q^2) := by
  apply repeatCertificate 1100 2 550 241127 400 55000000000 9 [(13,1), (53,1), (4108456873,1), (2553249319177,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP53, certP4108456873, certP2553249319177]
  · decide +kernel
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP34031 : Nat.Prime 34031 := by norm_num
private theorem certP4355969 : Nat.Prime 4355969 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 34031]
  · decide
  · simp [certP2, certP34031]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP93937 : Nat.Prime 93937 := by norm_num
private theorem certP36447557 : Nat.Prime 36447557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 97, 93937]
  · decide
  · simp [certP2, certP97, certP93937]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8513 : Nat.Prime 8513 := by norm_num
private theorem certP1191821 : Nat.Prime 1191821 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 8513]
  · decide
  · simp [certP2, certP5, certP7, certP8513]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14301853 : Nat.Prime 14301853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1191821]
  · decide
  · simp [certP2, certP3, certP1191821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP600677827 : Nat.Prime 600677827 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 14301853]
  · decide
  · simp [certP2, certP3, certP7, certP14301853]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3659013118987719268503136289 : Nat.Prime 3659013118987719268503136289 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 11, 109, 4355969, 36447557, 600677827]
  · decide
  · simp [certP2, certP11, certP109, certP4355969, certP36447557, certP600677827]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1101 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1101*q^2) := by
  apply repeatCertificate 1101 1 1101 482254 732 89181 5 [(2,4), (29,1), (277,1), (3659013118987719268503136289,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP277, certP3659013118987719268503136289]
  · decide +kernel
private theorem certP1753 : Nat.Prime 1753 := by norm_num
private theorem certP2437 : Nat.Prime 2437 := by norm_num
private theorem certP1381 : Nat.Prime 1381 := by norm_num
private theorem certP139 : Nat.Prime 139 := by norm_num
private theorem certP4241 : Nat.Prime 4241 := by norm_num
private theorem certP433 : Nat.Prime 433 := by norm_num
private theorem certP1109 : Nat.Prime 1109 := by norm_num
private theorem certP1267720081 : Nat.Prime 1267720081 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 3, 5, 11, 433, 1109]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP433, certP1109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP96775215543379 : Nat.Prime 96775215543379 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 4241, 1267720081]
  · decide
  · simp [certP2, certP3, certP4241, certP1267720081]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP887815827394958947 : Nat.Prime 887815827394958947 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 11, 139, 96775215543379]
  · decide
  · simp [certP2, certP3, certP11, certP139, certP96775215543379]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15374963666710776354819781 : Nat.Prime 15374963666710776354819781 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 11, 19, 1381, 887815827394958947]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP19, certP1381, certP887815827394958947]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1102 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1102*q^2) := by
  apply repeatCertificate 1102 2 551 241127 504 551 1 [(2,4), (1753,1), (2437,1), (15374963666710776354819781,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1753, certP2437, certP15374963666710776354819781]
  · decide +kernel
private theorem certP106921 : Nat.Prime 106921 := by norm_num
private theorem certP5132209 : Nat.Prime 5132209 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 106921]
  · decide
  · simp [certP2, certP3, certP106921]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP2467 : Nat.Prime 2467 := by norm_num
private theorem certP18916957 : Nat.Prime 18916957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 71, 2467]
  · decide
  · simp [certP2, certP3, certP71, certP2467]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP911 : Nat.Prime 911 := by norm_num
private theorem certP33349889 : Nat.Prime 33349889 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 11, 13, 911]
  · decide
  · simp [certP2, certP11, certP13, certP911]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP364123351367168641 : Nat.Prime 364123351367168641 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 2, 3, 5, 13, 61, 71, 101, 33349889]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP61, certP71, certP101, certP33349889]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1103 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1103*q^2) := by
  apply repeatCertificate 1103 1 1103 482254 1102 1103 1 [(2,4), (13,1), (17,1), (5132209,1), (18916957,1), (364123351367168641,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP17, certP5132209, certP18916957, certP364123351367168641]
  · decide +kernel
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP461 : Nat.Prime 461 := by norm_num
private theorem certP6207517 : Nat.Prime 6207517 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 7, 7, 17, 23]
  · decide
  · simp [certP2, certP3, certP7, certP17, certP23]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP605789 : Nat.Prime 605789 := by norm_num
private theorem certP827 : Nat.Prime 827 := by norm_num
private theorem certP72227 : Nat.Prime 72227 := by norm_num
private theorem certP238926917 : Nat.Prime 238926917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 827, 72227]
  · decide
  · simp [certP2, certP827, certP72227]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1104 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1104*q^2) := by
  apply repeatCertificate 1104 2 552 241127 352 36175872 7 [(5,1), (17,1), (269,1), (461,1), (6207517,1), (605789,1), (238926917,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP17, certP269, certP461, certP6207517, certP605789, certP238926917]
  · decide +kernel
private theorem certP94253 : Nat.Prime 94253 := by norm_num
private theorem certP92317 : Nat.Prime 92317 := by norm_num
private theorem certP293 : Nat.Prime 293 := by norm_num
private theorem certP41737 : Nat.Prime 41737 := by norm_num
private theorem certP41737001 : Nat.Prime 41737001 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 5, 5, 41737]
  · decide
  · simp [certP2, certP5, certP41737]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP83474003 : Nat.Prime 83474003 := by
  apply prime_of_lucas_residues _ 2 [2, 41737001]
  · decide
  · simp [certP2, certP41737001]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP97831531517 : Nat.Prime 97831531517 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 293, 83474003]
  · decide
  · simp [certP2, certP293, certP83474003]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11261273 : Nat.Prime 11261273 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 73, 1753]
  · decide
  · simp [certP2, certP11, certP73, certP1753]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP79617200111 : Nat.Prime 79617200111 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 7, 101, 11261273]
  · decide
  · simp [certP2, certP5, certP7, certP101, certP11261273]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP311562904878183695935481 : Nat.Prime 311562904878183695935481 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 97831531517, 79617200111]
  · decide
  · simp [certP2, certP5, certP97831531517, certP79617200111]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1105 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1105*q^2) := by
  apply repeatCertificate 1105 1 1105 482254 768 1105 1 [(2,4), (94253,1), (92317,1), (311562904878183695935481,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP94253, certP92317, certP311562904878183695935481]
  · decide +kernel
private theorem certP9029 : Nat.Prime 9029 := by norm_num
private theorem certP32089 : Nat.Prime 32089 := by norm_num
private theorem certP2823833 : Nat.Prime 2823833 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 32089]
  · decide
  · simp [certP2, certP11, certP32089]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3547 : Nat.Prime 3547 := by norm_num
private theorem certP1663 : Nat.Prime 1663 := by norm_num
private theorem certP61507 : Nat.Prime 61507 := by norm_num
private theorem certP76510033469 : Nat.Prime 76510033469 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 17, 1663, 61507]
  · decide
  · simp [certP2, certP11, certP17, certP1663, certP61507]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP721873695980684381 : Nat.Prime 721873695980684381 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 5, 7, 19, 3547, 76510033469]
  · decide
  · simp [certP2, certP5, certP7, certP19, certP3547, certP76510033469]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1106 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1106*q^2) := by
  apply repeatCertificate 1106 2 553 241127 468 553 1 [(2,4), (29,1), (109,1), (9029,1), (2823833,1), (721873695980684381,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP109, certP9029, certP2823833, certP721873695980684381]
  · decide +kernel
private theorem certP12049 : Nat.Prime 12049 := by norm_num
private theorem certP106433 : Nat.Prime 106433 := by norm_num
private theorem certP3533 : Nat.Prime 3533 := by norm_num
private theorem certP9482573 : Nat.Prime 9482573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 61, 3533]
  · decide
  · simp [certP2, certP11, certP61, certP3533]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP379 : Nat.Prime 379 := by norm_num
private theorem certP212131 : Nat.Prime 212131 := by norm_num
private theorem certP16240325099 : Nat.Prime 16240325099 := by
  apply prime_of_lucas_residues _ 2 [2, 101, 379, 212131]
  · decide
  · simp [certP2, certP101, certP379, certP212131]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP779535604753 : Nat.Prime 779535604753 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 16240325099]
  · decide
  · simp [certP2, certP3, certP16240325099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1107 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1107*q^2) := by
  apply repeatCertificate 1107 1 1107 482254 720 7263027 4 [(2,4), (37,1), (12049,1), (106433,1), (9482573,1), (779535604753,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP12049, certP106433, certP9482573, certP779535604753]
  · decide +kernel
private theorem certP95801 : Nat.Prime 95801 := by norm_num
private theorem certP1327 : Nat.Prime 1327 := by norm_num
private theorem certP21150002017 : Nat.Prime 21150002017 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 3, 3, 3, 11, 13, 43, 1327]
  · decide
  · simp [certP2, certP3, certP11, certP13, certP43, certP1327]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP191 : Nat.Prime 191 := by norm_num
private theorem certP4937 : Nat.Prime 4937 := by norm_num
private theorem certP3406531 : Nat.Prime 3406531 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 23, 4937]
  · decide
  · simp [certP2, certP3, certP5, certP23, certP4937]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP866662364773 : Nat.Prime 866662364773 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 37, 191, 3406531]
  · decide
  · simp [certP2, certP3, certP37, certP191, certP3406531]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1108 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1108*q^2) := by
  apply repeatCertificate 1108 2 554 241127 552 141824 9 [(29,1), (97,1), (95801,1), (21150002017,1), (866662364773,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP29, certP97, certP95801, certP21150002017, certP866662364773]
  · decide +kernel
private theorem certP1733 : Nat.Prime 1733 := by norm_num
private theorem certP7193 : Nat.Prime 7193 := by norm_num
private theorem certP409 : Nat.Prime 409 := by norm_num
private theorem certP141971 : Nat.Prime 141971 := by norm_num
private theorem certP4645291121 : Nat.Prime 4645291121 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 409, 141971]
  · decide
  · simp [certP2, certP5, certP409, certP141971]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP22063 : Nat.Prime 22063 := by norm_num
private theorem certP1777 : Nat.Prime 1777 := by norm_num
private theorem certP2878741 : Nat.Prime 2878741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 5, 1777]
  · decide
  · simp [certP2, certP3, certP5, certP1777]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17272447 : Nat.Prime 17272447 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 2878741]
  · decide
  · simp [certP2, certP3, certP2878741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP120421911418877 : Nat.Prime 120421911418877 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 79, 22063, 17272447]
  · decide
  · simp [certP2, certP79, certP22063, certP17272447]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1109 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1109*q^2) := by
  apply repeatCertificate 1109 1 1109 482254 1108 1109 1 [(2,4), (5,1), (229,1), (1733,1), (7193,1), (4645291121,1), (120421911418877,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP229, certP1733, certP7193, certP4645291121, certP120421911418877]
  · decide +kernel
private theorem certP1033 : Nat.Prime 1033 := by norm_num
private theorem certP5897 : Nat.Prime 5897 := by norm_num
private theorem certP129209 : Nat.Prime 129209 := by norm_num
private theorem certP70201 : Nat.Prime 70201 := by norm_num
private theorem certP1965629 : Nat.Prime 1965629 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 70201]
  · decide
  · simp [certP2, certP7, certP70201]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19471 : Nat.Prime 19471 := by norm_num
private theorem certP232250089 : Nat.Prime 232250089 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 7, 71, 19471]
  · decide
  · simp [certP2, certP3, certP7, certP71, certP19471]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1110 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1110*q^2) := by
  apply repeatCertificate 1110 2 555 241127 288 44955 5 [(2,4), (1033,1), (1109,1), (5897,1), (129209,1), (1965629,1), (232250089,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1033, certP1109, certP5897, certP129209, certP1965629, certP232250089]
  · decide +kernel
private theorem certP78367 : Nat.Prime 78367 := by norm_num
private theorem certP37553152933 : Nat.Prime 37553152933 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 3, 3, 3, 17, 29, 78367]
  · decide
  · simp [certP2, certP3, certP17, certP29, certP78367]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP72221 : Nat.Prime 72221 := by norm_num
private theorem certP1922234137 : Nat.Prime 1922234137 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 1109, 72221]
  · decide
  · simp [certP2, certP3, certP1109, certP72221]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13712609 : Nat.Prime 13712609 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 7, 13, 17, 277]
  · decide
  · simp [certP2, certP7, certP13, certP17, certP277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27425219 : Nat.Prime 27425219 := by
  apply prime_of_lucas_residues _ 2 [2, 13712609]
  · decide
  · simp [certP2, certP13712609]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3784680223 : Nat.Prime 3784680223 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 23, 27425219]
  · decide
  · simp [certP2, certP3, certP23, certP27425219]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP87300498267352470613 : Nat.Prime 87300498267352470613 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1922234137, 3784680223]
  · decide
  · simp [certP2, certP3, certP1922234137, certP3784680223]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1111 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1111*q^2) := by
  apply repeatCertificate 1111 1 1111 482254 1000 1111 1 [(2,4), (29,1), (61,1), (37553152933,1), (87300498267352470613,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP61, certP37553152933, certP87300498267352470613]
  · decide +kernel
private theorem certP631 : Nat.Prime 631 := by norm_num
private theorem certP787 : Nat.Prime 787 := by norm_num
private theorem certP2979583 : Nat.Prime 2979583 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 631, 787]
  · decide
  · simp [certP2, certP3, certP631, certP787]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1287179857 : Nat.Prime 1287179857 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 3, 3, 2979583]
  · decide
  · simp [certP2, certP3, certP2979583]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP2917 : Nat.Prime 2917 := by norm_num
private theorem certP158867 : Nat.Prime 158867 := by norm_num
private theorem certP10597064369 : Nat.Prime 10597064369 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 11, 379, 158867]
  · decide
  · simp [certP2, certP11, certP379, certP158867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP60398247073908404701 : Nat.Prime 60398247073908404701 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 5, 13, 167, 2917, 10597064369]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP167, certP2917, certP10597064369]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1112 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1112*q^2) := by
  apply repeatCertificate 1112 2 556 241127 552 9109504 8 [(1287179857,1), (60398247073908404701,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP1287179857, certP60398247073908404701]
  · decide +kernel
private theorem certP1949 : Nat.Prime 1949 := by norm_num
private theorem certP2833 : Nat.Prime 2833 := by norm_num
private theorem certP333097 : Nat.Prime 333097 := by norm_num
private theorem certP3209 : Nat.Prime 3209 := by norm_num
private theorem certP147639673 : Nat.Prime 147639673 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 3, 71, 3209]
  · decide
  · simp [certP2, certP3, certP71, certP3209]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29009 : Nat.Prime 29009 := by norm_num
private theorem certP2668829 : Nat.Prime 2668829 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 23, 29009]
  · decide
  · simp [certP2, certP23, certP29009]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5337659 : Nat.Prime 5337659 := by
  apply prime_of_lucas_residues _ 2 [2, 2668829]
  · decide
  · simp [certP2, certP2668829]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4419581653 : Nat.Prime 4419581653 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 23, 5337659]
  · decide
  · simp [certP2, certP3, certP23, certP5337659]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1113 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1113*q^2) := by
  apply repeatCertificate 1113 1 1113 482254 624 90153 5 [(2,4), (17,1), (1949,1), (2833,1), (333097,1), (147639673,1), (4419581653,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP1949, certP2833, certP333097, certP147639673, certP4419581653]
  · decide +kernel
private theorem certP84911581 : Nat.Prime 84911581 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 13, 131, 277]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP131, certP277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4663 : Nat.Prime 4663 := by norm_num
private theorem certP1283 : Nat.Prime 1283 := by norm_num
private theorem certP105389 : Nat.Prime 105389 := by norm_num
private theorem certP120647 : Nat.Prime 120647 := by norm_num
private theorem certP32626347908579 : Nat.Prime 32626347908579 := by
  apply prime_of_lucas_residues _ 2 [2, 1283, 105389, 120647]
  · decide
  · simp [certP2, certP1283, certP105389, certP120647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP429025382039524933141 : Nat.Prime 429025382039524933141 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 47, 4663, 32626347908579]
  · decide
  · simp [certP2, certP3, certP5, certP47, certP4663, certP32626347908579]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1114 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1114*q^2) := by
  apply repeatCertificate 1114 2 557 241127 556 557 1 [(2,4), (5,2), (89,1), (84911581,1), (429025382039524933141,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP89, certP84911581, certP429025382039524933141]
  · decide +kernel
private theorem certP8641 : Nat.Prime 8641 := by norm_num
private theorem certP49801 : Nat.Prime 49801 := by norm_num
private theorem certP1873 : Nat.Prime 1873 := by norm_num
private theorem certP56951 : Nat.Prime 56951 := by norm_num
private theorem certP2131 : Nat.Prime 2131 := by norm_num
private theorem certP5471 : Nat.Prime 5471 := by norm_num
private theorem certP582935051 : Nat.Prime 582935051 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 5, 2131, 5471]
  · decide
  · simp [certP2, certP5, certP2131, certP5471]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP32294601825401 : Nat.Prime 32294601825401 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 277, 582935051]
  · decide
  · simp [certP2, certP5, certP277, certP582935051]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9507758631315341480247481 : Nat.Prime 9507758631315341480247481 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 5, 23, 1873, 56951, 32294601825401]
  · decide
  · simp [certP2, certP3, certP5, certP23, certP1873, certP56951, certP32294601825401]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1115 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1115*q^2) := by
  apply repeatCertificate 1115 1 1115 482254 888 1115 1 [(2,4), (8641,1), (49801,1), (9507758631315341480247481,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP8641, certP49801, certP9507758631315341480247481]
  · decide +kernel
private theorem certP199 : Nat.Prime 199 := by norm_num
private theorem certP16799581 : Nat.Prime 16799581 := by
  apply prime_of_lucas_residues _ 31 [2, 2, 3, 3, 5, 7, 67, 199]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP67, certP199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3491 : Nat.Prime 3491 := by norm_num
private theorem certP4363 : Nat.Prime 4363 := by norm_num
private theorem certP12893 : Nat.Prime 12893 := by norm_num
private theorem certP26347 : Nat.Prime 26347 := by norm_num
private theorem certP23282667159331243501 : Nat.Prime 23282667159331243501 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 5, 5, 3491, 4363, 12893, 26347]
  · decide
  · simp [certP2, certP3, certP5, certP3491, certP4363, certP12893, certP26347]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1116 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1116*q^2) := by
  apply repeatCertificate 1116 2 558 241127 360 937225728 9 [(16799581,1), (23282667159331243501,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP16799581, certP23282667159331243501]
  · decide +kernel
private theorem certP6359 : Nat.Prime 6359 := by norm_num
private theorem certP8521061 : Nat.Prime 8521061 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 67, 6359]
  · decide
  · simp [certP2, certP5, certP67, certP6359]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP773 : Nat.Prime 773 := by norm_num
private theorem certP251323 : Nat.Prime 251323 := by norm_num
private theorem certP8159452519 : Nat.Prime 8159452519 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 773, 251323]
  · decide
  · simp [certP2, certP3, certP7, certP773, certP251323]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1011772112357 : Nat.Prime 1011772112357 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 31, 8159452519]
  · decide
  · simp [certP2, certP31, certP8159452519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP523 : Nat.Prime 523 := by norm_num
private theorem certP16467179 : Nat.Prime 16467179 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 13, 173, 523]
  · decide
  · simp [certP2, certP7, certP13, certP173, certP523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP953144164995193 : Nat.Prime 953144164995193 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 19, 29, 1459, 16467179]
  · decide
  · simp [certP2, certP3, certP19, certP29, certP1459, certP16467179]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1117 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1117*q^2) := by
  apply repeatCertificate 1117 1 1117 482254 1116 1117 1 [(2,4), (8521061,1), (1011772112357,1), (953144164995193,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP8521061, certP1011772112357, certP953144164995193]
  · decide +kernel
private theorem certP5717 : Nat.Prime 5717 := by norm_num
private theorem certP3295913 : Nat.Prime 3295913 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 167, 2467]
  · decide
  · simp [certP2, certP167, certP2467]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP138428347 : Nat.Prime 138428347 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 3295913]
  · decide
  · simp [certP2, certP3, certP7, certP3295913]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7211 : Nat.Prime 7211 := by norm_num
private theorem certP28961 : Nat.Prime 28961 := by norm_num
private theorem certP119881 : Nat.Prime 119881 := by norm_num
private theorem certP1198811 : Nat.Prime 1198811 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 119881]
  · decide
  · simp [certP2, certP5, certP119881]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16523563127958547 : Nat.Prime 16523563127958547 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 11, 7211, 28961, 1198811]
  · decide
  · simp [certP2, certP3, certP11, certP7211, certP28961, certP1198811]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP470759865301104487205355073909 : Nat.Prime 470759865301104487205355073909 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5717, 138428347, 16523563127958547]
  · decide
  · simp [certP2, certP3, certP5717, certP138428347, certP16523563127958547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP67789420603359046157571130642897 : Nat.Prime 67789420603359046157571130642897 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 3, 3, 470759865301104487205355073909]
  · decide
  · simp [certP2, certP3, certP470759865301104487205355073909]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1118 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1118*q^2) := by
  apply repeatCertificate 1118 2 559 241127 504 559 1 [(2,4), (67789420603359046157571130642897,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP67789420603359046157571130642897]
  · decide +kernel
private theorem certP1213 : Nat.Prime 1213 := by norm_num
private theorem certP152459 : Nat.Prime 152459 := by norm_num
private theorem certP619 : Nat.Prime 619 := by norm_num
private theorem certP2593 : Nat.Prime 2593 := by norm_num
private theorem certP202309 : Nat.Prime 202309 := by norm_num
private theorem certP1298877998813 : Nat.Prime 1298877998813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 619, 2593, 202309]
  · decide
  · simp [certP2, certP619, certP2593, certP202309]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2402051023159108055711 : Nat.Prime 2402051023159108055711 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 1213, 152459, 1298877998813]
  · decide
  · simp [certP2, certP5, certP1213, certP152459, certP1298877998813]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP93968236025984307139414321 : Nat.Prime 93968236025984307139414321 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 5, 163, 2402051023159108055711]
  · decide
  · simp [certP2, certP3, certP5, certP163, certP2402051023159108055711]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3758729441039372285576572841 : Nat.Prime 3758729441039372285576572841 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 93968236025984307139414321]
  · decide
  · simp [certP2, certP5, certP93968236025984307139414321]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1119 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1119*q^2) := by
  apply repeatCertificate 1119 1 1119 482254 744 90639 5 [(2,4), (5,1), (1669,1), (3758729441039372285576572841,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP1669, certP3758729441039372285576572841]
  · decide +kernel
private theorem certP733 : Nat.Prime 733 := by norm_num
private theorem certP1321 : Nat.Prime 1321 := by norm_num
private theorem certP4093 : Nat.Prime 4093 := by norm_num
private theorem certP907 : Nat.Prime 907 := by norm_num
private theorem certP2273 : Nat.Prime 2273 := by norm_num
private theorem certP7321 : Nat.Prime 7321 := by norm_num
private theorem certP3969689564683 : Nat.Prime 3969689564683 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 29, 457, 2273, 7321]
  · decide
  · simp [certP2, certP3, certP29, certP457, certP2273, certP7321]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP172824404888039089 : Nat.Prime 172824404888039089 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 907, 3969689564683]
  · decide
  · simp [certP2, certP3, certP907, certP3969689564683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1120 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1120*q^2) := by
  apply repeatCertificate 1120 2 560 241127 384 587202560 6 [(733,1), (1321,1), (4093,1), (172824404888039089,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP733, certP1321, certP4093, certP172824404888039089]
  · decide +kernel
private theorem certP142601 : Nat.Prime 142601 := by norm_num
private theorem certP10267273 : Nat.Prime 10267273 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 142601]
  · decide
  · simp [certP2, certP3, certP142601]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP164276369 : Nat.Prime 164276369 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 10267273]
  · decide
  · simp [certP2, certP10267273]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15091 : Nat.Prime 15091 := by norm_num
private theorem certP227 : Nat.Prime 227 := by norm_num
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP256471 : Nat.Prime 256471 := by norm_num
private theorem certP5642363 : Nat.Prime 5642363 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 256471]
  · decide
  · simp [certP2, certP11, certP256471]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP116018268007 : Nat.Prime 116018268007 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 23, 149, 5642363]
  · decide
  · simp [certP2, certP3, certP23, certP149, certP5642363]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7426793408200099 : Nat.Prime 7426793408200099 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 47, 227, 116018268007]
  · decide
  · simp [certP2, certP3, certP47, certP227, certP116018268007]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8130119210501133723412861 : Nat.Prime 8130119210501133723412861 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 13, 31, 15091, 7426793408200099]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP31, certP15091, certP7426793408200099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1121 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1121*q^2) := by
  apply repeatCertificate 1121 1 1121 482254 1044 1121 1 [(2,4), (5,1), (164276369,1), (8130119210501133723412861,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP164276369, certP8130119210501133723412861]
  · decide +kernel
private theorem certP27967 : Nat.Prime 27967 := by norm_num
private theorem certP2011778179 : Nat.Prime 2011778179 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 19, 631, 27967]
  · decide
  · simp [certP2, certP3, certP19, certP631, certP27967]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1129 : Nat.Prime 1129 := by norm_num
private theorem certP491 : Nat.Prime 491 := by norm_num
private theorem certP111043 : Nat.Prime 111043 := by norm_num
private theorem certP7057560395173 : Nat.Prime 7057560395173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 23, 67, 491, 111043]
  · decide
  · simp [certP2, certP3, certP7, certP23, certP67, certP491, certP111043]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4254904356404269279 : Nat.Prime 4254904356404269279 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 89, 1129, 7057560395173]
  · decide
  · simp [certP2, certP3, certP89, certP1129, certP7057560395173]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1266868713216029880013974915269 : Nat.Prime 1266868713216029880013974915269 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 37, 2011778179, 4254904356404269279]
  · decide
  · simp [certP2, certP37, certP2011778179, certP4254904356404269279]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1122 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1122*q^2) := by
  apply repeatCertificate 1122 2 561 241127 320 561 1 [(2,4), (29,1), (1266868713216029880013974915269,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP1266868713216029880013974915269]
  · decide +kernel
private theorem certP677 : Nat.Prime 677 := by norm_num
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP251533 : Nat.Prime 251533 := by norm_num
private theorem certP114908323457 : Nat.Prime 114908323457 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 43, 83, 251533]
  · decide
  · simp [certP2, certP43, certP83, certP251533]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP4639 : Nat.Prime 4639 := by norm_num
private theorem certP74400301 : Nat.Prime 74400301 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 3, 5, 5, 13, 6359]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP6359]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP64701886665694297 : Nat.Prime 64701886665694297 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 73, 107, 4639, 74400301]
  · decide
  · simp [certP2, certP3, certP73, certP107, certP4639, certP74400301]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP107922746958378087397 : Nat.Prime 107922746958378087397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 139, 64701886665694297]
  · decide
  · simp [certP2, certP3, certP139, certP64701886665694297]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1123 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1123*q^2) := by
  apply repeatCertificate 1123 1 1123 482254 1122 1123 1 [(2,4), (677,1), (114908323457,1), (107922746958378087397,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP677, certP114908323457, certP107922746958378087397]
  · decide +kernel
private theorem certP56333 : Nat.Prime 56333 := by norm_num
private theorem certP593 : Nat.Prime 593 := by norm_num
private theorem certP1262057 : Nat.Prime 1262057 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 19, 19, 19, 23]
  · decide
  · simp [certP2, certP19, certP23]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1229 : Nat.Prime 1229 := by norm_num
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP37902541727 : Nat.Prime 37902541727 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 17, 47, 67, 103, 491]
  · decide
  · simp [certP2, certP7, certP17, certP47, certP67, certP103, certP491]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP279493342694899 : Nat.Prime 279493342694899 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 1229, 37902541727]
  · decide
  · simp [certP2, certP3, certP1229, certP37902541727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP92872706351837123599903957 : Nat.Prime 92872706351837123599903957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 37, 593, 1262057, 279493342694899]
  · decide
  · simp [certP2, certP3, certP37, certP593, certP1262057, certP279493342694899]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1124 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1124*q^2) := by
  apply repeatCertificate 1124 2 562 241127 560 143872 9 [(56333,1), (92872706351837123599903957,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP56333, certP92872706351837123599903957]
  · decide +kernel
private theorem certP18133 : Nat.Prime 18133 := by norm_num
private theorem certP4206857 : Nat.Prime 4206857 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 29, 18133]
  · decide
  · simp [certP2, certP29, certP18133]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7028533 : Nat.Prime 7028533 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 3, 3, 3, 3, 3, 7, 1033]
  · decide
  · simp [certP2, certP3, certP7, certP1033]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10093 : Nat.Prime 10093 := by norm_num
private theorem certP67141 : Nat.Prime 67141 := by norm_num
private theorem certP27106164521 : Nat.Prime 27106164521 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 10093, 67141]
  · decide
  · simp [certP2, certP5, certP10093, certP67141]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1125 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1125*q^2) := by
  apply repeatCertificate 1125 1 1125 482254 600 35595703125 4 [(2,4), (61,1), (4206857,1), (7028533,1), (27106164521,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP4206857, certP7028533, certP27106164521]
  · decide +kernel
private theorem certP4253 : Nat.Prime 4253 := by norm_num
private theorem certP2297 : Nat.Prime 2297 := by norm_num
private theorem certP30509 : Nat.Prime 30509 := by norm_num
private theorem certP253013 : Nat.Prime 253013 := by norm_num
private theorem certP5647 : Nat.Prime 5647 := by norm_num
private theorem certP16883 : Nat.Prime 16883 := by norm_num
private theorem certP18876983599 : Nat.Prime 18876983599 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 11, 5647, 16883]
  · decide
  · simp [certP2, certP3, certP11, certP5647, certP16883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1530279021063131365305786373 : Nat.Prime 1530279021063131365305786373 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 127, 2297, 30509, 253013, 18876983599]
  · decide
  · simp [certP2, certP3, certP127, certP2297, certP30509, certP253013, certP18876983599]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1126 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1126*q^2) := by
  apply repeatCertificate 1126 2 563 241127 562 563 1 [(2,4), (13,1), (4253,1), (1530279021063131365305786373,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP4253, certP1530279021063131365305786373]
  · decide +kernel
private theorem certP587497 : Nat.Prime 587497 := by norm_num
private theorem certP381757 : Nat.Prime 381757 := by norm_num
private theorem certP3412907581 : Nat.Prime 3412907581 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 149, 381757]
  · decide
  · simp [certP2, certP3, certP5, certP149, certP381757]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7507 : Nat.Prime 7507 := by norm_num
private theorem certP1039 : Nat.Prime 1039 := by norm_num
private theorem certP1439 : Nat.Prime 1439 := by norm_num
private theorem certP53824357 : Nat.Prime 53824357 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 1039, 1439]
  · decide
  · simp [certP2, certP3, certP1039, certP1439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP964893961821613 : Nat.Prime 964893961821613 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 199, 7507, 53824357]
  · decide
  · simp [certP2, certP3, certP199, certP7507, certP53824357]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1127 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1127*q^2) := by
  apply repeatCertificate 1127 1 1127 482254 924 2705927 3 [(2,4), (587497,1), (3412907581,1), (964893961821613,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP587497, certP3412907581, certP964893961821613]
  · decide +kernel
private theorem certP7873 : Nat.Prime 7873 := by norm_num
private theorem certP87374900413 : Nat.Prime 87374900413 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 41, 73, 103, 7873]
  · decide
  · simp [certP2, certP3, certP41, certP73, certP103, certP7873]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP130259 : Nat.Prime 130259 := by norm_num
private theorem certP70339861 : Nat.Prime 70339861 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 5, 130259]
  · decide
  · simp [certP2, certP3, certP5, certP130259]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6909936127937621 : Nat.Prime 6909936127937621 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 89, 229, 241, 70339861]
  · decide
  · simp [certP2, certP5, certP89, certP229, certP241, certP70339861]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1128 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1128*q^2) := by
  apply repeatCertificate 1128 2 564 241127 368 2310144 7 [(281,1), (87374900413,1), (6909936127937621,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP281, certP87374900413, certP6909936127937621]
  · decide +kernel
private theorem certP39733 : Nat.Prime 39733 := by norm_num
private theorem certP9864649 : Nat.Prime 9864649 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 3, 19, 7211]
  · decide
  · simp [certP2, certP3, certP19, certP7211]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP39458597 : Nat.Prime 39458597 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 9864649]
  · decide
  · simp [certP2, certP9864649]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP887660598113 : Nat.Prime 887660598113 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 19, 37, 39458597]
  · decide
  · simp [certP2, certP19, certP37, certP39458597]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP251 : Nat.Prime 251 := by norm_num
private theorem certP887 : Nat.Prime 887 := by norm_num
private theorem certP8839 : Nat.Prime 8839 := by norm_num
private theorem certP1637283184577 : Nat.Prime 1637283184577 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 13, 251, 887, 8839]
  · decide
  · simp [certP2, certP13, certP251, certP887, certP8839]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1129 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1129*q^2) := by
  apply repeatCertificate 1129 1 1129 482254 1128 1129 1 [(2,4), (5,2), (13,1), (457,1), (39733,1), (887660598113,1), (1637283184577,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP457, certP39733, certP887660598113, certP1637283184577]
  · decide +kernel
private theorem certP6047 : Nat.Prime 6047 := by norm_num
private theorem certP1560127 : Nat.Prime 1560127 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 43, 6047]
  · decide
  · simp [certP2, certP3, certP43, certP6047]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4986165893 : Nat.Prime 4986165893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 47, 1560127]
  · decide
  · simp [certP2, certP17, certP47, certP1560127]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP594697 : Nat.Prime 594697 := by norm_num
private theorem certP17509 : Nat.Prime 17509 := by norm_num
private theorem certP8581 : Nat.Prime 8581 := by norm_num
private theorem certP1681877 : Nat.Prime 1681877 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 7, 8581]
  · decide
  · simp [certP2, certP7, certP8581]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP176687906359 : Nat.Prime 176687906359 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 17509, 1681877]
  · decide
  · simp [certP2, certP3, certP17509, certP1681877]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP216035778695443226489 : Nat.Prime 216035778695443226489 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 257, 594697, 176687906359]
  · decide
  · simp [certP2, certP257, certP594697, certP176687906359]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1130 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1130*q^2) := by
  apply repeatCertificate 1130 2 565 241127 448 565 1 [(2,4), (53,1), (4986165893,1), (216035778695443226489,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP4986165893, certP216035778695443226489]
  · decide +kernel
private theorem certP143093 : Nat.Prime 143093 := by norm_num
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP344249 : Nat.Prime 344249 := by norm_num
private theorem certP31670909 : Nat.Prime 31670909 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 344249]
  · decide
  · simp [certP2, certP23, certP344249]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4227752549 : Nat.Prime 4227752549 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 19, 53, 173, 6067]
  · decide
  · simp [certP2, certP19, certP53, certP173, certP6067]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8099683184230739804173 : Nat.Prime 8099683184230739804173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 71, 71, 31670909, 4227752549]
  · decide
  · simp [certP2, certP3, certP71, certP31670909, certP4227752549]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP173624808737170138442252429 : Nat.Prime 173624808737170138442252429 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 233, 8099683184230739804173]
  · decide
  · simp [certP2, certP23, certP233, certP8099683184230739804173]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1131 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1131*q^2) := by
  apply repeatCertificate 1131 1 1131 482254 672 91611 5 [(2,4), (143093,1), (173624808737170138442252429,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP143093, certP173624808737170138442252429]
  · decide +kernel
private theorem certP421409 : Nat.Prime 421409 := by norm_num
private theorem certP373 : Nat.Prime 373 := by norm_num
private theorem certP4657 : Nat.Prime 4657 := by norm_num
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP1244401 : Nat.Prime 1244401 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 5, 5, 17, 61]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP61]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3155800937 : Nat.Prime 3155800937 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 317, 1244401]
  · decide
  · simp [certP2, certP317, certP1244401]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP97664082519088413113 : Nat.Prime 97664082519088413113 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 131, 373, 4657, 3155800937]
  · decide
  · simp [certP2, certP17, certP131, certP373, certP4657, certP3155800937]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP672826843730484177424954075517 : Nat.Prime 672826843730484177424954075517 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 61, 67, 421409, 97664082519088413113]
  · decide
  · simp [certP2, certP61, certP67, certP421409, certP97664082519088413113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1132 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1132*q^2) := by
  apply repeatCertificate 1132 2 566 241127 564 1159168 12 [(672826843730484177424954075517,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP672826843730484177424954075517]
  · decide +kernel
private theorem certP62477 : Nat.Prime 62477 := by norm_num
private theorem certP17993377 : Nat.Prime 17993377 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 3, 62477]
  · decide
  · simp [certP2, certP3, certP62477]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP323377 : Nat.Prime 323377 := by norm_num
private theorem certP2179 : Nat.Prime 2179 := by norm_num
private theorem certP2617 : Nat.Prime 2617 := by norm_num
private theorem certP7978242381757 : Nat.Prime 7978242381757 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 31, 2179, 2617, 3761]
  · decide
  · simp [certP2, certP3, certP31, certP2179, certP2617, certP3761]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2422441342632247455400883 : Nat.Prime 2422441342632247455400883 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 7, 11, 13, 67, 323377, 7978242381757]
  · decide
  · simp [certP2, certP7, certP11, certP13, certP67, certP323377, certP7978242381757]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP348831553339043633577727153 : Nat.Prime 348831553339043633577727153 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 2422441342632247455400883]
  · decide
  · simp [certP2, certP3, certP2422441342632247455400883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1133 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1133*q^2) := by
  apply repeatCertificate 1133 1 1133 482254 1020 1133 1 [(2,4), (17993377,1), (348831553339043633577727153,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17993377, certP348831553339043633577727153]
  · decide +kernel
private theorem certP2551 : Nat.Prime 2551 := by norm_num
private theorem certP23357 : Nat.Prime 23357 := by norm_num
private theorem certP997 : Nat.Prime 997 := by norm_num
private theorem certP60166957 : Nat.Prime 60166957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 47, 107, 997]
  · decide
  · simp [certP2, certP3, certP47, certP107, certP997]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP361001743 : Nat.Prime 361001743 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 60166957]
  · decide
  · simp [certP2, certP3, certP60166957]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2166010459 : Nat.Prime 2166010459 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 361001743]
  · decide
  · simp [certP2, certP3, certP361001743]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3097414381151796313 : Nat.Prime 3097414381151796313 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 2551, 23357, 2166010459]
  · decide
  · simp [certP2, certP3, certP2551, certP23357, certP2166010459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1134 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1134*q^2) := by
  apply repeatCertificate 1134 2 567 241127 324 24407490807 5 [(2,4), (5,2), (41,1), (281,1), (3097414381151796313,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP41, certP281, certP3097414381151796313]
  · decide +kernel
private theorem certP264289 : Nat.Prime 264289 := by norm_num
private theorem certP36901 : Nat.Prime 36901 := by norm_num
private theorem certP3690101 : Nat.Prime 3690101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 36901]
  · decide
  · simp [certP2, certP5, certP36901]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27961 : Nat.Prime 27961 := by norm_num
private theorem certP4019 : Nat.Prime 4019 := by norm_num
private theorem certP22506401 : Nat.Prime 22506401 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 5, 7, 4019]
  · decide
  · simp [certP2, certP5, certP7, certP4019]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3775808870167 : Nat.Prime 3775808870167 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 27961, 22506401]
  · decide
  · simp [certP2, certP3, certP27961, certP22506401]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1532011794217039249 : Nat.Prime 1532011794217039249 := by
  apply prime_of_lucas_residues _ 34 [2, 2, 2, 2, 3, 79, 107, 3775808870167]
  · decide
  · simp [certP2, certP3, certP79, certP107, certP3775808870167]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1135 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1135*q^2) := by
  apply repeatCertificate 1135 1 1135 482254 904 1135 1 [(2,4), (17,1), (173,1), (264289,1), (3690101,1), (1532011794217039249,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP173, certP264289, certP3690101, certP1532011794217039249]
  · decide +kernel
private theorem certP67656233 : Nat.Prime 67656233 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 41, 79, 373]
  · decide
  · simp [certP2, certP7, certP41, certP79, certP373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1423 : Nat.Prime 1423 := by norm_num
private theorem certP210169 : Nat.Prime 210169 := by norm_num
private theorem certP306426403 : Nat.Prime 306426403 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 3, 3, 3, 210169]
  · decide
  · simp [certP2, certP3, certP210169]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13784247315678029 : Nat.Prime 13784247315678029 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 1129, 1423, 306426403]
  · decide
  · simp [certP2, certP7, certP1129, certP1423, certP306426403]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1136 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1136*q^2) := by
  apply repeatCertificate 1136 2 568 241127 560 148897792 7 [(29,1), (193,1), (67656233,1), (13784247315678029,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP29, certP193, certP67656233, certP13784247315678029]
  · decide +kernel
private theorem certP41299 : Nat.Prime 41299 := by norm_num
private theorem certP255227821 : Nat.Prime 255227821 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 103, 41299]
  · decide
  · simp [certP2, certP3, certP5, certP103, certP41299]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3062733853 : Nat.Prime 3062733853 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 255227821]
  · decide
  · simp [certP2, certP3, certP255227821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5879 : Nat.Prime 5879 := by norm_num
private theorem certP2027 : Nat.Prime 2027 := by norm_num
private theorem certP1031 : Nat.Prime 1031 := by norm_num
private theorem certP1793941 : Nat.Prime 1793941 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 29, 1031]
  · decide
  · simp [certP2, certP3, certP5, certP29, certP1031]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP829080596797 : Nat.Prime 829080596797 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 19, 2027, 1793941]
  · decide
  · simp [certP2, certP3, certP19, certP2027, certP1793941]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24872417903911 : Nat.Prime 24872417903911 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 829080596797]
  · decide
  · simp [certP2, certP3, certP5, certP829080596797]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP178979332505081549257 : Nat.Prime 178979332505081549257 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 17, 5879, 24872417903911]
  · decide
  · simp [certP2, certP3, certP17, certP5879, certP24872417903911]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1137 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1137*q^2) := by
  apply repeatCertificate 1137 1 1137 482254 756 92097 5 [(2,4), (61,1), (3062733853,1), (178979332505081549257,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP3062733853, certP178979332505081549257]
  · decide +kernel
private theorem certP211 : Nat.Prime 211 := by norm_num
private theorem certP4133 : Nat.Prime 4133 := by norm_num
private theorem certP69765041 : Nat.Prime 69765041 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 211, 4133]
  · decide
  · simp [certP2, certP5, certP211, certP4133]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP196193 : Nat.Prime 196193 := by norm_num
private theorem certP1193 : Nat.Prime 1193 := by norm_num
private theorem certP13807 : Nat.Prime 13807 := by norm_num
private theorem certP905814530993 : Nat.Prime 905814530993 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 491, 1193, 13807]
  · decide
  · simp [certP2, certP7, certP491, certP1193, certP13807]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP277179246483859 : Nat.Prime 277179246483859 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 17, 905814530993]
  · decide
  · simp [certP2, certP3, certP17, certP905814530993]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4567972744054250898109 : Nat.Prime 4567972744054250898109 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 196193, 277179246483859]
  · decide
  · simp [certP2, certP3, certP7, certP196193, certP277179246483859]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1138 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1138*q^2) := by
  apply repeatCertificate 1138 2 569 241127 568 569 1 [(2,4), (277,1), (69765041,1), (4567972744054250898109,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP277, certP69765041, certP4567972744054250898109]
  · decide +kernel
private theorem certP425857 : Nat.Prime 425857 := by norm_num
private theorem certP4603 : Nat.Prime 4603 := by norm_num
private theorem certP10037 : Nat.Prime 10037 := by norm_num
private theorem certP277201867 : Nat.Prime 277201867 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 4603, 10037]
  · decide
  · simp [certP2, certP3, certP4603, certP10037]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP127512858821 : Nat.Prime 127512858821 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 23, 277201867]
  · decide
  · simp [certP2, certP5, certP23, certP277201867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1530154305853 : Nat.Prime 1530154305853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 127512858821]
  · decide
  · simp [certP2, certP3, certP127512858821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP630423574011437 : Nat.Prime 630423574011437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 103, 1530154305853]
  · decide
  · simp [certP2, certP103, certP1530154305853]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP608989172495048143 : Nat.Prime 608989172495048143 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 23, 630423574011437]
  · decide
  · simp [certP2, certP3, certP7, certP23, certP630423574011437]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP198129219798189920654687890369 : Nat.Prime 198129219798189920654687890369 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 2, 2, 3, 23, 173, 425857, 608989172495048143]
  · decide
  · simp [certP2, certP3, certP23, certP173, certP425857, certP608989172495048143]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1139 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1139*q^2) := by
  apply repeatCertificate 1139 1 1139 482254 1056 1139 1 [(2,4), (5,2), (13,1), (109,1), (198129219798189920654687890369,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP109, certP198129219798189920654687890369]
  · decide +kernel
private theorem certP28753 : Nat.Prime 28753 := by norm_num
private theorem certP443609 : Nat.Prime 443609 := by norm_num
private theorem certP72101 : Nat.Prime 72101 := by norm_num
private theorem certP266629499 : Nat.Prime 266629499 := by
  apply prime_of_lucas_residues _ 2 [2, 43, 43, 72101]
  · decide
  · simp [certP2, certP43, certP72101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5440845289406987 : Nat.Prime 5440845289406987 := by
  apply prime_of_lucas_residues _ 2 [2, 23, 443609, 266629499]
  · decide
  · simp [certP2, certP23, certP443609, certP266629499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP55444825104796112883761 : Nat.Prime 55444825104796112883761 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 5, 17, 59, 127, 5440845289406987]
  · decide
  · simp [certP2, certP5, certP17, certP59, certP127, certP5440845289406987]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1140 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1140*q^2) := by
  apply repeatCertificate 1140 2 570 241127 288 11819520 9 [(17,1), (28753,1), (55444825104796112883761,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP28753, certP55444825104796112883761]
  · decide +kernel
private theorem certP239 : Nat.Prime 239 := by norm_num
private theorem certP89371 : Nat.Prime 89371 := by norm_num
private theorem certP22342751 : Nat.Prime 22342751 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 5, 5, 89371]
  · decide
  · simp [certP2, certP5, certP89371]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9505053130421 : Nat.Prime 9505053130421 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 89, 239, 22342751]
  · decide
  · simp [certP2, certP5, certP89, certP239, certP22342751]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP443089 : Nat.Prime 443089 := by norm_num
private theorem certP5317069 : Nat.Prime 5317069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 443089]
  · decide
  · simp [certP2, certP3, certP443089]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP483251 : Nat.Prime 483251 := by norm_num
private theorem certP67655141 : Nat.Prime 67655141 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 5, 7, 483251]
  · decide
  · simp [certP2, certP5, certP7, certP483251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17266898539282993 : Nat.Prime 17266898539282993 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 5317069, 67655141]
  · decide
  · simp [certP2, certP3, certP5317069, certP67655141]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP574849586169809402957 : Nat.Prime 574849586169809402957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 29, 41, 17266898539282993]
  · decide
  · simp [certP2, certP7, certP29, certP41, certP17266898539282993]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1141 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1141*q^2) := by
  apply repeatCertificate 1141 1 1141 482254 972 1141 1 [(2,4), (9505053130421,1), (574849586169809402957,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP9505053130421, certP574849586169809402957]
  · decide +kernel
private theorem certP673 : Nat.Prime 673 := by norm_num
private theorem certP219223021 : Nat.Prime 219223021 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 5, 61, 89, 673]
  · decide
  · simp [certP2, certP3, certP5, certP61, certP89, certP673]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP449 : Nat.Prime 449 := by norm_num
private theorem certP13469 : Nat.Prime 13469 := by norm_num
private theorem certP38903 : Nat.Prime 38903 := by norm_num
private theorem certP145193 : Nat.Prime 145193 := by norm_num
private theorem certP408371746092292134573121 : Nat.Prime 408371746092292134573121 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 449, 593, 13469, 38903, 145193]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP449, certP593, certP13469, certP38903, certP145193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1142 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1142*q^2) := by
  apply repeatCertificate 1142 2 571 241127 570 571 1 [(2,4), (219223021,1), (408371746092292134573121,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP219223021, certP408371746092292134573121]
  · decide +kernel
private theorem certP10211 : Nat.Prime 10211 := by norm_num
private theorem certP149251 : Nat.Prime 149251 := by norm_num
private theorem certP164592211789 : Nat.Prime 164592211789 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 10211, 149251]
  · decide
  · simp [certP2, certP3, certP10211, certP149251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1184303 : Nat.Prime 1184303 := by
  apply prime_of_lucas_residues _ 10 [2, 7, 29, 2917]
  · decide
  · simp [certP2, certP7, certP29, certP2917]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP67033 : Nat.Prime 67033 := by norm_num
private theorem certP286364977 : Nat.Prime 286364977 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 89, 67033]
  · decide
  · simp [certP2, certP3, certP89, certP67033]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2527292900905143013 : Nat.Prime 2527292900905143013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 23, 1184303, 286364977]
  · decide
  · simp [certP2, certP3, certP23, certP1184303, certP286364977]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1143 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1143*q^2) := by
  apply repeatCertificate 1143 1 1143 482254 756 7499223 5 [(2,4), (164592211789,1), (2527292900905143013,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP164592211789, certP2527292900905143013]
  · decide +kernel
private theorem certP2393 : Nat.Prime 2393 := by norm_num
private theorem certP6078221 : Nat.Prime 6078221 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 127, 2393]
  · decide
  · simp [certP2, certP5, certP127, certP2393]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7998938837 : Nat.Prime 7998938837 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 47, 6078221]
  · decide
  · simp [certP2, certP7, certP47, certP6078221]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP349 : Nat.Prime 349 := by norm_num
private theorem certP2307589 : Nat.Prime 2307589 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 19, 29, 349]
  · decide
  · simp [certP2, certP3, certP19, certP29, certP349]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1453781071 : Nat.Prime 1453781071 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 3, 5, 7, 2307589]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP2307589]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23260497137 : Nat.Prime 23260497137 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 1453781071]
  · decide
  · simp [certP2, certP1453781071]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP215215609794355897 : Nat.Prime 215215609794355897 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 11, 101, 347, 23260497137]
  · decide
  · simp [certP2, certP3, certP11, certP101, certP347, certP23260497137]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1144 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1144*q^2) := by
  apply repeatCertificate 1144 2 572 241127 480 2342912 7 [(149,1), (7998938837,1), (215215609794355897,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP149, certP7998938837, certP215215609794355897]
  · decide +kernel
private theorem certP4021 : Nat.Prime 4021 := by norm_num
private theorem certP10457 : Nat.Prime 10457 := by norm_num
private theorem certP80681 : Nat.Prime 80681 := by norm_num
private theorem certP515228867 : Nat.Prime 515228867 := by
  apply prime_of_lucas_residues _ 2 [2, 31, 103, 80681]
  · decide
  · simp [certP2, certP31, certP103, certP80681]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP513167951533 : Nat.Prime 513167951533 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 83, 515228867]
  · decide
  · simp [certP2, certP3, certP83, certP515228867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18917 : Nat.Prime 18917 := by norm_num
private theorem certP38959 : Nat.Prime 38959 := by norm_num
private theorem certP2370151488049 : Nat.Prime 2370151488049 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 67, 18917, 38959]
  · decide
  · simp [certP2, certP3, certP67, certP18917, certP38959]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1145 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1145*q^2) := by
  apply repeatCertificate 1145 1 1145 482254 912 1145 1 [(2,4), (89,1), (4021,1), (10457,1), (513167951533,1), (2370151488049,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP89, certP4021, certP10457, certP513167951533, certP2370151488049]
  · decide +kernel
private theorem certP5701 : Nat.Prime 5701 := by norm_num
private theorem certP22511 : Nat.Prime 22511 := by norm_num
private theorem certP120641 : Nat.Prime 120641 := by norm_num
private theorem certP1955831893 : Nat.Prime 1955831893 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 7, 193, 120641]
  · decide
  · simp [certP2, certP3, certP7, certP193, certP120641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP819972475987647553 : Nat.Prime 819972475987647553 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 3, 97, 22511, 1955831893]
  · decide
  · simp [certP2, certP3, certP97, certP22511, certP1955831893]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26084620017679129144063741 : Nat.Prime 26084620017679129144063741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 31, 5701, 819972475987647553]
  · decide
  · simp [certP2, certP3, certP5, certP31, certP5701, certP819972475987647553]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1146 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1146*q^2) := by
  apply repeatCertificate 1146 2 573 241127 380 573 1 [(2,4), (173,1), (10457,1), (26084620017679129144063741,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP173, certP10457, certP26084620017679129144063741]
  · decide +kernel
private theorem certP401 : Nat.Prime 401 := by norm_num
private theorem certP135613 : Nat.Prime 135613 := by norm_num
private theorem certP985981 : Nat.Prime 985981 := by norm_num
private theorem certP6871 : Nat.Prime 6871 := by norm_num
private theorem certP3019 : Nat.Prime 3019 := by norm_num
private theorem certP5623 : Nat.Prime 5623 := by norm_num
private theorem certP305565067 : Nat.Prime 305565067 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3019, 5623]
  · decide
  · simp [certP2, certP3, certP3019, certP5623]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP459569860769 : Nat.Prime 459569860769 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 47, 305565067]
  · decide
  · simp [certP2, certP47, certP305565067]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP606279266562009409 : Nat.Prime 606279266562009409 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 3, 6871, 459569860769]
  · decide
  · simp [certP2, certP3, certP6871, certP459569860769]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1147 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1147*q^2) := by
  apply repeatCertificate 1147 1 1147 482254 1080 1147 1 [(2,4), (233,1), (401,1), (135613,1), (985981,1), (606279266562009409,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP233, certP401, certP135613, certP985981, certP606279266562009409]
  · decide +kernel
private theorem certP26407 : Nat.Prime 26407 := by norm_num
private theorem certP839 : Nat.Prime 839 := by norm_num
private theorem certP1783 : Nat.Prime 1783 := by norm_num
private theorem certP25660937 : Nat.Prime 25660937 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 257, 1783]
  · decide
  · simp [certP2, certP7, certP257, certP1783]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP45137 : Nat.Prime 45137 := by norm_num
private theorem certP4673033611 : Nat.Prime 4673033611 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 7, 17, 29, 45137]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP17, certP29, certP45137]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP402432797180568769493 : Nat.Prime 402432797180568769493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 839, 25660937, 4673033611]
  · decide
  · simp [certP2, certP839, certP25660937, certP4673033611]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP595114401008247651776092457 : Nat.Prime 595114401008247651776092457 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 26407, 402432797180568769493]
  · decide
  · simp [certP2, certP7, certP26407, certP402432797180568769493]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1148 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1148*q^2) := by
  apply repeatCertificate 1148 2 574 241127 480 146944 9 [(17,1), (409,1), (595114401008247651776092457,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP409, certP595114401008247651776092457]
  · decide +kernel
private theorem certP1409 : Nat.Prime 1409 := by norm_num
private theorem certP4273 : Nat.Prime 4273 := by norm_num
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP431 : Nat.Prime 431 := by norm_num
private theorem certP162002557 : Nat.Prime 162002557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 53, 197, 431]
  · decide
  · simp [certP2, certP3, certP53, certP197, certP431]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP503 : Nat.Prime 503 := by norm_num
private theorem certP1021 : Nat.Prime 1021 := by norm_num
private theorem certP1027127 : Nat.Prime 1027127 := by
  apply prime_of_lucas_residues _ 5 [2, 503, 1021]
  · decide
  · simp [certP2, certP503, certP1021]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP783262621 : Nat.Prime 783262621 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 7, 37, 53, 317]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP37, certP53, certP317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP579247334006304241 : Nat.Prime 579247334006304241 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 3, 5, 1027127, 783262621]
  · decide
  · simp [certP2, certP3, certP5, certP1027127, certP783262621]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1149 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1149*q^2) := by
  apply repeatCertificate 1149 1 1149 482254 764 1149 1 [(2,4), (5,1), (1409,1), (4273,1), (162002557,1), (579247334006304241,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP1409, certP4273, certP162002557, certP579247334006304241]
  · decide +kernel
private theorem certP1069 : Nat.Prime 1069 := by norm_num
private theorem certP6857 : Nat.Prime 6857 := by norm_num
private theorem certP45228773 : Nat.Prime 45228773 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 97, 6857]
  · decide
  · simp [certP2, certP17, certP97, certP6857]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP646433 : Nat.Prime 646433 := by norm_num
private theorem certP253401737 : Nat.Prime 253401737 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 7, 646433]
  · decide
  · simp [certP2, certP7, certP646433]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP572087 : Nat.Prime 572087 := by norm_num
private theorem certP3432523 : Nat.Prime 3432523 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 572087]
  · decide
  · simp [certP2, certP3, certP572087]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP41190277 : Nat.Prime 41190277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3432523]
  · decide
  · simp [certP2, certP3, certP3432523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7579010969 : Nat.Prime 7579010969 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 23, 41190277]
  · decide
  · simp [certP2, certP23, certP41190277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1150 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1150*q^2) := by
  apply repeatCertificate 1150 2 575 241127 440 359375 3 [(2,4), (1069,1), (45228773,1), (253401737,1), (7579010969,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1069, certP45228773, certP253401737, certP7579010969]
  · decide +kernel
private theorem certP169457 : Nat.Prime 169457 := by norm_num
private theorem certP6473 : Nat.Prime 6473 := by norm_num
private theorem certP70823 : Nat.Prime 70823 := by norm_num
private theorem certP1833749117 : Nat.Prime 1833749117 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 6473, 70823]
  · decide
  · simp [certP2, certP6473, certP70823]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6379 : Nat.Prime 6379 := by norm_num
private theorem certP554753 : Nat.Prime 554753 := by norm_num
private theorem certP5232430297 : Nat.Prime 5232430297 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 131, 554753]
  · decide
  · simp [certP2, certP3, certP131, certP554753]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP133510691458253 : Nat.Prime 133510691458253 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 6379, 5232430297]
  · decide
  · simp [certP2, certP6379, certP5232430297]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8811705636244699 : Nat.Prime 8811705636244699 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 11, 133510691458253]
  · decide
  · simp [certP2, certP3, certP11, certP133510691458253]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP54680219942198333716619769673 : Nat.Prime 54680219942198333716619769673 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 47, 1833749117, 8811705636244699]
  · decide
  · simp [certP2, certP3, certP47, certP1833749117, certP8811705636244699]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1151 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1151*q^2) := by
  apply repeatCertificate 1151 1 1151 482254 1150 1151 1 [(2,4), (169457,1), (54680219942198333716619769673,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP169457, certP54680219942198333716619769673]
  · decide +kernel
private theorem certP557 : Nat.Prime 557 := by norm_num
private theorem certP555221 : Nat.Prime 555221 := by norm_num
private theorem certP2903 : Nat.Prime 2903 := by norm_num
private theorem certP1303 : Nat.Prime 1303 := by norm_num
private theorem certP1516693 : Nat.Prime 1516693 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 97, 1303]
  · decide
  · simp [certP2, certP3, certP97, certP1303]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9100159 : Nat.Prime 9100159 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 1516693]
  · decide
  · simp [certP2, certP3, certP1516693]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2219091972469 : Nat.Prime 2219091972469 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 2903, 9100159]
  · decide
  · simp [certP2, certP3, certP7, certP2903, certP9100159]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1152 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1152*q^2) := by
  apply repeatCertificate 1152 2 576 241127 384 50096498540544 6 [(13,1), (557,1), (555221,1), (2219091972469,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP557, certP555221, certP2219091972469]
  · decide +kernel
theorem range1089_1152 (s : ℕ) (lo : 1089 ≤ s) (hi : s ≤ 1152) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row1089
  · exact row1090
  · exact row1091
  · exact row1092
  · exact row1093
  · exact row1094
  · exact row1095
  · exact row1096
  · exact row1097
  · exact row1098
  · exact row1099
  · exact row1100
  · exact row1101
  · exact row1102
  · exact row1103
  · exact row1104
  · exact row1105
  · exact row1106
  · exact row1107
  · exact row1108
  · exact row1109
  · exact row1110
  · exact row1111
  · exact row1112
  · exact row1113
  · exact row1114
  · exact row1115
  · exact row1116
  · exact row1117
  · exact row1118
  · exact row1119
  · exact row1120
  · exact row1121
  · exact row1122
  · exact row1123
  · exact row1124
  · exact row1125
  · exact row1126
  · exact row1127
  · exact row1128
  · exact row1129
  · exact row1130
  · exact row1131
  · exact row1132
  · exact row1133
  · exact row1134
  · exact row1135
  · exact row1136
  · exact row1137
  · exact row1138
  · exact row1139
  · exact row1140
  · exact row1141
  · exact row1142
  · exact row1143
  · exact row1144
  · exact row1145
  · exact row1146
  · exact row1147
  · exact row1148
  · exact row1149
  · exact row1150
  · exact row1151
  · exact row1152
end TotientCounterexample.RepeatedRange_1089_1152
#print axioms TotientCounterexample.RepeatedRange_1089_1152.range1089_1152
