import Repeated
namespace TotientCounterexample.RepeatedRange_1985_2048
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
private theorem certP6737 : Nat.Prime 6737 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP4447 : Nat.Prime 4447 := by norm_num
private theorem certP1805483 : Nat.Prime 1805483 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 29, 4447]
  · decide
  · simp [certP2, certP7, certP29, certP4447]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP287437 : Nat.Prime 287437 := by norm_num
private theorem certP1149749 : Nat.Prime 1149749 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 287437]
  · decide
  · simp [certP2, certP287437]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2299499 : Nat.Prime 2299499 := by
  apply prime_of_lucas_residues _ 2 [2, 1149749]
  · decide
  · simp [certP2, certP1149749]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1108358519 : Nat.Prime 1108358519 := by
  apply prime_of_lucas_residues _ 7 [2, 241, 2299499]
  · decide
  · simp [certP2, certP241, certP2299499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP419 : Nat.Prime 419 := by norm_num
private theorem certP947 : Nat.Prime 947 := by norm_num
private theorem certP1697 : Nat.Prime 1697 := by norm_num
private theorem certP25587593399 : Nat.Prime 25587593399 := by
  apply prime_of_lucas_residues _ 7 [2, 19, 419, 947, 1697]
  · decide
  · simp [certP2, certP19, certP419, certP947, certP1697]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP361294774491003420061617699889 : Nat.Prime 361294774491003420061617699889 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 3, 3, 7, 7, 1805483, 1108358519, 25587593399]
  · decide
  · simp [certP2, certP3, certP7, certP1805483, certP1108358519, certP25587593399]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1985 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1985*q^2) := by
  apply repeatCertificate 1985 1 1985 482254 1584 1985 1 [(2,4), (17,1), (6737,1), (361294774491003420061617699889,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP6737, certP361294774491003420061617699889]
  · decide +kernel
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP33529 : Nat.Prime 33529 := by norm_num
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP17401 : Nat.Prime 17401 := by norm_num
private theorem certP11484661 : Nat.Prime 11484661 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 11, 17401]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP17401]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP311 : Nat.Prime 311 := by norm_num
private theorem certP1117 : Nat.Prime 1117 := by norm_num
private theorem certP10007 : Nat.Prime 10007 := by norm_num
private theorem certP226427 : Nat.Prime 226427 := by norm_num
private theorem certP75564342438119329 : Nat.Prime 75564342438119329 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 3, 311, 1117, 10007, 226427]
  · decide
  · simp [certP2, certP3, certP311, certP1117, certP10007, certP226427]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1986 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1986*q^2) := by
  apply repeatCertificate 1986 2 993 241127 660 80433 5 [(2,4), (181,1), (33529,1), (11484661,1), (75564342438119329,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP181, certP33529, certP11484661, certP75564342438119329]
  · decide +kernel
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP487 : Nat.Prime 487 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP4027 : Nat.Prime 4027 := by norm_num
private theorem certP25307 : Nat.Prime 25307 := by norm_num
private theorem certP1214737 : Nat.Prime 1214737 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 25307]
  · decide
  · simp [certP2, certP3, certP25307]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4858949 : Nat.Prime 4858949 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1214737]
  · decide
  · simp [certP2, certP1214737]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP355321 : Nat.Prime 355321 := by norm_num
private theorem certP18476693 : Nat.Prime 18476693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 355321]
  · decide
  · simp [certP2, certP13, certP355321]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP64984313435340970689126551 : Nat.Prime 64984313435340970689126551 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 5, 13, 43, 59, 109, 4027, 4858949, 18476693]
  · decide
  · simp [certP2, certP5, certP13, certP43, certP59, certP109, certP4027, certP4858949, certP18476693]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP129968626870681941378253103 : Nat.Prime 129968626870681941378253103 := by
  apply prime_of_lucas_residues _ 5 [2, 64984313435340970689126551]
  · decide
  · simp [certP2, certP64984313435340970689126551]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP373438855587530422162134640849901 : Nat.Prime 373438855587530422162134640849901 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 59, 487, 129968626870681941378253103]
  · decide
  · simp [certP2, certP5, certP59, certP487, certP129968626870681941378253103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1987 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1987*q^2) := by
  apply repeatCertificate 1987 1 1987 482254 1986 1987 1 [(2,4), (13,1), (17,1), (373438855587530422162134640849901,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP17, certP373438855587530422162134640849901]
  · decide +kernel
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP96557 : Nat.Prime 96557 := by norm_num
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP227 : Nat.Prime 227 := by norm_num
private theorem certP114199 : Nat.Prime 114199 := by norm_num
private theorem certP25249170503 : Nat.Prime 25249170503 := by
  apply prime_of_lucas_residues _ 5 [2, 227, 487, 114199]
  · decide
  · simp [certP2, certP227, certP487, certP114199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3924478571281291 : Nat.Prime 3924478571281291 := by
  apply prime_of_lucas_residues _ 10 [2, 3, 3, 5, 11, 157, 25249170503]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP157, certP25249170503]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15766657885113420430407671641 : Nat.Prime 15766657885113420430407671641 := by
  apply prime_of_lucas_residues _ 23 [2, 2, 2, 3, 3, 5, 7, 11, 19, 79, 96557, 3924478571281291]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP11, certP19, certP79, certP96557, certP3924478571281291]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1988 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1988*q^2) := by
  apply repeatCertificate 1988 2 994 241127 840 610968064 9 [(15766657885113420430407671641,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP15766657885113420430407671641]
  · decide +kernel
private theorem certP1301 : Nat.Prime 1301 := by norm_num
private theorem certP2617 : Nat.Prime 2617 := by norm_num
private theorem certP128237 : Nat.Prime 128237 := by norm_num
private theorem certP1025897 : Nat.Prime 1025897 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 128237]
  · decide
  · simp [certP2, certP128237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2659 : Nat.Prime 2659 := by norm_num
private theorem certP4973 : Nat.Prime 4973 := by norm_num
private theorem certP1087 : Nat.Prime 1087 := by norm_num
private theorem certP4591 : Nat.Prime 4591 := by norm_num
private theorem certP1497125101 : Nat.Prime 1497125101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 1087, 4591]
  · decide
  · simp [certP2, certP3, certP5, certP1087, certP4591]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP158374360923351257 : Nat.Prime 158374360923351257 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2659, 4973, 1497125101]
  · decide
  · simp [certP2, certP2659, certP4973, certP1497125101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1989 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1989*q^2) := by
  apply repeatCertificate 1989 1 1989 482254 1152 13049829 5 [(2,4), (5,1), (1301,1), (2617,1), (1025897,1), (158374360923351257,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP1301, certP2617, certP1025897, certP158374360923351257]
  · decide +kernel
private theorem certP2729 : Nat.Prime 2729 := by norm_num
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP281 : Nat.Prime 281 := by norm_num
private theorem certP2003 : Nat.Prime 2003 := by norm_num
private theorem certP11056561 : Nat.Prime 11056561 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 5, 23, 2003]
  · decide
  · simp [certP2, certP3, certP5, certP23, certP2003]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5638846111 : Nat.Prime 5638846111 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 5, 17, 11056561]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP11056561]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP4326011 : Nat.Prime 4326011 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 13, 107, 311]
  · decide
  · simp [certP2, certP5, certP13, certP107, certP311]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8652023 : Nat.Prime 8652023 := by
  apply prime_of_lucas_residues _ 5 [2, 4326011]
  · decide
  · simp [certP2, certP4326011]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP997232170981 : Nat.Prime 997232170981 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 17, 113, 8652023]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP113, certP8652023]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1099770541594040058622962217 : Nat.Prime 1099770541594040058622962217 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 29, 281, 5638846111, 997232170981]
  · decide
  · simp [certP2, certP3, certP29, certP281, certP5638846111, certP997232170981]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP202357779653303370786625047929 : Nat.Prime 202357779653303370786625047929 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 23, 1099770541594040058622962217]
  · decide
  · simp [certP2, certP23, certP1099770541594040058622962217]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1990 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1990*q^2) := by
  apply repeatCertificate 1990 2 995 241127 792 995 1 [(2,4), (2729,1), (202357779653303370786625047929,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2729, certP202357779653303370786625047929]
  · decide +kernel
private theorem certP1153 : Nat.Prime 1153 := by norm_num
private theorem certP11689 : Nat.Prime 11689 := by norm_num
private theorem certP2104021 : Nat.Prime 2104021 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 11689]
  · decide
  · simp [certP2, certP3, certP5, certP11689]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6967 : Nat.Prime 6967 := by norm_num
private theorem certP90239 : Nat.Prime 90239 := by norm_num
private theorem certP8801731583 : Nat.Prime 8801731583 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 6967, 90239]
  · decide
  · simp [certP2, certP7, certP6967, certP90239]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2746140253897 : Nat.Prime 2746140253897 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 13, 8801731583]
  · decide
  · simp [certP2, certP3, certP13, certP8801731583]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP280097 : Nat.Prime 280097 := by norm_num
private theorem certP15190780699 : Nat.Prime 15190780699 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 23, 131, 280097]
  · decide
  · simp [certP2, certP3, certP23, certP131, certP280097]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP151907806991 : Nat.Prime 151907806991 := by
  apply prime_of_lucas_residues _ 13 [2, 5, 15190780699]
  · decide
  · simp [certP2, certP5, certP15190780699]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9114468419461 : Nat.Prime 9114468419461 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 151907806991]
  · decide
  · simp [certP2, certP3, certP5, certP151907806991]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1991 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1991*q^2) := by
  apply repeatCertificate 1991 1 1991 482254 1800 1991 1 [(2,4), (1153,1), (2104021,1), (2746140253897,1), (9114468419461,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1153, certP2104021, certP2746140253897, certP9114468419461]
  · decide +kernel
private theorem certP1721 : Nat.Prime 1721 := by norm_num
private theorem certP359 : Nat.Prime 359 := by norm_num
private theorem certP45179 : Nat.Prime 45179 := by norm_num
private theorem certP14457281 : Nat.Prime 14457281 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 5, 45179]
  · decide
  · simp [certP2, certP5, certP45179]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP124563933097 : Nat.Prime 124563933097 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 359, 14457281]
  · decide
  · simp [certP2, certP3, certP359, certP14457281]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP491 : Nat.Prime 491 := by norm_num
private theorem certP3119 : Nat.Prime 3119 := by norm_num
private theorem certP307 : Nat.Prime 307 := by norm_num
private theorem certP1277 : Nat.Prime 1277 := by norm_num
private theorem certP7056703 : Nat.Prime 7056703 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 307, 1277]
  · decide
  · simp [certP2, certP3, certP307, certP1277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP64841037711523 : Nat.Prime 64841037711523 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 491, 3119, 7056703]
  · decide
  · simp [certP2, certP3, certP491, certP3119, certP7056703]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1668032029223658087921354486121 : Nat.Prime 1668032029223658087921354486121 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 5, 1721, 124563933097, 64841037711523]
  · decide
  · simp [certP2, certP3, certP5, certP1721, certP124563933097, certP64841037711523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1992 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1992*q^2) := by
  apply repeatCertificate 1992 2 996 241127 656 4079616 7 [(1668032029223658087921354486121,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP1668032029223658087921354486121]
  · decide +kernel
private theorem certP397 : Nat.Prime 397 := by norm_num
private theorem certP417811 : Nat.Prime 417811 := by norm_num
private theorem certP46794833 : Nat.Prime 46794833 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 417811]
  · decide
  · simp [certP2, certP7, certP417811]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2452236428533 : Nat.Prime 2452236428533 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 397, 46794833]
  · decide
  · simp [certP2, certP3, certP11, certP397, certP46794833]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP1979 : Nat.Prime 1979 := by norm_num
private theorem certP539783 : Nat.Prime 539783 := by norm_num
private theorem certP287099 : Nat.Prime 287099 := by norm_num
private theorem certP34063907533528180887181 : Nat.Prime 34063907533528180887181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 7, 7, 7, 7, 257, 1979, 539783, 287099]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP257, certP1979, certP539783, certP287099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1993 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1993*q^2) := by
  apply repeatCertificate 1993 1 1993 482254 1992 1993 1 [(2,4), (2452236428533,1), (34063907533528180887181,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2452236428533, certP34063907533528180887181]
  · decide +kernel
private theorem certP601 : Nat.Prime 601 := by norm_num
private theorem certP2281 : Nat.Prime 2281 := by norm_num
private theorem certP15809 : Nat.Prime 15809 := by norm_num
private theorem certP38933 : Nat.Prime 38933 := by norm_num
private theorem certP179 : Nat.Prime 179 := by norm_num
private theorem certP499 : Nat.Prime 499 := by norm_num
private theorem certP1691611 : Nat.Prime 1691611 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 113, 499]
  · decide
  · simp [certP2, certP3, certP5, certP113, certP499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18167902141 : Nat.Prime 18167902141 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 179, 1691611]
  · decide
  · simp [certP2, certP3, certP5, certP179, certP1691611]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3361236598631987857 : Nat.Prime 3361236598631987857 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 3, 3, 3, 11, 38933, 18167902141]
  · decide
  · simp [certP2, certP3, certP11, certP38933, certP18167902141]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9352250932248064901511089 : Nat.Prime 9352250932248064901511089 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 11, 15809, 3361236598631987857]
  · decide
  · simp [certP2, certP11, certP15809, certP3361236598631987857]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1994 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1994*q^2) := by
  apply repeatCertificate 1994 2 997 241127 996 997 1 [(2,4), (5,1), (13,1), (601,1), (2281,1), (9352250932248064901511089,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP601, certP2281, certP9352250932248064901511089]
  · decide +kernel
private theorem certP79829 : Nat.Prime 79829 := by norm_num
private theorem certP2554529 : Nat.Prime 2554529 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 79829]
  · decide
  · simp [certP2, certP79829]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP2521 : Nat.Prime 2521 := by norm_num
private theorem certP20369681 : Nat.Prime 20369681 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 101, 2521]
  · decide
  · simp [certP2, certP5, certP101, certP2521]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP101681 : Nat.Prime 101681 := by norm_num
private theorem certP40265677 : Nat.Prime 40265677 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 11, 101681]
  · decide
  · simp [certP2, certP3, certP11, certP101681]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1031 : Nat.Prime 1031 := by norm_num
private theorem certP4813 : Nat.Prime 4813 := by norm_num
private theorem certP9924407 : Nat.Prime 9924407 := by
  apply prime_of_lucas_residues _ 5 [2, 1031, 4813]
  · decide
  · simp [certP2, certP1031, certP4813]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP357278653 : Nat.Prime 357278653 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 9924407]
  · decide
  · simp [certP2, certP3, certP9924407]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1995 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1995*q^2) := by
  apply repeatCertificate 1995 1 1995 482254 864 161595 5 [(2,4), (13,2), (2554529,1), (20369681,1), (40265677,1), (357278653,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP2554529, certP20369681, certP40265677, certP357278653]
  · decide +kernel
private theorem certP4493 : Nat.Prime 4493 := by norm_num
private theorem certP8291 : Nat.Prime 8291 := by norm_num
private theorem certP149005853 : Nat.Prime 149005853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 4493, 8291]
  · decide
  · simp [certP2, certP4493, certP8291]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33289 : Nat.Prime 33289 := by norm_num
private theorem certP200483 : Nat.Prime 200483 := by norm_num
private theorem certP141709 : Nat.Prime 141709 := by norm_num
private theorem certP7368869 : Nat.Prime 7368869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 141709]
  · decide
  · simp [certP2, certP13, certP141709]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP673554721556142978689 : Nat.Prime 673554721556142978689 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 107, 33289, 200483, 7368869]
  · decide
  · simp [certP2, certP107, certP33289, certP200483, certP7368869]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1996 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1996*q^2) := by
  apply repeatCertificate 1996 2 998 241127 996 2043904 12 [(5,1), (13,1), (149005853,1), (673554721556142978689,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP13, certP149005853, certP673554721556142978689]
  · decide +kernel
private theorem certP6211 : Nat.Prime 6211 := by norm_num
private theorem certP1416109 : Nat.Prime 1416109 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 19, 6211]
  · decide
  · simp [certP2, certP3, certP19, certP6211]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3221 : Nat.Prime 3221 := by norm_num
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP13399 : Nat.Prime 13399 := by norm_num
private theorem certP296551 : Nat.Prime 296551 := by norm_num
private theorem certP3558613 : Nat.Prime 3558613 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 296551]
  · decide
  · simp [certP2, certP3, certP296551]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP106758391 : Nat.Prime 106758391 := by
  apply prime_of_lucas_residues _ 12 [2, 3, 5, 3558613]
  · decide
  · simp [certP2, certP3, certP5, certP3558613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4222705170338569 : Nat.Prime 4222705170338569 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 41, 13399, 106758391]
  · decide
  · simp [certP2, certP3, certP41, certP13399, certP106758391]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2657809347972096992600593 : Nat.Prime 2657809347972096992600593 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 23, 59, 3221, 4222705170338569]
  · decide
  · simp [certP2, certP3, certP23, certP59, certP3221, certP4222705170338569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1997 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1997*q^2) := by
  apply repeatCertificate 1997 1 1997 482254 1996 1997 1 [(2,4), (13,1), (1721,1), (1416109,1), (2657809347972096992600593,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP1721, certP1416109, certP2657809347972096992600593]
  · decide +kernel
private theorem certP1041349 : Nat.Prime 1041349 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 7, 7, 7, 11, 23]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP23]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP103703 : Nat.Prime 103703 := by norm_num
private theorem certP4562933 : Nat.Prime 4562933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 103703]
  · decide
  · simp [certP2, certP11, certP103703]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2909 : Nat.Prime 2909 := by norm_num
private theorem certP514967 : Nat.Prime 514967 := by norm_num
private theorem certP4098634712209 : Nat.Prime 4098634712209 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 3, 19, 2909, 514967]
  · decide
  · simp [certP2, certP3, certP19, certP2909, certP514967]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1998 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1998*q^2) := by
  apply repeatCertificate 1998 2 999 241127 648 530909559 5 [(2,4), (41,1), (1041349,1), (4562933,1), (4098634712209,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP1041349, certP4562933, certP4098634712209]
  · decide +kernel
private theorem certP509 : Nat.Prime 509 := by norm_num
private theorem certP2137 : Nat.Prime 2137 := by norm_num
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP72739 : Nat.Prime 72739 := by norm_num
private theorem certP36951413 : Nat.Prime 36951413 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 127, 72739]
  · decide
  · simp [certP2, certP127, certP72739]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP328128547441 : Nat.Prime 328128547441 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 5, 37, 36951413]
  · decide
  · simp [certP2, certP3, certP5, certP37, certP36951413]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4363 : Nat.Prime 4363 := by norm_num
private theorem certP57727 : Nat.Prime 57727 := by norm_num
private theorem certP5541793 : Nat.Prime 5541793 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 3, 57727]
  · decide
  · simp [certP2, certP3, certP57727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP47375057544210241 : Nat.Prime 47375057544210241 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 3, 5, 13, 157, 4363, 5541793]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP157, certP4363, certP5541793]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1999 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1999*q^2) := by
  apply repeatCertificate 1999 1 1999 482254 1998 1999 1 [(2,4), (5,1), (509,1), (2137,1), (328128547441,1), (47375057544210241,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP509, certP2137, certP328128547441, certP47375057544210241]
  · decide +kernel
private theorem certP1549 : Nat.Prime 1549 := by norm_num
private theorem certP94613 : Nat.Prime 94613 := by norm_num
private theorem certP24599381 : Nat.Prime 24599381 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 13, 94613]
  · decide
  · simp [certP2, certP5, certP13, certP94613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP49198763 : Nat.Prime 49198763 := by
  apply prime_of_lucas_residues _ 2 [2, 24599381]
  · decide
  · simp [certP2, certP24599381]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP631 : Nat.Prime 631 := by norm_num
private theorem certP8870761 : Nat.Prime 8870761 := by
  apply prime_of_lucas_residues _ 53 [2, 2, 2, 3, 3, 5, 41, 601]
  · decide
  · simp [certP2, certP3, certP5, certP41, certP601]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP89559203057 : Nat.Prime 89559203057 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 631, 8870761]
  · decide
  · simp [certP2, certP631, certP8870761]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27300827627132673770237 : Nat.Prime 27300827627132673770237 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1549, 49198763, 89559203057]
  · decide
  · simp [certP2, certP1549, certP49198763, certP89559203057]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2000 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2000*q^2) := by
  apply repeatCertificate 2000 2 1000 241127 800 25600000000000 7 [(13,1), (27300827627132673770237,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP27300827627132673770237]
  · decide +kernel
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP643 : Nat.Prime 643 := by norm_num
private theorem certP485884830133 : Nat.Prime 485884830133 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 13, 17, 17, 37, 151, 643]
  · decide
  · simp [certP2, certP3, certP13, certP17, certP37, certP151, certP643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2753 : Nat.Prime 2753 := by norm_num
private theorem certP35159 : Nat.Prime 35159 := by norm_num
private theorem certP22068741757 : Nat.Prime 22068741757 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 19, 2753, 35159]
  · decide
  · simp [certP2, certP3, certP19, certP2753, certP35159]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6301 : Nat.Prime 6301 := by norm_num
private theorem certP48677 : Nat.Prime 48677 := by norm_num
private theorem certP20856536837 : Nat.Prime 20856536837 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 6301, 48677]
  · decide
  · simp [certP2, certP17, certP6301, certP48677]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP920555050802221205219 : Nat.Prime 920555050802221205219 := by
  apply prime_of_lucas_residues _ 2 [2, 22068741757, 20856536837]
  · decide
  · simp [certP2, certP22068741757, certP20856536837]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21469619255381396912492368707078097 : Nat.Prime 21469619255381396912492368707078097 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 485884830133, 920555050802221205219]
  · decide
  · simp [certP2, certP3, certP485884830133, certP920555050802221205219]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2001 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2001*q^2) := by
  apply repeatCertificate 2001 1 2001 482254 1232 2001 1 [(2,4), (21469619255381396912492368707078097,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP21469619255381396912492368707078097]
  · decide +kernel
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP929 : Nat.Prime 929 := by norm_num
private theorem certP12197 : Nat.Prime 12197 := by norm_num
private theorem certP811297 : Nat.Prime 811297 := by norm_num
private theorem certP461 : Nat.Prime 461 := by norm_num
private theorem certP1427 : Nat.Prime 1427 := by norm_num
private theorem certP661 : Nat.Prime 661 := by norm_num
private theorem certP3821903 : Nat.Prime 3821903 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 7, 59, 661]
  · decide
  · simp [certP2, certP7, certP59, certP661]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7643807 : Nat.Prime 7643807 := by
  apply prime_of_lucas_residues _ 5 [2, 3821903]
  · decide
  · simp [certP2, certP3821903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4297638760067 : Nat.Prime 4297638760067 := by
  apply prime_of_lucas_residues _ 2 [2, 197, 1427, 7643807]
  · decide
  · simp [certP2, certP197, certP1427, certP7643807]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP269444759701160633 : Nat.Prime 269444759701160633 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 461, 4297638760067]
  · decide
  · simp [certP2, certP17, certP461, certP4297638760067]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2002 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2002*q^2) := by
  apply repeatCertificate 2002 2 1001 241127 720 1001 1 [(2,4), (197,1), (929,1), (12197,1), (811297,1), (269444759701160633,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP197, certP929, certP12197, certP811297, certP269444759701160633]
  · decide +kernel
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP709 : Nat.Prime 709 := by norm_num
private theorem certP8311 : Nat.Prime 8311 := by norm_num
private theorem certP24659 : Nat.Prime 24659 := by norm_num
private theorem certP77003 : Nat.Prime 77003 := by norm_num
private theorem certP63124271583389 : Nat.Prime 63124271583389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 8311, 24659, 77003]
  · decide
  · simp [certP2, certP8311, certP24659, certP77003]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP97397 : Nat.Prime 97397 := by norm_num
private theorem certP1363559 : Nat.Prime 1363559 := by
  apply prime_of_lucas_residues _ 7 [2, 7, 97397]
  · decide
  · simp [certP2, certP7, certP97397]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP163661 : Nat.Prime 163661 := by norm_num
private theorem certP8183051 : Nat.Prime 8183051 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 5, 163661]
  · decide
  · simp [certP2, certP5, certP163661]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP35928994539998981 : Nat.Prime 35928994539998981 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 23, 1363559, 8183051]
  · decide
  · simp [certP2, certP5, certP7, certP23, certP1363559, certP8183051]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2003 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2003*q^2) := by
  apply repeatCertificate 2003 1 2003 482254 2002 2003 1 [(2,4), (53,1), (709,1), (63124271583389,1), (35928994539998981,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP709, certP63124271583389, certP35928994539998981]
  · decide +kernel
private theorem certP401 : Nat.Prime 401 := by norm_num
private theorem certP95153 : Nat.Prime 95153 := by norm_num
private theorem certP247001 : Nat.Prime 247001 := by norm_num
private theorem certP439 : Nat.Prime 439 := by norm_num
private theorem certP571 : Nat.Prime 571 := by norm_num
private theorem certP18307 : Nat.Prime 18307 := by norm_num
private theorem certP54152107 : Nat.Prime 54152107 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 17, 29, 18307]
  · decide
  · simp [certP2, certP3, certP17, certP29, certP18307]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP44957930935738897 : Nat.Prime 44957930935738897 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 23, 439, 571, 54152107]
  · decide
  · simp [certP2, certP3, certP23, certP439, certP571, certP54152107]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2004 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2004*q^2) := by
  apply repeatCertificate 2004 2 1002 241127 664 256512 9 [(5,1), (13,1), (401,1), (95153,1), (247001,1), (44957930935738897,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP13, certP401, certP95153, certP247001, certP44957930935738897]
  · decide +kernel
private theorem certP521 : Nat.Prime 521 := by norm_num
private theorem certP6997 : Nat.Prime 6997 := by norm_num
private theorem certP162989 : Nat.Prime 162989 := by norm_num
private theorem certP476253859 : Nat.Prime 476253859 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 487, 162989]
  · decide
  · simp [certP2, certP3, certP487, certP162989]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13329393005693 : Nat.Prime 13329393005693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 6997, 476253859]
  · decide
  · simp [certP2, certP6997, certP476253859]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP421 : Nat.Prime 421 := by norm_num
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP8147357 : Nat.Prime 8147357 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 41, 47, 151]
  · decide
  · simp [certP2, certP7, certP41, certP47, certP151]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP268228916625401 : Nat.Prime 268228916625401 := by
  apply prime_of_lucas_residues _ 12 [2, 2, 2, 5, 5, 17, 23, 421, 8147357]
  · decide
  · simp [certP2, certP5, certP17, certP23, certP421, certP8147357]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2005 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2005*q^2) := by
  apply repeatCertificate 2005 1 2005 482254 1600 1253125 5 [(2,4), (37,1), (521,1), (13329393005693,1), (268228916625401,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP521, certP13329393005693, certP268228916625401]
  · decide +kernel
private theorem certP139 : Nat.Prime 139 := by norm_num
private theorem certP191 : Nat.Prime 191 := by norm_num
private theorem certP2230117 : Nat.Prime 2230117 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 7, 139, 191]
  · decide
  · simp [certP2, certP3, certP7, certP139, certP191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP28921 : Nat.Prime 28921 := by norm_num
private theorem certP775661221 : Nat.Prime 775661221 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 149, 28921]
  · decide
  · simp [certP2, certP3, certP5, certP149, certP28921]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP74463477217 : Nat.Prime 74463477217 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 775661221]
  · decide
  · simp [certP2, certP3, certP775661221]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12841 : Nat.Prime 12841 := by norm_num
private theorem certP133451 : Nat.Prime 133451 := by norm_num
private theorem certP20563731493 : Nat.Prime 20563731493 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 12841, 133451]
  · decide
  · simp [certP2, certP3, certP12841, certP133451]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4434445314076493 : Nat.Prime 4434445314076493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 13, 13, 29, 20563731493]
  · decide
  · simp [certP2, certP11, certP13, certP29, certP20563731493]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2006 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2006*q^2) := by
  apply repeatCertificate 2006 2 1003 241127 928 1003 1 [(2,4), (2230117,1), (74463477217,1), (4434445314076493,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2230117, certP74463477217, certP4434445314076493]
  · decide +kernel
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP1286981 : Nat.Prime 1286981 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 229, 281]
  · decide
  · simp [certP2, certP5, certP229, certP281]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP199 : Nat.Prime 199 := by norm_num
private theorem certP4919 : Nat.Prime 4919 := by norm_num
private theorem certP2597233 : Nat.Prime 2597233 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 3, 11, 4919]
  · decide
  · simp [certP2, certP3, certP11, certP4919]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1075254463 : Nat.Prime 1075254463 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 23, 2597233]
  · decide
  · simp [certP2, certP3, certP23, certP2597233]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP87302060359897 : Nat.Prime 87302060359897 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 17, 199, 1075254463]
  · decide
  · simp [certP2, certP3, certP17, certP199, certP1075254463]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16179277383941846537809 : Nat.Prime 16179277383941846537809 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 3, 1286981, 87302060359897]
  · decide
  · simp [certP2, certP3, certP1286981, certP87302060359897]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2007 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2007*q^2) := by
  apply repeatCertificate 2007 1 2007 482254 1332 13167927 5 [(2,4), (13,2), (97,1), (101,1), (149,1), (16179277383941846537809,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP97, certP101, certP149, certP16179277383941846537809]
  · decide +kernel
private theorem certP312209 : Nat.Prime 312209 := by norm_num
private theorem certP2497673 : Nat.Prime 2497673 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 312209]
  · decide
  · simp [certP2, certP312209]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP859 : Nat.Prime 859 := by norm_num
private theorem certP89113 : Nat.Prime 89113 := by norm_num
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP59141 : Nat.Prime 59141 := by norm_num
private theorem certP2054321777 : Nat.Prime 2054321777 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 13, 167, 59141]
  · decide
  · simp [certP2, certP13, certP167, certP59141]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP89634985784452383631 : Nat.Prime 89634985784452383631 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 5, 19, 859, 89113, 2054321777]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP859, certP89113, certP2054321777]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP831933932383666360623018103709 : Nat.Prime 831933932383666360623018103709 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 929, 2497673, 89634985784452383631]
  · decide
  · simp [certP2, certP929, certP2497673, certP89634985784452383631]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2008 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2008*q^2) := by
  apply repeatCertificate 2008 2 1004 241127 1000 16449536 8 [(831933932383666360623018103709,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP831933932383666360623018103709]
  · decide +kernel
private theorem certP617 : Nat.Prime 617 := by norm_num
private theorem certP109913 : Nat.Prime 109913 := by norm_num
private theorem certP17053 : Nat.Prime 17053 := by norm_num
private theorem certP16273 : Nat.Prime 16273 := by norm_num
private theorem certP28614485607439 : Nat.Prime 28614485607439 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 59, 109, 199, 229, 16273]
  · decide
  · simp [certP2, certP3, certP59, certP109, certP199, certP229, certP16273]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14936761487083159 : Nat.Prime 14936761487083159 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 29, 28614485607439]
  · decide
  · simp [certP2, certP3, certP29, certP28614485607439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP305659912367074932512401 : Nat.Prime 305659912367074932512401 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 5, 5, 17053, 14936761487083159]
  · decide
  · simp [certP2, certP3, certP5, certP17053, certP14936761487083159]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2009 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2009*q^2) := by
  apply repeatCertificate 2009 1 2009 482254 1680 4823609 3 [(2,4), (617,1), (109913,1), (305659912367074932512401,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP617, certP109913, certP305659912367074932512401]
  · decide +kernel
private theorem certP116041 : Nat.Prime 116041 := by norm_num
private theorem certP163 : Nat.Prime 163 := by norm_num
private theorem certP1723 : Nat.Prime 1723 := by norm_num
private theorem certP12329 : Nat.Prime 12329 := by norm_num
private theorem certP169942937 : Nat.Prime 169942937 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 1723, 12329]
  · decide
  · simp [certP2, certP1723, certP12329]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16513501 : Nat.Prime 16513501 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 5, 101, 109]
  · decide
  · simp [certP2, certP3, certP5, certP101, certP109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1155945071 : Nat.Prime 1155945071 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 7, 16513501]
  · decide
  · simp [certP2, certP5, certP7, certP16513501]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37298743100193229844880841 : Nat.Prime 37298743100193229844880841 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 17, 163, 571, 169942937, 1155945071]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP163, certP571, certP169942937, certP1155945071]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2010 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2010*q^2) := by
  apply repeatCertificate 2010 2 1005 241127 528 81405 5 [(2,4), (116041,1), (37298743100193229844880841,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP116041, certP37298743100193229844880841]
  · decide +kernel
private theorem certP239251 : Nat.Prime 239251 := by norm_num
private theorem certP130981 : Nat.Prime 130981 := by norm_num
private theorem certP36150757 : Nat.Prime 36150757 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 23, 130981]
  · decide
  · simp [certP2, certP3, certP23, certP130981]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP138385676208113 : Nat.Prime 138385676208113 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 239251, 36150757]
  · decide
  · simp [certP2, certP239251, certP36150757]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30047 : Nat.Prime 30047 := by norm_num
private theorem certP383 : Nat.Prime 383 := by norm_num
private theorem certP541 : Nat.Prime 541 := by norm_num
private theorem certP691 : Nat.Prime 691 := by norm_num
private theorem certP162363027583 : Nat.Prime 162363027583 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 3, 3, 7, 383, 541, 691]
  · decide
  · simp [certP2, certP3, certP7, certP383, certP541, certP691]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1229387516226173053 : Nat.Prime 1229387516226173053 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 3, 3, 7, 30047, 162363027583]
  · decide
  · simp [certP2, certP3, certP7, certP30047, certP162363027583]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2011 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2011*q^2) := by
  apply repeatCertificate 2011 1 2011 482254 2010 2011 1 [(2,4), (509,1), (138385676208113,1), (1229387516226173053,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP509, certP138385676208113, certP1229387516226173053]
  · decide +kernel
private theorem certP3797 : Nat.Prime 3797 := by norm_num
private theorem certP17209 : Nat.Prime 17209 := by norm_num
private theorem certP1021 : Nat.Prime 1021 := by norm_num
private theorem certP473981 : Nat.Prime 473981 := by norm_num
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP1319 : Nat.Prime 1319 := by norm_num
private theorem certP378022763 : Nat.Prime 378022763 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 73, 151, 1319]
  · decide
  · simp [certP2, certP13, certP73, certP151, certP1319]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP756045527 : Nat.Prime 756045527 := by
  apply prime_of_lucas_residues _ 5 [2, 378022763]
  · decide
  · simp [certP2, certP378022763]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP45152253081556363 : Nat.Prime 45152253081556363 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 7, 473981, 756045527]
  · decide
  · simp [certP2, certP3, certP7, certP473981, certP756045527]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP103080607086057588249029 : Nat.Prime 103080607086057588249029 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 43, 1021, 45152253081556363]
  · decide
  · simp [certP2, certP13, certP43, certP1021, certP45152253081556363]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2012 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2012*q^2) := by
  apply repeatCertificate 2012 2 1006 241127 1004 2060288 12 [(3797,1), (17209,1), (103080607086057588249029,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP3797, certP17209, certP103080607086057588249029]
  · decide +kernel
private theorem certP5569 : Nat.Prime 5569 := by norm_num
private theorem certP18523 : Nat.Prime 18523 := by norm_num
private theorem certP2525796281 : Nat.Prime 2525796281 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 7, 487, 18523]
  · decide
  · simp [certP2, certP5, certP7, certP487, certP18523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP127133 : Nat.Prime 127133 := by norm_num
private theorem certP587 : Nat.Prime 587 := by norm_num
private theorem certP2017 : Nat.Prime 2017 := by norm_num
private theorem certP21311623 : Nat.Prime 21311623 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 587, 2017]
  · decide
  · simp [certP2, certP3, certP587, certP2017]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP85246493 : Nat.Prime 85246493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 21311623]
  · decide
  · simp [certP2, certP21311623]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30688737481 : Nat.Prime 30688737481 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 5, 85246493]
  · decide
  · simp [certP2, certP3, certP5, certP85246493]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP78031025243439461 : Nat.Prime 78031025243439461 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 127133, 30688737481]
  · decide
  · simp [certP2, certP5, certP127133, certP30688737481]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2013 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2013*q^2) := by
  apply repeatCertificate 2013 1 2013 482254 1200 163053 5 [(2,4), (229,1), (5569,1), (2525796281,1), (78031025243439461,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP229, certP5569, certP2525796281, certP78031025243439461]
  · decide +kernel
private theorem certP1753 : Nat.Prime 1753 := by norm_num
private theorem certP390763 : Nat.Prime 390763 := by norm_num
private theorem certP2689 : Nat.Prime 2689 := by norm_num
private theorem certP5792107 : Nat.Prime 5792107 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 359, 2689]
  · decide
  · simp [certP2, certP3, certP359, certP2689]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP36213457722257 : Nat.Prime 36213457722257 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 390763, 5792107]
  · decide
  · simp [certP2, certP390763, certP5792107]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP76289 : Nat.Prime 76289 := by norm_num
private theorem certP1093068793 : Nat.Prime 1093068793 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 199, 76289]
  · decide
  · simp [certP2, certP3, certP199, certP76289]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP273267198251 : Nat.Prime 273267198251 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 5, 5, 1093068793]
  · decide
  · simp [certP2, certP5, certP1093068793]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2377424624783701 : Nat.Prime 2377424624783701 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 29, 273267198251]
  · decide
  · simp [certP2, certP3, certP5, certP29, certP273267198251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2014 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2014*q^2) := by
  apply repeatCertificate 2014 2 1007 241127 936 1007 1 [(2,4), (5,1), (1753,1), (36213457722257,1), (2377424624783701,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP1753, certP36213457722257, certP2377424624783701]
  · decide +kernel
private theorem certP293 : Nat.Prime 293 := by norm_num
private theorem certP318641 : Nat.Prime 318641 := by norm_num
private theorem certP60703 : Nat.Prime 60703 := by norm_num
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP283 : Nat.Prime 283 := by norm_num
private theorem certP2551 : Nat.Prime 2551 := by norm_num
private theorem certP5804341321 : Nat.Prime 5804341321 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 5, 67, 283, 2551]
  · decide
  · simp [certP2, certP3, certP5, certP67, certP283, certP2551]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP467204074782687139 : Nat.Prime 467204074782687139 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 13, 17, 60703, 5804341321]
  · decide
  · simp [certP2, certP3, certP13, certP17, certP60703, certP5804341321]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4303544759821535787520325893 : Nat.Prime 4303544759821535787520325893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 11, 73, 318641, 467204074782687139]
  · decide
  · simp [certP2, certP3, certP11, certP73, certP318641, certP467204074782687139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2015 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2015*q^2) := by
  apply repeatCertificate 2015 1 2015 482254 1440 1259375 5 [(2,4), (41,1), (293,1), (4303544759821535787520325893,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP293, certP4303544759821535787520325893]
  · decide +kernel
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP5281 : Nat.Prime 5281 := by norm_num
private theorem certP3760073 : Nat.Prime 3760073 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 89, 5281]
  · decide
  · simp [certP2, certP89, certP5281]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9413 : Nat.Prime 9413 := by norm_num
private theorem certP949643 : Nat.Prime 949643 := by norm_num
private theorem certP5041590111277 : Nat.Prime 5041590111277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 47, 9413, 949643]
  · decide
  · simp [certP2, certP3, certP47, certP9413, certP949643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3952606647241169 : Nat.Prime 3952606647241169 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 7, 5041590111277]
  · decide
  · simp [certP2, certP7, certP5041590111277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP47431279766894029 : Nat.Prime 47431279766894029 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3952606647241169]
  · decide
  · simp [certP2, certP3, certP3952606647241169]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2016 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2016*q^2) := by
  apply repeatCertificate 2016 2 1008 241127 576 6934744793088 6 [(5,1), (3760073,1), (47431279766894029,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP3760073, certP47431279766894029]
  · decide +kernel
private theorem certP1789 : Nat.Prime 1789 := by norm_num
private theorem certP16723573 : Nat.Prime 16723573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 19, 41, 1789]
  · decide
  · simp [certP2, certP3, certP19, certP41, certP1789]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP267577169 : Nat.Prime 267577169 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 16723573]
  · decide
  · simp [certP2, certP16723573]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33287 : Nat.Prime 33287 := by norm_num
private theorem certP9786379 : Nat.Prime 9786379 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 7, 33287]
  · decide
  · simp [certP2, certP3, certP7, certP33287]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2207 : Nat.Prime 2207 := by norm_num
private theorem certP207121 : Nat.Prime 207121 := by norm_num
private theorem certP2485453 : Nat.Prime 2485453 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 207121]
  · decide
  · simp [certP2, certP3, certP207121]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3753034031 : Nat.Prime 3753034031 := by
  apply prime_of_lucas_residues _ 13 [2, 5, 151, 2485453]
  · decide
  · simp [certP2, certP5, certP151, certP2485453]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP82829461064171 : Nat.Prime 82829461064171 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 2207, 3753034031]
  · decide
  · simp [certP2, certP5, certP2207, certP3753034031]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17394186823475911 : Nat.Prime 17394186823475911 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 5, 7, 82829461064171]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP82829461064171]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP25193463488398521637607813 : Nat.Prime 25193463488398521637607813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 37, 9786379, 17394186823475911]
  · decide
  · simp [certP2, certP37, certP9786379, certP17394186823475911]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2017 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2017*q^2) := by
  apply repeatCertificate 2017 1 2017 482254 2016 2017 1 [(2,4), (13,1), (267577169,1), (25193463488398521637607813,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP267577169, certP25193463488398521637607813]
  · decide +kernel
private theorem certP5839 : Nat.Prime 5839 := by norm_num
private theorem certP6949 : Nat.Prime 6949 := by norm_num
private theorem certP533191 : Nat.Prime 533191 := by norm_num
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP17033 : Nat.Prime 17033 := by norm_num
private theorem certP848243401 : Nat.Prime 848243401 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 5, 5, 83, 17033]
  · decide
  · simp [certP2, certP3, certP5, certP83, certP17033]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP35626222843 : Nat.Prime 35626222843 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 848243401]
  · decide
  · simp [certP2, certP3, certP7, certP848243401]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1595628836246089093 : Nat.Prime 1595628836246089093 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 533191, 35626222843]
  · decide
  · simp [certP2, certP3, certP7, certP533191, certP35626222843]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP874225968324554533196122689935953 : Nat.Prime 874225968324554533196122689935953 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 3, 3, 3, 23, 151, 5839, 6949, 1595628836246089093]
  · decide
  · simp [certP2, certP3, certP23, certP151, certP5839, certP6949, certP1595628836246089093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2018 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2018*q^2) := by
  apply repeatCertificate 2018 2 1009 241127 1008 1009 1 [(2,4), (874225968324554533196122689935953,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP874225968324554533196122689935953]
  · decide +kernel
private theorem certP211 : Nat.Prime 211 := by norm_num
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP4767757 : Nat.Prime 4767757 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 211, 269]
  · decide
  · simp [certP2, certP3, certP7, certP211, certP269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP416887 : Nat.Prime 416887 := by norm_num
private theorem certP24839795009 : Nat.Prime 24839795009 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 7, 7, 19, 416887]
  · decide
  · simp [certP2, certP7, certP19, certP416887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2833 : Nat.Prime 2833 := by norm_num
private theorem certP412273 : Nat.Prime 412273 := by norm_num
private theorem certP563484505433233 : Nat.Prime 563484505433233 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 19, 23, 23, 2833, 412273]
  · decide
  · simp [certP2, certP3, certP19, certP23, certP2833, certP412273]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2019 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2019*q^2) := by
  apply repeatCertificate 2019 1 2019 482254 1344 163539 5 [(2,4), (5,1), (4767757,1), (24839795009,1), (563484505433233,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP4767757, certP24839795009, certP563484505433233]
  · decide +kernel
private theorem certP44699 : Nat.Prime 44699 := by norm_num
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP11533217 : Nat.Prime 11533217 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 353, 1021]
  · decide
  · simp [certP2, certP353, certP1021]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8248372266929 : Nat.Prime 8248372266929 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 44699, 11533217]
  · decide
  · simp [certP2, certP44699, certP11533217]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP271 : Nat.Prime 271 := by norm_num
private theorem certP378593 : Nat.Prime 378593 := by norm_num
private theorem certP45218326373191 : Nat.Prime 45218326373191 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5, 59, 83, 271, 378593]
  · decide
  · simp [certP2, certP3, certP5, certP59, certP83, certP271, certP378593]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP542619916478293 : Nat.Prime 542619916478293 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 45218326373191]
  · decide
  · simp [certP2, certP3, certP45218326373191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2020 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2020*q^2) := by
  apply repeatCertificate 2020 2 1010 241127 800 161600000 9 [(13,1), (8248372266929,1), (542619916478293,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP8248372266929, certP542619916478293]
  · decide +kernel
private theorem certP2221 : Nat.Prime 2221 := by norm_num
private theorem certP98689 : Nat.Prime 98689 := by norm_num
private theorem certP17359 : Nat.Prime 17359 := by norm_num
private theorem certP13192841 : Nat.Prime 13192841 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 19, 17359]
  · decide
  · simp [certP2, certP5, certP19, certP17359]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP41609 : Nat.Prime 41609 := by norm_num
private theorem certP152419 : Nat.Prime 152419 := by norm_num
private theorem certP642077 : Nat.Prime 642077 := by norm_num
private theorem certP28251389 : Nat.Prime 28251389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 642077]
  · decide
  · simp [certP2, certP11, certP642077]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26517214815021296813 : Nat.Prime 26517214815021296813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 37, 41609, 152419, 28251389]
  · decide
  · simp [certP2, certP37, certP41609, certP152419, certP28251389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2021 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2021*q^2) := by
  apply repeatCertificate 2021 1 2021 482254 1932 2021 1 [(2,4), (2221,1), (98689,1), (13192841,1), (26517214815021296813,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2221, certP98689, certP13192841, certP26517214815021296813]
  · decide +kernel
private theorem certP1672921 : Nat.Prime 1672921 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 3, 5, 1549]
  · decide
  · simp [certP2, certP3, certP5, certP1549]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10037527 : Nat.Prime 10037527 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 1672921]
  · decide
  · simp [certP2, certP3, certP1672921]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6263416849 : Nat.Prime 6263416849 := by
  apply prime_of_lucas_residues _ 22 [2, 2, 2, 2, 3, 13, 10037527]
  · decide
  · simp [certP2, certP3, certP13, certP10037527]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP484763 : Nat.Prime 484763 := by norm_num
private theorem certP310547 : Nat.Prime 310547 := by norm_num
private theorem certP47283942179327213 : Nat.Prime 47283942179327213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 31, 149, 484763, 310547]
  · decide
  · simp [certP2, certP17, certP31, certP149, certP484763, certP310547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2022 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2022*q^2) := by
  apply repeatCertificate 2022 2 1011 241127 672 81891 5 [(2,4), (97,1), (197,1), (6263416849,1), (47283942179327213,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP97, certP197, certP6263416849, certP47283942179327213]
  · decide +kernel
private theorem certP67061 : Nat.Prime 67061 := by norm_num
private theorem certP99017 : Nat.Prime 99017 := by norm_num
private theorem certP499157 : Nat.Prime 499157 := by norm_num
private theorem certP619 : Nat.Prime 619 := by norm_num
private theorem certP9623 : Nat.Prime 9623 := by norm_num
private theorem certP81534447257 : Nat.Prime 81534447257 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 29, 59, 619, 9623]
  · decide
  · simp [certP2, certP29, certP59, certP619, certP9623]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2023 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2023*q^2) := by
  apply repeatCertificate 2023 1 2023 482254 1632 168962983 3 [(2,4), (13,1), (157,1), (67061,1), (99017,1), (499157,1), (81534447257,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP157, certP67061, certP99017, certP499157, certP81534447257]
  · decide +kernel
private theorem certP1123 : Nat.Prime 1123 := by norm_num
private theorem certP32198657 : Nat.Prime 32198657 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 1123]
  · decide
  · simp [certP2, certP7, certP1123]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14797 : Nat.Prime 14797 := by norm_num
private theorem certP36755749 : Nat.Prime 36755749 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 23, 14797]
  · decide
  · simp [certP2, certP3, certP23, certP14797]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2905595969 : Nat.Prime 2905595969 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 11, 67, 229, 269]
  · decide
  · simp [certP2, certP11, certP67, certP229, certP269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2024 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2024*q^2) := by
  apply repeatCertificate 2024 2 1012 241127 880 60689170432 7 [(53,1), (32198657,1), (36755749,1), (2905595969,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP53, certP32198657, certP36755749, certP2905595969]
  · decide +kernel
private theorem certP1709 : Nat.Prime 1709 := by norm_num
private theorem certP463807 : Nat.Prime 463807 := by norm_num
private theorem certP1855229 : Nat.Prime 1855229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 463807]
  · decide
  · simp [certP2, certP463807]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13267 : Nat.Prime 13267 := by norm_num
private theorem certP2122721 : Nat.Prime 2122721 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 13267]
  · decide
  · simp [certP2, certP5, certP13267]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1729799 : Nat.Prime 1729799 := by
  apply prime_of_lucas_residues _ 11 [2, 7, 7, 19, 929]
  · decide
  · simp [certP2, certP7, certP19, certP929]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15421898784931801 : Nat.Prime 15421898784931801 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 5, 5, 7, 2122721, 1729799]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP2122721, certP1729799]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2025 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2025*q^2) := by
  apply repeatCertificate 2025 1 2025 482254 1080 672605015625 4 [(2,4), (1709,1), (1855229,1), (15421898784931801,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1709, certP1855229, certP15421898784931801]
  · decide +kernel
private theorem certP177109 : Nat.Prime 177109 := by norm_num
private theorem certP48761 : Nat.Prime 48761 := by norm_num
private theorem certP128857 : Nat.Prime 128857 := by norm_num
private theorem certP157733 : Nat.Prime 157733 := by norm_num
private theorem certP659 : Nat.Prime 659 := by norm_num
private theorem certP2091667 : Nat.Prime 2091667 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 23, 23, 659]
  · decide
  · simp [certP2, certP3, certP23, certP659]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5014869114617547601833303533 : Nat.Prime 5014869114617547601833303533 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 19, 139, 229, 48761, 128857, 157733, 2091667]
  · decide
  · simp [certP2, certP19, certP139, certP229, certP48761, certP128857, certP157733, certP2091667]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2026 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2026*q^2) := by
  apply repeatCertificate 2026 2 1013 241127 1012 1013 1 [(2,4), (177109,1), (5014869114617547601833303533,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP177109, certP5014869114617547601833303533]
  · decide +kernel
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP1489 : Nat.Prime 1489 := by norm_num
private theorem certP4419353 : Nat.Prime 4419353 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 53, 1489]
  · decide
  · simp [certP2, certP7, certP53, certP1489]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17341 : Nat.Prime 17341 := by norm_num
private theorem certP26011501 : Nat.Prime 26011501 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 5, 17341]
  · decide
  · simp [certP2, certP3, certP5, certP17341]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2809242109 : Nat.Prime 2809242109 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 26011501]
  · decide
  · simp [certP2, certP3, certP26011501]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2287 : Nat.Prime 2287 := by norm_num
private theorem certP27397 : Nat.Prime 27397 := by norm_num
private theorem certP58771 : Nat.Prime 58771 := by norm_num
private theorem certP88377863087257 : Nat.Prime 88377863087257 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 2287, 27397, 58771]
  · decide
  · simp [certP2, certP3, certP2287, certP27397, certP58771]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2027 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2027*q^2) := by
  apply repeatCertificate 2027 1 2027 482254 2026 2027 1 [(2,4), (257,1), (317,1), (4419353,1), (2809242109,1), (88377863087257,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP257, certP317, certP4419353, certP2809242109, certP88377863087257]
  · decide +kernel
private theorem certP8803 : Nat.Prime 8803 := by norm_num
private theorem certP11443 : Nat.Prime 11443 := by norm_num
private theorem certP402930917 : Nat.Prime 402930917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 8803, 11443]
  · decide
  · simp [certP2, certP8803, certP11443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP152461 : Nat.Prime 152461 := by norm_num
private theorem certP1093 : Nat.Prime 1093 := by norm_num
private theorem certP1357507 : Nat.Prime 1357507 := by
  apply prime_of_lucas_residues _ 13 [2, 3, 3, 3, 23, 1093]
  · decide
  · simp [certP2, certP3, certP23, certP1093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8145043 : Nat.Prime 8145043 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 1357507]
  · decide
  · simp [certP2, certP3, certP1357507]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28437252078846701 : Nat.Prime 28437252078846701 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 229, 152461, 8145043]
  · decide
  · simp [certP2, certP5, certP229, certP152461, certP8145043]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2028 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2028*q^2) := by
  apply repeatCertificate 2028 2 1014 241127 624 600532268544 9 [(402930917,1), (28437252078846701,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP402930917, certP28437252078846701]
  · decide +kernel
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP4807531 : Nat.Prime 4807531 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5, 7, 13, 587]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP13, certP587]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1204709578229 : Nat.Prime 1204709578229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 61, 79, 4807531]
  · decide
  · simp [certP2, certP13, certP61, certP79, certP4807531]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1811 : Nat.Prime 1811 := by norm_num
private theorem certP31907 : Nat.Prime 31907 := by norm_num
private theorem certP24887461 : Nat.Prime 24887461 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 13, 31907]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP31907]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3690068620862513 : Nat.Prime 3690068620862513 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 7, 17, 43, 1811, 24887461]
  · decide
  · simp [certP2, certP7, certP17, certP43, certP1811, certP24887461]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28717678136714733521918610421421 : Nat.Prime 28717678136714733521918610421421 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 17, 19, 1204709578229, 3690068620862513]
  · decide
  · simp [certP2, certP5, certP17, certP19, certP1204709578229, certP3690068620862513]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2029 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2029*q^2) := by
  apply repeatCertificate 2029 1 2029 482254 2028 2029 1 [(2,4), (5,5), (28717678136714733521918610421421,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP28717678136714733521918610421421]
  · decide +kernel
private theorem certP4643 : Nat.Prime 4643 := by norm_num
private theorem certP3732973 : Nat.Prime 3732973 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 67, 4643]
  · decide
  · simp [certP2, certP3, certP67, certP4643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14931893 : Nat.Prime 14931893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3732973]
  · decide
  · simp [certP2, certP3732973]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP769 : Nat.Prime 769 := by norm_num
private theorem certP3329 : Nat.Prime 3329 := by norm_num
private theorem certP258847 : Nat.Prime 258847 := by norm_num
private theorem certP1723403327 : Nat.Prime 1723403327 := by
  apply prime_of_lucas_residues _ 5 [2, 3329, 258847]
  · decide
  · simp [certP2, certP3329, certP258847]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15055375720139681 : Nat.Prime 15055375720139681 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 71, 769, 1723403327]
  · decide
  · simp [certP2, certP5, certP71, certP769, certP1723403327]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2030 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2030*q^2) := by
  apply repeatCertificate 2030 2 1015 241127 672 2437015 5 [(2,4), (13,1), (257,2), (14931893,1), (15055375720139681,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP257, certP14931893, certP15055375720139681]
  · decide +kernel
private theorem certP539509 : Nat.Prime 539509 := by norm_num
private theorem certP102013 : Nat.Prime 102013 := by norm_num
private theorem certP147011 : Nat.Prime 147011 := by norm_num
private theorem certP1176089 : Nat.Prime 1176089 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 147011]
  · decide
  · simp [certP2, certP147011]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5461757317 : Nat.Prime 5461757317 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 43, 1176089]
  · decide
  · simp [certP2, certP3, certP43, certP1176089]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2411 : Nat.Prime 2411 := by norm_num
private theorem certP8641 : Nat.Prime 8641 := by norm_num
private theorem certP127875722239 : Nat.Prime 127875722239 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 11, 31, 2411, 8641]
  · decide
  · simp [certP2, certP3, certP11, certP31, certP2411, certP8641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP502866836355972868389361 : Nat.Prime 502866836355972868389361 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 3, 5, 5461757317, 127875722239]
  · decide
  · simp [certP2, certP3, certP5, certP5461757317, certP127875722239]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2031 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2031*q^2) := by
  apply repeatCertificate 2031 1 2031 482254 1352 2031 1 [(2,4), (539509,1), (102013,1), (502866836355972868389361,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP539509, certP102013, certP502866836355972868389361]
  · decide +kernel
private theorem certP20887 : Nat.Prime 20887 := by norm_num
private theorem certP12114461 : Nat.Prime 12114461 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 29, 20887]
  · decide
  · simp [certP2, certP5, certP29, certP20887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP66863 : Nat.Prime 66863 := by norm_num
private theorem certP152447641 : Nat.Prime 152447641 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 5, 19, 66863]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP66863]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7317486769 : Nat.Prime 7317486769 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 152447641]
  · decide
  · simp [certP2, certP3, certP152447641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3019 : Nat.Prime 3019 := by norm_num
private theorem certP4951 : Nat.Prime 4951 := by norm_num
private theorem certP1742753 : Nat.Prime 1742753 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 11, 4951]
  · decide
  · simp [certP2, certP11, certP4951]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP610319071613 : Nat.Prime 610319071613 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 29, 3019, 1742753]
  · decide
  · simp [certP2, certP29, certP3019, certP1742753]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2032 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2032*q^2) := by
  apply repeatCertificate 2032 2 1016 241127 1008 266338304 7 [(12114461,1), (7317486769,1), (610319071613,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP12114461, certP7317486769, certP610319071613]
  · decide +kernel
private theorem certP73433 : Nat.Prime 73433 := by norm_num
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP467 : Nat.Prime 467 := by norm_num
private theorem certP1529226059 : Nat.Prime 1529226059 := by
  apply prime_of_lucas_residues _ 2 [2, 17, 19, 37, 137, 467]
  · decide
  · simp [certP2, certP17, certP19, certP37, certP137, certP467]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP809 : Nat.Prime 809 := by norm_num
private theorem certP1523 : Nat.Prime 1523 := by norm_num
private theorem certP25098019591 : Nat.Prime 25098019591 := by
  apply prime_of_lucas_residues _ 14 [2, 3, 5, 7, 97, 809, 1523]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP97, certP809, certP1523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP702744548549 : Nat.Prime 702744548549 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 25098019591]
  · decide
  · simp [certP2, certP7, certP25098019591]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1009280084248972936083639726761 : Nat.Prime 1009280084248972936083639726761 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 11, 17, 23, 53, 103, 1529226059, 702744548549]
  · decide
  · simp [certP2, certP5, certP11, certP17, certP23, certP53, certP103, certP1529226059, certP702744548549]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2033 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2033*q^2) := by
  apply repeatCertificate 2033 1 2033 482254 1908 2033 1 [(2,4), (73433,1), (1009280084248972936083639726761,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73433, certP1009280084248972936083639726761]
  · decide +kernel
private theorem certP40361 : Nat.Prime 40361 := by norm_num
private theorem certP23831 : Nat.Prime 23831 := by norm_num
private theorem certP113387899 : Nat.Prime 113387899 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 13, 61, 23831]
  · decide
  · simp [certP2, certP3, certP13, certP61, certP23831]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP443 : Nat.Prime 443 := by norm_num
private theorem certP558881 : Nat.Prime 558881 := by norm_num
private theorem certP1485505699 : Nat.Prime 1485505699 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 443, 558881]
  · decide
  · simp [certP2, certP3, certP443, certP558881]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2448113391953 : Nat.Prime 2448113391953 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 103, 1485505699]
  · decide
  · simp [certP2, certP103, certP1485505699]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP438586565763156399260261 : Nat.Prime 438586565763156399260261 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 79, 113387899, 2448113391953]
  · decide
  · simp [certP2, certP5, certP79, certP113387899, certP2448113391953]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2034 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2034*q^2) := by
  apply repeatCertificate 2034 2 1017 241127 672 82377 3 [(2,4), (5,2), (13,1), (40361,1), (438586565763156399260261,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP40361, certP438586565763156399260261]
  · decide +kernel
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP2857 : Nat.Prime 2857 := by norm_num
private theorem certP1279937 : Nat.Prime 1279937 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 2, 7, 2857]
  · decide
  · simp [certP2, certP7, certP2857]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP349 : Nat.Prime 349 := by norm_num
private theorem certP3461 : Nat.Prime 3461 := by norm_num
private theorem certP2415779 : Nat.Prime 2415779 := by
  apply prime_of_lucas_residues _ 2 [2, 349, 3461]
  · decide
  · simp [certP2, certP349, certP3461]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP46171 : Nat.Prime 46171 := by norm_num
private theorem certP787907 : Nat.Prime 787907 := by norm_num
private theorem certP42546979 : Nat.Prime 42546979 := by
  apply prime_of_lucas_residues _ 13 [2, 3, 3, 3, 787907]
  · decide
  · simp [certP2, certP3, certP787907]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP35359858213363 : Nat.Prime 35359858213363 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 46171, 42546979]
  · decide
  · simp [certP2, certP3, certP46171, certP42546979]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP683372823318558838217 : Nat.Prime 683372823318558838217 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2415779, 35359858213363]
  · decide
  · simp [certP2, certP2415779, certP35359858213363]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2035 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2035*q^2) := by
  apply repeatCertificate 2035 1 2035 482254 1440 1271875 5 [(2,4), (233,1), (257,1), (1279937,1), (683372823318558838217,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP233, certP257, certP1279937, certP683372823318558838217]
  · decide +kernel
private theorem certP857 : Nat.Prime 857 := by norm_num
private theorem certP331 : Nat.Prime 331 := by norm_num
private theorem certP126457 : Nat.Prime 126457 := by norm_num
private theorem certP1004574409 : Nat.Prime 1004574409 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 331, 126457]
  · decide
  · simp [certP2, certP3, certP331, certP126457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12054892909 : Nat.Prime 12054892909 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1004574409]
  · decide
  · simp [certP2, certP3, certP1004574409]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2677 : Nat.Prime 2677 := by norm_num
private theorem certP97499 : Nat.Prime 97499 := by norm_num
private theorem certP133813 : Nat.Prime 133813 := by norm_num
private theorem certP69851676760199 : Nat.Prime 69851676760199 := by
  apply prime_of_lucas_residues _ 11 [2, 2677, 97499, 133813]
  · decide
  · simp [certP2, certP2677, certP97499, certP133813]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37719905450507461 : Nat.Prime 37719905450507461 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 3, 3, 5, 69851676760199]
  · decide
  · simp [certP2, certP3, certP5, certP69851676760199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2036 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2036*q^2) := by
  apply repeatCertificate 2036 2 1018 241127 1016 260608 9 [(5,1), (29,1), (857,1), (12054892909,1), (37719905450507461,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP29, certP857, certP12054892909, certP37719905450507461]
  · decide +kernel
private theorem certP4670957 : Nat.Prime 4670957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 31, 139, 271]
  · decide
  · simp [certP2, certP31, certP139, certP271]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP415273 : Nat.Prime 415273 := by norm_num
private theorem certP51493853 : Nat.Prime 51493853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 31, 415273]
  · decide
  · simp [certP2, certP31, certP415273]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP307187 : Nat.Prime 307187 := by norm_num
private theorem certP84701 : Nat.Prime 84701 := by norm_num
private theorem certP10672327 : Nat.Prime 10672327 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 7, 84701]
  · decide
  · simp [certP2, certP3, certP7, certP84701]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5485576079 : Nat.Prime 5485576079 := by
  apply prime_of_lucas_residues _ 7 [2, 257, 10672327]
  · decide
  · simp [certP2, certP257, certP10672327]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP43884608633 : Nat.Prime 43884608633 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5485576079]
  · decide
  · simp [certP2, certP5485576079]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP970616251594466713 : Nat.Prime 970616251594466713 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 307187, 43884608633]
  · decide
  · simp [certP2, certP3, certP307187, certP43884608633]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2037 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2037*q^2) := by
  apply repeatCertificate 2037 1 2037 482254 1152 164997 5 [(2,4), (4670957,1), (51493853,1), (970616251594466713,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP4670957, certP51493853, certP970616251594466713]
  · decide +kernel
private theorem certP266177 : Nat.Prime 266177 := by norm_num
private theorem certP5938408871 : Nat.Prime 5938408871 := by
  apply prime_of_lucas_residues _ 13 [2, 5, 23, 97, 266177]
  · decide
  · simp [certP2, certP5, certP23, certP97, certP266177]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22779736429157 : Nat.Prime 22779736429157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 137, 5938408871]
  · decide
  · simp [certP2, certP7, certP137, certP5938408871]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6217 : Nat.Prime 6217 := by norm_num
private theorem certP53201 : Nat.Prime 53201 := by norm_num
private theorem certP121054725823 : Nat.Prime 121054725823 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 61, 6217, 53201]
  · decide
  · simp [certP2, certP3, certP61, certP6217, certP53201]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP484218903293 : Nat.Prime 484218903293 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 121054725823]
  · decide
  · simp [certP2, certP121054725823]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1078981108456565557 : Nat.Prime 1078981108456565557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 11, 17, 331, 484218903293]
  · decide
  · simp [certP2, certP3, certP11, certP17, certP331, certP484218903293]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2038 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2038*q^2) := by
  apply repeatCertificate 2038 2 1019 241127 1018 1019 1 [(2,4), (37,1), (22779736429157,1), (1078981108456565557,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP22779736429157, certP1078981108456565557]
  · decide +kernel
private theorem certP3529 : Nat.Prime 3529 := by norm_num
private theorem certP389 : Nat.Prime 389 := by norm_num
private theorem certP827 : Nat.Prime 827 := by norm_num
private theorem certP1231 : Nat.Prime 1231 := by norm_num
private theorem certP255767 : Nat.Prime 255767 := by norm_num
private theorem certP816169 : Nat.Prime 816169 := by norm_num
private theorem certP7397755817 : Nat.Prime 7397755817 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 103, 816169]
  · decide
  · simp [certP2, certP11, certP103, certP816169]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21369591764064235781471443 : Nat.Prime 21369591764064235781471443 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 43, 43, 827, 1231, 255767, 7397755817]
  · decide
  · simp [certP2, certP3, certP43, certP827, certP1231, certP255767, certP7397755817]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP399013017418607410511634783697 : Nat.Prime 399013017418607410511634783697 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 3, 389, 21369591764064235781471443]
  · decide
  · simp [certP2, certP3, certP389, certP21369591764064235781471443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2039 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2039*q^2) := by
  apply repeatCertificate 2039 1 2039 482254 2038 2039 1 [(2,4), (5,1), (13,1), (3529,1), (399013017418607410511634783697,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP3529, certP399013017418607410511634783697]
  · decide +kernel
private theorem certP247201 : Nat.Prime 247201 := by norm_num
private theorem certP639833 : Nat.Prime 639833 := by norm_num
private theorem certP14401 : Nat.Prime 14401 := by norm_num
private theorem certP236549 : Nat.Prime 236549 := by norm_num
private theorem certP354823501 : Nat.Prime 354823501 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 5, 5, 236549]
  · decide
  · simp [certP2, certP3, certP5, certP236549]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP541640203217507 : Nat.Prime 541640203217507 := by
  apply prime_of_lucas_residues _ 2 [2, 53, 14401, 354823501]
  · decide
  · simp [certP2, certP53, certP14401, certP354823501]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8843901238135454297 : Nat.Prime 8843901238135454297 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 157, 541640203217507]
  · decide
  · simp [certP2, certP13, certP157, certP541640203217507]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2040 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2040*q^2) := by
  apply repeatCertificate 2040 2 1020 241127 512 4177920 7 [(247201,1), (639833,1), (8843901238135454297,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP247201, certP639833, certP8843901238135454297]
  · decide +kernel
private theorem certP1619 : Nat.Prime 1619 := by norm_num
private theorem certP9781 : Nat.Prime 9781 := by norm_num
private theorem certP1917077 : Nat.Prime 1917077 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 7, 9781]
  · decide
  · simp [certP2, certP7, certP9781]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP211859 : Nat.Prime 211859 := by norm_num
private theorem certP121577 : Nat.Prime 121577 := by norm_num
private theorem certP313553 : Nat.Prime 313553 := by norm_num
private theorem certP1372349990917 : Nat.Prime 1372349990917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 121577, 313553]
  · decide
  · simp [certP2, certP3, certP121577, certP313553]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP581489393451369407 : Nat.Prime 581489393451369407 := by
  apply prime_of_lucas_residues _ 5 [2, 211859, 1372349990917]
  · decide
  · simp [certP2, certP211859, certP1372349990917]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP144383707678718024090075667281 : Nat.Prime 144383707678718024090075667281 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 1619, 1917077, 581489393451369407]
  · decide
  · simp [certP2, certP5, certP1619, certP1917077, certP581489393451369407]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2041 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2041*q^2) := by
  apply repeatCertificate 2041 1 2041 482254 1872 58293001 5 [(2,4), (17,1), (144383707678718024090075667281,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP144383707678718024090075667281]
  · decide +kernel
private theorem certP1297 : Nat.Prime 1297 := by norm_num
private theorem certP1787 : Nat.Prime 1787 := by norm_num
private theorem certP185419121 : Nat.Prime 185419121 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 1297, 1787]
  · decide
  · simp [certP2, certP5, certP1297, certP1787]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1229 : Nat.Prime 1229 := by norm_num
private theorem certP4704613 : Nat.Prime 4704613 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 11, 29, 1229]
  · decide
  · simp [certP2, certP3, certP11, certP29, certP1229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP433 : Nat.Prime 433 := by norm_num
private theorem certP26263 : Nat.Prime 26263 := by norm_num
private theorem certP103093 : Nat.Prime 103093 := by norm_num
private theorem certP1649489 : Nat.Prime 1649489 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 103093]
  · decide
  · simp [certP2, certP103093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP225093471837973 : Nat.Prime 225093471837973 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 433, 26263, 1649489]
  · decide
  · simp [certP2, certP3, certP433, certP26263, certP1649489]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12707732085888740033389 : Nat.Prime 12707732085888740033389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 4704613, 225093471837973]
  · decide
  · simp [certP2, certP3, certP4704613, certP225093471837973]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2042 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2042*q^2) := by
  apply repeatCertificate 2042 2 1021 241127 1020 1021 1 [(2,4), (389,1), (185419121,1), (12707732085888740033389,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP389, certP185419121, certP12707732085888740033389]
  · decide +kernel
private theorem certP8293 : Nat.Prime 8293 := by norm_num
private theorem certP13309 : Nat.Prime 13309 := by norm_num
private theorem certP1499 : Nat.Prime 1499 := by norm_num
private theorem certP38791 : Nat.Prime 38791 := by norm_num
private theorem certP1493 : Nat.Prime 1493 := by norm_num
private theorem certP45605179 : Nat.Prime 45605179 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 1493, 1697]
  · decide
  · simp [certP2, certP3, certP1493, certP1697]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1276945013 : Nat.Prime 1276945013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 45605179]
  · decide
  · simp [certP2, certP7, certP45605179]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP693475635989963 : Nat.Prime 693475635989963 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 38791, 1276945013]
  · decide
  · simp [certP2, certP7, certP38791, certP1276945013]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP241987776719896428759157 : Nat.Prime 241987776719896428759157 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 19, 1021, 1499, 693475635989963]
  · decide
  · simp [certP2, certP3, certP19, certP1021, certP1499, certP693475635989963]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2043 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2043*q^2) := by
  apply repeatCertificate 2043 1 2043 482254 1356 165483 3 [(2,4), (13,1), (8293,1), (13309,1), (241987776719896428759157,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP8293, certP13309, certP241987776719896428759157]
  · decide +kernel
private theorem certP21617 : Nat.Prime 21617 := by norm_num
private theorem certP20521 : Nat.Prime 20521 := by norm_num
private theorem certP23629 : Nat.Prime 23629 := by norm_num
private theorem certP1481 : Nat.Prime 1481 := by norm_num
private theorem certP1873 : Nat.Prime 1873 := by norm_num
private theorem certP88765217 : Nat.Prime 88765217 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 1481, 1873]
  · decide
  · simp [certP2, certP1481, certP1873]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP382100285997825242507501 : Nat.Prime 382100285997825242507501 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 5, 5, 5, 5, 53, 67, 20521, 23629, 88765217]
  · decide
  · simp [certP2, certP5, certP53, certP67, certP20521, certP23629, certP88765217]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2044 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2044*q^2) := by
  apply repeatCertificate 2044 2 1022 241127 864 261632 9 [(5,3), (41,1), (21617,1), (382100285997825242507501,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP41, certP21617, certP382100285997825242507501]
  · decide +kernel
private theorem certP4517 : Nat.Prime 4517 := by norm_num
private theorem certP9601 : Nat.Prime 9601 := by norm_num
private theorem certP14489 : Nat.Prime 14489 := by norm_num
private theorem certP4810349 : Nat.Prime 4810349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 83, 14489]
  · decide
  · simp [certP2, certP83, certP14489]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24631 : Nat.Prime 24631 := by norm_num
private theorem certP937 : Nat.Prime 937 := by norm_num
private theorem certP19528920269 : Nat.Prime 19528920269 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 11, 13, 83, 439, 937]
  · decide
  · simp [certP2, certP11, certP13, certP83, certP439, certP937]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1977941226119278769 : Nat.Prime 1977941226119278769 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 257, 24631, 19528920269]
  · decide
  · simp [certP2, certP257, certP24631, certP19528920269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2045 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2045*q^2) := by
  apply repeatCertificate 2045 1 2045 482254 1632 2045 1 [(2,4), (113,1), (4517,1), (9601,1), (4810349,1), (1977941226119278769,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP4517, certP9601, certP4810349, certP1977941226119278769]
  · decide +kernel
private theorem certP761543 : Nat.Prime 761543 := by norm_num
private theorem certP37898948939 : Nat.Prime 37898948939 := by
  apply prime_of_lucas_residues _ 2 [2, 149, 167, 761543]
  · decide
  · simp [certP2, certP149, certP167, certP761543]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33654266657833 : Nat.Prime 33654266657833 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 37, 37898948939]
  · decide
  · simp [certP2, certP3, certP37, certP37898948939]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2503 : Nat.Prime 2503 := by norm_num
private theorem certP12011 : Nat.Prime 12011 := by norm_num
private theorem certP9379822297 : Nat.Prime 9379822297 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 13, 2503, 12011]
  · decide
  · simp [certP2, certP3, certP13, certP2503, certP12011]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP56278933783 : Nat.Prime 56278933783 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 9379822297]
  · decide
  · simp [certP2, certP3, certP9379822297]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP337673602699 : Nat.Prime 337673602699 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 56278933783]
  · decide
  · simp [certP2, certP3, certP56278933783]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33767360269901 : Nat.Prime 33767360269901 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 337673602699]
  · decide
  · simp [certP2, certP5, certP337673602699]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP153168746184270937 : Nat.Prime 153168746184270937 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 3, 7, 33767360269901]
  · decide
  · simp [certP2, certP3, certP7, certP33767360269901]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2046 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2046*q^2) := by
  apply repeatCertificate 2046 2 1023 241127 600 82863 5 [(2,4), (33654266657833,1), (153168746184270937,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP33654266657833, certP153168746184270937]
  · decide +kernel
private theorem certP48221 : Nat.Prime 48221 := by norm_num
private theorem certP1471 : Nat.Prime 1471 := by norm_num
private theorem certP35437 : Nat.Prime 35437 := by norm_num
private theorem certP278675363143 : Nat.Prime 278675363143 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 3, 3, 11, 1471, 35437]
  · decide
  · simp [certP2, certP3, certP11, certP1471, certP35437]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1051 : Nat.Prime 1051 := by norm_num
private theorem certP2837 : Nat.Prime 2837 := by norm_num
private theorem certP3092510342417 : Nat.Prime 3092510342417 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 11, 71, 83, 1051, 2837]
  · decide
  · simp [certP2, certP11, certP71, certP83, certP1051, certP2837]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP34575564169760549786409464631233 : Nat.Prime 34575564169760549786409464631233 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 13, 48221, 278675363143, 3092510342417]
  · decide
  · simp [certP2, certP13, certP48221, certP278675363143, certP3092510342417]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2047 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2047*q^2) := by
  apply repeatCertificate 2047 1 2047 482254 1936 2047 1 [(2,4), (37,1), (61,1), (34575564169760549786409464631233,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP61, certP34575564169760549786409464631233]
  · decide +kernel
private theorem certP1049 : Nat.Prime 1049 := by norm_num
private theorem certP1733 : Nat.Prime 1733 := by norm_num
private theorem certP212981 : Nat.Prime 212981 := by norm_num
private theorem certP540971741 : Nat.Prime 540971741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 127, 212981]
  · decide
  · simp [certP2, certP5, certP127, certP212981]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP25473277340209 : Nat.Prime 25473277340209 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 3, 3, 109, 540971741]
  · decide
  · simp [certP2, certP3, certP109, certP540971741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP101893109360837 : Nat.Prime 101893109360837 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 25473277340209]
  · decide
  · simp [certP2, certP25473277340209]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2048 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2048*q^2) := by
  apply repeatCertificate 2048 2 1024 241127 1024 1125899906842624 5 [(73,1), (1049,1), (1733,1), (101893109360837,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP73, certP1049, certP1733, certP101893109360837]
  · decide +kernel
theorem range1985_2048 (s : ℕ) (lo : 1985 ≤ s) (hi : s ≤ 2048) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row1985
  · exact row1986
  · exact row1987
  · exact row1988
  · exact row1989
  · exact row1990
  · exact row1991
  · exact row1992
  · exact row1993
  · exact row1994
  · exact row1995
  · exact row1996
  · exact row1997
  · exact row1998
  · exact row1999
  · exact row2000
  · exact row2001
  · exact row2002
  · exact row2003
  · exact row2004
  · exact row2005
  · exact row2006
  · exact row2007
  · exact row2008
  · exact row2009
  · exact row2010
  · exact row2011
  · exact row2012
  · exact row2013
  · exact row2014
  · exact row2015
  · exact row2016
  · exact row2017
  · exact row2018
  · exact row2019
  · exact row2020
  · exact row2021
  · exact row2022
  · exact row2023
  · exact row2024
  · exact row2025
  · exact row2026
  · exact row2027
  · exact row2028
  · exact row2029
  · exact row2030
  · exact row2031
  · exact row2032
  · exact row2033
  · exact row2034
  · exact row2035
  · exact row2036
  · exact row2037
  · exact row2038
  · exact row2039
  · exact row2040
  · exact row2041
  · exact row2042
  · exact row2043
  · exact row2044
  · exact row2045
  · exact row2046
  · exact row2047
  · exact row2048
end TotientCounterexample.RepeatedRange_1985_2048
#print axioms TotientCounterexample.RepeatedRange_1985_2048.range1985_2048
