import Repeated
namespace TotientCounterexample.RepeatedRange_385_448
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
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP65179 : Nat.Prime 65179 := by norm_num
private theorem certP230733661 : Nat.Prime 230733661 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 59, 65179]
  · decide
  · simp [certP2, certP3, certP5, certP59, certP65179]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP179 : Nat.Prime 179 := by norm_num
private theorem certP31181 : Nat.Prime 31181 := by norm_num
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP210943 : Nat.Prime 210943 := by norm_num
private theorem certP713831113 : Nat.Prime 713831113 := by
  apply prime_of_lucas_residues _ 20 [2, 2, 2, 3, 3, 47, 210943]
  · decide
  · simp [certP2, certP3, certP47, certP210943]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16159818911643304873 : Nat.Prime 16159818911643304873 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 13, 13, 179, 31181, 713831113]
  · decide
  · simp [certP2, certP3, certP13, certP179, certP31181, certP713831113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row385 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (385*q^2) := by
  apply repeatCertificate 385 1 385 482254 240 240625 5 [(2,4), (13,1), (230733661,1), (16159818911643304873,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP230733661, certP16159818911643304873]
  · decide +kernel
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP6733 : Nat.Prime 6733 := by norm_num
private theorem certP13469 : Nat.Prime 13469 := by norm_num
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP2239 : Nat.Prime 2239 := by norm_num
private theorem certP336521701 : Nat.Prime 336521701 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 5, 167, 2239]
  · decide
  · simp [certP2, certP3, certP5, certP167, certP2239]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP9403 : Nat.Prime 9403 := by norm_num
private theorem certP68040109 : Nat.Prime 68040109 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 3, 67, 9403]
  · decide
  · simp [certP2, certP3, certP67, certP9403]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1311268980649 : Nat.Prime 1311268980649 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 11, 73, 68040109]
  · decide
  · simp [certP2, certP3, certP11, certP73, certP68040109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row386 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (386*q^2) := by
  apply repeatCertificate 386 2 193 241127 192 193 1 [(2,4), (29,1), (6733,1), (13469,1), (336521701,1), (1311268980649,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP6733, certP13469, certP336521701, certP1311268980649]
  · decide +kernel
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP812213 : Nat.Prime 812213 := by norm_num
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP1069 : Nat.Prime 1069 := by norm_num
private theorem certP16619 : Nat.Prime 16619 := by norm_num
private theorem certP129469 : Nat.Prime 129469 := by norm_num
private theorem certP1294691 : Nat.Prime 1294691 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 129469]
  · decide
  · simp [certP2, certP5, certP129469]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1320584821 : Nat.Prime 1320584821 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 5, 17, 1294691]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP1294691]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP380351811689508714973 : Nat.Prime 380351811689508714973 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 193, 1069, 16619, 1320584821]
  · decide
  · simp [certP2, certP3, certP7, certP193, certP1069, certP16619, certP1320584821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row387 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (387*q^2) := by
  apply repeatCertificate 387 1 387 482254 252 2539107 5 [(2,4), (17,1), (812213,1), (380351811689508714973,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP812213, certP380351811689508714973]
  · decide +kernel
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP8971 : Nat.Prime 8971 := by norm_num
private theorem certP430819 : Nat.Prime 430819 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP7283 : Nat.Prime 7283 := by norm_num
private theorem certP354911 : Nat.Prime 354911 := by norm_num
private theorem certP196063524899677 : Nat.Prime 196063524899677 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 7, 7, 43, 7283, 354911]
  · decide
  · simp [certP2, certP3, certP7, certP43, certP7283, certP354911]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3031045826974026578994293 : Nat.Prime 3031045826974026578994293 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 8971, 430819, 196063524899677]
  · decide
  · simp [certP2, certP8971, certP430819, certP196063524899677]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5637745238171689436929384981 : Nat.Prime 5637745238171689436929384981 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 31, 3031045826974026578994293]
  · decide
  · simp [certP2, certP3, certP5, certP31, certP3031045826974026578994293]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row388 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (388*q^2) := by
  apply repeatCertificate 388 2 194 241127 192 49664 9 [(13,1), (5637745238171689436929384981,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP5637745238171689436929384981]
  · decide +kernel
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP14389 : Nat.Prime 14389 := by norm_num
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP2843 : Nat.Prime 2843 := by norm_num
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP77041 : Nat.Prime 77041 := by norm_num
private theorem certP914322589 : Nat.Prime 914322589 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 23, 43, 77041]
  · decide
  · simp [certP2, certP3, certP23, certP43, certP77041]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4486789759044520999 : Nat.Prime 4486789759044520999 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 7, 7, 19, 103, 2843, 914322589]
  · decide
  · simp [certP2, certP3, certP7, certP19, certP103, certP2843, certP914322589]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP171214228119348556760028373 : Nat.Prime 171214228119348556760028373 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 3, 13, 17, 14389, 4486789759044520999]
  · decide
  · simp [certP2, certP3, certP13, certP17, certP14389, certP4486789759044520999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row389 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (389*q^2) := by
  apply repeatCertificate 389 1 389 482254 388 389 1 [(2,4), (5,1), (17,1), (73,1), (113,1), (171214228119348556760028373,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP17, certP73, certP113, certP171214228119348556760028373]
  · decide +kernel
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP68281 : Nat.Prime 68281 := by norm_num
private theorem certP1223 : Nat.Prime 1223 := by norm_num
private theorem certP15776701 : Nat.Prime 15776701 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 43, 1223]
  · decide
  · simp [certP2, certP3, certP5, certP43, certP1223]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP3889 : Nat.Prime 3889 := by norm_num
private theorem certP18413 : Nat.Prime 18413 := by norm_num
private theorem certP19504343371033 : Nat.Prime 19504343371033 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 13, 97, 3889, 18413]
  · decide
  · simp [certP2, certP3, certP13, certP97, certP3889, certP18413]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row390 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (390*q^2) := by
  apply repeatCertificate 390 2 195 241127 96 15795 5 [(2,4), (277,1), (68281,1), (15776701,1), (19504343371033,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP277, certP68281, certP15776701, certP19504343371033]
  · decide +kernel
private theorem certP5813 : Nat.Prime 5813 := by norm_num
private theorem certP28297 : Nat.Prime 28297 := by norm_num
private theorem certP221813 : Nat.Prime 221813 := by norm_num
private theorem certP50213139689 : Nat.Prime 50213139689 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 28297, 221813]
  · decide
  · simp [certP2, certP28297, certP221813]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1167555924048629 : Nat.Prime 1167555924048629 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5813, 50213139689]
  · decide
  · simp [certP2, certP5813, certP50213139689]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP719 : Nat.Prime 719 := by norm_num
private theorem certP6803 : Nat.Prime 6803 := by norm_num
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP523 : Nat.Prime 523 := by norm_num
private theorem certP18802897 : Nat.Prime 18802897 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 2, 3, 7, 107, 523]
  · decide
  · simp [certP2, certP3, certP7, certP107, certP523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP76152552581097613 : Nat.Prime 76152552581097613 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 23, 719, 6803, 18802897]
  · decide
  · simp [certP2, certP3, certP23, certP719, certP6803, certP18802897]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row391 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (391*q^2) := by
  apply repeatCertificate 391 1 391 482254 352 391 1 [(2,4), (1167555924048629,1), (76152552581097613,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1167555924048629, certP76152552581097613]
  · decide +kernel
private theorem certP457 : Nat.Prime 457 := by norm_num
private theorem certP358229 : Nat.Prime 358229 := by norm_num
private theorem certP8297 : Nat.Prime 8297 := by norm_num
private theorem certP3137 : Nat.Prime 3137 := by norm_num
private theorem certP105930217 : Nat.Prime 105930217 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 7, 67, 3137]
  · decide
  · simp [certP2, certP3, certP7, certP67, certP3137]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10546836125389 : Nat.Prime 10546836125389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 8297, 105930217]
  · decide
  · simp [certP2, certP3, certP8297, certP105930217]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row392 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (392*q^2) := by
  apply repeatCertificate 392 2 196 241127 168 7710244864 8 [(13,1), (17,1), (457,1), (358229,1), (10546836125389,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP17, certP457, certP358229, certP10546836125389]
  · decide +kernel
private theorem certP761 : Nat.Prime 761 := by norm_num
private theorem certP521 : Nat.Prime 521 := by norm_num
private theorem certP10799 : Nat.Prime 10799 := by norm_num
private theorem certP22505117 : Nat.Prime 22505117 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 521, 10799]
  · decide
  · simp [certP2, certP521, certP10799]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP191 : Nat.Prime 191 := by norm_num
private theorem certP239 : Nat.Prime 239 := by norm_num
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP29097377 : Nat.Prime 29097377 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 7, 7, 7, 11, 241]
  · decide
  · simp [certP2, certP7, certP11, certP241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP39863406491 : Nat.Prime 39863406491 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 137, 29097377]
  · decide
  · simp [certP2, certP5, certP137, certP29097377]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4640297839414530451 : Nat.Prime 4640297839414530451 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 5, 17, 191, 239, 39863406491]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP191, certP239, certP39863406491]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP38146353238489438985837433929761 : Nat.Prime 38146353238489438985837433929761 := by
  apply prime_of_lucas_residues _ 23 [2, 2, 2, 2, 2, 3, 5, 761, 22505117, 4640297839414530451]
  · decide
  · simp [certP2, certP3, certP5, certP761, certP22505117, certP4640297839414530451]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row393 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (393*q^2) := by
  apply repeatCertificate 393 1 393 482254 260 393 1 [(2,4), (38146353238489438985837433929761,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP38146353238489438985837433929761]
  · decide +kernel
private theorem certP857 : Nat.Prime 857 := by norm_num
private theorem certP13457 : Nat.Prime 13457 := by norm_num
private theorem certP70381 : Nat.Prime 70381 := by norm_num
private theorem certP122029 : Nat.Prime 122029 := by norm_num
private theorem certP807203 : Nat.Prime 807203 := by norm_num
private theorem certP29059309 : Nat.Prime 29059309 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 807203]
  · decide
  · simp [certP2, certP3, certP807203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP87553 : Nat.Prime 87553 := by norm_num
private theorem row394 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (394*q^2) := by
  apply repeatCertificate 394 2 197 241127 196 197 1 [(2,4), (5,1), (857,1), (13457,1), (70381,1), (122029,1), (29059309,1), (87553,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP857, certP13457, certP70381, certP122029, certP29059309, certP87553]
  · decide +kernel
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP3089 : Nat.Prime 3089 := by norm_num
private theorem certP1519789 : Nat.Prime 1519789 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 41, 3089]
  · decide
  · simp [certP2, certP3, certP41, certP3089]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP102810686273 : Nat.Prime 102810686273 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 7, 151, 1519789]
  · decide
  · simp [certP2, certP7, certP151, certP1519789]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP213023741957657 : Nat.Prime 213023741957657 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 37, 102810686273]
  · decide
  · simp [certP2, certP7, certP37, certP102810686273]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9199 : Nat.Prime 9199 := by norm_num
private theorem certP17657 : Nat.Prime 17657 := by norm_num
private theorem certP2922545036505973 : Nat.Prime 2922545036505973 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 17, 193, 457, 9199, 17657]
  · decide
  · simp [certP2, certP3, certP17, certP193, certP457, certP9199, certP17657]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row395 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (395*q^2) := by
  apply repeatCertificate 395 1 395 482254 312 395 1 [(2,4), (101,1), (213023741957657,1), (2922545036505973,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP101, certP213023741957657, certP2922545036505973]
  · decide +kernel
private theorem certP2521 : Nat.Prime 2521 := by norm_num
private theorem certP117787 : Nat.Prime 117787 := by norm_num
private theorem certP53710873 : Nat.Prime 53710873 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 19, 117787]
  · decide
  · simp [certP2, certP3, certP19, certP117787]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6469 : Nat.Prime 6469 := by norm_num
private theorem certP52515343 : Nat.Prime 52515343 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 11, 41, 6469]
  · decide
  · simp [certP2, certP3, certP11, certP41, certP6469]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP74361725689 : Nat.Prime 74361725689 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 59, 52515343]
  · decide
  · simp [certP2, certP3, certP59, certP52515343]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row396 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (396*q^2) := by
  apply repeatCertificate 396 2 198 241127 120 4105728 9 [(193,1), (241,1), (2521,1), (53710873,1), (74361725689,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP193, certP241, certP2521, certP53710873, certP74361725689]
  · decide +kernel
private theorem certP12101 : Nat.Prime 12101 := by norm_num
private theorem certP102299 : Nat.Prime 102299 := by norm_num
private theorem certP1371615580493 : Nat.Prime 1371615580493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 277, 12101, 102299]
  · decide
  · simp [certP2, certP277, certP12101, certP102299]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2399 : Nat.Prime 2399 := by norm_num
private theorem certP7268971 : Nat.Prime 7268971 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 101, 2399]
  · decide
  · simp [certP2, certP3, certP5, certP101, certP2399]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP227 : Nat.Prime 227 := by norm_num
private theorem certP2081 : Nat.Prime 2081 := by norm_num
private theorem certP18167131 : Nat.Prime 18167131 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 3, 5, 97, 2081]
  · decide
  · simp [certP2, certP3, certP5, certP97, certP2081]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP74230897267 : Nat.Prime 74230897267 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 227, 18167131]
  · decide
  · simp [certP2, certP3, certP227, certP18167131]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP296923589069 : Nat.Prime 296923589069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 74230897267]
  · decide
  · simp [certP2, certP74230897267]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP94966474158973031957 : Nat.Prime 94966474158973031957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 7268971, 296923589069]
  · decide
  · simp [certP2, certP11, certP7268971, certP296923589069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row397 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (397*q^2) := by
  apply repeatCertificate 397 1 397 482254 396 397 1 [(2,4), (1371615580493,1), (94966474158973031957,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1371615580493, certP94966474158973031957]
  · decide +kernel
private theorem certP809 : Nat.Prime 809 := by norm_num
private theorem certP657649 : Nat.Prime 657649 := by norm_num
private theorem certP5651 : Nat.Prime 5651 := by norm_num
private theorem certP206939 : Nat.Prime 206939 := by norm_num
private theorem certP222252487 : Nat.Prime 222252487 := by
  apply prime_of_lucas_residues _ 13 [2, 3, 179, 206939]
  · decide
  · simp [certP2, certP3, certP179, certP206939]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17335693987 : Nat.Prime 17335693987 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 13, 222252487]
  · decide
  · simp [certP2, certP3, certP13, certP222252487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3722632255380407 : Nat.Prime 3722632255380407 := by
  apply prime_of_lucas_residues _ 10 [2, 19, 5651, 17335693987]
  · decide
  · simp [certP2, certP19, certP5651, certP17335693987]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP189705339734185540721 : Nat.Prime 189705339734185540721 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 5, 7, 7, 13, 3722632255380407]
  · decide
  · simp [certP2, certP5, certP7, certP13, certP3722632255380407]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row398 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (398*q^2) := by
  apply repeatCertificate 398 2 199 241127 198 199 1 [(2,4), (13,1), (809,1), (657649,1), (189705339734185540721,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP809, certP657649, certP189705339734185540721]
  · decide +kernel
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP77803365421 : Nat.Prime 77803365421 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 3, 5, 11, 11, 11, 37, 67, 131]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP37, certP67, certP131]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20089 : Nat.Prime 20089 := by norm_num
private theorem certP926899 : Nat.Prime 926899 := by norm_num
private theorem certP325336921920193 : Nat.Prime 325336921920193 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 3, 7, 13, 20089, 926899]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP20089, certP926899]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row399 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (399*q^2) := by
  apply repeatCertificate 399 1 399 482254 216 32319 5 [(2,4), (5,2), (17,1), (29,1), (77803365421,1), (325336921920193,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP17, certP29, certP77803365421, certP325336921920193]
  · decide +kernel
private theorem certP51679 : Nat.Prime 51679 := by norm_num
private theorem certP2480593 : Nat.Prime 2480593 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 51679]
  · decide
  · simp [certP2, certP3, certP51679]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP263 : Nat.Prime 263 := by norm_num
private theorem certP3447931 : Nat.Prime 3447931 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 5, 19, 23, 263]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP23, certP263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9433 : Nat.Prime 9433 := by norm_num
private theorem certP21054457 : Nat.Prime 21054457 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 31, 9433]
  · decide
  · simp [certP2, certP3, certP31, certP9433]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP290377259913869 : Nat.Prime 290377259913869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3447931, 21054457]
  · decide
  · simp [certP2, certP3447931, certP21054457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row400 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (400*q^2) := by
  apply repeatCertificate 400 2 200 241127 160 8192000000 7 [(17,1), (29,1), (2480593,1), (290377259913869,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP29, certP2480593, certP290377259913869]
  · decide +kernel
private theorem certP1109 : Nat.Prime 1109 := by norm_num
private theorem certP4637 : Nat.Prime 4637 := by norm_num
private theorem certP51980771 : Nat.Prime 51980771 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 19, 59, 4637]
  · decide
  · simp [certP2, certP5, certP19, certP59, certP4637]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP415846169 : Nat.Prime 415846169 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 51980771]
  · decide
  · simp [certP2, certP51980771]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP359 : Nat.Prime 359 := by norm_num
private theorem certP2851 : Nat.Prime 2851 := by norm_num
private theorem certP236737 : Nat.Prime 236737 := by norm_num
private theorem certP75767 : Nat.Prime 75767 := by norm_num
private theorem certP1060739 : Nat.Prime 1060739 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 75767]
  · decide
  · simp [certP2, certP7, certP75767]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22617729961343289257 : Nat.Prime 22617729961343289257 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 359, 2851, 236737, 1060739]
  · decide
  · simp [certP2, certP11, certP359, certP2851, certP236737, certP1060739]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row401 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (401*q^2) := by
  apply repeatCertificate 401 1 401 482254 400 401 1 [(2,4), (13,1), (1109,1), (415846169,1), (22617729961343289257,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP1109, certP415846169, certP22617729961343289257]
  · decide +kernel
private theorem certP659 : Nat.Prime 659 := by norm_num
private theorem certP1238921 : Nat.Prime 1238921 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 47, 659]
  · decide
  · simp [certP2, certP5, certP47, certP659]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP170179 : Nat.Prime 170179 := by norm_num
private theorem certP1526165273 : Nat.Prime 1526165273 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 19, 59, 170179]
  · decide
  · simp [certP2, certP19, certP59, certP170179]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3083 : Nat.Prime 3083 := by norm_num
private theorem certP76949 : Nat.Prime 76949 := by norm_num
private theorem certP4611824430481 : Nat.Prime 4611824430481 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 3083, 76949]
  · decide
  · simp [certP2, certP3, certP5, certP3083, certP76949]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row402 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (402*q^2) := by
  apply repeatCertificate 402 2 201 241127 132 16281 5 [(2,4), (1238921,1), (1526165273,1), (4611824430481,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1238921, certP1526165273, certP4611824430481]
  · decide +kernel
private theorem certP883121 : Nat.Prime 883121 := by norm_num
private theorem certP791276417 : Nat.Prime 791276417 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 7, 883121]
  · decide
  · simp [certP2, certP7, certP883121]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1039 : Nat.Prime 1039 := by norm_num
private theorem certP1823 : Nat.Prime 1823 := by norm_num
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP208387 : Nat.Prime 208387 := by norm_num
private theorem certP203385713 : Nat.Prime 203385713 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 61, 208387]
  · decide
  · simp [certP2, certP61, certP208387]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1696485865500685811801 : Nat.Prime 1696485865500685811801 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 97, 227, 1039, 1823, 203385713]
  · decide
  · simp [certP2, certP5, certP97, certP227, certP1039, certP1823, certP203385713]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row403 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (403*q^2) := by
  apply repeatCertificate 403 1 403 482254 360 403 1 [(2,4), (73,1), (791276417,1), (1696485865500685811801,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP791276417, certP1696485865500685811801]
  · decide +kernel
private theorem certP2293 : Nat.Prime 2293 := by norm_num
private theorem certP463 : Nat.Prime 463 := by norm_num
private theorem certP3491 : Nat.Prime 3491 := by norm_num
private theorem certP340129 : Nat.Prime 340129 := by norm_num
private theorem certP1360517 : Nat.Prime 1360517 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 340129]
  · decide
  · simp [certP2, certP340129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP96331 : Nat.Prime 96331 := by norm_num
private theorem certP2697269 : Nat.Prime 2697269 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 96331]
  · decide
  · simp [certP2, certP7, certP96331]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP32367229 : Nat.Prime 32367229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 2697269]
  · decide
  · simp [certP2, certP3, certP2697269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP284708428654524479477 : Nat.Prime 284708428654524479477 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 463, 3491, 1360517, 32367229]
  · decide
  · simp [certP2, certP463, certP3491, certP1360517, certP32367229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP156020218902679414753397 : Nat.Prime 156020218902679414753397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 137, 284708428654524479477]
  · decide
  · simp [certP2, certP137, certP284708428654524479477]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row404 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (404*q^2) := by
  apply repeatCertificate 404 2 202 241127 200 51712 9 [(241,1), (2293,1), (156020218902679414753397,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP241, certP2293, certP156020218902679414753397]
  · decide +kernel
private theorem certP896573 : Nat.Prime 896573 := by norm_num
private theorem certP547 : Nat.Prime 547 := by norm_num
private theorem certP757 : Nat.Prime 757 := by norm_num
private theorem certP2441 : Nat.Prime 2441 := by norm_num
private theorem certP13591 : Nat.Prime 13591 := by norm_num
private theorem certP350201960837 : Nat.Prime 350201960837 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 13, 29, 2441, 13591]
  · decide
  · simp [certP2, certP7, certP13, certP29, certP2441, certP13591]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP290022555482848247 : Nat.Prime 290022555482848247 := by
  apply prime_of_lucas_residues _ 5 [2, 547, 757, 350201960837]
  · decide
  · simp [certP2, certP547, certP757, certP350201960837]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP54524240430775470437 : Nat.Prime 54524240430775470437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 47, 290022555482848247]
  · decide
  · simp [certP2, certP47, certP290022555482848247]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row405 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (405*q^2) := by
  apply repeatCertificate 405 1 405 482254 216 215233605 4 [(2,4), (896573,1), (54524240430775470437,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP896573, certP54524240430775470437]
  · decide +kernel
private theorem certP47363 : Nat.Prime 47363 := by norm_num
private theorem certP8123 : Nat.Prime 8123 := by norm_num
private theorem certP40471 : Nat.Prime 40471 := by norm_num
private theorem certP33186221 : Nat.Prime 33186221 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 41, 40471]
  · decide
  · simp [certP2, certP5, certP41, certP40471]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP602762261237189 : Nat.Prime 602762261237189 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 43, 8123, 33186221]
  · decide
  · simp [certP2, certP13, certP43, certP8123, certP33186221]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1211552145086749891 : Nat.Prime 1211552145086749891 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 67, 602762261237189]
  · decide
  · simp [certP2, certP3, certP5, certP67, certP602762261237189]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP424173245479321689766304737 : Nat.Prime 424173245479321689766304737 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 2, 2, 2, 3, 7, 11, 47363, 1211552145086749891]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP47363, certP1211552145086749891]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row406 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (406*q^2) := by
  apply repeatCertificate 406 2 203 241127 168 487403 5 [(2,4), (424173245479321689766304737,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP424173245479321689766304737]
  · decide +kernel
private theorem certP613 : Nat.Prime 613 := by norm_num
private theorem certP1289 : Nat.Prime 1289 := by norm_num
private theorem certP155741 : Nat.Prime 155741 := by norm_num
private theorem certP64641547979 : Nat.Prime 64641547979 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 23, 1289, 155741]
  · decide
  · simp [certP2, certP7, certP23, certP1289, certP155741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5857 : Nat.Prime 5857 := by norm_num
private theorem certP117101 : Nat.Prime 117101 := by norm_num
private theorem certP24690980053 : Nat.Prime 24690980053 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5857, 117101]
  · decide
  · simp [certP2, certP3, certP5857, certP117101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6469036773887 : Nat.Prime 6469036773887 := by
  apply prime_of_lucas_residues _ 5 [2, 131, 24690980053]
  · decide
  · simp [certP2, certP131, certP24690980053]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5018022611965582617892477 : Nat.Prime 5018022611965582617892477 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 64641547979, 6469036773887]
  · decide
  · simp [certP2, certP3, certP64641547979, certP6469036773887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row407 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (407*q^2) := by
  apply repeatCertificate 407 1 407 482254 360 407 1 [(2,4), (29,1), (613,1), (1109,1), (5018022611965582617892477,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP613, certP1109, certP5018022611965582617892477]
  · decide +kernel
private theorem certP5897 : Nat.Prime 5897 := by norm_num
private theorem certP2753 : Nat.Prime 2753 := by norm_num
private theorem certP1244357 : Nat.Prime 1244357 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 113, 2753]
  · decide
  · simp [certP2, certP113, certP2753]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP499 : Nat.Prime 499 := by norm_num
private theorem certP673 : Nat.Prime 673 := by norm_num
private theorem certP49702397 : Nat.Prime 49702397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 37, 499, 673]
  · decide
  · simp [certP2, certP37, certP499, certP673]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP190270081 : Nat.Prime 190270081 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 11, 11, 13]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP11, certP13]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7610803241 : Nat.Prime 7610803241 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 190270081]
  · decide
  · simp [certP2, certP5, certP190270081]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row408 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (408*q^2) := by
  apply repeatCertificate 408 2 204 241127 128 835584 7 [(5897,1), (1244357,1), (49702397,1), (7610803241,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5897, certP1244357, certP49702397, certP7610803241]
  · decide +kernel
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP5801 : Nat.Prime 5801 := by norm_num
private theorem certP389 : Nat.Prime 389 := by norm_num
private theorem certP6299 : Nat.Prime 6299 := by norm_num
private theorem certP14701867 : Nat.Prime 14701867 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 389, 6299]
  · decide
  · simp [certP2, certP3, certP389, certP6299]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10938189049 : Nat.Prime 10938189049 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 31, 14701867]
  · decide
  · simp [certP2, certP3, certP31, certP14701867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP491 : Nat.Prime 491 := by norm_num
private theorem certP1789 : Nat.Prime 1789 := by norm_num
private theorem certP2879391923 : Nat.Prime 2879391923 := by
  apply prime_of_lucas_residues _ 5 [2, 11, 149, 491, 1789]
  · decide
  · simp [certP2, certP11, certP149, certP491, certP1789]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP74864189999 : Nat.Prime 74864189999 := by
  apply prime_of_lucas_residues _ 7 [2, 13, 2879391923]
  · decide
  · simp [certP2, certP13, certP2879391923]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP598913519993 : Nat.Prime 598913519993 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 74864189999]
  · decide
  · simp [certP2, certP74864189999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP32231064183972537770752441 : Nat.Prime 32231064183972537770752441 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 5, 41, 10938189049, 598913519993]
  · decide
  · simp [certP2, certP3, certP5, certP41, certP10938189049, certP598913519993]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row409 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (409*q^2) := by
  apply repeatCertificate 409 1 409 482254 408 409 1 [(2,4), (5,1), (157,1), (5801,1), (32231064183972537770752441,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP157, certP5801, certP32231064183972537770752441]
  · decide +kernel
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP9901 : Nat.Prime 9901 := by norm_num
private theorem certP773 : Nat.Prime 773 := by norm_num
private theorem certP556229 : Nat.Prime 556229 := by norm_num
private theorem certP47111 : Nat.Prime 47111 := by norm_num
private theorem certP173651147 : Nat.Prime 173651147 := by
  apply prime_of_lucas_residues _ 2 [2, 19, 97, 47111]
  · decide
  · simp [certP2, certP19, certP97, certP47111]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP862517585032471812449 : Nat.Prime 862517585032471812449 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 19, 19, 773, 556229, 173651147]
  · decide
  · simp [certP2, certP19, certP773, certP556229, certP173651147]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row410 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (410*q^2) := by
  apply repeatCertificate 410 2 205 241127 160 128125 5 [(2,4), (181,1), (9901,1), (862517585032471812449,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP181, certP9901, certP862517585032471812449]
  · decide +kernel
private theorem certP733 : Nat.Prime 733 := by norm_num
private theorem certP75377 : Nat.Prime 75377 := by norm_num
private theorem certP21767 : Nat.Prime 21767 := by norm_num
private theorem certP1218953 : Nat.Prime 1218953 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 21767]
  · decide
  · simp [certP2, certP7, certP21767]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP681361 : Nat.Prime 681361 := by norm_num
private theorem certP66037 : Nat.Prime 66037 := by norm_num
private theorem certP107244089 : Nat.Prime 107244089 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 29, 66037]
  · decide
  · simp [certP2, certP7, certP29, certP66037]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23383020712041281 : Nat.Prime 23383020712041281 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 5, 681361, 107244089]
  · decide
  · simp [certP2, certP5, certP681361, certP107244089]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row411 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (411*q^2) := by
  apply repeatCertificate 411 1 411 482254 272 411 1 [(2,4), (29,1), (733,1), (75377,1), (1218953,1), (23383020712041281,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP733, certP75377, certP1218953, certP23383020712041281]
  · decide +kernel
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP21377 : Nat.Prime 21377 := by norm_num
private theorem certP811 : Nat.Prime 811 := by norm_num
private theorem certP10671139 : Nat.Prime 10671139 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 17, 43, 811]
  · decide
  · simp [certP2, certP3, certP17, certP43, certP811]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1213 : Nat.Prime 1213 := by norm_num
private theorem certP902789 : Nat.Prime 902789 := by norm_num
private theorem certP1805579 : Nat.Prime 1805579 := by
  apply prime_of_lucas_residues _ 2 [2, 902789]
  · decide
  · simp [certP2, certP902789]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP249679075279 : Nat.Prime 249679075279 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 19, 1213, 1805579]
  · decide
  · simp [certP2, certP3, certP19, certP1213, certP1805579]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1139120524718752860788741 : Nat.Prime 1139120524718752860788741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 21377, 10671139, 249679075279]
  · decide
  · simp [certP2, certP5, certP21377, certP10671139, certP249679075279]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row412 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (412*q^2) := by
  apply repeatCertificate 412 2 206 241127 204 421888 12 [(29,1), (353,1), (1139120524718752860788741,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP29, certP353, certP1139120524718752860788741]
  · decide +kernel
private theorem certP1013 : Nat.Prime 1013 := by norm_num
private theorem certP701 : Nat.Prime 701 := by norm_num
private theorem certP2087 : Nat.Prime 2087 := by norm_num
private theorem certP52667533 : Nat.Prime 52667533 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 701, 2087]
  · decide
  · simp [certP2, certP3, certP701, certP2087]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3631 : Nat.Prime 3631 := by norm_num
private theorem certP1495973 : Nat.Prime 1495973 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 103, 3631]
  · decide
  · simp [certP2, certP103, certP3631]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8975839 : Nat.Prime 8975839 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 1495973]
  · decide
  · simp [certP2, certP3, certP1495973]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5851 : Nat.Prime 5851 := by norm_num
private theorem certP127301 : Nat.Prime 127301 := by norm_num
private theorem certP5918483947847 : Nat.Prime 5918483947847 := by
  apply prime_of_lucas_residues _ 5 [2, 29, 137, 5851, 127301]
  · decide
  · simp [certP2, certP29, certP137, certP5851, certP127301]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1699947489278690196257 : Nat.Prime 1699947489278690196257 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 8975839, 5918483947847]
  · decide
  · simp [certP2, certP8975839, certP5918483947847]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row413 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (413*q^2) := by
  apply repeatCertificate 413 1 413 482254 348 413 1 [(2,4), (1013,1), (52667533,1), (1699947489278690196257,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1013, certP52667533, certP1699947489278690196257]
  · decide +kernel
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP5381 : Nat.Prime 5381 := by norm_num
private theorem certP24197 : Nat.Prime 24197 := by norm_num
private theorem certP62539 : Nat.Prime 62539 := by norm_num
private theorem certP1500937 : Nat.Prime 1500937 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 62539]
  · decide
  · simp [certP2, certP3, certP62539]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP567013 : Nat.Prime 567013 := by norm_num
private theorem certP3402079 : Nat.Prime 3402079 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 567013]
  · decide
  · simp [certP2, certP3, certP567013]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP347012059 : Nat.Prime 347012059 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 17, 3402079]
  · decide
  · simp [certP2, certP3, certP17, certP3402079]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1894776322910059560834200141 : Nat.Prime 1894776322910059560834200141 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 11, 127, 5381, 24197, 1500937, 347012059]
  · decide
  · simp [certP2, certP5, certP11, certP127, certP5381, certP24197, certP1500937, certP347012059]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row414 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (414*q^2) := by
  apply repeatCertificate 414 2 207 241127 132 16767 3 [(2,4), (5,1), (1894776322910059560834200141,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP1894776322910059560834200141]
  · decide +kernel
private theorem certP89653 : Nat.Prime 89653 := by norm_num
private theorem certP897689604535693 : Nat.Prime 897689604535693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 101, 101, 157, 521, 89653]
  · decide
  · simp [certP2, certP3, certP101, certP157, certP521, certP89653]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP937 : Nat.Prime 937 := by norm_num
private theorem certP449 : Nat.Prime 449 := by norm_num
private theorem certP1171 : Nat.Prime 1171 := by norm_num
private theorem certP7360907 : Nat.Prime 7360907 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 449, 1171]
  · decide
  · simp [certP2, certP7, certP449, certP1171]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13049445373229 : Nat.Prime 13049445373229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 43, 937, 7360907]
  · decide
  · simp [certP2, certP11, certP43, certP937, certP7360907]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3053570217335587 : Nat.Prime 3053570217335587 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 13, 13049445373229]
  · decide
  · simp [certP2, certP3, certP13, certP13049445373229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP85499966085396437 : Nat.Prime 85499966085396437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 3053570217335587]
  · decide
  · simp [certP2, certP7, certP3053570217335587]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row415 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (415*q^2) := by
  apply repeatCertificate 415 1 415 482254 328 415 1 [(2,4), (897689604535693,1), (85499966085396437,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP897689604535693, certP85499966085396437]
  · decide +kernel
private theorem certP127837 : Nat.Prime 127837 := by norm_num
private theorem certP3068089 : Nat.Prime 3068089 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 127837]
  · decide
  · simp [certP2, certP3, certP127837]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10321 : Nat.Prime 10321 := by norm_num
private theorem certP20269 : Nat.Prime 20269 := by norm_num
private theorem certP326549 : Nat.Prime 326549 := by norm_num
private theorem row416 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (416*q^2) := by
  apply repeatCertificate 416 2 208 241127 192 218103808 6 [(17,1), (37,1), (157,1), (3068089,1), (10321,1), (20269,1), (326549,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP37, certP157, certP3068089, certP10321, certP20269, certP326549]
  · decide +kernel
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP5333 : Nat.Prime 5333 := by norm_num
private theorem certP9293 : Nat.Prime 9293 := by norm_num
private theorem certP142731558721 : Nat.Prime 142731558721 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5333, 9293]
  · decide
  · simp [certP2, certP3, certP5, certP5333, certP9293]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP6053 : Nat.Prime 6053 := by norm_num
private theorem certP77623673 : Nat.Prime 77623673 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 229, 6053]
  · decide
  · simp [certP2, certP7, certP229, certP6053]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP46012208407481 : Nat.Prime 46012208407481 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 7, 29, 73, 77623673]
  · decide
  · simp [certP2, certP5, certP7, certP29, certP73, certP77623673]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row417 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (417*q^2) := by
  apply repeatCertificate 417 1 417 482254 276 33777 5 [(2,4), (17,1), (53,1), (101,1), (142731558721,1), (46012208407481,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP53, certP101, certP142731558721, certP46012208407481]
  · decide +kernel
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP414217 : Nat.Prime 414217 := by norm_num
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP12041 : Nat.Prime 12041 := by norm_num
private theorem certP43443929 : Nat.Prime 43443929 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 41, 12041]
  · decide
  · simp [certP2, certP11, certP41, certP12041]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP336273935077553969 : Nat.Prime 336273935077553969 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 11, 11, 89, 167, 269, 43443929]
  · decide
  · simp [certP2, certP11, certP89, certP167, certP269, certP43443929]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP672547870155107939 : Nat.Prime 672547870155107939 := by
  apply prime_of_lucas_residues _ 2 [2, 336273935077553969]
  · decide
  · simp [certP2, certP336273935077553969]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP242117233255838858041 : Nat.Prime 242117233255838858041 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 5, 672547870155107939]
  · decide
  · simp [certP2, certP3, certP5, certP672547870155107939]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row418 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (418*q^2) := by
  apply repeatCertificate 418 2 209 241127 180 209 1 [(2,4), (89,1), (137,1), (414217,1), (242117233255838858041,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP89, certP137, certP414217, certP242117233255838858041]
  · decide +kernel
private theorem certP1879 : Nat.Prime 1879 := by norm_num
private theorem certP708359 : Nat.Prime 708359 := by norm_num
private theorem certP35417951 : Nat.Prime 35417951 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 5, 708359]
  · decide
  · simp [certP2, certP5, certP708359]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP798603959149 : Nat.Prime 798603959149 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1879, 35417951]
  · decide
  · simp [certP2, certP3, certP1879, certP35417951]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8963 : Nat.Prime 8963 := by norm_num
private theorem certP10753 : Nat.Prime 10753 := by norm_num
private theorem certP327179 : Nat.Prime 327179 := by norm_num
private theorem certP192381253 : Nat.Prime 192381253 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 7, 7, 327179]
  · decide
  · simp [certP2, certP3, certP7, certP327179]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP40494722320156468729 : Nat.Prime 40494722320156468729 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 3, 7, 13, 8963, 10753, 192381253]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP8963, certP10753, certP192381253]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row419 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (419*q^2) := by
  apply repeatCertificate 419 1 419 482254 418 419 1 [(2,4), (5,1), (798603959149,1), (40494722320156468729,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP798603959149, certP40494722320156468729]
  · decide +kernel
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP1091 : Nat.Prime 1091 := by norm_num
private theorem certP33073 : Nat.Prime 33073 := by norm_num
private theorem certP192737 : Nat.Prime 192737 := by norm_num
private theorem certP80949541 : Nat.Prime 80949541 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 7, 192737]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP192737]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP492612927186713 : Nat.Prime 492612927186713 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 23, 33073, 80949541]
  · decide
  · simp [certP2, certP23, certP33073, certP80949541]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP965252102646281145130129 : Nat.Prime 965252102646281145130129 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 17, 31, 71, 1091, 492612927186713]
  · decide
  · simp [certP2, certP3, certP17, certP31, certP71, certP1091, certP492612927186713]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP463321009270214949662461921 : Nat.Prime 463321009270214949662461921 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 3, 5, 965252102646281145130129]
  · decide
  · simp [certP2, certP3, certP5, certP965252102646281145130129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row420 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (420*q^2) := by
  apply repeatCertificate 420 2 210 241127 96 4354560 9 [(463321009270214949662461921,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP463321009270214949662461921]
  · decide +kernel
private theorem certP11131 : Nat.Prime 11131 := by norm_num
private theorem certP63331 : Nat.Prime 63331 := by norm_num
private theorem certP10957 : Nat.Prime 10957 := by norm_num
private theorem certP9401107 : Nat.Prime 9401107 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 11, 13, 10957]
  · decide
  · simp [certP2, certP3, certP11, certP13, certP10957]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP2731 : Nat.Prime 2731 := by norm_num
private theorem certP4603 : Nat.Prime 4603 := by norm_num
private theorem certP3573147343907 : Nat.Prime 3573147343907 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 79, 257, 2731, 4603]
  · decide
  · simp [certP2, certP7, certP79, certP257, certP2731, certP4603]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP164812326141020034796795880395441 : Nat.Prime 164812326141020034796795880395441 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 5, 29, 11131, 63331, 9401107, 3573147343907]
  · decide
  · simp [certP2, certP3, certP5, certP29, certP11131, certP63331, certP9401107, certP3573147343907]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row421 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (421*q^2) := by
  apply repeatCertificate 421 1 421 482254 420 421 1 [(2,4), (164812326141020034796795880395441,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP164812326141020034796795880395441]
  · decide +kernel
private theorem certP431 : Nat.Prime 431 := by norm_num
private theorem certP577 : Nat.Prime 577 := by norm_num
private theorem certP641 : Nat.Prime 641 := by norm_num
private theorem certP853 : Nat.Prime 853 := by norm_num
private theorem certP3785856253 : Nat.Prime 3785856253 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 577, 641, 853]
  · decide
  · simp [certP2, certP3, certP577, certP641, certP853]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP281 : Nat.Prime 281 := by norm_num
private theorem certP619 : Nat.Prime 619 := by norm_num
private theorem certP1857001 : Nat.Prime 1857001 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 5, 5, 619]
  · decide
  · simp [certP2, certP3, certP5, certP619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP357966654767 : Nat.Prime 357966654767 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 7, 7, 281, 1857001]
  · decide
  · simp [certP2, certP7, certP281, certP1857001]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7009147662885899984039773 : Nat.Prime 7009147662885899984039773 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 431, 3785856253, 357966654767]
  · decide
  · simp [certP2, certP3, certP431, certP3785856253, certP357966654767]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row422 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (422*q^2) := by
  apply repeatCertificate 422 2 211 241127 210 211 1 [(2,4), (236737,1), (7009147662885899984039773,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP236737, certP7009147662885899984039773]
  · decide +kernel
private theorem certP401 : Nat.Prime 401 := by norm_num
private theorem certP157007 : Nat.Prime 157007 := by norm_num
private theorem certP13188589 : Nat.Prime 13188589 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 7, 157007]
  · decide
  · simp [certP2, certP3, certP7, certP157007]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP283 : Nat.Prime 283 := by norm_num
private theorem certP10169 : Nat.Prime 10169 := by norm_num
private theorem certP991 : Nat.Prime 991 := by norm_num
private theorem certP24677 : Nat.Prime 24677 := by norm_num
private theorem certP11738355361 : Nat.Prime 11738355361 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 5, 991, 24677]
  · decide
  · simp [certP2, certP3, certP5, certP991, certP24677]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1891733535634910633 : Nat.Prime 1891733535634910633 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 283, 10169, 11738355361]
  · decide
  · simp [certP2, certP7, certP283, certP10169, certP11738355361]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row423 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (423*q^2) := by
  apply repeatCertificate 423 1 423 482254 276 34263 3 [(2,4), (61,1), (401,1), (13188589,1), (1891733535634910633,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP401, certP13188589, certP1891733535634910633]
  · decide +kernel
private theorem certP6449 : Nat.Prime 6449 := by norm_num
private theorem certP439969 : Nat.Prime 439969 := by norm_num
private theorem certP1861308213137 : Nat.Prime 1861308213137 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 41, 6449, 439969]
  · decide
  · simp [certP2, certP41, certP6449, certP439969]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1877 : Nat.Prime 1877 := by norm_num
private theorem certP114234221 : Nat.Prime 114234221 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 17, 179, 1877]
  · decide
  · simp [certP2, certP5, certP17, certP179, certP1877]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP689986118262101 : Nat.Prime 689986118262101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 11, 17, 17, 19, 114234221]
  · decide
  · simp [certP2, certP5, certP11, certP17, certP19, certP114234221]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row424 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (424*q^2) := by
  apply repeatCertificate 424 2 212 241127 208 868352 7 [(5,1), (1861308213137,1), (689986118262101,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP1861308213137, certP689986118262101]
  · decide +kernel
private theorem certP29717 : Nat.Prime 29717 := by norm_num
private theorem certP240677 : Nat.Prime 240677 := by norm_num
private theorem certP513683 : Nat.Prime 513683 := by norm_num
private theorem certP22602053 : Nat.Prime 22602053 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 513683]
  · decide
  · simp [certP2, certP11, certP513683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP994490333 : Nat.Prime 994490333 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 22602053]
  · decide
  · simp [certP2, certP11, certP22602053]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP495829 : Nat.Prime 495829 := by norm_num
private theorem certP11899897 : Nat.Prime 11899897 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 2, 3, 495829]
  · decide
  · simp [certP2, certP3, certP495829]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP47599589 : Nat.Prime 47599589 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11899897]
  · decide
  · simp [certP2, certP11899897]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16564656973 : Nat.Prime 16564656973 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 29, 47599589]
  · decide
  · simp [certP2, certP3, certP29, certP47599589]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row425 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (425*q^2) := by
  apply repeatCertificate 425 1 425 482254 320 265625 3 [(2,4), (29717,1), (240677,1), (994490333,1), (16564656973,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29717, certP240677, certP994490333, certP16564656973]
  · decide +kernel
private theorem certP2203 : Nat.Prime 2203 := by norm_num
private theorem certP80532869 : Nat.Prime 80532869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 19, 37, 2203]
  · decide
  · simp [certP2, certP13, certP19, certP37, certP2203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7892221163 : Nat.Prime 7892221163 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 7, 80532869]
  · decide
  · simp [certP2, certP7, certP80532869]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3209 : Nat.Prime 3209 := by norm_num
private theorem certP18682799 : Nat.Prime 18682799 := by
  apply prime_of_lucas_residues _ 7 [2, 41, 71, 3209]
  · decide
  · simp [certP2, certP41, certP71, certP3209]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP204396995254817 : Nat.Prime 204396995254817 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 7, 13, 13, 17, 17, 18682799]
  · decide
  · simp [certP2, certP7, certP13, certP17, certP18682799]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP891618218295184520070544755121 : Nat.Prime 891618218295184520070544755121 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 5, 7, 7, 47, 7892221163, 204396995254817]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP47, certP7892221163, certP204396995254817]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row426 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (426*q^2) := by
  apply repeatCertificate 426 2 213 241127 140 213 1 [(2,4), (891618218295184520070544755121,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP891618218295184520070544755121]
  · decide +kernel
private theorem certP7303651 : Nat.Prime 7303651 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 5, 23, 29, 73]
  · decide
  · simp [certP2, certP3, certP5, certP23, certP29, certP73]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP188677 : Nat.Prime 188677 := by norm_num
private theorem certP243818985313 : Nat.Prime 243818985313 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 3, 7, 641, 188677]
  · decide
  · simp [certP2, certP3, certP7, certP641, certP188677]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP975275941253 : Nat.Prime 975275941253 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 243818985313]
  · decide
  · simp [certP2, certP243818985313]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1950551882507 : Nat.Prime 1950551882507 := by
  apply prime_of_lucas_residues _ 2 [2, 975275941253]
  · decide
  · simp [certP2, certP975275941253]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP61791023970410639135302889 : Nat.Prime 61791023970410639135302889 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 463, 1171, 7303651, 1950551882507]
  · decide
  · simp [certP2, certP463, certP1171, certP7303651, certP1950551882507]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP103808920270289873747308853520001 : Nat.Prime 103808920270289873747308853520001 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 5, 5, 7, 61791023970410639135302889]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP61791023970410639135302889]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row427 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (427*q^2) := by
  apply repeatCertificate 427 1 427 482254 360 427 1 [(2,4), (103808920270289873747308853520001,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP103808920270289873747308853520001]
  · decide +kernel
private theorem certP114041 : Nat.Prime 114041 := by norm_num
private theorem certP954977 : Nat.Prime 954977 := by norm_num
private theorem certP1251019871 : Nat.Prime 1251019871 := by
  apply prime_of_lucas_residues _ 17 [2, 5, 131, 954977]
  · decide
  · simp [certP2, certP5, certP131, certP954977]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP70057112777 : Nat.Prime 70057112777 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 1251019871]
  · decide
  · simp [certP2, certP7, certP1251019871]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1117 : Nat.Prime 1117 := by norm_num
private theorem certP1571 : Nat.Prime 1571 := by norm_num
private theorem certP80783 : Nat.Prime 80783 := by norm_num
private theorem certP1701102886573 : Nat.Prime 1701102886573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1117, 1571, 80783]
  · decide
  · simp [certP2, certP3, certP1117, certP1571, certP80783]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row428 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (428*q^2) := by
  apply repeatCertificate 428 2 214 241127 212 438272 12 [(114041,1), (70057112777,1), (1701102886573,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP114041, certP70057112777, certP1701102886573]
  · decide +kernel
private theorem certP313 : Nat.Prime 313 := by norm_num
private theorem certP3541 : Nat.Prime 3541 := by norm_num
private theorem certP163 : Nat.Prime 163 := by norm_num
private theorem certP2687 : Nat.Prime 2687 := by norm_num
private theorem certP6389687 : Nat.Prime 6389687 := by
  apply prime_of_lucas_residues _ 5 [2, 29, 41, 2687]
  · decide
  · simp [certP2, certP29, certP41, certP2687]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP23003 : Nat.Prime 23003 := by norm_num
private theorem certP49208983727 : Nat.Prime 49208983727 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 7, 83, 263, 23003]
  · decide
  · simp [certP2, certP7, certP83, certP263, certP23003]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1742571079971281154359 : Nat.Prime 1742571079971281154359 := by
  apply prime_of_lucas_residues _ 7 [2, 17, 163, 6389687, 49208983727]
  · decide
  · simp [certP2, certP17, certP163, certP6389687, certP49208983727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13940568639770249234873 : Nat.Prime 13940568639770249234873 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 1742571079971281154359]
  · decide
  · simp [certP2, certP1742571079971281154359]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row429 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (429*q^2) := by
  apply repeatCertificate 429 1 429 482254 240 34749 5 [(2,4), (29,1), (313,1), (3541,1), (13940568639770249234873,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP313, certP3541, certP13940568639770249234873]
  · decide +kernel
private theorem certP12919 : Nat.Prime 12919 := by norm_num
private theorem certP28292611 : Nat.Prime 28292611 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 73, 12919]
  · decide
  · simp [certP2, certP3, certP5, certP73, certP12919]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2111 : Nat.Prime 2111 := by norm_num
private theorem certP4013 : Nat.Prime 4013 := by norm_num
private theorem certP559115239 : Nat.Prime 559115239 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 11, 2111, 4013]
  · decide
  · simp [certP2, certP3, certP11, certP2111, certP4013]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2129 : Nat.Prime 2129 := by norm_num
private theorem certP102801358123 : Nat.Prime 102801358123 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 29, 359, 773, 2129]
  · decide
  · simp [certP2, certP3, certP29, certP359, certP773, certP2129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1170861986828205773790381048241 : Nat.Prime 1170861986828205773790381048241 := by
  apply prime_of_lucas_residues _ 22 [2, 2, 2, 2, 3, 3, 5, 28292611, 559115239, 102801358123]
  · decide
  · simp [certP2, certP3, certP5, certP28292611, certP559115239, certP102801358123]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row430 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (430*q^2) := by
  apply repeatCertificate 430 2 215 241127 168 215 1 [(2,4), (1170861986828205773790381048241,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1170861986828205773790381048241]
  · decide +kernel
private theorem certP1123 : Nat.Prime 1123 := by norm_num
private theorem certP5167501 : Nat.Prime 5167501 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 5, 5, 5, 5, 13, 53]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP53]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30176138839601 : Nat.Prime 30176138839601 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 5, 13, 1123, 5167501]
  · decide
  · simp [certP2, certP5, certP13, certP1123, certP5167501]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3547 : Nat.Prime 3547 := by norm_num
private theorem certP1844441 : Nat.Prime 1844441 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 13, 3547]
  · decide
  · simp [certP2, certP5, certP13, certP3547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3271 : Nat.Prime 3271 := by norm_num
private theorem certP214996289 : Nat.Prime 214996289 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 13, 79, 3271]
  · decide
  · simp [certP2, certP13, certP79, certP3271]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP461581837405278637 : Nat.Prime 461581837405278637 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 97, 1844441, 214996289]
  · decide
  · simp [certP2, certP3, certP97, certP1844441, certP214996289]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row431 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (431*q^2) := by
  apply repeatCertificate 431 1 431 482254 430 431 1 [(2,4), (13,1), (30176138839601,1), (461581837405278637,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP30176138839601, certP461581837405278637]
  · decide +kernel
private theorem certP470749 : Nat.Prime 470749 := by norm_num
private theorem certP32189 : Nat.Prime 32189 := by norm_num
private theorem certP1931341 : Nat.Prime 1931341 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 5, 32189]
  · decide
  · simp [certP2, certP3, certP5, certP32189]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP54077549 : Nat.Prime 54077549 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 1931341]
  · decide
  · simp [certP2, certP7, certP1931341]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1511119 : Nat.Prime 1511119 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 7, 67, 179]
  · decide
  · simp [certP2, certP3, certP7, certP67, certP179]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP350579609 : Nat.Prime 350579609 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 29, 1511119]
  · decide
  · simp [certP2, certP29, certP1511119]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row432 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (432*q^2) := by
  apply repeatCertificate 432 2 216 241127 144 371504185344 7 [(470749,1), (54077549,1), (350579609,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP470749, certP54077549, certP350579609]
  · decide +kernel
private theorem certP1081277 : Nat.Prime 1081277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 23, 23, 73]
  · decide
  · simp [certP2, certP7, certP23, certP73]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2179854433 : Nat.Prime 2179854433 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 2, 3, 3, 7, 1081277]
  · decide
  · simp [certP2, certP3, certP7, certP1081277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP941 : Nat.Prime 941 := by norm_num
private theorem certP2424017 : Nat.Prime 2424017 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 23, 941]
  · decide
  · simp [certP2, certP7, certP23, certP941]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2311 : Nat.Prime 2311 := by norm_num
private theorem certP25969 : Nat.Prime 25969 := by norm_num
private theorem certP1080258463 : Nat.Prime 1080258463 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 2311, 25969]
  · decide
  · simp [certP2, certP3, certP2311, certP25969]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5237129757411743 : Nat.Prime 5237129757411743 := by
  apply prime_of_lucas_residues _ 5 [2, 2424017, 1080258463]
  · decide
  · simp [certP2, certP2424017, certP1080258463]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10474259514823487 : Nat.Prime 10474259514823487 := by
  apply prime_of_lucas_residues _ 5 [2, 5237129757411743]
  · decide
  · simp [certP2, certP5237129757411743]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP84622799531400730291441 : Nat.Prime 84622799531400730291441 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 3, 3, 5, 7, 7, 229, 10474259514823487]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP229, certP10474259514823487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row433 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (433*q^2) := by
  apply repeatCertificate 433 1 433 482254 432 433 1 [(2,4), (2179854433,1), (84622799531400730291441,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2179854433, certP84622799531400730291441]
  · decide +kernel
private theorem certP459829 : Nat.Prime 459829 := by norm_num
private theorem certP6101 : Nat.Prime 6101 := by norm_num
private theorem certP159473 : Nat.Prime 159473 := by norm_num
private theorem certP15309409 : Nat.Prime 15309409 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 3, 159473]
  · decide
  · simp [certP2, certP3, certP159473]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP176389 : Nat.Prime 176389 := by norm_num
private theorem certP68438933 : Nat.Prime 68438933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 97, 176389]
  · decide
  · simp [certP2, certP97, certP176389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3221760236800120997689 : Nat.Prime 3221760236800120997689 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 3, 7, 6101, 15309409, 68438933]
  · decide
  · simp [certP2, certP3, certP7, certP6101, certP15309409, certP68438933]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row434 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (434*q^2) := by
  apply repeatCertificate 434 2 217 241127 180 217 1 [(2,4), (17,1), (53,1), (459829,1), (3221760236800120997689,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP53, certP459829, certP3221760236800120997689]
  · decide +kernel
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP1483 : Nat.Prime 1483 := by norm_num
private theorem certP1203101 : Nat.Prime 1203101 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 5, 5, 53, 227]
  · decide
  · simp [certP2, certP5, certP53, certP227]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP476427997 : Nat.Prime 476427997 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 11, 1203101]
  · decide
  · simp [certP2, certP3, certP11, certP1203101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1312082703739 : Nat.Prime 1312082703739 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 3, 17, 476427997]
  · decide
  · simp [certP2, certP3, certP17, certP476427997]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4951800123910987 : Nat.Prime 4951800123910987 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 17, 37, 1312082703739]
  · decide
  · simp [certP2, certP3, certP17, certP37, certP1312082703739]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP561019146838619183153 : Nat.Prime 561019146838619183153 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 73, 97, 4951800123910987]
  · decide
  · simp [certP2, certP73, certP97, certP4951800123910987]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1632367116522400951784393839 : Nat.Prime 1632367116522400951784393839 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 109, 1483, 561019146838619183153]
  · decide
  · simp [certP2, certP3, certP109, certP1483, certP561019146838619183153]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP32124984853160850731116870751521 : Nat.Prime 32124984853160850731116870751521 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 5, 41, 1632367116522400951784393839]
  · decide
  · simp [certP2, certP3, certP5, certP41, certP1632367116522400951784393839]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row435 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (435*q^2) := by
  apply repeatCertificate 435 1 435 482254 224 435 1 [(2,4), (32124984853160850731116870751521,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP32124984853160850731116870751521]
  · decide +kernel
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP6863 : Nat.Prime 6863 := by norm_num
private theorem certP178697 : Nat.Prime 178697 := by norm_num
private theorem certP67904861 : Nat.Prime 67904861 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 19, 178697]
  · decide
  · simp [certP2, certP5, certP19, certP178697]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1063 : Nat.Prime 1063 := by norm_num
private theorem certP44193366097 : Nat.Prime 44193366097 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 11, 71, 1063, 1109]
  · decide
  · simp [certP2, certP3, certP11, certP71, certP1063, certP1109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5684352836936076409931197 : Nat.Prime 5684352836936076409931197 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 23, 6863, 67904861, 44193366097]
  · decide
  · simp [certP2, certP3, certP23, certP6863, certP67904861, certP44193366097]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row436 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (436*q^2) := by
  apply repeatCertificate 436 2 218 241127 216 55808 9 [(5,1), (13,1), (317,1), (5684352836936076409931197,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP13, certP317, certP5684352836936076409931197]
  · decide +kernel
private theorem certP929 : Nat.Prime 929 := by norm_num
private theorem certP739 : Nat.Prime 739 := by norm_num
private theorem certP24036169 : Nat.Prime 24036169 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 13, 41, 1879]
  · decide
  · simp [certP2, certP3, certP13, certP41, certP1879]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP108191 : Nat.Prime 108191 := by norm_num
private theorem certP13848449 : Nat.Prime 13848449 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 108191]
  · decide
  · simp [certP2, certP108191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP118404238951 : Nat.Prime 118404238951 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 5, 5, 19, 13848449]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP13848449]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP779799697581477529007 : Nat.Prime 779799697581477529007 := by
  apply prime_of_lucas_residues _ 5 [2, 137, 24036169, 118404238951]
  · decide
  · simp [certP2, certP137, certP24036169, certP118404238951]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP103728955772288140908511141 : Nat.Prime 103728955772288140908511141 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 739, 779799697581477529007]
  · decide
  · simp [certP2, certP3, certP5, certP739, certP779799697581477529007]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row437 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (437*q^2) := by
  apply repeatCertificate 437 1 437 482254 396 437 1 [(2,4), (13,1), (113,1), (929,1), (103728955772288140908511141,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP113, certP929, certP103728955772288140908511141]
  · decide +kernel
private theorem certP16141 : Nat.Prime 16141 := by norm_num
private theorem certP859 : Nat.Prime 859 := by norm_num
private theorem certP1721 : Nat.Prime 1721 := by norm_num
private theorem certP10584907241 : Nat.Prime 10584907241 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 179, 859, 1721]
  · decide
  · simp [certP2, certP5, certP179, certP859, certP1721]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5443 : Nat.Prime 5443 := by norm_num
private theorem certP159367077497 : Nat.Prime 159367077497 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 313, 1063, 5443]
  · decide
  · simp [certP2, certP11, certP313, certP1063, certP5443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6747542930300013823109 : Nat.Prime 6747542930300013823109 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 10584907241, 159367077497]
  · decide
  · simp [certP2, certP10584907241, certP159367077497]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row438 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (438*q^2) := by
  apply repeatCertificate 438 2 219 241127 144 17739 5 [(2,4), (113,1), (16141,1), (6747542930300013823109,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP16141, certP6747542930300013823109]
  · decide +kernel
private theorem certP937207 : Nat.Prime 937207 := by norm_num
private theorem certP379 : Nat.Prime 379 := by norm_num
private theorem certP31159 : Nat.Prime 31159 := by norm_num
private theorem certP70855567 : Nat.Prime 70855567 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 379, 31159]
  · decide
  · simp [certP2, certP3, certP379, certP31159]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP139 : Nat.Prime 139 := by norm_num
private theorem certP19211 : Nat.Prime 19211 := by norm_num
private theorem certP3348016237 : Nat.Prime 3348016237 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 47, 103, 19211]
  · decide
  · simp [certP2, certP3, certP47, certP103, certP19211]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP85628863277513 : Nat.Prime 85628863277513 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 23, 139, 3348016237]
  · decide
  · simp [certP2, certP23, certP139, certP3348016237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12134563318187323929743 : Nat.Prime 12134563318187323929743 := by
  apply prime_of_lucas_residues _ 5 [2, 70855567, 85628863277513]
  · decide
  · simp [certP2, certP70855567, certP85628863277513]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP38985264859889471658307236661829 : Nat.Prime 38985264859889471658307236661829 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 857, 937207, 12134563318187323929743]
  · decide
  · simp [certP2, certP857, certP937207, certP12134563318187323929743]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row439 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (439*q^2) := by
  apply repeatCertificate 439 1 439 482254 438 439 1 [(2,4), (5,1), (38985264859889471658307236661829,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP38985264859889471658307236661829]
  · decide +kernel
private theorem certP7669 : Nat.Prime 7669 := by norm_num
private theorem certP666493 : Nat.Prime 666493 := by norm_num
private theorem certP14662847 : Nat.Prime 14662847 := by
  apply prime_of_lucas_residues _ 5 [2, 11, 666493]
  · decide
  · simp [certP2, certP11, certP666493]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13493924837161 : Nat.Prime 13493924837161 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 7669, 14662847]
  · decide
  · simp [certP2, certP3, certP5, certP7669, certP14662847]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP575380955056545041 : Nat.Prime 575380955056545041 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 13, 41, 13493924837161]
  · decide
  · simp [certP2, certP5, certP13, certP41, certP13493924837161]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP74532547394204618430977 : Nat.Prime 74532547394204618430977 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 23, 575380955056545041]
  · decide
  · simp [certP2, certP11, certP23, certP575380955056545041]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row440 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (440*q^2) := by
  apply repeatCertificate 440 2 220 241127 160 563200000 7 [(97,1), (74532547394204618430977,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP97, certP74532547394204618430977]
  · decide +kernel
private theorem certP347 : Nat.Prime 347 := by norm_num
private theorem certP291701 : Nat.Prime 291701 := by norm_num
private theorem certP631 : Nat.Prime 631 := by norm_num
private theorem certP1347817 : Nat.Prime 1347817 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 89, 631]
  · decide
  · simp [certP2, certP3, certP89, certP631]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5739004787 : Nat.Prime 5739004787 := by
  apply prime_of_lucas_residues _ 2 [2, 2129, 1347817]
  · decide
  · simp [certP2, certP2129, certP1347817]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP45912038297 : Nat.Prime 45912038297 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5739004787]
  · decide
  · simp [certP2, certP5739004787]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11571195585548042209 : Nat.Prime 11571195585548042209 := by
  apply prime_of_lucas_residues _ 35 [2, 2, 2, 2, 2, 3, 3, 3, 291701, 45912038297]
  · decide
  · simp [certP2, certP3, certP291701, certP45912038297]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2698217671420434674463457 : Nat.Prime 2698217671420434674463457 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 7, 347, 11571195585548042209]
  · decide
  · simp [certP2, certP3, certP7, certP347, certP11571195585548042209]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row441 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (441*q^2) := by
  apply repeatCertificate 441 1 441 482254 252 6947055801 5 [(2,4), (2698217671420434674463457,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2698217671420434674463457]
  · decide +kernel
private theorem certP1361 : Nat.Prime 1361 := by norm_num
private theorem certP4157 : Nat.Prime 4157 := by norm_num
private theorem certP311 : Nat.Prime 311 := by norm_num
private theorem certP4107689 : Nat.Prime 4107689 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 127, 311]
  · decide
  · simp [certP2, certP13, certP127, certP311]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2251013573 : Nat.Prime 2251013573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 137, 4107689]
  · decide
  · simp [certP2, certP137, certP4107689]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31793 : Nat.Prime 31793 := by norm_num
private theorem certP103067 : Nat.Prime 103067 := by norm_num
private theorem certP1442939 : Nat.Prime 1442939 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 103067]
  · decide
  · simp [certP2, certP7, certP103067]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP121844955169313 : Nat.Prime 121844955169313 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 83, 31793, 1442939]
  · decide
  · simp [certP2, certP83, certP31793, certP1442939]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row442 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (442*q^2) := by
  apply repeatCertificate 442 2 221 241127 192 221 1 [(2,4), (1361,1), (4157,1), (2251013573,1), (121844955169313,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1361, certP4157, certP2251013573, certP121844955169313]
  · decide +kernel
private theorem certP160969 : Nat.Prime 160969 := by norm_num
private theorem certP3863257 : Nat.Prime 3863257 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 160969]
  · decide
  · simp [certP2, certP3, certP160969]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22783 : Nat.Prime 22783 := by norm_num
private theorem certP1831 : Nat.Prime 1831 := by norm_num
private theorem certP1901 : Nat.Prime 1901 := by norm_num
private theorem certP6961463 : Nat.Prime 6961463 := by
  apply prime_of_lucas_residues _ 5 [2, 1831, 1901]
  · decide
  · simp [certP2, certP1831, certP1901]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7121 : Nat.Prime 7121 := by norm_num
private theorem certP51607 : Nat.Prime 51607 := by norm_num
private theorem certP124212785087 : Nat.Prime 124212785087 := by
  apply prime_of_lucas_residues _ 5 [2, 13, 13, 7121, 51607]
  · decide
  · simp [certP2, certP13, certP7121, certP51607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP52324585861498265671869089 : Nat.Prime 52324585861498265671869089 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 83, 22783, 6961463, 124212785087]
  · decide
  · simp [certP2, certP83, certP22783, certP6961463, certP124212785087]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row443 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (443*q^2) := by
  apply repeatCertificate 443 1 443 482254 442 443 1 [(2,4), (3863257,1), (52324585861498265671869089,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP3863257, certP52324585861498265671869089]
  · decide +kernel
private theorem certP747953 : Nat.Prime 747953 := by norm_num
private theorem certP5153 : Nat.Prime 5153 := by norm_num
private theorem certP2435720041 : Nat.Prime 2435720041 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 5, 13, 101, 5153]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP101, certP5153]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP551321 : Nat.Prime 551321 := by norm_num
private theorem certP56234743 : Nat.Prime 56234743 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 17, 551321]
  · decide
  · simp [certP2, certP3, certP17, certP551321]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6748169161 : Nat.Prime 6748169161 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 5, 56234743]
  · decide
  · simp [certP2, certP3, certP5, certP56234743]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row444 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (444*q^2) := by
  apply repeatCertificate 444 2 222 241127 144 4603392 9 [(5,1), (13,1), (747953,1), (2435720041,1), (6748169161,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP13, certP747953, certP2435720041, certP6748169161]
  · decide +kernel
private theorem certP373 : Nat.Prime 373 := by norm_num
private theorem certP388187 : Nat.Prime 388187 := by norm_num
private theorem certP8687625061 : Nat.Prime 8687625061 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 373, 388187]
  · decide
  · simp [certP2, certP3, certP5, certP373, certP388187]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1025139757199 : Nat.Prime 1025139757199 := by
  apply prime_of_lucas_residues _ 23 [2, 59, 8687625061]
  · decide
  · simp [certP2, certP59, certP8687625061]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2050279514399 : Nat.Prime 2050279514399 := by
  apply prime_of_lucas_residues _ 7 [2, 1025139757199]
  · decide
  · simp [certP2, certP1025139757199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1185703 : Nat.Prime 1185703 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 7, 7, 37, 109]
  · decide
  · simp [certP2, certP3, certP7, certP37, certP109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3419567453 : Nat.Prime 3419567453 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 103, 1185703]
  · decide
  · simp [certP2, certP7, certP103, certP1185703]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15169201221509 : Nat.Prime 15169201221509 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1109, 3419567453]
  · decide
  · simp [certP2, certP1109, certP3419567453]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP212368817101127 : Nat.Prime 212368817101127 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 15169201221509]
  · decide
  · simp [certP2, certP7, certP15169201221509]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP310058472967645421 : Nat.Prime 310058472967645421 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 73, 212368817101127]
  · decide
  · simp [certP2, certP5, certP73, certP212368817101127]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP101713045662623923553007346716641 : Nat.Prime 101713045662623923553007346716641 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 2, 5, 2050279514399, 310058472967645421]
  · decide
  · simp [certP2, certP5, certP2050279514399, certP310058472967645421]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row445 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (445*q^2) := by
  apply repeatCertificate 445 1 445 482254 352 445 1 [(2,4), (101713045662623923553007346716641,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP101713045662623923553007346716641]
  · decide +kernel
private theorem certP439 : Nat.Prime 439 := by norm_num
private theorem certP1633081 : Nat.Prime 1633081 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 5, 31, 439]
  · decide
  · simp [certP2, certP3, certP5, certP31, certP439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP91249 : Nat.Prime 91249 := by norm_num
private theorem certP9537088522817 : Nat.Prime 9537088522817 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 1633081, 91249]
  · decide
  · simp [certP2, certP1633081, certP91249]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4999 : Nat.Prime 4999 := by norm_num
private theorem certP20611 : Nat.Prime 20611 := by norm_num
private theorem certP5357788229 : Nat.Prime 5357788229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 4999, 20611]
  · decide
  · simp [certP2, certP13, certP4999, certP20611]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP743778877526239 : Nat.Prime 743778877526239 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 17, 1361, 5357788229]
  · decide
  · simp [certP2, certP3, certP17, certP1361, certP5357788229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2975115510104957 : Nat.Prime 2975115510104957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 743778877526239]
  · decide
  · simp [certP2, certP743778877526239]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row446 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (446*q^2) := by
  apply repeatCertificate 446 2 223 241127 222 223 1 [(2,4), (73,1), (9537088522817,1), (2975115510104957,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP9537088522817, certP2975115510104957]
  · decide +kernel
private theorem certP230089 : Nat.Prime 230089 := by norm_num
private theorem certP2300891 : Nat.Prime 2300891 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 230089]
  · decide
  · simp [certP2, certP5, certP230089]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13805347 : Nat.Prime 13805347 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 2300891]
  · decide
  · simp [certP2, certP3, certP2300891]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP496992493 : Nat.Prime 496992493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 13805347]
  · decide
  · simp [certP2, certP3, certP13805347]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37771429469 : Nat.Prime 37771429469 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 19, 496992493]
  · decide
  · simp [certP2, certP19, certP496992493]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP859561 : Nat.Prime 859561 := by norm_num
private theorem certP683 : Nat.Prime 683 := by norm_num
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP10253 : Nat.Prime 10253 := by norm_num
private theorem certP9555797 : Nat.Prime 9555797 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 233, 10253]
  · decide
  · simp [certP2, certP233, certP10253]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP248450723 : Nat.Prime 248450723 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 9555797]
  · decide
  · simp [certP2, certP13, certP9555797]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP492785114421337 : Nat.Prime 492785114421337 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 11, 11, 683, 248450723]
  · decide
  · simp [certP2, certP3, certP11, certP683, certP248450723]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1694315462948475412229 : Nat.Prime 1694315462948475412229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 859561, 492785114421337]
  · decide
  · simp [certP2, certP859561, certP492785114421337]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row447 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (447*q^2) := by
  apply repeatCertificate 447 1 447 482254 296 447 1 [(2,4), (37771429469,1), (1694315462948475412229,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37771429469, certP1694315462948475412229]
  · decide +kernel
private theorem certP2290097 : Nat.Prime 2290097 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 41, 3491]
  · decide
  · simp [certP2, certP41, certP3491]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1009 : Nat.Prime 1009 := by norm_num
private theorem certP1237 : Nat.Prime 1237 := by norm_num
private theorem certP42589 : Nat.Prime 42589 := by norm_num
private theorem certP14671259229013 : Nat.Prime 14671259229013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 23, 1009, 1237, 42589]
  · decide
  · simp [certP2, certP3, certP23, certP1009, certP1237, certP42589]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row448 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (448*q^2) := by
  apply repeatCertificate 448 2 224 241127 192 15032385536 7 [(41,1), (277,1), (2290097,1), (14671259229013,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP41, certP277, certP2290097, certP14671259229013]
  · decide +kernel
theorem range385_448 (s : ℕ) (lo : 385 ≤ s) (hi : s ≤ 448) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row385
  · exact row386
  · exact row387
  · exact row388
  · exact row389
  · exact row390
  · exact row391
  · exact row392
  · exact row393
  · exact row394
  · exact row395
  · exact row396
  · exact row397
  · exact row398
  · exact row399
  · exact row400
  · exact row401
  · exact row402
  · exact row403
  · exact row404
  · exact row405
  · exact row406
  · exact row407
  · exact row408
  · exact row409
  · exact row410
  · exact row411
  · exact row412
  · exact row413
  · exact row414
  · exact row415
  · exact row416
  · exact row417
  · exact row418
  · exact row419
  · exact row420
  · exact row421
  · exact row422
  · exact row423
  · exact row424
  · exact row425
  · exact row426
  · exact row427
  · exact row428
  · exact row429
  · exact row430
  · exact row431
  · exact row432
  · exact row433
  · exact row434
  · exact row435
  · exact row436
  · exact row437
  · exact row438
  · exact row439
  · exact row440
  · exact row441
  · exact row442
  · exact row443
  · exact row444
  · exact row445
  · exact row446
  · exact row447
  · exact row448
end TotientCounterexample.RepeatedRange_385_448
#print axioms TotientCounterexample.RepeatedRange_385_448.range385_448
