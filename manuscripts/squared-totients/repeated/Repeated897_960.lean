import Repeated
namespace TotientCounterexample.RepeatedRange_897_960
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
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP647033 : Nat.Prime 647033 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP3581 : Nat.Prime 3581 := by norm_num
private theorem certP2363461 : Nat.Prime 2363461 := by
  apply prime_of_lucas_residues _ 18 [2, 2, 3, 5, 11, 3581]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP3581]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP18061 : Nat.Prime 18061 := by norm_num
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP315493 : Nat.Prime 315493 := by norm_num
private theorem certP63729587 : Nat.Prime 63729587 := by
  apply prime_of_lucas_residues _ 2 [2, 101, 315493]
  · decide
  · simp [certP2, certP101, certP315493]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP55649518383376837 : Nat.Prime 55649518383376837 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 17, 79, 18061, 63729587]
  · decide
  · simp [certP2, certP3, certP17, certP79, certP18061, certP63729587]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row897 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (897*q^2) := by
  apply repeatCertificate 897 1 897 482254 528 72657 5 [(2,4), (113,1), (647033,1), (2363461,1), (55649518383376837,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP647033, certP2363461, certP55649518383376837]
  · decide +kernel
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP41341 : Nat.Prime 41341 := by norm_num
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP4297 : Nat.Prime 4297 := by norm_num
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP281 : Nat.Prime 281 := by norm_num
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP449 : Nat.Prime 449 := by norm_num
private theorem certP2192917 : Nat.Prime 2192917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 37, 449]
  · decide
  · simp [certP2, certP3, certP11, certP37, certP449]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP1423 : Nat.Prime 1423 := by norm_num
private theorem certP1115633 : Nat.Prime 1115633 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 7, 7, 1423]
  · decide
  · simp [certP2, certP7, certP1423]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP225488142990417449 : Nat.Prime 225488142990417449 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 41, 281, 2192917, 1115633]
  · decide
  · simp [certP2, certP41, certP281, certP2192917, certP1115633]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7588601414966379832060697 : Nat.Prime 7588601414966379832060697 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 89, 4297, 225488142990417449]
  · decide
  · simp [certP2, certP11, certP89, certP4297, certP225488142990417449]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row898 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (898*q^2) := by
  apply repeatCertificate 898 2 449 241127 448 449 1 [(2,4), (109,1), (41341,1), (7588601414966379832060697,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP109, certP41341, certP7588601414966379832060697]
  · decide +kernel
private theorem certP8317 : Nat.Prime 8317 := by norm_num
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP2593 : Nat.Prime 2593 := by norm_num
private theorem certP7104821 : Nat.Prime 7104821 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 137, 2593]
  · decide
  · simp [certP2, certP5, certP137, certP2593]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16554232931 : Nat.Prime 16554232931 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 233, 7104821]
  · decide
  · simp [certP2, certP5, certP233, certP7104821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP794603180689 : Nat.Prime 794603180689 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 3, 16554232931]
  · decide
  · simp [certP2, certP3, certP16554232931]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP440579 : Nat.Prime 440579 := by norm_num
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP929 : Nat.Prime 929 := by norm_num
private theorem certP8389 : Nat.Prime 8389 := by norm_num
private theorem certP6141184229 : Nat.Prime 6141184229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 197, 929, 8389]
  · decide
  · simp [certP2, certP197, certP929, certP8389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP422085581802860197 : Nat.Prime 422085581802860197 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 440579, 6141184229]
  · decide
  · simp [certP2, certP3, certP13, certP440579, certP6141184229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row899 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (899*q^2) := by
  apply repeatCertificate 899 1 899 482254 840 899 1 [(2,4), (8317,1), (794603180689,1), (422085581802860197,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP8317, certP794603180689, certP422085581802860197]
  · decide +kernel
private theorem certP8297 : Nat.Prime 8297 := by norm_num
private theorem certP1991281 : Nat.Prime 1991281 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 5, 8297]
  · decide
  · simp [certP2, certP3, certP5, certP8297]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1129 : Nat.Prime 1129 := by norm_num
private theorem certP293 : Nat.Prime 293 := by norm_num
private theorem certP260873 : Nat.Prime 260873 := by norm_num
private theorem certP5217461 : Nat.Prime 5217461 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 260873]
  · decide
  · simp [certP2, certP5, certP260873]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6114864293 : Nat.Prime 6114864293 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 293, 5217461]
  · decide
  · simp [certP2, certP293, certP5217461]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3355189348383343 : Nat.Prime 3355189348383343 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 3, 3, 1129, 6114864293]
  · decide
  · simp [certP2, certP3, certP1129, certP6114864293]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17638169474212667509491121 : Nat.Prime 17638169474212667509491121 := by
  apply prime_of_lucas_residues _ 29 [2, 2, 2, 2, 3, 5, 11, 1991281, 3355189348383343]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP1991281, certP3355189348383343]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row900 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (900*q^2) := by
  apply repeatCertificate 900 2 450 241127 240 5832000000 9 [(17638169474212667509491121,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17638169474212667509491121]
  · decide +kernel
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP2833 : Nat.Prime 2833 := by norm_num
private theorem certP283 : Nat.Prime 283 := by norm_num
private theorem certP34649 : Nat.Prime 34649 := by norm_num
private theorem certP478157 : Nat.Prime 478157 := by norm_num
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP1483 : Nat.Prime 1483 := by norm_num
private theorem certP44519 : Nat.Prime 44519 := by norm_num
private theorem certP14784498217319 : Nat.Prime 14784498217319 := by
  apply prime_of_lucas_residues _ 17 [2, 19, 71, 83, 1483, 44519]
  · decide
  · simp [certP2, certP19, certP71, certP83, certP1483, certP44519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP155524848910169223827 : Nat.Prime 155524848910169223827 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 478157, 14784498217319]
  · decide
  · simp [certP2, certP11, certP478157, certP14784498217319]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6100099514553729289984110437 : Nat.Prime 6100099514553729289984110437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 283, 34649, 155524848910169223827]
  · decide
  · simp [certP2, certP283, certP34649, certP155524848910169223827]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row901 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (901*q^2) := by
  apply repeatCertificate 901 1 901 482254 832 901 1 [(2,4), (157,1), (2833,1), (6100099514553729289984110437,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP157, certP2833, certP6100099514553729289984110437]
  · decide +kernel
private theorem certP2797 : Nat.Prime 2797 := by norm_num
private theorem certP23537 : Nat.Prime 23537 := by norm_num
private theorem certP14461 : Nat.Prime 14461 := by norm_num
private theorem certP9255041 : Nat.Prime 9255041 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 5, 14461]
  · decide
  · simp [certP2, certP5, certP14461]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2053 : Nat.Prime 2053 := by norm_num
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP795533 : Nat.Prime 795533 := by norm_num
private theorem certP135985228889 : Nat.Prime 135985228889 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 23, 929, 795533]
  · decide
  · simp [certP2, certP23, certP929, certP795533]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP45785138685095189 : Nat.Prime 45785138685095189 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 41, 2053, 135985228889]
  · decide
  · simp [certP2, certP41, certP2053, certP135985228889]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row902 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (902*q^2) := by
  apply repeatCertificate 902 2 451 241127 400 451 1 [(2,4), (2797,1), (23537,1), (9255041,1), (45785138685095189,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2797, certP23537, certP9255041, certP45785138685095189]
  · decide +kernel
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP4118599 : Nat.Prime 4118599 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 11, 11, 31, 61]
  · decide
  · simp [certP2, certP3, certP11, certP31, certP61]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16474397 : Nat.Prime 16474397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 4118599]
  · decide
  · simp [certP2, certP4118599]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1907 : Nat.Prime 1907 := by norm_num
private theorem certP4933 : Nat.Prime 4933 := by norm_num
private theorem certP1558829 : Nat.Prime 1558829 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 79, 4933]
  · decide
  · simp [certP2, certP79, certP4933]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP103793070137 : Nat.Prime 103793070137 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 29, 41, 1558829]
  · decide
  · simp [certP2, certP7, certP29, certP41, certP1558829]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP104508827148664753 : Nat.Prime 104508827148664753 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 11, 1907, 103793070137]
  · decide
  · simp [certP2, certP3, certP11, certP1907, certP103793070137]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row903 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (903*q^2) := by
  apply repeatCertificate 903 1 903 482254 504 175616343 5 [(2,4), (29,1), (73,1), (16474397,1), (104508827148664753,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP73, certP16474397, certP104508827148664753]
  · decide +kernel
private theorem certP1873 : Nat.Prime 1873 := by norm_num
private theorem certP2659 : Nat.Prime 2659 := by norm_num
private theorem certP1988933 : Nat.Prime 1988933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 17, 2659]
  · decide
  · simp [certP2, certP11, certP17, certP2659]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP6269773 : Nat.Prime 6269773 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 19, 107, 257]
  · decide
  · simp [certP2, certP3, certP19, certP107, certP257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP37217 : Nat.Prime 37217 := by norm_num
private theorem certP6699061 : Nat.Prime 6699061 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 3, 5, 37217]
  · decide
  · simp [certP2, certP3, certP5, certP37217]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP66990611 : Nat.Prime 66990611 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 6699061]
  · decide
  · simp [certP2, certP5, certP6699061]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP401943667 : Nat.Prime 401943667 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 66990611]
  · decide
  · simp [certP2, certP3, certP66990611]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1159205535629 : Nat.Prime 1159205535629 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 103, 401943667]
  · decide
  · simp [certP2, certP7, certP103, certP401943667]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row904 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (904*q^2) := by
  apply repeatCertificate 904 2 452 241127 448 1851392 7 [(5,1), (1873,1), (1988933,1), (6269773,1), (1159205535629,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP1873, certP1988933, certP6269773, certP1159205535629]
  · decide +kernel
private theorem certP62597 : Nat.Prime 62597 := by norm_num
private theorem certP2383 : Nat.Prime 2383 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP138909781 : Nat.Prime 138909781 := by
  apply prime_of_lucas_residues _ 18 [2, 2, 3, 3, 5, 43, 131, 137]
  · decide
  · simp [certP2, certP3, certP5, certP43, certP131, certP137]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27763 : Nat.Prime 27763 := by norm_num
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP7477 : Nat.Prime 7477 := by norm_num
private theorem certP68369689 : Nat.Prime 68369689 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 3, 127, 7477]
  · decide
  · simp [certP2, certP3, certP127, certP7477]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11309915795877650227823299 : Nat.Prime 11309915795877650227823299 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 2383, 138909781, 27763, 68369689]
  · decide
  · simp [certP2, certP3, certP2383, certP138909781, certP27763, certP68369689]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP45239663183510600911293197 : Nat.Prime 45239663183510600911293197 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11309915795877650227823299]
  · decide
  · simp [certP2, certP11309915795877650227823299]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row905 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (905*q^2) := by
  apply repeatCertificate 905 1 905 482254 720 565625 5 [(2,4), (62597,1), (45239663183510600911293197,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP62597, certP45239663183510600911293197]
  · decide +kernel
private theorem certP6067 : Nat.Prime 6067 := by norm_num
private theorem certP552909979 : Nat.Prime 552909979 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 61, 83, 6067]
  · decide
  · simp [certP2, certP3, certP61, certP83, certP6067]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2725846196471 : Nat.Prime 2725846196471 := by
  apply prime_of_lucas_residues _ 13 [2, 5, 17, 29, 552909979]
  · decide
  · simp [certP2, certP5, certP17, certP29, certP552909979]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5009 : Nat.Prime 5009 := by norm_num
private theorem certP2173907 : Nat.Prime 2173907 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 31, 5009]
  · decide
  · simp [certP2, certP7, certP31, certP5009]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP356621 : Nat.Prime 356621 := by norm_num
private theorem certP19970777 : Nat.Prime 19970777 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 356621]
  · decide
  · simp [certP2, certP7, certP356621]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP173658447662957 : Nat.Prime 173658447662957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2173907, 19970777]
  · decide
  · simp [certP2, certP2173907, certP19970777]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP227215785142622187557195878561 : Nat.Prime 227215785142622187557195878561 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 5, 2725846196471, 173658447662957]
  · decide
  · simp [certP2, certP3, certP5, certP2725846196471, certP173658447662957]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row906 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (906*q^2) := by
  apply repeatCertificate 906 2 453 241127 300 36693 5 [(2,4), (227215785142622187557195878561,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP227215785142622187557195878561]
  · decide +kernel
private theorem certP709 : Nat.Prime 709 := by norm_num
private theorem certP21617 : Nat.Prime 21617 := by norm_num
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP5343713 : Nat.Prime 5343713 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 11, 17, 19, 47]
  · decide
  · simp [certP2, certP11, certP17, certP19, certP47]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP68895581 : Nat.Prime 68895581 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 13, 23, 41, 281]
  · decide
  · simp [certP2, certP5, certP13, certP23, certP41, certP281]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2791 : Nat.Prime 2791 := by norm_num
private theorem certP3533 : Nat.Prime 3533 := by norm_num
private theorem certP8017 : Nat.Prime 8017 := by norm_num
private theorem certP632419634009 : Nat.Prime 632419634009 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2791, 3533, 8017]
  · decide
  · simp [certP2, certP2791, certP3533, certP8017]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row907 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (907*q^2) := by
  apply repeatCertificate 907 1 907 482254 906 907 1 [(2,4), (709,1), (21617,1), (5343713,1), (68895581,1), (632419634009,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP709, certP21617, certP5343713, certP68895581, certP632419634009]
  · decide +kernel
private theorem certP601 : Nat.Prime 601 := by norm_num
private theorem certP179 : Nat.Prime 179 := by norm_num
private theorem certP178301 : Nat.Prime 178301 := by norm_num
private theorem certP1069807 : Nat.Prime 1069807 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 178301]
  · decide
  · simp [certP2, certP3, certP178301]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14170663523 : Nat.Prime 14170663523 := by
  apply prime_of_lucas_residues _ 2 [2, 37, 179, 1069807]
  · decide
  · simp [certP2, certP37, certP179, certP1069807]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP199 : Nat.Prime 199 := by norm_num
private theorem certP643 : Nat.Prime 643 := by norm_num
private theorem certP13518433 : Nat.Prime 13518433 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 3, 73, 643]
  · decide
  · simp [certP2, certP3, certP73, certP643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP459626723 : Nat.Prime 459626723 := by
  apply prime_of_lucas_residues _ 2 [2, 17, 13518433]
  · decide
  · simp [certP2, certP17, certP13518433]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16097966346353 : Nat.Prime 16097966346353 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 11, 199, 459626723]
  · decide
  · simp [certP2, certP11, certP199, certP459626723]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1645193250764956449001836229 : Nat.Prime 1645193250764956449001836229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 601, 14170663523, 16097966346353]
  · decide
  · simp [certP2, certP3, certP601, certP14170663523, certP16097966346353]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row908 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (908*q^2) := by
  apply repeatCertificate 908 2 454 241127 452 929792 12 [(13,2), (1645193250764956449001836229,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP1645193250764956449001836229]
  · decide +kernel
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP45319 : Nat.Prime 45319 := by norm_num
private theorem certP136303 : Nat.Prime 136303 := by norm_num
private theorem certP3221 : Nat.Prime 3221 := by norm_num
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP907 : Nat.Prime 907 := by norm_num
private theorem certP23830519 : Nat.Prime 23830519 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 29, 151, 907]
  · decide
  · simp [certP2, certP3, certP29, certP151, certP907]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14737555526209 : Nat.Prime 14737555526209 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 3, 3221, 23830519]
  · decide
  · simp [certP2, certP3, certP3221, certP23830519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP788563346280354355686095827073 : Nat.Prime 788563346280354355686095827073 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 31, 37, 59, 45319, 136303, 14737555526209]
  · decide
  · simp [certP2, certP31, certP37, certP59, certP45319, certP136303, certP14737555526209]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row909 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (909*q^2) := by
  apply repeatCertificate 909 1 909 482254 600 73629 3 [(2,4), (17,1), (788563346280354355686095827073,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP788563346280354355686095827073]
  · decide +kernel
private theorem certP4129 : Nat.Prime 4129 := by norm_num
private theorem certP139 : Nat.Prime 139 := by norm_num
private theorem certP1124789 : Nat.Prime 1124789 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 17, 17, 139]
  · decide
  · simp [certP2, certP7, certP17, certP139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP35897 : Nat.Prime 35897 := by norm_num
private theorem certP4164053 : Nat.Prime 4164053 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 29, 35897]
  · decide
  · simp [certP2, certP29, certP35897]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP389 : Nat.Prime 389 := by norm_num
private theorem certP383 : Nat.Prime 383 := by norm_num
private theorem certP2671 : Nat.Prime 2671 := by norm_num
private theorem certP6137959 : Nat.Prime 6137959 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 383, 2671]
  · decide
  · simp [certP2, certP3, certP383, certP2671]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4775332103 : Nat.Prime 4775332103 := by
  apply prime_of_lucas_residues _ 5 [2, 389, 6137959]
  · decide
  · simp [certP2, certP389, certP6137959]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8423685829693 : Nat.Prime 8423685829693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 7, 7, 4775332103]
  · decide
  · simp [certP2, certP3, certP7, certP4775332103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row910 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (910*q^2) := by
  apply repeatCertificate 910 2 455 241127 288 455 1 [(2,4), (109,1), (4129,1), (1124789,1), (4164053,1), (8423685829693,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP109, certP4129, certP1124789, certP4164053, certP8423685829693]
  · decide +kernel
private theorem certP18773 : Nat.Prime 18773 := by norm_num
private theorem certP1367 : Nat.Prime 1367 := by norm_num
private theorem certP6581 : Nat.Prime 6581 := by norm_num
private theorem certP63027566363 : Nat.Prime 63027566363 := by
  apply prime_of_lucas_residues _ 2 [2, 31, 113, 1367, 6581]
  · decide
  · simp [certP2, certP31, certP113, certP1367, certP6581]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8823859290821 : Nat.Prime 8823859290821 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 63027566363]
  · decide
  · simp [certP2, certP5, certP7, certP63027566363]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4229 : Nat.Prime 4229 := by norm_num
private theorem certP31793623 : Nat.Prime 31793623 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 179, 4229]
  · decide
  · simp [certP2, certP3, certP7, certP179, certP4229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP25933 : Nat.Prime 25933 := by norm_num
private theorem certP43100647 : Nat.Prime 43100647 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 277, 25933]
  · decide
  · simp [certP2, certP3, certP277, certP25933]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21925211548385297 : Nat.Prime 21925211548385297 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 31793623, 43100647]
  · decide
  · simp [certP2, certP31793623, certP43100647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row911 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (911*q^2) := by
  apply repeatCertificate 911 1 911 482254 910 911 1 [(2,4), (18773,1), (8823859290821,1), (21925211548385297,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP18773, certP8823859290821, certP21925211548385297]
  · decide +kernel
private theorem certP62903 : Nat.Prime 62903 := by norm_num
private theorem certP128322121 : Nat.Prime 128322121 := by
  apply prime_of_lucas_residues _ 26 [2, 2, 2, 3, 5, 17, 62903]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP62903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4619596357 : Nat.Prime 4619596357 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 128322121]
  · decide
  · simp [certP2, certP3, certP128322121]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP1951 : Nat.Prime 1951 := by norm_num
private theorem certP3181 : Nat.Prime 3181 := by norm_num
private theorem certP58632193 : Nat.Prime 58632193 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3181]
  · decide
  · simp [certP2, certP3, certP3181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11658314793068389 : Nat.Prime 11658314793068389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 19, 149, 1951, 58632193]
  · decide
  · simp [certP2, certP3, certP19, certP149, certP1951, certP58632193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row912 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (912*q^2) := by
  apply repeatCertificate 912 2 456 241127 288 2420637696 7 [(4619596357,1), (11658314793068389,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP4619596357, certP11658314793068389]
  · decide +kernel
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP2179 : Nat.Prime 2179 := by norm_num
private theorem certP62376838441 : Nat.Prime 62376838441 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 5, 7, 53, 643, 2179]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP53, certP643, certP2179]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28097 : Nat.Prime 28097 := by norm_num
private theorem certP38783 : Nat.Prime 38783 := by norm_num
private theorem certP200237 : Nat.Prime 200237 := by norm_num
private theorem certP17220383 : Nat.Prime 17220383 := by
  apply prime_of_lucas_residues _ 5 [2, 43, 200237]
  · decide
  · simp [certP2, certP43, certP200237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5629442827781769901 : Nat.Prime 5629442827781769901 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 5, 28097, 38783, 17220383]
  · decide
  · simp [certP2, certP3, certP5, certP28097, certP38783, certP17220383]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP42108232351807638859481 : Nat.Prime 42108232351807638859481 := by
  apply prime_of_lucas_residues _ 12 [2, 2, 2, 5, 11, 17, 5629442827781769901]
  · decide
  · simp [certP2, certP5, certP11, certP17, certP5629442827781769901]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row913 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (913*q^2) := by
  apply repeatCertificate 913 1 913 482254 820 913 1 [(2,4), (62376838441,1), (42108232351807638859481,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP62376838441, certP42108232351807638859481]
  · decide +kernel
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP32009 : Nat.Prime 32009 := by norm_num
private theorem certP18059 : Nat.Prime 18059 := by norm_num
private theorem certP4586987 : Nat.Prime 4586987 := by
  apply prime_of_lucas_residues _ 2 [2, 127, 18059]
  · decide
  · simp [certP2, certP127, certP18059]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP797 : Nat.Prime 797 := by norm_num
private theorem certP170857 : Nat.Prime 170857 := by norm_num
private theorem certP1634076349 : Nat.Prime 1634076349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 797, 170857]
  · decide
  · simp [certP2, certP3, certP797, certP170857]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14905375478545005312541 : Nat.Prime 14905375478545005312541 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 11, 23, 131, 4586987, 1634076349]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP23, certP131, certP4586987, certP1634076349]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row914 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (914*q^2) := by
  apply repeatCertificate 914 2 457 241127 456 457 1 [(2,4), (5,2), (17,1), (181,1), (32009,1), (14905375478545005312541,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP17, certP181, certP32009, certP14905375478545005312541]
  · decide +kernel
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP57809 : Nat.Prime 57809 := by norm_num
private theorem certP42793 : Nat.Prime 42793 := by norm_num
private theorem certP57513793 : Nat.Prime 57513793 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 2, 2, 3, 7, 42793]
  · decide
  · simp [certP2, certP3, certP7, certP42793]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2437 : Nat.Prime 2437 := by norm_num
private theorem certP12917 : Nat.Prime 12917 := by norm_num
private theorem certP8007055423357 : Nat.Prime 8007055423357 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 11, 41, 47, 2437, 12917]
  · decide
  · simp [certP2, certP3, certP11, certP41, certP47, certP2437, certP12917]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row915 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (915*q^2) := by
  apply repeatCertificate 915 1 915 482254 480 231609375 6 [(2,4), (97,1), (57809,1), (57513793,1), (8007055423357,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP97, certP57809, certP57513793, certP8007055423357]
  · decide +kernel
private theorem certP509 : Nat.Prime 509 := by norm_num
private theorem certP227 : Nat.Prime 227 := by norm_num
private theorem certP399647 : Nat.Prime 399647 := by norm_num
private theorem certP857 : Nat.Prime 857 := by norm_num
private theorem certP2817817 : Nat.Prime 2817817 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 137, 857]
  · decide
  · simp [certP2, certP3, certP137, certP857]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP43738633336031980301 : Nat.Prime 43738633336031980301 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 5, 29, 59, 227, 399647, 2817817]
  · decide
  · simp [certP2, certP5, certP29, certP59, certP227, certP399647, certP2817817]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row916 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (916*q^2) := by
  apply repeatCertificate 916 2 458 241127 456 117248 9 [(5,2), (17,1), (37,1), (509,1), (6581,1), (43738633336031980301,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP17, certP37, certP509, certP6581, certP43738633336031980301]
  · decide +kernel
private theorem certP3986513 : Nat.Prime 3986513 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 41, 59, 103]
  · decide
  · simp [certP2, certP41, certP59, certP103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP297151 : Nat.Prime 297151 := by norm_num
private theorem certP7907 : Nat.Prime 7907 := by norm_num
private theorem certP556043 : Nat.Prime 556043 := by norm_num
private theorem certP1112087 : Nat.Prime 1112087 := by
  apply prime_of_lucas_residues _ 5 [2, 556043]
  · decide
  · simp [certP2, certP556043]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP86742787 : Nat.Prime 86742787 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 13, 1112087]
  · decide
  · simp [certP2, certP3, certP13, certP1112087]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP50831273183 : Nat.Prime 50831273183 := by
  apply prime_of_lucas_residues _ 5 [2, 293, 86742787]
  · decide
  · simp [certP2, certP293, certP86742787]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP101662546367 : Nat.Prime 101662546367 := by
  apply prime_of_lucas_residues _ 5 [2, 50831273183]
  · decide
  · simp [certP2, certP50831273183]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5440428063910345393 : Nat.Prime 5440428063910345393 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 47, 7907, 101662546367]
  · decide
  · simp [certP2, certP3, certP47, certP7907, certP101662546367]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP569053281145896111444120737 : Nat.Prime 569053281145896111444120737 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 11, 297151, 5440428063910345393]
  · decide
  · simp [certP2, certP11, certP297151, certP5440428063910345393]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row917 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (917*q^2) := by
  apply repeatCertificate 917 1 917 482254 780 917 1 [(2,4), (3986513,1), (569053281145896111444120737,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP3986513, certP569053281145896111444120737]
  · decide +kernel
private theorem certP677 : Nat.Prime 677 := by norm_num
private theorem certP158761 : Nat.Prime 158761 := by norm_num
private theorem certP1183397 : Nat.Prime 1183397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 19, 23, 677]
  · decide
  · simp [certP2, certP19, certP23, certP677]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4799 : Nat.Prime 4799 := by norm_num
private theorem certP520409 : Nat.Prime 520409 := by norm_num
private theorem certP21817660222177 : Nat.Prime 21817660222177 := by
  apply prime_of_lucas_residues _ 31 [2, 2, 2, 2, 2, 3, 7, 13, 4799, 520409]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP4799, certP520409]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row918 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (918*q^2) := by
  apply repeatCertificate 918 2 459 241127 288 3011499 4 [(2,4), (677,1), (158761,1), (1183397,1), (21817660222177,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP677, certP158761, certP1183397, certP21817660222177]
  · decide +kernel
private theorem certP641 : Nat.Prime 641 := by norm_num
private theorem certP3299 : Nat.Prime 3299 := by norm_num
private theorem certP1253621 : Nat.Prime 1253621 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 19, 3299]
  · decide
  · simp [certP2, certP5, certP19, certP3299]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2507243 : Nat.Prime 2507243 := by
  apply prime_of_lucas_residues _ 2 [2, 1253621]
  · decide
  · simp [certP2, certP1253621]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP653 : Nat.Prime 653 := by norm_num
private theorem certP19477 : Nat.Prime 19477 := by norm_num
private theorem certP1447 : Nat.Prime 1447 := by norm_num
private theorem certP37441 : Nat.Prime 37441 := by norm_num
private theorem certP1946933 : Nat.Prime 1946933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 37441]
  · decide
  · simp [certP2, certP13, certP37441]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27257063 : Nat.Prime 27257063 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 1946933]
  · decide
  · simp [certP2, certP7, certP1946933]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3786333135457 : Nat.Prime 3786333135457 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 1447, 27257063]
  · decide
  · simp [certP2, certP3, certP1447, certP27257063]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP288938436257881684903 : Nat.Prime 288938436257881684903 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 653, 19477, 3786333135457]
  · decide
  · simp [certP2, certP3, certP653, certP19477, certP3786333135457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1173590972216402479868028934981 : Nat.Prime 1173590972216402479868028934981 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 5, 2507243, 288938436257881684903]
  · decide
  · simp [certP2, certP3, certP5, certP2507243, certP288938436257881684903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row919 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (919*q^2) := by
  apply repeatCertificate 919 1 919 482254 918 919 1 [(2,4), (5,1), (641,1), (1173590972216402479868028934981,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP641, certP1173590972216402479868028934981]
  · decide +kernel
private theorem certP937 : Nat.Prime 937 := by norm_num
private theorem certP6367 : Nat.Prime 6367 := by norm_num
private theorem certP30881 : Nat.Prime 30881 := by norm_num
private theorem certP521 : Nat.Prime 521 := by norm_num
private theorem certP6829 : Nat.Prime 6829 := by norm_num
private theorem certP193670441 : Nat.Prime 193670441 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 709, 6829]
  · decide
  · simp [certP2, certP5, certP709, certP6829]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP605413798567 : Nat.Prime 605413798567 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 521, 193670441]
  · decide
  · simp [certP2, certP3, certP521, certP193670441]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5951802681537855220451 : Nat.Prime 5951802681537855220451 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 5, 6367, 30881, 605413798567]
  · decide
  · simp [certP2, certP5, certP6367, certP30881, certP605413798567]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP547565846701482680281493 : Nat.Prime 547565846701482680281493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 5951802681537855220451]
  · decide
  · simp [certP2, certP23, certP5951802681537855220451]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row920 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (920*q^2) := by
  apply repeatCertificate 920 2 460 241127 352 1884160 7 [(181,1), (937,1), (547565846701482680281493,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP181, certP937, certP547565846701482680281493]
  · decide +kernel
private theorem certP3001 : Nat.Prime 3001 := by norm_num
private theorem certP1794599 : Nat.Prime 1794599 := by
  apply prime_of_lucas_residues _ 7 [2, 13, 23, 3001]
  · decide
  · simp [certP2, certP13, certP23, certP3001]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37361 : Nat.Prime 37361 := by norm_num
private theorem certP1868051 : Nat.Prime 1868051 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 5, 37361]
  · decide
  · simp [certP2, certP5, certP37361]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP112083061 : Nat.Prime 112083061 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 1868051]
  · decide
  · simp [certP2, certP3, certP5, certP1868051]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28244931373 : Nat.Prime 28244931373 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 7, 112083061]
  · decide
  · simp [certP2, certP3, certP7, certP112083061]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP45137 : Nat.Prime 45137 := by norm_num
private theorem certP14902883291 : Nat.Prime 14902883291 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 137, 241, 45137]
  · decide
  · simp [certP2, certP5, certP137, certP241, certP45137]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP841861831628246777087 : Nat.Prime 841861831628246777087 := by
  apply prime_of_lucas_residues _ 5 [2, 28244931373, 14902883291]
  · decide
  · simp [certP2, certP28244931373, certP14902883291]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP350506621073347048795944322217 : Nat.Prime 350506621073347048795944322217 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 29, 1794599, 841861831628246777087]
  · decide
  · simp [certP2, certP29, certP1794599, certP841861831628246777087]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row921 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (921*q^2) := by
  apply repeatCertificate 921 1 921 482254 612 74601 5 [(2,4), (41,1), (350506621073347048795944322217,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP350506621073347048795944322217]
  · decide +kernel
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP2953 : Nat.Prime 2953 := by norm_num
private theorem certP669113 : Nat.Prime 669113 := by norm_num
private theorem certP93047 : Nat.Prime 93047 := by norm_num
private theorem certP1674847 : Nat.Prime 1674847 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 93047]
  · decide
  · simp [certP2, certP3, certP93047]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP36739 : Nat.Prime 36739 := by norm_num
private theorem certP261061 : Nat.Prime 261061 := by norm_num
private theorem certP38364480317 : Nat.Prime 38364480317 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 36739, 261061]
  · decide
  · simp [certP2, certP36739, certP261061]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP54487930281132551153 : Nat.Prime 54487930281132551153 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 53, 1674847, 38364480317]
  · decide
  · simp [certP2, certP53, certP1674847, certP38364480317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row922 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (922*q^2) := by
  apply repeatCertificate 922 2 461 241127 460 461 1 [(2,4), (353,1), (2953,1), (669113,1), (54487930281132551153,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP353, certP2953, certP669113, certP54487930281132551153]
  · decide +kernel
private theorem certP446227 : Nat.Prime 446227 := by norm_num
private theorem certP9265457429 : Nat.Prime 9265457429 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 29, 179, 446227]
  · decide
  · simp [certP2, certP29, certP179, certP446227]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2311 : Nat.Prime 2311 := by norm_num
private theorem certP881473 : Nat.Prime 881473 := by norm_num
private theorem certP627608777 : Nat.Prime 627608777 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 89, 881473]
  · decide
  · simp [certP2, certP89, certP881473]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP433 : Nat.Prime 433 := by norm_num
private theorem certP284129 : Nat.Prime 284129 := by norm_num
private theorem certP2214501427 : Nat.Prime 2214501427 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 433, 284129]
  · decide
  · simp [certP2, certP3, certP433, certP284129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33356172774341394697 : Nat.Prime 33356172774341394697 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 627608777, 2214501427]
  · decide
  · simp [certP2, certP3, certP627608777, certP2214501427]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP308344461126011852579069 : Nat.Prime 308344461126011852579069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2311, 33356172774341394697]
  · decide
  · simp [certP2, certP2311, certP33356172774341394697]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row923 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (923*q^2) := by
  apply repeatCertificate 923 1 923 482254 840 923 1 [(2,4), (9265457429,1), (308344461126011852579069,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP9265457429, certP308344461126011852579069]
  · decide +kernel
private theorem certP2617 : Nat.Prime 2617 := by norm_num
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP96737 : Nat.Prime 96737 := by norm_num
private theorem certP1283313043 : Nat.Prime 1283313043 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 11, 67, 96737]
  · decide
  · simp [certP2, certP3, certP11, certP67, certP96737]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP744321564941 : Nat.Prime 744321564941 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 29, 1283313043]
  · decide
  · simp [certP2, certP5, certP29, certP1283313043]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2585814870067540930337 : Nat.Prime 2585814870067540930337 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 7, 7, 37, 233, 257, 744321564941]
  · decide
  · simp [certP2, certP7, certP37, certP233, certP257, certP744321564941]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row924 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (924*q^2) := by
  apply repeatCertificate 924 2 462 241127 240 9580032 9 [(29,1), (61,1), (2617,1), (2585814870067540930337,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP29, certP61, certP2617, certP2585814870067540930337]
  · decide +kernel
private theorem certP271 : Nat.Prime 271 := by norm_num
private theorem certP3418937 : Nat.Prime 3418937 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 19, 83, 271]
  · decide
  · simp [certP2, certP19, certP83, certP271]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP142559 : Nat.Prime 142559 := by norm_num
private theorem certP473295881 : Nat.Prime 473295881 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 83, 142559]
  · decide
  · simp [certP2, certP5, certP83, certP142559]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP163171 : Nat.Prime 163171 := by norm_num
private theorem certP4895131 : Nat.Prime 4895131 := by
  apply prime_of_lucas_residues _ 10 [2, 3, 5, 163171]
  · decide
  · simp [certP2, certP3, certP5, certP163171]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3309108557 : Nat.Prime 3309108557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 13, 4895131]
  · decide
  · simp [certP2, certP13, certP4895131]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19854651343 : Nat.Prime 19854651343 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3309108557]
  · decide
  · simp [certP2, certP3, certP3309108557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1794542806985713 : Nat.Prime 1794542806985713 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 7, 269, 19854651343]
  · decide
  · simp [certP2, certP3, certP7, certP269, certP19854651343]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row925 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (925*q^2) := by
  apply repeatCertificate 925 1 925 482254 720 578125 3 [(2,4), (3418937,1), (473295881,1), (1794542806985713,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP3418937, certP473295881, certP1794542806985713]
  · decide +kernel
private theorem certP307 : Nat.Prime 307 := by norm_num
private theorem certP8035356601 : Nat.Prime 8035356601 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 3, 3, 5, 5, 37, 131, 307]
  · decide
  · simp [certP2, certP3, certP5, certP37, certP131, certP307]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21832337 : Nat.Prime 21832337 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 23, 41, 1447]
  · decide
  · simp [certP2, certP23, certP41, certP1447]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP401 : Nat.Prime 401 := by norm_num
private theorem certP1093 : Nat.Prime 1093 := by norm_num
private theorem certP750357617 : Nat.Prime 750357617 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 107, 401, 1093]
  · decide
  · simp [certP2, certP107, certP401, certP1093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP294877086567496723 : Nat.Prime 294877086567496723 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 21832337, 750357617]
  · decide
  · simp [certP2, certP3, certP21832337, certP750357617]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2948770865674967231 : Nat.Prime 2948770865674967231 := by
  apply prime_of_lucas_residues _ 13 [2, 5, 294877086567496723]
  · decide
  · simp [certP2, certP5, certP294877086567496723]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23590166925399737849 : Nat.Prime 23590166925399737849 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2948770865674967231]
  · decide
  · simp [certP2, certP2948770865674967231]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4812394052781546521197 : Nat.Prime 4812394052781546521197 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 17, 23590166925399737849]
  · decide
  · simp [certP2, certP3, certP17, certP23590166925399737849]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row926 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (926*q^2) := by
  apply repeatCertificate 926 2 463 241127 462 463 1 [(2,4), (8035356601,1), (4812394052781546521197,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP8035356601, certP4812394052781546521197]
  · decide +kernel
private theorem certP593 : Nat.Prime 593 := by norm_num
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP3511 : Nat.Prime 3511 := by norm_num
private theorem certP102079 : Nat.Prime 102079 := by norm_num
private theorem certP876569 : Nat.Prime 876569 := by norm_num
private theorem certP47666069083 : Nat.Prime 47666069083 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 19, 53, 876569]
  · decide
  · simp [certP2, certP3, certP19, certP53, certP876569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP302015586783880051395007601 : Nat.Prime 302015586783880051395007601 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 5, 193, 229, 3511, 102079, 47666069083]
  · decide
  · simp [certP2, certP5, certP193, certP229, certP3511, certP102079, certP47666069083]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row927 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (927*q^2) := by
  apply repeatCertificate 927 1 927 482254 612 6082047 5 [(2,4), (593,1), (302015586783880051395007601,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP593, certP302015586783880051395007601]
  · decide +kernel
private theorem certP331 : Nat.Prime 331 := by norm_num
private theorem certP29670841 : Nat.Prime 29670841 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 3, 3, 5, 83, 331]
  · decide
  · simp [certP2, certP3, certP5, certP83, certP331]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1151 : Nat.Prime 1151 := by norm_num
private theorem certP10007 : Nat.Prime 10007 := by norm_num
private theorem certP4763333 : Nat.Prime 4763333 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 17, 10007]
  · decide
  · simp [certP2, certP7, certP17, certP10007]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP679841939093 : Nat.Prime 679841939093 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 31, 1151, 4763333]
  · decide
  · simp [certP2, certP31, certP1151, certP4763333]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1359683878187 : Nat.Prime 1359683878187 := by
  apply prime_of_lucas_residues _ 2 [2, 679841939093]
  · decide
  · simp [certP2, certP679841939093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19035574294619 : Nat.Prime 19035574294619 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 1359683878187]
  · decide
  · simp [certP2, certP7, certP1359683878187]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1446322934905151621 : Nat.Prime 1446322934905151621 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 29, 131, 19035574294619]
  · decide
  · simp [certP2, certP5, certP29, certP131, certP19035574294619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row928 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (928*q^2) := by
  apply repeatCertificate 928 2 464 241127 448 486539264 6 [(13,1), (29670841,1), (1446322934905151621,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP29670841, certP1446322934905151621]
  · decide +kernel
private theorem certP212593 : Nat.Prime 212593 := by norm_num
private theorem certP1275559 : Nat.Prime 1275559 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 212593]
  · decide
  · simp [certP2, certP3, certP212593]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1515364093 : Nat.Prime 1515364093 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 11, 1275559]
  · decide
  · simp [certP2, certP3, certP11, certP1275559]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP983 : Nat.Prime 983 := by norm_num
private theorem certP7266817 : Nat.Prime 7266817 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 19, 83]
  · decide
  · simp [certP2, certP3, certP19, certP83]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3134817651997 : Nat.Prime 3134817651997 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 23, 521, 7266817]
  · decide
  · simp [certP2, certP3, certP23, certP521, certP7266817]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP103684429779399633606509 : Nat.Prime 103684429779399633606509 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 401, 983, 1907, 3134817651997]
  · decide
  · simp [certP2, certP11, certP401, certP983, certP1907, certP3134817651997]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row929 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (929*q^2) := by
  apply repeatCertificate 929 1 929 482254 928 929 1 [(2,4), (5,2), (1515364093,1), (103684429779399633606509,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP1515364093, certP103684429779399633606509]
  · decide +kernel
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP14503 : Nat.Prime 14503 := by norm_num
private theorem certP1827379 : Nat.Prime 1827379 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 7, 14503]
  · decide
  · simp [certP2, certP3, certP7, certP14503]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3631 : Nat.Prime 3631 := by norm_num
private theorem certP10613 : Nat.Prime 10613 := by norm_num
private theorem certP77071607 : Nat.Prime 77071607 := by
  apply prime_of_lucas_residues _ 5 [2, 3631, 10613]
  · decide
  · simp [certP2, certP3631, certP10613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP39858010580383511213 : Nat.Prime 39858010580383511213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 139, 509, 1827379, 77071607]
  · decide
  · simp [certP2, certP139, certP509, certP1827379, certP77071607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP361591871985239213724337 : Nat.Prime 361591871985239213724337 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 3, 3, 3, 7, 39858010580383511213]
  · decide
  · simp [certP2, certP3, certP7, certP39858010580383511213]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row930 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (930*q^2) := by
  apply repeatCertificate 930 2 465 241127 240 117703125 6 [(2,4), (173,1), (361591871985239213724337,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP173, certP361591871985239213724337]
  · decide +kernel
private theorem certP5647 : Nat.Prime 5647 := by norm_num
private theorem certP53569 : Nat.Prime 53569 := by norm_num
private theorem certP101921 : Nat.Prime 101921 := by norm_num
private theorem certP2988163907873 : Nat.Prime 2988163907873 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 11, 13, 43, 149, 101921]
  · decide
  · simp [certP2, certP11, certP13, certP43, certP149, certP101921]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP764950615058675757790618073 : Nat.Prime 764950615058675757790618073 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 79, 103, 5647, 53569, 2988163907873]
  · decide
  · simp [certP2, certP13, certP79, certP103, certP5647, certP53569, certP2988163907873]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row931 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (931*q^2) := by
  apply repeatCertificate 931 1 931 482254 756 2235331 3 [(2,4), (5,1), (229,1), (764950615058675757790618073,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP229, certP764950615058675757790618073]
  · decide +kernel
private theorem certP12553 : Nat.Prime 12553 := by norm_num
private theorem certP104842657 : Nat.Prime 104842657 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 3, 29, 12553]
  · decide
  · simp [certP2, certP3, certP29, certP12553]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4007 : Nat.Prime 4007 := by norm_num
private theorem certP8951 : Nat.Prime 8951 := by norm_num
private theorem certP727 : Nat.Prime 727 := by norm_num
private theorem certP89559131 : Nat.Prime 89559131 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 97, 127, 727]
  · decide
  · simp [certP2, certP5, certP97, certP127, certP727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5863615424833 : Nat.Prime 5863615424833 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 3, 11, 31, 89559131]
  · decide
  · simp [certP2, certP3, certP11, certP31, certP89559131]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23554527720908183247473 : Nat.Prime 23554527720908183247473 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 4007, 8951, 5863615424833]
  · decide
  · simp [certP2, certP7, certP4007, certP8951, certP5863615424833]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row932 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (932*q^2) := by
  apply repeatCertificate 932 2 466 241127 464 119296 9 [(104842657,1), (23554527720908183247473,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP104842657, certP23554527720908183247473]
  · decide +kernel
private theorem certP1489 : Nat.Prime 1489 := by norm_num
private theorem certP45121 : Nat.Prime 45121 := by norm_num
private theorem certP332451529 : Nat.Prime 332451529 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 307, 45121]
  · decide
  · simp [certP2, certP3, certP307, certP45121]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18133 : Nat.Prime 18133 := by norm_num
private theorem certP27924821 : Nat.Prime 27924821 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 7, 11, 18133]
  · decide
  · simp [certP2, certP5, certP7, certP11, certP18133]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1087 : Nat.Prime 1087 := by norm_num
private theorem certP637695073 : Nat.Prime 637695073 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 3, 3, 7, 97, 1087]
  · decide
  · simp [certP2, certP3, certP7, certP97, certP1087]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP85404869594248850669 : Nat.Prime 85404869594248850669 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 109, 27924821, 637695073]
  · decide
  · simp [certP2, certP11, certP109, certP27924821, certP637695073]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row933 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (933*q^2) := by
  apply repeatCertificate 933 1 933 482254 620 933 1 [(2,4), (29,1), (1489,1), (332451529,1), (85404869594248850669,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP1489, certP332451529, certP85404869594248850669]
  · decide +kernel
private theorem certP2089 : Nat.Prime 2089 := by norm_num
private theorem certP496681 : Nat.Prime 496681 := by norm_num
private theorem certP600973 : Nat.Prime 600973 := by norm_num
private theorem certP20341 : Nat.Prime 20341 := by norm_num
private theorem certP11171 : Nat.Prime 11171 := by norm_num
private theorem certP30295753 : Nat.Prime 30295753 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 113, 11171]
  · decide
  · simp [certP2, certP3, certP113, certP11171]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3756673373 : Nat.Prime 3756673373 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 31, 30295753]
  · decide
  · simp [certP2, certP31, certP30295753]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7513346747 : Nat.Prime 7513346747 := by
  apply prime_of_lucas_residues _ 2 [2, 3756673373]
  · decide
  · simp [certP2, certP3756673373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12837634839181069 : Nat.Prime 12837634839181069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 20341, 7513346747]
  · decide
  · simp [certP2, certP3, certP7, certP20341, certP7513346747]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row934 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (934*q^2) := by
  apply repeatCertificate 934 2 467 241127 466 467 1 [(2,4), (5,1), (2089,1), (496681,1), (600973,1), (12837634839181069,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP2089, certP496681, certP600973, certP12837634839181069]
  · decide +kernel
private theorem certP481489 : Nat.Prime 481489 := by norm_num
private theorem certP175261997 : Nat.Prime 175261997 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 13, 481489]
  · decide
  · simp [certP2, certP7, certP13, certP481489]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP247094261 : Nat.Prime 247094261 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 7, 89, 2833]
  · decide
  · simp [certP2, certP5, certP7, certP89, certP2833]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1976754089 : Nat.Prime 1976754089 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 247094261]
  · decide
  · simp [certP2, certP247094261]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP599 : Nat.Prime 599 := by norm_num
private theorem certP11069 : Nat.Prime 11069 := by norm_num
private theorem certP17881 : Nat.Prime 17881 := by norm_num
private theorem certP6164961327773 : Nat.Prime 6164961327773 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 599, 11069, 17881]
  · decide
  · simp [certP2, certP13, certP599, certP11069, certP17881]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row935 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (935*q^2) := by
  apply repeatCertificate 935 1 935 482254 640 584375 5 [(2,4), (175261997,1), (1976754089,1), (6164961327773,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP175261997, certP1976754089, certP6164961327773]
  · decide +kernel
private theorem certP1107721 : Nat.Prime 1107721 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 5, 17, 181]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP659597 : Nat.Prime 659597 := by norm_num
private theorem certP2269 : Nat.Prime 2269 := by norm_num
private theorem certP1551997 : Nat.Prime 1551997 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 19, 2269]
  · decide
  · simp [certP2, certP3, certP19, certP2269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18426466173763 : Nat.Prime 18426466173763 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 659597, 1551997]
  · decide
  · simp [certP2, certP3, certP659597, certP1551997]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP674392112044867173023921 : Nat.Prime 674392112044867173023921 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 7, 59, 1107721, 18426466173763]
  · decide
  · simp [certP2, certP5, certP7, certP59, certP1107721, certP18426466173763]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row936 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (936*q^2) := by
  apply repeatCertificate 936 2 468 241127 288 12576964608 7 [(17,1), (674392112044867173023921,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP674392112044867173023921]
  · decide +kernel
private theorem certP7717 : Nat.Prime 7717 := by norm_num
private theorem certP5531 : Nat.Prime 5531 := by norm_num
private theorem certP83557 : Nat.Prime 83557 := by norm_num
private theorem certP19851137833 : Nat.Prime 19851137833 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 19, 521, 83557]
  · decide
  · simp [certP2, certP3, certP19, certP521, certP83557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP60563280582840377 : Nat.Prime 60563280582840377 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 37, 937, 19851137833]
  · decide
  · simp [certP2, certP11, certP37, certP937, certP19851137833]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP118299949311787204611040921 : Nat.Prime 118299949311787204611040921 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 3, 3, 5, 109, 5531, 60563280582840377]
  · decide
  · simp [certP2, certP3, certP5, certP109, certP5531, certP60563280582840377]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row937 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (937*q^2) := by
  apply repeatCertificate 937 1 937 482254 936 937 1 [(2,4), (61,1), (73,1), (7717,1), (118299949311787204611040921,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP73, certP7717, certP118299949311787204611040921]
  · decide +kernel
private theorem certP1277 : Nat.Prime 1277 := by norm_num
private theorem certP134683 : Nat.Prime 134683 := by norm_num
private theorem certP1346831 : Nat.Prime 1346831 := by
  apply prime_of_lucas_residues _ 13 [2, 5, 134683]
  · decide
  · simp [certP2, certP5, certP134683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6879612749 : Nat.Prime 6879612749 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1277, 1346831]
  · decide
  · simp [certP2, certP1277, certP1346831]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1787 : Nat.Prime 1787 := by norm_num
private theorem certP919901 : Nat.Prime 919901 := by norm_num
private theorem certP460281664361 : Nat.Prime 460281664361 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 5, 7, 1787, 919901]
  · decide
  · simp [certP2, certP5, certP7, certP1787, certP919901]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP423459131212121 : Nat.Prime 423459131212121 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 23, 460281664361]
  · decide
  · simp [certP2, certP5, certP23, certP460281664361]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2540754787272727 : Nat.Prime 2540754787272727 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 423459131212121]
  · decide
  · simp [certP2, certP3, certP423459131212121]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29985436761686821268979577703857 : Nat.Prime 29985436761686821268979577703857 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 3, 11, 19, 19, 6879612749, 2540754787272727]
  · decide
  · simp [certP2, certP3, certP11, certP19, certP6879612749, certP2540754787272727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row938 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (938*q^2) := by
  apply repeatCertificate 938 2 469 241127 396 469 1 [(2,4), (29985436761686821268979577703857,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29985436761686821268979577703857]
  · decide +kernel
private theorem certP863 : Nat.Prime 863 := by norm_num
private theorem certP2347361 : Nat.Prime 2347361 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 17, 863]
  · decide
  · simp [certP2, certP5, certP17, certP863]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP169243 : Nat.Prime 169243 := by norm_num
private theorem certP1109 : Nat.Prime 1109 := by norm_num
private theorem certP16937 : Nat.Prime 16937 := by norm_num
private theorem certP651248787377 : Nat.Prime 651248787377 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 11, 197, 1109, 16937]
  · decide
  · simp [certP2, certP11, certP197, certP1109, certP16937]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4188333343837733219 : Nat.Prime 4188333343837733219 := by
  apply prime_of_lucas_residues _ 2 [2, 19, 169243, 651248787377]
  · decide
  · simp [certP2, certP19, certP169243, certP651248787377]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1809001583723668492750050857 : Nat.Prime 1809001583723668492750050857 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 23, 2347361, 4188333343837733219]
  · decide
  · simp [certP2, certP23, certP2347361, certP4188333343837733219]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row939 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (939*q^2) := by
  apply repeatCertificate 939 1 939 482254 624 76059 5 [(2,4), (5,1), (17,1), (101,1), (1809001583723668492750050857,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP17, certP101, certP1809001583723668492750050857]
  · decide +kernel
private theorem certP9173 : Nat.Prime 9173 := by norm_num
private theorem certP10687 : Nat.Prime 10687 := by norm_num
private theorem certP263323 : Nat.Prime 263323 := by norm_num
private theorem certP33769594813 : Nat.Prime 33769594813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 10687, 263323]
  · decide
  · simp [certP2, certP3, certP10687, certP263323]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP111053 : Nat.Prime 111053 := by norm_num
private theorem certP585577 : Nat.Prime 585577 := by norm_num
private theorem certP5855771 : Nat.Prime 5855771 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 585577]
  · decide
  · simp [certP2, certP5, certP585577]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33815648716877 : Nat.Prime 33815648716877 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 111053, 5855771]
  · decide
  · simp [certP2, certP13, certP111053, certP5855771]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1676003608043511261019890587681 : Nat.Prime 1676003608043511261019890587681 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 9173, 33769594813, 33815648716877]
  · decide
  · simp [certP2, certP5, certP9173, certP33769594813, certP33815648716877]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row940 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (940*q^2) := by
  apply repeatCertificate 940 2 470 241127 368 120320 9 [(1676003608043511261019890587681,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP1676003608043511261019890587681]
  · decide +kernel
private theorem certP25453 : Nat.Prime 25453 := by norm_num
private theorem certP65668741 : Nat.Prime 65668741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 43, 25453]
  · decide
  · simp [certP2, certP3, certP5, certP43, certP25453]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14867 : Nat.Prime 14867 := by norm_num
private theorem certP17923 : Nat.Prime 17923 := by norm_num
private theorem certP45247 : Nat.Prime 45247 := by norm_num
private theorem certP175167787897 : Nat.Prime 175167787897 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 17923, 45247]
  · decide
  · simp [certP2, certP3, certP17923, certP45247]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5255033636911 : Nat.Prime 5255033636911 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 175167787897]
  · decide
  · simp [certP2, certP3, certP5, certP175167787897]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP707533417370839569096229 : Nat.Prime 707533417370839569096229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 41, 79, 233, 14867, 5255033636911]
  · decide
  · simp [certP2, certP3, certP41, certP79, certP233, certP14867, certP5255033636911]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row941 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (941*q^2) := by
  apply repeatCertificate 941 1 941 482254 940 941 1 [(2,4), (89,1), (65668741,1), (707533417370839569096229,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP89, certP65668741, certP707533417370839569096229]
  · decide +kernel
private theorem certP71353 : Nat.Prime 71353 := by norm_num
private theorem certP457 : Nat.Prime 457 := by norm_num
private theorem certP1082177 : Nat.Prime 1082177 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 37, 457]
  · decide
  · simp [certP2, certP37, certP457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6493063 : Nat.Prime 6493063 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 1082177]
  · decide
  · simp [certP2, certP3, certP1082177]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18217 : Nat.Prime 18217 := by norm_num
private theorem certP211 : Nat.Prime 211 := by norm_num
private theorem certP7485437 : Nat.Prime 7485437 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 7, 181, 211]
  · decide
  · simp [certP2, certP7, certP181, certP211]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP35181449103883 : Nat.Prime 35181449103883 := by
  apply prime_of_lucas_residues _ 14 [2, 3, 43, 18217, 7485437]
  · decide
  · simp [certP2, certP3, certP43, certP18217, certP7485437]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP38377141397751385089673 : Nat.Prime 38377141397751385089673 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 7, 6493063, 35181449103883]
  · decide
  · simp [certP2, certP3, certP7, certP6493063, certP35181449103883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row942 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (942*q^2) := by
  apply repeatCertificate 942 2 471 241127 312 38151 5 [(2,4), (97,1), (71353,1), (38377141397751385089673,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP97, certP71353, certP38377141397751385089673]
  · decide +kernel
private theorem certP11981 : Nat.Prime 11981 := by norm_num
private theorem certP75196951 : Nat.Prime 75196951 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 5, 17, 37, 797]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP37, certP797]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP451181707 : Nat.Prime 451181707 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 75196951]
  · decide
  · simp [certP2, certP3, certP75196951]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21943 : Nat.Prime 21943 := by norm_num
private theorem certP10937 : Nat.Prime 10937 := by norm_num
private theorem certP6168469 : Nat.Prime 6168469 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 47, 10937]
  · decide
  · simp [certP2, certP3, certP47, certP10937]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15655574323 : Nat.Prime 15655574323 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 3, 47, 6168469]
  · decide
  · simp [certP2, certP3, certP47, certP6168469]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3193737161893 : Nat.Prime 3193737161893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 17, 15655574323]
  · decide
  · simp [certP2, certP3, certP17, certP15655574323]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP280320698173672397 : Nat.Prime 280320698173672397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 21943, 3193737161893]
  · decide
  · simp [certP2, certP21943, certP3193737161893]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP280775767862933033872676527381 : Nat.Prime 280775767862933033872676527381 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 5, 37, 451181707, 280320698173672397]
  · decide
  · simp [certP2, certP3, certP5, certP37, certP451181707, certP280320698173672397]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row943 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (943*q^2) := by
  apply repeatCertificate 943 1 943 482254 880 943 1 [(2,4), (11981,1), (280775767862933033872676527381,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP11981, certP280775767862933033872676527381]
  · decide +kernel
private theorem certP1301 : Nat.Prime 1301 := by norm_num
private theorem certP1787701 : Nat.Prime 1787701 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 59, 101]
  · decide
  · simp [certP2, certP3, certP5, certP59, certP101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21452413 : Nat.Prime 21452413 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 1787701]
  · decide
  · simp [certP2, certP3, certP1787701]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP379 : Nat.Prime 379 := by norm_num
private theorem certP1409 : Nat.Prime 1409 := by norm_num
private theorem certP411188471 : Nat.Prime 411188471 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 7, 11, 379, 1409]
  · decide
  · simp [certP2, certP5, certP7, certP11, certP379, certP1409]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14802784957 : Nat.Prime 14802784957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 411188471]
  · decide
  · simp [certP2, certP3, certP411188471]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row944 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (944*q^2) := by
  apply repeatCertificate 944 2 472 241127 464 123731968 7 [(5,3), (173,1), (277,1), (1301,1), (21452413,1), (14802784957,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP173, certP277, certP1301, certP21452413, certP14802784957]
  · decide +kernel
private theorem certP180307 : Nat.Prime 180307 := by norm_num
private theorem certP1063 : Nat.Prime 1063 := by norm_num
private theorem certP6841 : Nat.Prime 6841 := by norm_num
private theorem certP17321413 : Nat.Prime 17321413 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 211, 6841]
  · decide
  · simp [certP2, certP3, certP211, certP6841]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP40949760330257 : Nat.Prime 40949760330257 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 139, 1063, 17321413]
  · decide
  · simp [certP2, certP139, certP1063, certP17321413]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14250516594929437 : Nat.Prime 14250516594929437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 29, 40949760330257]
  · decide
  · simp [certP2, certP3, certP29, certP40949760330257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP142505165949294371 : Nat.Prime 142505165949294371 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 14250516594929437]
  · decide
  · simp [certP2, certP5, certP14250516594929437]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9455641856109546615898097 : Nat.Prime 9455641856109546615898097 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 23, 180307, 142505165949294371]
  · decide
  · simp [certP2, certP23, certP180307, certP142505165949294371]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row945 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (945*q^2) := by
  apply repeatCertificate 945 1 945 482254 432 502211745 5 [(2,4), (113,1), (9455641856109546615898097,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP9455641856109546615898097]
  · decide +kernel
private theorem certP443 : Nat.Prime 443 := by norm_num
private theorem certP421 : Nat.Prime 421 := by norm_num
private theorem certP39063574549 : Nat.Prime 39063574549 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 29, 31, 47, 61, 421]
  · decide
  · simp [certP2, certP3, certP29, certP31, certP47, certP61, certP421]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP733 : Nat.Prime 733 := by norm_num
private theorem certP14121979 : Nat.Prime 14121979 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 13, 13, 19, 733]
  · decide
  · simp [certP2, certP3, certP13, certP19, certP733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6835037837 : Nat.Prime 6835037837 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 11, 14121979]
  · decide
  · simp [certP2, certP11, certP14121979]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP546803026961 : Nat.Prime 546803026961 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 6835037837]
  · decide
  · simp [certP2, certP5, certP6835037837]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6561636323533 : Nat.Prime 6561636323533 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 546803026961]
  · decide
  · simp [certP2, certP3, certP546803026961]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP65616363235331 : Nat.Prime 65616363235331 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 6561636323533]
  · decide
  · simp [certP2, certP5, certP6561636323533]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP463284773452447708674127314937 : Nat.Prime 463284773452447708674127314937 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 17, 443, 39063574549, 65616363235331]
  · decide
  · simp [certP2, certP3, certP17, certP443, certP39063574549, certP65616363235331]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row946 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (946*q^2) := by
  apply repeatCertificate 946 2 473 241127 420 473 1 [(2,4), (73,1), (463284773452447708674127314937,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP463284773452447708674127314937]
  · decide +kernel
private theorem certP2917 : Nat.Prime 2917 := by norm_num
private theorem certP104428601 : Nat.Prime 104428601 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 179, 2917]
  · decide
  · simp [certP2, certP5, certP179, certP2917]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP32164009109 : Nat.Prime 32164009109 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 11, 104428601]
  · decide
  · simp [certP2, certP7, certP11, certP104428601]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4945601 : Nat.Prime 4945601 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 5, 5, 11, 281]
  · decide
  · simp [certP2, certP5, certP11, certP281]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP349 : Nat.Prime 349 := by norm_num
private theorem certP12539 : Nat.Prime 12539 := by norm_num
private theorem certP9496537215547 : Nat.Prime 9496537215547 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 101, 349, 3581, 12539]
  · decide
  · simp [certP2, certP3, certP101, certP349, certP3581, certP12539]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10144674133145235089353 : Nat.Prime 10144674133145235089353 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 3, 4945601, 9496537215547]
  · decide
  · simp [certP2, certP3, certP4945601, certP9496537215547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row947 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (947*q^2) := by
  apply repeatCertificate 947 1 947 482254 946 947 1 [(2,4), (13,1), (32164009109,1), (10144674133145235089353,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP32164009109, certP10144674133145235089353]
  · decide +kernel
private theorem certP8719 : Nat.Prime 8719 := by norm_num
private theorem certP13183129 : Nat.Prime 13183129 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 3, 3, 7, 8719]
  · decide
  · simp [certP2, certP3, certP7, certP8719]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7283 : Nat.Prime 7283 := by norm_num
private theorem certP617 : Nat.Prime 617 := by norm_num
private theorem certP4561 : Nat.Prime 4561 := by norm_num
private theorem certP5062711 : Nat.Prime 5062711 := by
  apply prime_of_lucas_residues _ 51 [2, 3, 5, 37, 4561]
  · decide
  · simp [certP2, certP3, certP5, certP37, certP4561]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18742156123 : Nat.Prime 18742156123 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 617, 5062711]
  · decide
  · simp [certP2, certP3, certP617, certP5062711]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2132662298436471817 : Nat.Prime 2132662298436471817 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 3, 7, 31, 7283, 18742156123]
  · decide
  · simp [certP2, certP3, certP7, certP31, certP7283, certP18742156123]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row948 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (948*q^2) := by
  apply repeatCertificate 948 2 474 241127 312 9828864 9 [(601,1), (13183129,1), (2132662298436471817,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP601, certP13183129, certP2132662298436471817]
  · decide +kernel
private theorem certP158071 : Nat.Prime 158071 := by norm_num
private theorem certP70815809 : Nat.Prime 70815809 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 7, 158071]
  · decide
  · simp [certP2, certP7, certP158071]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP81817 : Nat.Prime 81817 := by norm_num
private theorem certP10193 : Nat.Prime 10193 := by norm_num
private theorem certP1333305559 : Nat.Prime 1333305559 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 13, 13, 43, 10193]
  · decide
  · simp [certP2, certP3, certP13, certP43, certP10193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP485323223477 : Nat.Prime 485323223477 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 13, 1333305559]
  · decide
  · simp [certP2, certP7, certP13, certP1333305559]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9028235069298598433640781 : Nat.Prime 9028235069298598433640781 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 7, 23, 23537, 81817, 485323223477]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP23, certP23537, certP81817, certP485323223477]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row949 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (949*q^2) := by
  apply repeatCertificate 949 1 949 482254 864 949 1 [(2,4), (5,1), (70815809,1), (9028235069298598433640781,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP70815809, certP9028235069298598433640781]
  · decide +kernel
private theorem certP92641 : Nat.Prime 92641 := by norm_num
private theorem certP16477 : Nat.Prime 16477 := by norm_num
private theorem certP63421 : Nat.Prime 63421 := by norm_num
private theorem certP541 : Nat.Prime 541 := by norm_num
private theorem certP15570429031 : Nat.Prime 15570429031 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 3, 5, 13, 17, 541, 1447]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP17, certP541, certP1447]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP809662309613 : Nat.Prime 809662309613 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 15570429031]
  · decide
  · simp [certP2, certP13, certP15570429031]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27074791981749343514273 : Nat.Prime 27074791981749343514273 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 16477, 63421, 809662309613]
  · decide
  · simp [certP2, certP16477, certP63421, certP809662309613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row950 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (950*q^2) := by
  apply repeatCertificate 950 2 475 241127 360 296875 3 [(2,4), (17,1), (92641,1), (27074791981749343514273,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP92641, certP27074791981749343514273]
  · decide +kernel
private theorem certP255253 : Nat.Prime 255253 := by norm_num
private theorem certP789533 : Nat.Prime 789533 := by norm_num
private theorem certP18948793 : Nat.Prime 18948793 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 789533]
  · decide
  · simp [certP2, certP3, certP789533]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1249 : Nat.Prime 1249 := by norm_num
private theorem certP13451 : Nat.Prime 13451 := by norm_num
private theorem certP7209737 : Nat.Prime 7209737 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 67, 13451]
  · decide
  · simp [certP2, certP67, certP13451]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP892999 : Nat.Prime 892999 := by norm_num
private theorem certP385988238055079377 : Nat.Prime 385988238055079377 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 1249, 7209737, 892999]
  · decide
  · simp [certP2, certP3, certP1249, certP7209737, certP892999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row951 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (951*q^2) := by
  apply repeatCertificate 951 1 951 482254 632 951 1 [(2,4), (709,1), (255253,1), (18948793,1), (385988238055079377,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP709, certP255253, certP18948793, certP385988238055079377]
  · decide +kernel
private theorem certP1613497 : Nat.Prime 1613497 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 23, 37, 79]
  · decide
  · simp [certP2, certP3, certP23, certP37, certP79]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP971 : Nat.Prime 971 := by norm_num
private theorem certP8575873 : Nat.Prime 8575873 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 23, 971]
  · decide
  · simp [certP2, certP3, certP23, certP971]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP251 : Nat.Prime 251 := by norm_num
private theorem certP16921 : Nat.Prime 16921 := by norm_num
private theorem certP61592441 : Nat.Prime 61592441 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 7, 13, 16921]
  · decide
  · simp [certP2, certP5, certP7, certP13, certP16921]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP123184883 : Nat.Prime 123184883 := by
  apply prime_of_lucas_residues _ 2 [2, 61592441]
  · decide
  · simp [certP2, certP61592441]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6678591616729 : Nat.Prime 6678591616729 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 3, 3, 251, 123184883]
  · decide
  · simp [certP2, certP3, certP251, certP123184883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row952 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (952*q^2) := by
  apply repeatCertificate 952 2 476 241127 384 1949696 7 [(1249,1), (1613497,1), (8575873,1), (6678591616729,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP1249, certP1613497, certP8575873, certP6678591616729]
  · decide +kernel
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP17401 : Nat.Prime 17401 := by norm_num
private theorem certP191 : Nat.Prime 191 := by norm_num
private theorem certP2513179 : Nat.Prime 2513179 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 3, 17, 43, 191]
  · decide
  · simp [certP2, certP3, certP17, certP43, certP191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP524781933349 : Nat.Prime 524781933349 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 17401, 2513179]
  · decide
  · simp [certP2, certP3, certP17401, certP2513179]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1289 : Nat.Prime 1289 := by norm_num
private theorem certP2485193 : Nat.Prime 2485193 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 241, 1289]
  · decide
  · simp [certP2, certP241, certP1289]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP442601 : Nat.Prime 442601 := by norm_num
private theorem certP359392013 : Nat.Prime 359392013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 29, 442601]
  · decide
  · simp [certP2, certP7, certP29, certP442601]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26151681318131543521 : Nat.Prime 26151681318131543521 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 5, 61, 2485193, 359392013]
  · decide
  · simp [certP2, certP3, certP5, certP61, certP2485193, certP359392013]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row953 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (953*q^2) := by
  apply repeatCertificate 953 1 953 482254 952 953 1 [(2,4), (317,1), (524781933349,1), (26151681318131543521,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP317, certP524781933349, certP26151681318131543521]
  · decide +kernel
private theorem certP761 : Nat.Prime 761 := by norm_num
private theorem certP2621 : Nat.Prime 2621 := by norm_num
private theorem certP3826661 : Nat.Prime 3826661 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 73, 2621]
  · decide
  · simp [certP2, certP5, certP73, certP2621]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7653323 : Nat.Prime 7653323 := by
  apply prime_of_lucas_residues _ 2 [2, 3826661]
  · decide
  · simp [certP2, certP3826661]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP84309006169 : Nat.Prime 84309006169 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 3, 3, 3, 17, 7653323]
  · decide
  · simp [certP2, certP3, certP17, certP7653323]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13093 : Nat.Prime 13093 := by norm_num
private theorem certP19861 : Nat.Prime 19861 := by norm_num
private theorem certP4354110982313 : Nat.Prime 4354110982313 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 13, 23, 13093, 19861]
  · decide
  · simp [certP2, certP7, certP13, certP23, certP13093, certP19861]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row954 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (954*q^2) := by
  apply repeatCertificate 954 2 477 241127 312 38637 3 [(2,4), (5,1), (197,1), (761,1), (84309006169,1), (4354110982313,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP197, certP761, certP84309006169, certP4354110982313]
  · decide +kernel
private theorem certP4733 : Nat.Prime 4733 := by norm_num
private theorem certP29473 : Nat.Prime 29473 := by norm_num
private theorem certP564797 : Nat.Prime 564797 := by norm_num
private theorem certP6263 : Nat.Prime 6263 := by norm_num
private theorem certP174917 : Nat.Prime 174917 := by norm_num
private theorem certP216910023859 : Nat.Prime 216910023859 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 3, 11, 6263, 174917]
  · decide
  · simp [certP2, certP3, certP11, certP6263, certP174917]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP387622053678735495173 : Nat.Prime 387622053678735495173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 113, 564797, 216910023859]
  · decide
  · simp [certP2, certP7, certP113, certP564797, certP216910023859]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row955 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (955*q^2) := by
  apply repeatCertificate 955 1 955 482254 760 2984375 6 [(2,4), (13,1), (4733,1), (29473,1), (387622053678735495173,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP4733, certP29473, certP387622053678735495173]
  · decide +kernel
private theorem certP3863 : Nat.Prime 3863 := by norm_num
private theorem certP223 : Nat.Prime 223 := by norm_num
private theorem certP263 : Nat.Prime 263 := by norm_num
private theorem certP21582833 : Nat.Prime 21582833 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 23, 223, 263]
  · decide
  · simp [certP2, certP23, certP223, certP263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19751 : Nat.Prime 19751 := by norm_num
private theorem certP220421161 : Nat.Prime 220421161 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 3, 5, 31, 19751]
  · decide
  · simp [certP2, certP3, certP5, certP31, certP19751]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4310332485336786883600337 : Nat.Prime 4310332485336786883600337 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 107, 137, 3863, 21582833, 220421161]
  · decide
  · simp [certP2, certP107, certP137, certP3863, certP21582833, certP220421161]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP86206649706735737672006741 : Nat.Prime 86206649706735737672006741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 4310332485336786883600337]
  · decide
  · simp [certP2, certP5, certP4310332485336786883600337]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row956 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (956*q^2) := by
  apply repeatCertificate 956 2 478 241127 476 978944 12 [(5,1), (13,1), (61,1), (86206649706735737672006741,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP13, certP61, certP86206649706735737672006741]
  · decide +kernel
private theorem certP821 : Nat.Prime 821 := by norm_num
private theorem certP38177 : Nat.Prime 38177 := by norm_num
private theorem certP2309 : Nat.Prime 2309 := by norm_num
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP117721 : Nat.Prime 117721 := by norm_num
private theorem certP393188141 : Nat.Prime 393188141 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 167, 117721]
  · decide
  · simp [certP2, certP5, certP167, certP117721]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP652283 : Nat.Prime 652283 := by norm_num
private theorem certP279337 : Nat.Prime 279337 := by norm_num
private theorem certP1117349 : Nat.Prime 1117349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 279337]
  · decide
  · simp [certP2, certP279337]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2915311031069 : Nat.Prime 2915311031069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 652283, 1117349]
  · decide
  · simp [certP2, certP652283, certP1117349]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31760730701173872377415133 : Nat.Prime 31760730701173872377415133 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 2309, 393188141, 2915311031069]
  · decide
  · simp [certP2, certP3, certP2309, certP393188141, certP2915311031069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row957 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (957*q^2) := by
  apply repeatCertificate 957 1 957 482254 560 957 1 [(2,4), (821,1), (38177,1), (31760730701173872377415133,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP821, certP38177, certP31760730701173872377415133]
  · decide +kernel
private theorem certP1069 : Nat.Prime 1069 := by norm_num
private theorem certP70481 : Nat.Prime 70481 := by norm_num
private theorem certP163 : Nat.Prime 163 := by norm_num
private theorem certP701 : Nat.Prime 701 := by norm_num
private theorem certP1871 : Nat.Prime 1871 := by norm_num
private theorem certP432413 : Nat.Prime 432413 := by norm_num
private theorem certP76050203963 : Nat.Prime 76050203963 := by
  apply prime_of_lucas_residues _ 2 [2, 47, 1871, 432413]
  · decide
  · simp [certP2, certP47, certP1871, certP432413]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP295450631484425147 : Nat.Prime 295450631484425147 := by
  apply prime_of_lucas_residues _ 2 [2, 17, 163, 701, 76050203963]
  · decide
  · simp [certP2, certP17, certP163, certP701, certP76050203963]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8055166016791367207809 : Nat.Prime 8055166016791367207809 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 2, 3, 71, 295450631484425147]
  · decide
  · simp [certP2, certP3, certP71, certP295450631484425147]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row958 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (958*q^2) := by
  apply repeatCertificate 958 2 479 241127 478 479 1 [(2,4), (73,1), (1069,1), (70481,1), (8055166016791367207809,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP1069, certP70481, certP8055166016791367207809]
  · decide +kernel
private theorem certP50593 : Nat.Prime 50593 := by norm_num
private theorem certP86813 : Nat.Prime 86813 := by norm_num
private theorem certP153947 : Nat.Prime 153947 := by norm_num
private theorem certP311 : Nat.Prime 311 := by norm_num
private theorem certP1140749 : Nat.Prime 1140749 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 131, 311]
  · decide
  · simp [certP2, certP7, certP131, certP311]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP218111 : Nat.Prime 218111 := by norm_num
private theorem certP105129503 : Nat.Prime 105129503 := by
  apply prime_of_lucas_residues _ 5 [2, 241, 218111]
  · decide
  · simp [certP2, certP241, certP218111]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10738546579278362063842363901 : Nat.Prime 10738546579278362063842363901 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 67, 86813, 153947, 1140749, 105129503]
  · decide
  · simp [certP2, certP5, certP67, certP86813, certP153947, certP1140749, certP105129503]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row959 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (959*q^2) := by
  apply repeatCertificate 959 1 959 482254 816 959 1 [(2,4), (5,1), (50593,1), (10738546579278362063842363901,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP50593, certP10738546579278362063842363901]
  · decide +kernel
private theorem certP12421 : Nat.Prime 12421 := by norm_num
private theorem certP33181 : Nat.Prime 33181 := by norm_num
private theorem certP5707133 : Nat.Prime 5707133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 43, 33181]
  · decide
  · simp [certP2, certP43, certP33181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3319 : Nat.Prime 3319 := by norm_num
private theorem certP11050261 : Nat.Prime 11050261 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 13, 31, 457]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP31, certP457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP248808737501057 : Nat.Prime 248808737501057 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 53, 3319, 11050261]
  · decide
  · simp [certP2, certP53, certP3319, certP11050261]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row960 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (960*q^2) := by
  apply repeatCertificate 960 2 480 241127 256 8053063680 6 [(12421,1), (5707133,1), (248808737501057,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP12421, certP5707133, certP248808737501057]
  · decide +kernel
theorem range897_960 (s : ℕ) (lo : 897 ≤ s) (hi : s ≤ 960) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row897
  · exact row898
  · exact row899
  · exact row900
  · exact row901
  · exact row902
  · exact row903
  · exact row904
  · exact row905
  · exact row906
  · exact row907
  · exact row908
  · exact row909
  · exact row910
  · exact row911
  · exact row912
  · exact row913
  · exact row914
  · exact row915
  · exact row916
  · exact row917
  · exact row918
  · exact row919
  · exact row920
  · exact row921
  · exact row922
  · exact row923
  · exact row924
  · exact row925
  · exact row926
  · exact row927
  · exact row928
  · exact row929
  · exact row930
  · exact row931
  · exact row932
  · exact row933
  · exact row934
  · exact row935
  · exact row936
  · exact row937
  · exact row938
  · exact row939
  · exact row940
  · exact row941
  · exact row942
  · exact row943
  · exact row944
  · exact row945
  · exact row946
  · exact row947
  · exact row948
  · exact row949
  · exact row950
  · exact row951
  · exact row952
  · exact row953
  · exact row954
  · exact row955
  · exact row956
  · exact row957
  · exact row958
  · exact row959
  · exact row960
end TotientCounterexample.RepeatedRange_897_960
#print axioms TotientCounterexample.RepeatedRange_897_960.range897_960
