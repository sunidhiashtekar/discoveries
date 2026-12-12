import Repeated
namespace TotientCounterexample.RepeatedRange_2241_2304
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
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP5981 : Nat.Prime 5981 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP5669 : Nat.Prime 5669 := by norm_num
private theorem certP1088449 : Nat.Prime 1088449 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 3, 5669]
  · decide
  · simp [certP2, certP3, certP5669]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP283 : Nat.Prime 283 := by norm_num
private theorem certP15485761 : Nat.Prime 15485761 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 2, 3, 3, 5, 19, 283]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP283]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP709 : Nat.Prime 709 := by norm_num
private theorem certP699757 : Nat.Prime 699757 := by norm_num
private theorem certP2976766279 : Nat.Prime 2976766279 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 709, 699757]
  · decide
  · simp [certP2, certP3, certP709, certP699757]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP71442390697 : Nat.Prime 71442390697 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 2976766279]
  · decide
  · simp [certP2, certP3, certP2976766279]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2241 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2241*q^2) := by
  apply repeatCertificate 2241 1 2241 482254 1476 14703201 4 [(2,4), (5,1), (13,2), (5981,1), (1088449,1), (15485761,1), (71442390697,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP5981, certP1088449, certP15485761, certP71442390697]
  · decide +kernel
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP1128373 : Nat.Prime 1128373 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 7, 19, 101]
  · decide
  · simp [certP2, certP3, certP7, certP19, certP101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP585911 : Nat.Prime 585911 := by norm_num
private theorem certP35154661 : Nat.Prime 35154661 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 585911]
  · decide
  · simp [certP2, certP3, certP5, certP585911]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP491 : Nat.Prime 491 := by norm_num
private theorem certP1499 : Nat.Prime 1499 := by norm_num
private theorem certP990889 : Nat.Prime 990889 := by norm_num
private theorem certP85903 : Nat.Prime 85903 := by norm_num
private theorem certP2255376048463868509 : Nat.Prime 2255376048463868509 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 491, 1499, 990889, 85903]
  · decide
  · simp [certP2, certP3, certP491, certP1499, certP990889, certP85903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2242 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2242*q^2) := by
  apply repeatCertificate 2242 2 1121 241127 1044 1121 1 [(2,4), (13,1), (1128373,1), (35154661,1), (2255376048463868509,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP1128373, certP35154661, certP2255376048463868509]
  · decide +kernel
private theorem certP2797 : Nat.Prime 2797 := by norm_num
private theorem certP833759 : Nat.Prime 833759 := by norm_num
private theorem certP6670073 : Nat.Prime 6670073 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 833759]
  · decide
  · simp [certP2, certP833759]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9338102201 : Nat.Prime 9338102201 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 5, 7, 6670073]
  · decide
  · simp [certP2, certP5, certP7, certP6670073]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1193 : Nat.Prime 1193 := by norm_num
private theorem certP9811 : Nat.Prime 9811 := by norm_num
private theorem certP11470432541 : Nat.Prime 11470432541 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 7, 1193, 9811]
  · decide
  · simp [certP2, certP5, certP7, certP1193, certP9811]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP61819 : Nat.Prime 61819 := by norm_num
private theorem certP69623 : Nat.Prime 69623 := by norm_num
private theorem certP447618520649 : Nat.Prime 447618520649 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 61819, 69623]
  · decide
  · simp [certP2, certP13, certP61819, certP69623]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2243 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2243*q^2) := by
  apply repeatCertificate 2243 1 2243 482254 2242 2243 1 [(2,4), (2797,1), (9338102201,1), (11470432541,1), (447618520649,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2797, certP9338102201, certP11470432541, certP447618520649]
  · decide +kernel
private theorem certP8689 : Nat.Prime 8689 := by norm_num
private theorem certP163573 : Nat.Prime 163573 := by norm_num
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP105199 : Nat.Prime 105199 := by norm_num
private theorem certP3225401341 : Nat.Prime 3225401341 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 3, 5, 7, 73, 105199]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP73, certP105199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP25561 : Nat.Prime 25561 := by norm_num
private theorem certP80347 : Nat.Prime 80347 := by norm_num
private theorem certP616124900101 : Nat.Prime 616124900101 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 5, 25561, 80347]
  · decide
  · simp [certP2, certP3, certP5, certP25561, certP80347]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2244 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2244*q^2) := by
  apply repeatCertificate 2244 2 1122 241127 640 287232 9 [(13,1), (8689,1), (163573,1), (3225401341,1), (616124900101,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP8689, certP163573, certP3225401341, certP616124900101]
  · decide +kernel
private theorem certP14957 : Nat.Prime 14957 := by norm_num
private theorem certP4817 : Nat.Prime 4817 := by norm_num
private theorem certP4219693 : Nat.Prime 4219693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 73, 4817]
  · decide
  · simp [certP2, certP3, certP73, certP4817]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP1637 : Nat.Prime 1637 := by norm_num
private theorem certP2370377 : Nat.Prime 2370377 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 181, 1637]
  · decide
  · simp [certP2, certP181, certP1637]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP115891 : Nat.Prime 115891 := by norm_num
private theorem certP199 : Nat.Prime 199 := by norm_num
private theorem certP2953 : Nat.Prime 2953 := by norm_num
private theorem certP16454117 : Nat.Prime 16454117 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 199, 2953]
  · decide
  · simp [certP2, certP7, certP199, certP2953]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP114413044394821 : Nat.Prime 114413044394821 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 5, 115891, 16454117]
  · decide
  · simp [certP2, certP3, certP5, certP115891, certP16454117]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1073960113776511965367321 : Nat.Prime 1073960113776511965367321 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 3, 5, 11, 2370377, 114413044394821]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP2370377, certP114413044394821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2245 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2245*q^2) := by
  apply repeatCertificate 2245 1 2245 482254 1792 2245 1 [(2,4), (14957,1), (4219693,1), (1073960113776511965367321,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP14957, certP4219693, certP1073960113776511965367321]
  · decide +kernel
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP1217 : Nat.Prime 1217 := by norm_num
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP10889 : Nat.Prime 10889 := by norm_num
private theorem certP2308469 : Nat.Prime 2308469 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 53, 10889]
  · decide
  · simp [certP2, certP53, certP10889]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4616939 : Nat.Prime 4616939 := by
  apply prime_of_lucas_residues _ 2 [2, 2308469]
  · decide
  · simp [certP2, certP2308469]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP36935513 : Nat.Prime 36935513 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 4616939]
  · decide
  · simp [certP2, certP4616939]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP421 : Nat.Prime 421 := by norm_num
private theorem certP3137 : Nat.Prime 3137 := by norm_num
private theorem certP961452857 : Nat.Prime 961452857 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 13, 421, 3137]
  · decide
  · simp [certP2, certP7, certP13, certP421, certP3137]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP223 : Nat.Prime 223 := by norm_num
private theorem certP1933 : Nat.Prime 1933 := by norm_num
private theorem certP4643 : Nat.Prime 4643 := by norm_num
private theorem certP112078788473 : Nat.Prime 112078788473 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 223, 1933, 4643]
  · decide
  · simp [certP2, certP7, certP223, certP1933, certP4643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2246 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2246*q^2) := by
  apply repeatCertificate 2246 2 1123 241127 1122 1123 1 [(2,4), (277,1), (1217,1), (36935513,1), (961452857,1), (112078788473,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP277, certP1217, certP36935513, certP961452857, certP112078788473]
  · decide +kernel
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP4877 : Nat.Prime 4877 := by norm_num
private theorem certP10243 : Nat.Prime 10243 := by norm_num
private theorem certP49555470113 : Nat.Prime 49555470113 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 31, 4877, 10243]
  · decide
  · simp [certP2, certP31, certP4877, certP10243]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP449 : Nat.Prime 449 := by norm_num
private theorem certP701089 : Nat.Prime 701089 := by norm_num
private theorem certP53657 : Nat.Prime 53657 := by norm_num
private theorem certP36701389 : Nat.Prime 36701389 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 3, 19, 53657]
  · decide
  · simp [certP2, certP3, certP19, certP53657]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6991067609946199564481 : Nat.Prime 6991067609946199564481 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 5, 31, 61, 449, 701089, 36701389]
  · decide
  · simp [certP2, certP5, certP31, certP61, certP449, certP701089, certP36701389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2247 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2247*q^2) := by
  apply repeatCertificate 2247 1 2247 482254 1272 182007 5 [(2,4), (49555470113,1), (6991067609946199564481,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP49555470113, certP6991067609946199564481]
  · decide +kernel
private theorem certP227 : Nat.Prime 227 := by norm_num
private theorem certP12269 : Nat.Prime 12269 := by norm_num
private theorem certP44561009 : Nat.Prime 44561009 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 227, 12269]
  · decide
  · simp [certP2, certP227, certP12269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1070533680217 : Nat.Prime 1070533680217 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 3, 7, 11, 13, 44561009]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP13, certP44561009]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP373 : Nat.Prime 373 := by norm_num
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP2203 : Nat.Prime 2203 := by norm_num
private theorem certP487733 : Nat.Prime 487733 := by norm_num
private theorem certP2243505468313 : Nat.Prime 2243505468313 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 3, 29, 2203, 487733]
  · decide
  · simp [certP2, certP3, certP29, certP2203, certP487733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22435054683131 : Nat.Prime 22435054683131 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 2243505468313]
  · decide
  · simp [certP2, certP5, certP2243505468313]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4887072831735791993 : Nat.Prime 4887072831735791993 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 73, 373, 22435054683131]
  · decide
  · simp [certP2, certP73, certP373, certP22435054683131]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2248 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2248*q^2) := by
  apply repeatCertificate 2248 2 1124 241127 1120 4603904 7 [(1070533680217,1), (4887072831735791993,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP1070533680217, certP4887072831735791993]
  · decide +kernel
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP1979 : Nat.Prime 1979 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP1253279 : Nat.Prime 1253279 := by
  apply prime_of_lucas_residues _ 11 [2, 13, 19, 43, 59]
  · decide
  · simp [certP2, certP13, certP19, certP43, certP59]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP68489 : Nat.Prime 68489 := by norm_num
private theorem certP4931209 : Nat.Prime 4931209 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 68489]
  · decide
  · simp [certP2, certP3, certP68489]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP49312091 : Nat.Prime 49312091 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 4931209]
  · decide
  · simp [certP2, certP5, certP4931209]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP291853 : Nat.Prime 291853 := by norm_num
private theorem certP974789021 : Nat.Prime 974789021 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 167, 291853]
  · decide
  · simp [certP2, certP5, certP167, certP291853]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP405594366035397313924953112303 : Nat.Prime 405594366035397313924953112303 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 3, 3, 3, 7, 1979, 1253279, 49312091, 974789021]
  · decide
  · simp [certP2, certP3, certP7, certP1979, certP1253279, certP49312091, certP974789021]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20716137839623953206030905163988029 : Nat.Prime 20716137839623953206030905163988029 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 113, 113, 405594366035397313924953112303]
  · decide
  · simp [certP2, certP113, certP405594366035397313924953112303]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2249 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2249*q^2) := by
  apply repeatCertificate 2249 1 2249 482254 2064 2249 1 [(2,4), (5,1), (20716137839623953206030905163988029,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP20716137839623953206030905163988029]
  · decide +kernel
private theorem certP31601 : Nat.Prime 31601 := by norm_num
private theorem certP136895533 : Nat.Prime 136895533 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 19, 19, 31601]
  · decide
  · simp [certP2, certP3, certP19, certP31601]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP347 : Nat.Prime 347 := by norm_num
private theorem certP2633 : Nat.Prime 2633 := by norm_num
private theorem certP55259 : Nat.Prime 55259 := by norm_num
private theorem certP466503951227161 : Nat.Prime 466503951227161 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 5, 7, 11, 347, 2633, 55259]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP11, certP347, certP2633, certP55259]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP128755090538696437 : Nat.Prime 128755090538696437 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 23, 466503951227161]
  · decide
  · simp [certP2, certP3, certP23, certP466503951227161]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2250 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2250*q^2) := by
  apply repeatCertificate 2250 2 1125 241127 600 35595703125 4 [(2,4), (136895533,1), (128755090538696437,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP136895533, certP128755090538696437]
  · decide +kernel
private theorem certP2741 : Nat.Prime 2741 := by norm_num
private theorem certP674857 : Nat.Prime 674857 := by norm_num
private theorem certP10797713 : Nat.Prime 10797713 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 674857]
  · decide
  · simp [certP2, certP674857]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2411 : Nat.Prime 2411 := by norm_num
private theorem certP86738137 : Nat.Prime 86738137 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 1499, 2411]
  · decide
  · simp [certP2, certP3, certP1499, certP2411]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP853 : Nat.Prime 853 := by norm_num
private theorem certP753437 : Nat.Prime 753437 := by norm_num
private theorem certP15068741 : Nat.Prime 15068741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 753437]
  · decide
  · simp [certP2, certP5, certP753437]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30137483 : Nat.Prime 30137483 := by
  apply prime_of_lucas_residues _ 2 [2, 15068741]
  · decide
  · simp [certP2, certP15068741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP308487275989 : Nat.Prime 308487275989 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 853, 30137483]
  · decide
  · simp [certP2, certP3, certP853, certP30137483]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2251 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2251*q^2) := by
  apply repeatCertificate 2251 1 2251 482254 2250 2251 1 [(2,4), (13,1), (73,1), (181,1), (2741,1), (10797713,1), (86738137,1), (308487275989,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP73, certP181, certP2741, certP10797713, certP86738137, certP308487275989]
  · decide +kernel
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP1951 : Nat.Prime 1951 := by norm_num
private theorem certP2528497 : Nat.Prime 2528497 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 3, 3, 1951]
  · decide
  · simp [certP2, certP3, certP1951]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26839 : Nat.Prime 26839 := by norm_num
private theorem certP3328037 : Nat.Prime 3328037 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 31, 26839]
  · decide
  · simp [certP2, certP31, certP26839]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP7643 : Nat.Prime 7643 := by norm_num
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP1529081 : Nat.Prime 1529081 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 7, 43, 127]
  · decide
  · simp [certP2, certP5, certP7, certP43, certP127]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3058163 : Nat.Prime 3058163 := by
  apply prime_of_lucas_residues _ 2 [2, 1529081]
  · decide
  · simp [certP2, certP1529081]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1211964786176269 : Nat.Prime 1211964786176269 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 29, 149, 7643, 3058163]
  · decide
  · simp [certP2, certP3, certP29, certP149, certP7643, certP3058163]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2252 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2252*q^2) := by
  apply repeatCertificate 2252 2 1126 241127 1124 2306048 12 [(17,1), (61,1), (2528497,1), (3328037,1), (1211964786176269,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP61, certP2528497, certP3328037, certP1211964786176269]
  · decide +kernel
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP857 : Nat.Prime 857 := by norm_num
private theorem certP10429691 : Nat.Prime 10429691 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 857, 1217]
  · decide
  · simp [certP2, certP5, certP857, certP1217]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP153650207813 : Nat.Prime 153650207813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 29, 127, 10429691]
  · decide
  · simp [certP2, certP29, certP127, certP10429691]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1091 : Nat.Prime 1091 := by norm_num
private theorem certP2789 : Nat.Prime 2789 := by norm_num
private theorem certP507971 : Nat.Prime 507971 := by norm_num
private theorem certP3091307301659 : Nat.Prime 3091307301659 := by
  apply prime_of_lucas_residues _ 2 [2, 1091, 2789, 507971]
  · decide
  · simp [certP2, certP1091, certP2789, certP507971]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24730458413273 : Nat.Prime 24730458413273 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 3091307301659]
  · decide
  · simp [certP2, certP3091307301659]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8902965028778281 : Nat.Prime 8902965028778281 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 5, 24730458413273]
  · decide
  · simp [certP2, certP3, certP5, certP24730458413273]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2253 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2253*q^2) := by
  apply repeatCertificate 2253 1 2253 482254 1500 182493 5 [(2,4), (17,1), (113,1), (197,1), (153650207813,1), (8902965028778281,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP113, certP197, certP153650207813, certP8902965028778281]
  · decide +kernel
private theorem certP2179 : Nat.Prime 2179 := by norm_num
private theorem certP3251069 : Nat.Prime 3251069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 373, 2179]
  · decide
  · simp [certP2, certP373, certP2179]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP39012829 : Nat.Prime 39012829 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3251069]
  · decide
  · simp [certP2, certP3, certP3251069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3637 : Nat.Prime 3637 := by norm_num
private theorem certP49727 : Nat.Prime 49727 := by norm_num
private theorem certP1446856793 : Nat.Prime 1446856793 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 3637, 49727]
  · decide
  · simp [certP2, certP3637, certP49727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP907 : Nat.Prime 907 := by norm_num
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP151561 : Nat.Prime 151561 := by norm_num
private theorem certP21521663 : Nat.Prime 21521663 := by
  apply prime_of_lucas_residues _ 5 [2, 71, 151561]
  · decide
  · simp [certP2, certP71, certP151561]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1405450680553 : Nat.Prime 1405450680553 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 907, 21521663]
  · decide
  · simp [certP2, certP3, certP907, certP21521663]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2254 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2254*q^2) := by
  apply repeatCertificate 2254 2 1127 241127 924 2705927 3 [(2,4), (5,1), (39012829,1), (1446856793,1), (1405450680553,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP39012829, certP1446856793, certP1405450680553]
  · decide +kernel
private theorem certP599 : Nat.Prime 599 := by norm_num
private theorem certP1181 : Nat.Prime 1181 := by norm_num
private theorem certP2829677 : Nat.Prime 2829677 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 599, 1181]
  · decide
  · simp [certP2, certP599, certP1181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP541 : Nat.Prime 541 := by norm_num
private theorem certP52711 : Nat.Prime 52711 := by norm_num
private theorem certP1140666041 : Nat.Prime 1140666041 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 541, 52711]
  · decide
  · simp [certP2, certP5, certP541, certP52711]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP161641 : Nat.Prime 161641 := by norm_num
private theorem certP971 : Nat.Prime 971 := by norm_num
private theorem certP4922971 : Nat.Prime 4922971 := by
  apply prime_of_lucas_residues _ 10 [2, 3, 5, 13, 13, 971]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP971]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP433221449 : Nat.Prime 433221449 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 4922971]
  · decide
  · simp [certP2, certP11, certP4922971]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3465771593 : Nat.Prime 3465771593 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 433221449]
  · decide
  · simp [certP2, certP433221449]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24649274586820973 : Nat.Prime 24649274586820973 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 161641, 3465771593]
  · decide
  · simp [certP2, certP11, certP161641, certP3465771593]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2255 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2255*q^2) := by
  apply repeatCertificate 2255 1 2255 482254 1600 1409375 5 [(2,4), (2829677,1), (1140666041,1), (24649274586820973,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2829677, certP1140666041, certP24649274586820973]
  · decide +kernel
private theorem certP494849 : Nat.Prime 494849 := by norm_num
private theorem certP574219 : Nat.Prime 574219 := by norm_num
private theorem certP117140677 : Nat.Prime 117140677 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 17, 574219]
  · decide
  · simp [certP2, certP3, certP17, certP574219]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP21499 : Nat.Prime 21499 := by norm_num
private theorem certP170179 : Nat.Prime 170179 := by norm_num
private theorem certP1800069733933 : Nat.Prime 1800069733933 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 41, 21499, 170179]
  · decide
  · simp [certP2, certP3, certP41, certP21499, certP170179]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2256 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2256*q^2) := by
  apply repeatCertificate 2256 2 1128 241127 736 73924608 7 [(5,3), (13,1), (494849,1), (117140677,1), (1800069733933,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP13, certP494849, certP117140677, certP1800069733933]
  · decide +kernel
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP672667 : Nat.Prime 672667 := by norm_num
private theorem certP919 : Nat.Prime 919 := by norm_num
private theorem certP4549 : Nat.Prime 4549 := by norm_num
private theorem certP76561 : Nat.Prime 76561 := by norm_num
private theorem certP1920393803347 : Nat.Prime 1920393803347 := by
  apply prime_of_lucas_residues _ 13 [2, 3, 919, 4549, 76561]
  · decide
  · simp [certP2, certP3, certP919, certP4549, certP76561]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP3943 : Nat.Prime 3943 := by norm_num
private theorem certP5772553 : Nat.Prime 5772553 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 61, 3943]
  · decide
  · simp [certP2, certP3, certP61, certP3943]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3315777533413 : Nat.Prime 3315777533413 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 151, 317, 5772553]
  · decide
  · simp [certP2, certP3, certP151, certP317, certP5772553]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17133093866396883718639020441749 : Nat.Prime 17133093866396883718639020441749 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 672667, 1920393803347, 3315777533413]
  · decide
  · simp [certP2, certP672667, certP1920393803347, certP3315777533413]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2257 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2257*q^2) := by
  apply repeatCertificate 2257 1 2257 482254 2160 2257 1 [(2,4), (29,1), (241,1), (17133093866396883718639020441749,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP241, certP17133093866396883718639020441749]
  · decide +kernel
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP18251 : Nat.Prime 18251 := by norm_num
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP661 : Nat.Prime 661 := by norm_num
private theorem certP4729 : Nat.Prime 4729 := by norm_num
private theorem certP31258691 : Nat.Prime 31258691 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 661, 4729]
  · decide
  · simp [certP2, certP5, certP661, certP4729]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP44137271693 : Nat.Prime 44137271693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 353, 31258691]
  · decide
  · simp [certP2, certP353, certP31258691]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1251409 : Nat.Prime 1251409 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 3, 29, 29, 31]
  · decide
  · simp [certP2, certP3, certP29, certP31]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP74843 : Nat.Prime 74843 := by norm_num
private theorem certP561955222723 : Nat.Prime 561955222723 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 1251409, 74843]
  · decide
  · simp [certP2, certP3, certP1251409, certP74843]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP427085969269481 : Nat.Prime 427085969269481 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 19, 561955222723]
  · decide
  · simp [certP2, certP5, certP19, certP561955222723]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1370650671188236202842622043474673 : Nat.Prime 1370650671188236202842622043474673 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 83, 18251, 44137271693, 427085969269481]
  · decide
  · simp [certP2, certP3, certP83, certP18251, certP44137271693, certP427085969269481]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2258 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2258*q^2) := by
  apply repeatCertificate 2258 2 1129 241127 1128 1129 1 [(2,4), (1370650671188236202842622043474673,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1370650671188236202842622043474673]
  · decide +kernel
private theorem certP30271 : Nat.Prime 30271 := by norm_num
private theorem certP1089757 : Nat.Prime 1089757 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 30271]
  · decide
  · simp [certP2, certP3, certP30271]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP65385421 : Nat.Prime 65385421 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 1089757]
  · decide
  · simp [certP2, certP3, certP5, certP1089757]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP81421 : Nat.Prime 81421 := by norm_num
private theorem certP15144307 : Nat.Prime 15144307 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 31, 81421]
  · decide
  · simp [certP2, certP3, certP31, certP81421]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1150967333 : Nat.Prime 1150967333 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 19, 15144307]
  · decide
  · simp [certP2, certP19, certP15144307]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2861 : Nat.Prime 2861 := by norm_num
private theorem certP13903 : Nat.Prime 13903 := by norm_num
private theorem certP21717959719 : Nat.Prime 21717959719 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 13, 2861, 13903]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP2861, certP13903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17982470647333 : Nat.Prime 17982470647333 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 23, 21717959719]
  · decide
  · simp [certP2, certP3, certP23, certP21717959719]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP107894823883999 : Nat.Prime 107894823883999 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 17982470647333]
  · decide
  · simp [certP2, certP3, certP17982470647333]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6905268728575937 : Nat.Prime 6905268728575937 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 107894823883999]
  · decide
  · simp [certP2, certP107894823883999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2259 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2259*q^2) := by
  apply repeatCertificate 2259 1 2259 482254 1500 182979 3 [(2,4), (65385421,1), (1150967333,1), (6905268728575937,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP65385421, certP1150967333, certP6905268728575937]
  · decide +kernel
private theorem certP253469 : Nat.Prime 253469 := by norm_num
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP3015343 : Nat.Prime 3015343 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 11, 97, 157]
  · decide
  · simp [certP2, certP3, certP11, certP97, certP157]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2569072237 : Nat.Prime 2569072237 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 71, 3015343]
  · decide
  · simp [certP2, certP3, certP71, certP3015343]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP16319 : Nat.Prime 16319 := by norm_num
private theorem certP19321697 : Nat.Prime 19321697 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 37, 16319]
  · decide
  · simp [certP2, certP37, certP16319]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5564648737 : Nat.Prime 5564648737 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 3, 19321697]
  · decide
  · simp [certP2, certP3, certP19321697]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2030029810201501682999 : Nat.Prime 2030029810201501682999 := by
  apply prime_of_lucas_residues _ 19 [2, 71, 2569072237, 5564648737]
  · decide
  · simp [certP2, certP71, certP2569072237, certP5564648737]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13243914481754596979885477 : Nat.Prime 13243914481754596979885477 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 233, 2030029810201501682999]
  · decide
  · simp [certP2, certP7, certP233, certP2030029810201501682999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2260 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2260*q^2) := by
  apply repeatCertificate 2260 2 1130 241127 896 289280 9 [(17,1), (253469,1), (13243914481754596979885477,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP253469, certP13243914481754596979885477]
  · decide +kernel
private theorem certP673 : Nat.Prime 673 := by norm_num
private theorem certP14639 : Nat.Prime 14639 := by norm_num
private theorem certP424273 : Nat.Prime 424273 := by norm_num
private theorem certP2029 : Nat.Prime 2029 := by norm_num
private theorem certP378137 : Nat.Prime 378137 := by norm_num
private theorem certP3173902975506941 : Nat.Prime 3173902975506941 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 17, 23, 23, 23, 2029, 378137]
  · decide
  · simp [certP2, certP5, certP17, certP23, certP2029, certP378137]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP212268474618249197214458303537 : Nat.Prime 212268474618249197214458303537 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 673, 14639, 424273, 3173902975506941]
  · decide
  · simp [certP2, certP673, certP14639, certP424273, certP3173902975506941]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2261 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2261*q^2) := by
  apply repeatCertificate 2261 1 2261 482254 1728 2261 1 [(2,4), (41,1), (73,1), (97,1), (212268474618249197214458303537,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP73, certP97, certP212268474618249197214458303537]
  · decide +kernel
private theorem certP13033 : Nat.Prime 13033 := by norm_num
private theorem certP827 : Nat.Prime 827 := by norm_num
private theorem certP1801 : Nat.Prime 1801 := by norm_num
private theorem certP3746081 : Nat.Prime 3746081 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 13, 1801]
  · decide
  · simp [certP2, certP5, certP13, certP1801]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12392035949 : Nat.Prime 12392035949 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 827, 3746081]
  · decide
  · simp [certP2, certP827, certP3746081]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13397 : Nat.Prime 13397 := by norm_num
private theorem certP404051 : Nat.Prime 404051 := by norm_num
private theorem certP257784539 : Nat.Prime 257784539 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 29, 404051]
  · decide
  · simp [certP2, certP11, certP29, certP404051]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP911734419811513 : Nat.Prime 911734419811513 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 2, 3, 11, 13397, 257784539]
  · decide
  · simp [certP2, certP3, certP11, certP13397, certP257784539]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2262 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2262*q^2) := by
  apply repeatCertificate 2262 2 1131 241127 672 91611 5 [(2,4), (53,1), (13033,1), (12392035949,1), (911734419811513,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP13033, certP12392035949, certP911734419811513]
  · decide +kernel
private theorem certP953 : Nat.Prime 953 := by norm_num
private theorem certP616729 : Nat.Prime 616729 := by norm_num
private theorem certP2466917 : Nat.Prime 2466917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 616729]
  · decide
  · simp [certP2, certP616729]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP479 : Nat.Prime 479 := by norm_num
private theorem certP12917 : Nat.Prime 12917 := by norm_num
private theorem certP1039 : Nat.Prime 1039 := by norm_num
private theorem certP5591 : Nat.Prime 5591 := by norm_num
private theorem certP11618099 : Nat.Prime 11618099 := by
  apply prime_of_lucas_residues _ 2 [2, 1039, 5591]
  · decide
  · simp [certP2, certP1039, certP5591]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP44424313057433227 : Nat.Prime 44424313057433227 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 103, 479, 12917, 11618099]
  · decide
  · simp [certP2, certP3, certP103, certP479, certP12917, certP11618099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP120015929877641855295198830350342321 : Nat.Prime 120015929877641855295198830350342321 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 5, 37, 151, 857, 953, 2466917, 44424313057433227]
  · decide
  · simp [certP2, certP3, certP5, certP37, certP151, certP857, certP953, certP2466917, certP44424313057433227]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2263 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2263*q^2) := by
  apply repeatCertificate 2263 1 2263 482254 2160 2263 1 [(2,4), (120015929877641855295198830350342321,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP120015929877641855295198830350342321]
  · decide +kernel
private theorem certP775309 : Nat.Prime 775309 := by norm_num
private theorem certP691 : Nat.Prime 691 := by norm_num
private theorem certP3001 : Nat.Prime 3001 := by norm_num
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP389 : Nat.Prime 389 := by norm_num
private theorem certP23719 : Nat.Prime 23719 := by norm_num
private theorem certP246038942207 : Nat.Prime 246038942207 := by
  apply prime_of_lucas_residues _ 5 [2, 67, 199, 389, 23719]
  · decide
  · simp [certP2, certP67, certP199, certP389, certP23719]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4081669920833408297 : Nat.Prime 4081669920833408297 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 691, 3001, 246038942207]
  · decide
  · simp [certP2, certP691, certP3001, certP246038942207]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2264 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2264*q^2) := by
  apply repeatCertificate 2264 2 1132 241127 1128 18546688 8 [(5,2), (73,1), (233,1), (775309,1), (4081669920833408297,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP73, certP233, certP775309, certP4081669920833408297]
  · decide +kernel
private theorem certP757 : Nat.Prime 757 := by norm_num
private theorem certP139 : Nat.Prime 139 := by norm_num
private theorem certP1187 : Nat.Prime 1187 := by norm_num
private theorem certP7387066597 : Nat.Prime 7387066597 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 7, 13, 41, 139, 1187]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP41, certP139, certP1187]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2377 : Nat.Prime 2377 := by norm_num
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP3739 : Nat.Prime 3739 := by norm_num
private theorem certP27387988051 : Nat.Prime 27387988051 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 5, 47, 1039, 3739]
  · decide
  · simp [certP2, certP3, certP5, certP47, certP1039, certP3739]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP273879880511 : Nat.Prime 273879880511 := by
  apply prime_of_lucas_residues _ 19 [2, 5, 27387988051]
  · decide
  · simp [certP2, certP5, certP27387988051]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5208099807797177 : Nat.Prime 5208099807797177 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2377, 273879880511]
  · decide
  · simp [certP2, certP2377, certP273879880511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2265 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2265*q^2) := by
  apply repeatCertificate 2265 1 2265 482254 1200 114665625 5 [(2,4), (17,1), (757,1), (7387066597,1), (5208099807797177,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP757, certP7387066597, certP5208099807797177]
  · decide +kernel
private theorem certP27281 : Nat.Prime 27281 := by norm_num
private theorem certP44617 : Nat.Prime 44617 := by norm_num
private theorem certP305069 : Nat.Prime 305069 := by norm_num
private theorem certP281 : Nat.Prime 281 := by norm_num
private theorem certP2087 : Nat.Prime 2087 := by norm_num
private theorem certP82171 : Nat.Prime 82171 := by norm_num
private theorem certP5443 : Nat.Prime 5443 := by norm_num
private theorem certP5312369 : Nat.Prime 5312369 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 61, 5443]
  · decide
  · simp [certP2, certP61, certP5443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3071968944850671037 : Nat.Prime 3071968944850671037 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 281, 2087, 82171, 5312369]
  · decide
  · simp [certP2, certP3, certP281, certP2087, certP82171, certP5312369]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2266 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2266*q^2) := by
  apply repeatCertificate 2266 2 1133 241127 1020 1133 1 [(2,4), (27281,1), (44617,1), (305069,1), (3071968944850671037,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP27281, certP44617, certP305069, certP3071968944850671037]
  · decide +kernel
private theorem certP83617 : Nat.Prime 83617 := by norm_num
private theorem certP195663781 : Nat.Prime 195663781 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 3, 5, 13, 83617]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP83617]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6329 : Nat.Prime 6329 := by norm_num
private theorem certP4099 : Nat.Prime 4099 := by norm_num
private theorem certP33464237 : Nat.Prime 33464237 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 157, 4099]
  · decide
  · simp [certP2, certP13, certP157, certP4099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP602356267 : Nat.Prime 602356267 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 33464237]
  · decide
  · simp [certP2, certP3, certP33464237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP156725178603042956867 : Nat.Prime 156725178603042956867 := by
  apply prime_of_lucas_residues _ 2 [2, 19, 67, 67, 241, 6329, 602356267]
  · decide
  · simp [certP2, certP19, certP67, certP241, certP6329, certP602356267]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20060822861189498478977 : Nat.Prime 20060822861189498478977 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 156725178603042956867]
  · decide
  · simp [certP2, certP156725178603042956867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2267 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2267*q^2) := by
  apply repeatCertificate 2267 1 2267 482254 2266 2267 1 [(2,4), (101,1), (353,1), (195663781,1), (20060822861189498478977,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP101, certP353, certP195663781, certP20060822861189498478977]
  · decide +kernel
private theorem certP368857 : Nat.Prime 368857 := by norm_num
private theorem certP487 : Nat.Prime 487 := by norm_num
private theorem certP12437 : Nat.Prime 12437 := by norm_num
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP45131 : Nat.Prime 45131 := by norm_num
private theorem certP85568377 : Nat.Prime 85568377 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 79, 45131]
  · decide
  · simp [certP2, certP3, certP79, certP45131]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2128427809499 : Nat.Prime 2128427809499 := by
  apply prime_of_lucas_residues _ 2 [2, 12437, 85568377]
  · decide
  · simp [certP2, certP12437, certP85568377]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP45607951101944573 : Nat.Prime 45607951101944573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 487, 2128427809499]
  · decide
  · simp [certP2, certP11, certP487, certP2128427809499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2268 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2268*q^2) := by
  apply repeatCertificate 2268 2 1134 241127 648 12496635293184 9 [(53,1), (368857,1), (45607951101944573,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP53, certP368857, certP45607951101944573]
  · decide +kernel
private theorem certP247901 : Nat.Prime 247901 := by norm_num
private theorem certP557 : Nat.Prime 557 := by norm_num
private theorem certP83663 : Nat.Prime 83663 := by norm_num
private theorem certP2580241 : Nat.Prime 2580241 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 5, 13, 827]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP827]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP41283857 : Nat.Prime 41283857 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2580241]
  · decide
  · simp [certP2, certP2580241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23862069347 : Nat.Prime 23862069347 := by
  apply prime_of_lucas_residues _ 2 [2, 17, 17, 41283857]
  · decide
  · simp [certP2, certP17, certP41283857]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10499310512681 : Nat.Prime 10499310512681 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 11, 23862069347]
  · decide
  · simp [certP2, certP5, certP11, certP23862069347]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5795619402999913 : Nat.Prime 5795619402999913 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 23, 10499310512681]
  · decide
  · simp [certP2, certP3, certP23, certP10499310512681]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP113302934071779311620355012161 : Nat.Prime 113302934071779311620355012161 := by
  apply prime_of_lucas_residues _ 29 [2, 2, 2, 2, 2, 2, 3, 5, 19, 23, 557, 83663, 5795619402999913]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP23, certP557, certP83663, certP5795619402999913]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2269 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2269*q^2) := by
  apply repeatCertificate 2269 1 2269 482254 2268 2269 1 [(2,4), (5,1), (247901,1), (113302934071779311620355012161,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP247901, certP113302934071779311620355012161]
  · decide +kernel
private theorem certP1213 : Nat.Prime 1213 := by norm_num
private theorem certP21193 : Nat.Prime 21193 := by norm_num
private theorem certP200437 : Nat.Prime 200437 := by norm_num
private theorem certP3607867 : Nat.Prime 3607867 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 200437]
  · decide
  · simp [certP2, certP3, certP200437]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP36078671 : Nat.Prime 36078671 := by
  apply prime_of_lucas_residues _ 13 [2, 5, 3607867]
  · decide
  · simp [certP2, certP5, certP3607867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP432944053 : Nat.Prime 432944053 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 36078671]
  · decide
  · simp [certP2, certP3, certP36078671]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP125053 : Nat.Prime 125053 := by norm_num
private theorem certP15881 : Nat.Prime 15881 := by norm_num
private theorem certP43831561 : Nat.Prime 43831561 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 5, 23, 15881]
  · decide
  · simp [certP2, certP3, certP5, certP23, certP15881]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6467896473324941 : Nat.Prime 6467896473324941 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 59, 125053, 43831561]
  · decide
  · simp [certP2, certP5, certP59, certP125053, certP43831561]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2270 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2270*q^2) := by
  apply repeatCertificate 2270 2 1135 241127 904 1135 1 [(2,4), (13,1), (1213,1), (21193,1), (432944053,1), (6467896473324941,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP1213, certP21193, certP432944053, certP6467896473324941]
  · decide +kernel
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP22709 : Nat.Prime 22709 := by norm_num
private theorem certP263 : Nat.Prime 263 := by norm_num
private theorem certP62627 : Nat.Prime 62627 := by norm_num
private theorem certP197650813 : Nat.Prime 197650813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 263, 62627]
  · decide
  · simp [certP2, certP3, certP263, certP62627]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP2633441 : Nat.Prime 2633441 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 109, 151]
  · decide
  · simp [certP2, certP5, certP109, certP151]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP239 : Nat.Prime 239 := by norm_num
private theorem certP2281973 : Nat.Prime 2281973 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 11, 31, 239]
  · decide
  · simp [certP2, certP7, certP11, certP31, certP239]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5360421603110957 : Nat.Prime 5360421603110957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 223, 2633441, 2281973]
  · decide
  · simp [certP2, certP223, certP2633441, certP2281973]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2271 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2271*q^2) := by
  apply repeatCertificate 2271 1 2271 482254 1512 183951 5 [(2,4), (97,1), (229,1), (22709,1), (197650813,1), (5360421603110957,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP97, certP229, certP22709, certP197650813, certP5360421603110957]
  · decide +kernel
private theorem certP191 : Nat.Prime 191 := by norm_num
private theorem certP251 : Nat.Prime 251 := by norm_num
private theorem certP467 : Nat.Prime 467 := by norm_num
private theorem certP8205191 : Nat.Prime 8205191 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 7, 251, 467]
  · decide
  · simp [certP2, certP5, certP7, certP251, certP467]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18806297773 : Nat.Prime 18806297773 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 191, 8205191]
  · decide
  · simp [certP2, certP3, certP191, certP8205191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP569 : Nat.Prime 569 := by norm_num
private theorem certP18899 : Nat.Prime 18899 := by norm_num
private theorem certP19528412297 : Nat.Prime 19528412297 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 227, 569, 18899]
  · decide
  · simp [certP2, certP227, certP569, certP18899]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28980163848749 : Nat.Prime 28980163848749 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 53, 19528412297]
  · decide
  · simp [certP2, certP7, certP53, certP19528412297]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2272 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2272*q^2) := by
  apply repeatCertificate 2272 2 1136 241127 1120 4764729344 7 [(61,1), (157,1), (18806297773,1), (28980163848749,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP61, certP157, certP18806297773, certP28980163848749]
  · decide +kernel
private theorem certP7717 : Nat.Prime 7717 := by norm_num
private theorem certP87553 : Nat.Prime 87553 := by norm_num
private theorem certP4801 : Nat.Prime 4801 := by norm_num
private theorem certP383 : Nat.Prime 383 := by norm_num
private theorem certP1321 : Nat.Prime 1321 := by norm_num
private theorem certP179 : Nat.Prime 179 := by norm_num
private theorem certP6516317 : Nat.Prime 6516317 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 19, 179, 479]
  · decide
  · simp [certP2, certP19, certP179, certP479]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1875822048709637209 : Nat.Prime 1875822048709637209 := by
  apply prime_of_lucas_residues _ 21 [2, 2, 2, 3, 151, 157, 383, 1321, 6516317]
  · decide
  · simp [certP2, certP3, certP151, certP157, certP383, certP1321, certP6516317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP108069859870259618884909 : Nat.Prime 108069859870259618884909 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 4801, 1875822048709637209]
  · decide
  · simp [certP2, certP3, certP4801, certP1875822048709637209]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2273 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2273*q^2) := by
  apply repeatCertificate 2273 1 2273 482254 2272 2273 1 [(2,4), (13,1), (149,1), (7717,1), (87553,1), (108069859870259618884909,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP149, certP7717, certP87553, certP108069859870259618884909]
  · decide +kernel
private theorem certP191141 : Nat.Prime 191141 := by norm_num
private theorem certP30188569 : Nat.Prime 30188569 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 19, 239, 277]
  · decide
  · simp [certP2, certP3, certP19, certP239, certP277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6853339 : Nat.Prime 6853339 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 19, 29, 691]
  · decide
  · simp [certP2, certP3, certP19, certP29, certP691]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16903 : Nat.Prime 16903 := by norm_num
private theorem certP238535137 : Nat.Prime 238535137 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 3, 7, 7, 16903]
  · decide
  · simp [certP2, certP3, certP7, certP16903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP313874334196309057 : Nat.Prime 313874334196309057 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 3, 6853339, 238535137]
  · decide
  · simp [certP2, certP3, certP6853339, certP238535137]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2274 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2274*q^2) := by
  apply repeatCertificate 2274 2 1137 241127 756 92097 5 [(2,4), (5,1), (191141,1), (30188569,1), (313874334196309057,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP191141, certP30188569, certP313874334196309057]
  · decide +kernel
private theorem certP20593 : Nat.Prime 20593 := by norm_num
private theorem certP707981 : Nat.Prime 707981 := by norm_num
private theorem certP10303 : Nat.Prime 10303 := by norm_num
private theorem certP4861 : Nat.Prime 4861 := by norm_num
private theorem certP5351 : Nat.Prime 5351 := by norm_num
private theorem certP2653143523 : Nat.Prime 2653143523 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 17, 4861, 5351]
  · decide
  · simp [certP2, certP3, certP17, certP4861, certP5351]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP79485476332154618449 : Nat.Prime 79485476332154618449 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 3, 3, 53, 127, 10303, 2653143523]
  · decide
  · simp [certP2, certP3, certP53, certP127, certP10303, certP2653143523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2275 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2275*q^2) := by
  apply repeatCertificate 2275 1 2275 482254 1440 1421875 3 [(2,4), (53,1), (20593,1), (707981,1), (79485476332154618449,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP20593, certP707981, certP79485476332154618449]
  · decide +kernel
private theorem certP21840209 : Nat.Prime 21840209 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 13, 13, 41, 197]
  · decide
  · simp [certP2, certP13, certP41, certP197]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP313037 : Nat.Prime 313037 := by norm_num
private theorem certP2504297 : Nat.Prime 2504297 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 313037]
  · decide
  · simp [certP2, certP313037]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18081024341 : Nat.Prime 18081024341 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 19, 19, 2504297]
  · decide
  · simp [certP2, certP5, certP19, certP2504297]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP593 : Nat.Prime 593 := by norm_num
private theorem certP26038803157 : Nat.Prime 26038803157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 19, 29, 29, 229, 593]
  · decide
  · simp [certP2, certP3, certP19, certP29, certP229, certP593]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2276 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2276*q^2) := by
  apply repeatCertificate 2276 2 1138 241127 1136 291328 9 [(5,1), (17,1), (101,1), (21840209,1), (18081024341,1), (26038803157,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP17, certP101, certP21840209, certP18081024341, certP26038803157]
  · decide +kernel
private theorem certP6961 : Nat.Prime 6961 := by norm_num
private theorem certP591743 : Nat.Prime 591743 := by norm_num
private theorem certP24853207 : Nat.Prime 24853207 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 7, 591743]
  · decide
  · simp [certP2, certP3, certP7, certP591743]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP692012695709 : Nat.Prime 692012695709 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 6961, 24853207]
  · decide
  · simp [certP2, certP6961, certP24853207]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3011 : Nat.Prime 3011 := by norm_num
private theorem certP2879 : Nat.Prime 2879 := by norm_num
private theorem certP9327961 : Nat.Prime 9327961 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 3, 3, 3, 5, 2879]
  · decide
  · simp [certP2, certP3, certP5, certP2879]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP123580558512401 : Nat.Prime 123580558512401 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 5, 11, 3011, 9327961]
  · decide
  · simp [certP2, certP5, certP11, certP3011, certP9327961]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP38062812021819509 : Nat.Prime 38062812021819509 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 11, 123580558512401]
  · decide
  · simp [certP2, certP7, certP11, certP123580558512401]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2277 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2277*q^2) := by
  apply repeatCertificate 2277 1 2277 482254 1320 2700342117 5 [(2,4), (692012695709,1), (38062812021819509,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP692012695709, certP38062812021819509]
  · decide +kernel
private theorem certP751057 : Nat.Prime 751057 := by norm_num
private theorem certP18223 : Nat.Prime 18223 := by norm_num
private theorem certP1928183 : Nat.Prime 1928183 := by
  apply prime_of_lucas_residues _ 5 [2, 23, 167, 251]
  · decide
  · simp [certP2, certP23, certP167, certP251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3856367 : Nat.Prime 3856367 := by
  apply prime_of_lucas_residues _ 5 [2, 1928183]
  · decide
  · simp [certP2, certP1928183]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2707748089051 : Nat.Prime 2707748089051 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 5, 31, 151, 3856367]
  · decide
  · simp [certP2, certP3, certP5, certP31, certP151, certP3856367]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP367114103095216215121 : Nat.Prime 367114103095216215121 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 3, 5, 31, 18223, 2707748089051]
  · decide
  · simp [certP2, certP3, certP5, certP31, certP18223, certP2707748089051]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2278 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2278*q^2) := by
  apply repeatCertificate 2278 2 1139 241127 1056 1139 1 [(2,4), (37,1), (101,1), (1193,1), (751057,1), (367114103095216215121,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP101, certP1193, certP751057, certP367114103095216215121]
  · decide +kernel
private theorem certP27407 : Nat.Prime 27407 := by norm_num
private theorem certP200290357 : Nat.Prime 200290357 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 7, 29, 27407]
  · decide
  · simp [certP2, certP3, certP7, certP29, certP27407]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26399 : Nat.Prime 26399 := by norm_num
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP1210883 : Nat.Prime 1210883 := by
  apply prime_of_lucas_residues _ 2 [2, 193, 3137]
  · decide
  · simp [certP2, certP193, certP3137]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP457 : Nat.Prime 457 := by norm_num
private theorem certP12457 : Nat.Prime 12457 := by norm_num
private theorem certP568943329061 : Nat.Prime 568943329061 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 19, 263, 457, 12457]
  · decide
  · simp [certP2, certP5, certP19, certP263, certP457, certP12457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3413659974367 : Nat.Prime 3413659974367 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 568943329061]
  · decide
  · simp [certP2, certP3, certP568943329061]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP124834878383922187137043817 : Nat.Prime 124834878383922187137043817 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 13, 26399, 1210883, 3413659974367]
  · decide
  · simp [certP2, certP11, certP13, certP26399, certP1210883, certP3413659974367]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2279 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2279*q^2) := by
  apply repeatCertificate 2279 1 2279 482254 2184 2279 1 [(2,4), (5,1), (200290357,1), (124834878383922187137043817,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP200290357, certP124834878383922187137043817]
  · decide +kernel
private theorem certP506861 : Nat.Prime 506861 := by norm_num
private theorem certP161595396577 : Nat.Prime 161595396577 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 41, 506861]
  · decide
  · simp [certP2, certP3, certP41, certP506861]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5807 : Nat.Prime 5807 := by norm_num
private theorem certP2311187 : Nat.Prime 2311187 := by
  apply prime_of_lucas_residues _ 2 [2, 199, 5807]
  · decide
  · simp [certP2, certP199, certP5807]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2801 : Nat.Prime 2801 := by norm_num
private theorem certP3853 : Nat.Prime 3853 := by norm_num
private theorem certP215845061 : Nat.Prime 215845061 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 2801, 3853]
  · decide
  · simp [certP2, certP5, certP2801, certP3853]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP167616388463128753 : Nat.Prime 167616388463128753 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 3, 7, 2311187, 215845061]
  · decide
  · simp [certP2, certP3, certP7, certP2311187, certP215845061]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2280 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2280*q^2) := by
  apply repeatCertificate 2280 2 1140 241127 576 378224640 7 [(161595396577,1), (167616388463128753,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP161595396577, certP167616388463128753]
  · decide +kernel
private theorem certP18517 : Nat.Prime 18517 := by norm_num
private theorem certP201073 : Nat.Prime 201073 := by norm_num
private theorem certP286541 : Nat.Prime 286541 := by norm_num
private theorem certP1483 : Nat.Prime 1483 := by norm_num
private theorem certP411679 : Nat.Prime 411679 := by norm_num
private theorem certP41167901 : Nat.Prime 41167901 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 411679]
  · decide
  · simp [certP2, certP5, certP411679]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP122103994367 : Nat.Prime 122103994367 := by
  apply prime_of_lucas_residues _ 5 [2, 1483, 41167901]
  · decide
  · simp [certP2, certP1483, certP41167901]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3663119831011 : Nat.Prime 3663119831011 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 122103994367]
  · decide
  · simp [certP2, certP3, certP5, certP122103994367]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP901127478428707 : Nat.Prime 901127478428707 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 41, 3663119831011]
  · decide
  · simp [certP2, certP3, certP41, certP3663119831011]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP134448219781563084401 : Nat.Prime 134448219781563084401 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 5, 373, 901127478428707]
  · decide
  · simp [certP2, certP5, certP373, certP901127478428707]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2281 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2281*q^2) := by
  apply repeatCertificate 2281 1 2281 482254 2280 2281 1 [(2,4), (18517,1), (201073,1), (286541,1), (134448219781563084401,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP18517, certP201073, certP286541, certP134448219781563084401]
  · decide +kernel
private theorem certP1109 : Nat.Prime 1109 := by norm_num
private theorem certP17513329 : Nat.Prime 17513329 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 3, 7, 47, 1109]
  · decide
  · simp [certP2, certP3, certP7, certP47, certP1109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8447 : Nat.Prime 8447 := by norm_num
private theorem certP3547741 : Nat.Prime 3547741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 7, 8447]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP8447]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21467 : Nat.Prime 21467 := by norm_num
private theorem certP371299 : Nat.Prime 371299 := by norm_num
private theorem certP14155403077 : Nat.Prime 14155403077 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 3, 353, 371299]
  · decide
  · simp [certP2, certP3, certP353, certP371299]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12762709589866279 : Nat.Prime 12762709589866279 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 21467, 14155403077]
  · decide
  · simp [certP2, certP3, certP7, certP21467, certP14155403077]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP60854691183635035714593217 : Nat.Prime 60854691183635035714593217 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 2, 3, 7, 3547741, 12762709589866279]
  · decide
  · simp [certP2, certP3, certP7, certP3547741, certP12762709589866279]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2282 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2282*q^2) := by
  apply repeatCertificate 2282 2 1141 241127 972 1141 1 [(2,4), (17513329,1), (60854691183635035714593217,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17513329, certP60854691183635035714593217]
  · decide +kernel
private theorem certP344167 : Nat.Prime 344167 := by norm_num
private theorem certP53690053 : Nat.Prime 53690053 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 13, 344167]
  · decide
  · simp [certP2, certP3, certP13, certP344167]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3331 : Nat.Prime 3331 := by norm_num
private theorem certP4237033 : Nat.Prime 4237033 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 53, 3331]
  · decide
  · simp [certP2, certP3, certP53, certP3331]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP307 : Nat.Prime 307 := by norm_num
private theorem certP47609 : Nat.Prime 47609 := by norm_num
private theorem certP3237413 : Nat.Prime 3237413 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 47609]
  · decide
  · simp [certP2, certP17, certP47609]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6474827 : Nat.Prime 6474827 := by
  apply prime_of_lucas_residues _ 2 [2, 3237413]
  · decide
  · simp [certP2, certP3237413]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP274312520683 : Nat.Prime 274312520683 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 23, 307, 6474827]
  · decide
  · simp [certP2, certP3, certP23, certP307, certP6474827]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP69736272146823212341 : Nat.Prime 69736272146823212341 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 3, 5, 4237033, 274312520683]
  · decide
  · simp [certP2, certP3, certP5, certP4237033, certP274312520683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2283 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2283*q^2) := by
  apply repeatCertificate 2283 1 2283 482254 1520 2283 1 [(2,4), (41,1), (149,1), (1933,1), (53690053,1), (69736272146823212341,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP149, certP1933, certP53690053, certP69736272146823212341]
  · decide +kernel
private theorem certP2053 : Nat.Prime 2053 := by norm_num
private theorem certP670447 : Nat.Prime 670447 := by norm_num
private theorem certP811 : Nat.Prime 811 := by norm_num
private theorem certP43638289 : Nat.Prime 43638289 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 19, 59, 811]
  · decide
  · simp [certP2, certP3, certP19, certP59, certP811]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10723 : Nat.Prime 10723 := by norm_num
private theorem certP87793 : Nat.Prime 87793 := by norm_num
private theorem certP214640189293 : Nat.Prime 214640189293 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 19, 10723, 87793]
  · decide
  · simp [certP2, certP3, certP19, certP10723, certP87793]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11190561624628203341749147160477 : Nat.Prime 11190561624628203341749147160477 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 31, 2053, 670447, 43638289, 214640189293]
  · decide
  · simp [certP2, certP7, certP31, certP2053, certP670447, certP43638289, certP214640189293]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2284 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2284*q^2) := by
  apply repeatCertificate 2284 2 1142 241127 1140 2338816 12 [(11190561624628203341749147160477,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP11190561624628203341749147160477]
  · decide +kernel
private theorem certP174197 : Nat.Prime 174197 := by norm_num
private theorem certP1045183 : Nat.Prime 1045183 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 174197]
  · decide
  · simp [certP2, certP3, certP174197]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5273 : Nat.Prime 5273 := by norm_num
private theorem certP13691 : Nat.Prime 13691 := by norm_num
private theorem certP39623 : Nat.Prime 39623 := by norm_num
private theorem certP838949 : Nat.Prime 838949 := by norm_num
private theorem certP6085904122168281229097 : Nat.Prime 6085904122168281229097 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 317, 5273, 13691, 39623, 838949]
  · decide
  · simp [certP2, certP317, certP5273, certP13691, certP39623, certP838949]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP72755276923956720139513422468757921 : Nat.Prime 72755276923956720139513422468757921 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 3, 5, 13, 13, 47, 1045183, 6085904122168281229097]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP47, certP1045183, certP6085904122168281229097]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2285 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2285*q^2) := by
  apply repeatCertificate 2285 1 2285 482254 1824 2285 1 [(2,4), (72755276923956720139513422468757921,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP72755276923956720139513422468757921]
  · decide +kernel
private theorem certP129293 : Nat.Prime 129293 := by norm_num
private theorem certP499070981 : Nat.Prime 499070981 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 193, 129293]
  · decide
  · simp [certP2, certP5, certP193, certP129293]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP433 : Nat.Prime 433 := by norm_num
private theorem certP3539 : Nat.Prime 3539 := by norm_num
private theorem certP322771 : Nat.Prime 322771 := by norm_num
private theorem certP8925263693 : Nat.Prime 8925263693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 31, 223, 322771]
  · decide
  · simp [certP2, certP31, certP223, certP322771]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP164123496656702293 : Nat.Prime 164123496656702293 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 433, 3539, 8925263693]
  · decide
  · simp [certP2, certP3, certP433, certP3539, certP8925263693]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2286 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2286*q^2) := by
  apply repeatCertificate 2286 2 1143 241127 756 7499223 5 [(2,4), (5,1), (277,1), (499070981,1), (164123496656702293,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP277, certP499070981, certP164123496656702293]
  · decide +kernel
private theorem certP1237 : Nat.Prime 1237 := by norm_num
private theorem certP337166617 : Nat.Prime 337166617 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 41, 277, 1237]
  · decide
  · simp [certP2, certP3, certP41, certP277, certP1237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP271 : Nat.Prime 271 := by norm_num
private theorem certP68813 : Nat.Prime 68813 := by norm_num
private theorem certP3804257893 : Nat.Prime 3804257893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 17, 271, 68813]
  · decide
  · simp [certP2, certP3, certP17, certP271, certP68813]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP607 : Nat.Prime 607 := by norm_num
private theorem certP3666281 : Nat.Prime 3666281 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 151, 607]
  · decide
  · simp [certP2, certP5, certP151, certP607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP116903 : Nat.Prime 116903 := by norm_num
private theorem certP1548100482847717 : Nat.Prime 1548100482847717 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 43, 3666281, 116903]
  · decide
  · simp [certP2, certP3, certP7, certP43, certP3666281, certP116903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2287 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2287*q^2) := by
  apply repeatCertificate 2287 1 2287 482254 2286 2287 1 [(2,4), (73,1), (337166617,1), (3804257893,1), (1548100482847717,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP337166617, certP3804257893, certP1548100482847717]
  · decide +kernel
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP2687 : Nat.Prime 2687 := by norm_num
private theorem certP10365414193 : Nat.Prime 10365414193 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 7, 43, 89, 2687]
  · decide
  · simp [certP2, certP3, certP7, certP43, certP89, certP2687]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10133 : Nat.Prime 10133 := by norm_num
private theorem certP131797 : Nat.Prime 131797 := by norm_num
private theorem certP199741 : Nat.Prime 199741 := by norm_num
private theorem certP24737690222989805377 : Nat.Prime 24737690222989805377 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 2, 3, 3, 7, 23, 10133, 131797, 199741]
  · decide
  · simp [certP2, certP3, certP7, certP23, certP10133, certP131797, certP199741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2288 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2288*q^2) := by
  apply repeatCertificate 2288 2 1144 241127 960 74973184 7 [(10365414193,1), (24737690222989805377,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP10365414193, certP24737690222989805377]
  · decide +kernel
private theorem certP150097 : Nat.Prime 150097 := by norm_num
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP37021 : Nat.Prime 37021 := by norm_num
private theorem certP9941 : Nat.Prime 9941 := by norm_num
private theorem certP173569861 : Nat.Prime 173569861 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 97, 9941]
  · decide
  · simp [certP2, certP3, certP5, certP97, certP9941]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6255457790441 : Nat.Prime 6255457790441 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 17, 53, 173569861]
  · decide
  · simp [certP2, certP5, certP17, certP53, certP173569861]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17132532745576604988781 : Nat.Prime 17132532745576604988781 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 3, 3, 5, 137, 37021, 6255457790441]
  · decide
  · simp [certP2, certP3, certP5, certP137, certP37021, certP6255457790441]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12129833183868236332056949 : Nat.Prime 12129833183868236332056949 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 59, 17132532745576604988781]
  · decide
  · simp [certP2, certP3, certP59, certP17132532745576604988781]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2289 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2289*q^2) := by
  apply repeatCertificate 2289 1 2289 482254 1296 185409 5 [(2,4), (5,1), (41,1), (150097,1), (12129833183868236332056949,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP41, certP150097, certP12129833183868236332056949]
  · decide +kernel
private theorem certP82457 : Nat.Prime 82457 := by norm_num
private theorem certP8269 : Nat.Prime 8269 := by norm_num
private theorem certP318569 : Nat.Prime 318569 := by norm_num
private theorem certP386129 : Nat.Prime 386129 := by norm_num
private theorem certP41058641087 : Nat.Prime 41058641087 := by
  apply prime_of_lucas_residues _ 5 [2, 79, 673, 386129]
  · decide
  · simp [certP2, certP79, certP673, certP386129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP116386878616552466903575333 : Nat.Prime 116386878616552466903575333 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 71, 421, 8269, 318569, 41058641087]
  · decide
  · simp [certP2, certP3, certP71, certP421, certP8269, certP318569, certP41058641087]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2290 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2290*q^2) := by
  apply repeatCertificate 2290 2 1145 241127 912 1145 1 [(2,4), (101,1), (82457,1), (116386878616552466903575333,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP101, certP82457, certP116386878616552466903575333]
  · decide +kernel
private theorem certP103237 : Nat.Prime 103237 := by norm_num
private theorem certP102031 : Nat.Prime 102031 := by norm_num
private theorem certP14746336369 : Nat.Prime 14746336369 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 3011, 102031]
  · decide
  · simp [certP2, certP3, certP3011, certP102031]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8609 : Nat.Prime 8609 := by norm_num
private theorem certP439 : Nat.Prime 439 := by norm_num
private theorem certP17137 : Nat.Prime 17137 := by norm_num
private theorem certP69182823029 : Nat.Prime 69182823029 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 11, 19, 439, 17137]
  · decide
  · simp [certP2, certP11, certP19, certP439, certP17137]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP59559492345666101 : Nat.Prime 59559492345666101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 8609, 69182823029]
  · decide
  · simp [certP2, certP5, certP8609, certP69182823029]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2291 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2291*q^2) := by
  apply repeatCertificate 2291 1 2291 482254 2184 2291 1 [(2,4), (5,1), (277,1), (103237,1), (14746336369,1), (59559492345666101,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP277, certP103237, certP14746336369, certP59559492345666101]
  · decide +kernel
private theorem certP773 : Nat.Prime 773 := by norm_num
private theorem certP1042081 : Nat.Prime 1042081 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 2, 3, 5, 13, 167]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP167]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP42703 : Nat.Prime 42703 := by norm_num
private theorem certP2732993 : Nat.Prime 2732993 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 42703]
  · decide
  · simp [certP2, certP42703]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP41737 : Nat.Prime 41737 := by norm_num
private theorem certP76128289 : Nat.Prime 76128289 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 2, 3, 19, 41737]
  · decide
  · simp [certP2, certP3, certP19, certP41737]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP281402101 : Nat.Prime 281402101 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 3, 3, 5, 5, 7, 7, 709]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP709]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2292 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2292*q^2) := by
  apply repeatCertificate 2292 2 1146 241127 760 293376 9 [(773,1), (1042081,1), (2732993,1), (76128289,1), (281402101,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP773, certP1042081, certP2732993, certP76128289, certP281402101]
  · decide +kernel
private theorem certP101741 : Nat.Prime 101741 := by norm_num
private theorem certP359 : Nat.Prime 359 := by norm_num
private theorem certP91369 : Nat.Prime 91369 := by norm_num
private theorem certP2624117681 : Nat.Prime 2624117681 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 359, 91369]
  · decide
  · simp [certP2, certP5, certP359, certP91369]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1578961 : Nat.Prime 1578961 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 3, 3, 3, 5, 17, 43]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP43]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9473767 : Nat.Prime 9473767 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 1578961]
  · decide
  · simp [certP2, certP3, certP1578961]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1761301 : Nat.Prime 1761301 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 5, 19, 103]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2712403541 : Nat.Prime 2712403541 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 11, 1761301]
  · decide
  · simp [certP2, certP5, certP7, certP11, certP1761301]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP205573433259271577 : Nat.Prime 205573433259271577 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 9473767, 2712403541]
  · decide
  · simp [certP2, certP9473767, certP2712403541]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2293 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2293*q^2) := by
  apply repeatCertificate 2293 1 2293 482254 2292 2293 1 [(2,4), (17,1), (157,1), (101741,1), (2624117681,1), (205573433259271577,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP157, certP101741, certP2624117681, certP205573433259271577]
  · decide +kernel
private theorem certP441349 : Nat.Prime 441349 := by norm_num
private theorem certP29683 : Nat.Prime 29683 := by norm_num
private theorem certP1959079 : Nat.Prime 1959079 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 11, 29683]
  · decide
  · simp [certP2, certP3, certP11, certP29683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP191599 : Nat.Prime 191599 := by norm_num
private theorem certP245683 : Nat.Prime 245683 := by norm_num
private theorem certP2881691474668507 : Nat.Prime 2881691474668507 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 19, 179, 191599, 245683]
  · decide
  · simp [certP2, certP3, certP19, certP179, certP191599, certP245683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP90327380040033664400849 : Nat.Prime 90327380040033664400849 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 1959079, 2881691474668507]
  · decide
  · simp [certP2, certP1959079, certP2881691474668507]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1301222938571347011348585965024641 : Nat.Prime 1301222938571347011348585965024641 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 441349, 90327380040033664400849]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP441349, certP90327380040033664400849]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2294 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2294*q^2) := by
  apply repeatCertificate 2294 2 1147 241127 1080 1147 1 [(2,4), (1301222938571347011348585965024641,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1301222938571347011348585965024641]
  · decide +kernel
private theorem certP977 : Nat.Prime 977 := by norm_num
private theorem certP1123 : Nat.Prime 1123 := by norm_num
private theorem certP106649 : Nat.Prime 106649 := by norm_num
private theorem certP230361841 : Nat.Prime 230361841 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 3, 3, 5, 106649]
  · decide
  · simp [certP2, certP3, certP5, certP106649]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37243 : Nat.Prime 37243 := by norm_num
private theorem certP130657 : Nat.Prime 130657 := by norm_num
private theorem certP91345652996573 : Nat.Prime 91345652996573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 19, 19, 37243, 130657]
  · decide
  · simp [certP2, certP13, certP19, certP37243, certP130657]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP277047344267447425796371724437 : Nat.Prime 277047344267447425796371724437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 977, 1123, 230361841, 91345652996573]
  · decide
  · simp [certP2, certP3, certP977, certP1123, certP230361841, certP91345652996573]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2295 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2295*q^2) := by
  apply repeatCertificate 2295 1 2295 482254 1152 15057495 4 [(2,4), (13,1), (277047344267447425796371724437,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP277047344267447425796371724437]
  · decide +kernel
private theorem certP769 : Nat.Prime 769 := by norm_num
private theorem certP1597 : Nat.Prime 1597 := by norm_num
private theorem certP1252654861 : Nat.Prime 1252654861 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 17, 769, 1597]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP769, certP1597]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP263071 : Nat.Prime 263071 := by norm_num
private theorem certP1036147997762599 : Nat.Prime 1036147997762599 := by
  apply prime_of_lucas_residues _ 12 [2, 3, 7, 67, 103, 107, 127, 263071]
  · decide
  · simp [certP2, certP3, certP7, certP67, certP103, certP107, certP127, certP263071]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8852848492883645857 : Nat.Prime 8852848492883645857 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 89, 1036147997762599]
  · decide
  · simp [certP2, certP3, certP89, certP1036147997762599]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2296 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2296*q^2) := by
  apply repeatCertificate 2296 2 1148 241127 960 4702208 7 [(373,1), (1252654861,1), (8852848492883645857,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP373, certP1252654861, certP8852848492883645857]
  · decide +kernel
private theorem certP685459 : Nat.Prime 685459 := by norm_num
private theorem certP1044639517 : Nat.Prime 1044639517 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 127, 685459]
  · decide
  · simp [certP2, certP3, certP127, certP685459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2309 : Nat.Prime 2309 := by norm_num
private theorem certP4931 : Nat.Prime 4931 := by norm_num
private theorem certP16223 : Nat.Prime 16223 := by norm_num
private theorem certP36523 : Nat.Prime 36523 := by norm_num
private theorem certP16073 : Nat.Prime 16073 := by norm_num
private theorem certP2507389 : Nat.Prime 2507389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 16073]
  · decide
  · simp [certP2, certP3, certP13, certP16073]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP141208455734725257876466853 : Nat.Prime 141208455734725257876466853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2087, 2309, 4931, 16223, 36523, 2507389]
  · decide
  · simp [certP2, certP2087, certP2309, certP4931, certP16223, certP36523, certP2507389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2297 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2297*q^2) := by
  apply repeatCertificate 2297 1 2297 482254 2296 2297 1 [(2,4), (1044639517,1), (141208455734725257876466853,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1044639517, certP141208455734725257876466853]
  · decide +kernel
private theorem certP677 : Nat.Prime 677 := by norm_num
private theorem certP632389 : Nat.Prime 632389 := by norm_num
private theorem certP997 : Nat.Prime 997 := by norm_num
private theorem certP1116641 : Nat.Prime 1116641 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 7, 997]
  · decide
  · simp [certP2, certP5, certP7, certP997]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3378955667 : Nat.Prime 3378955667 := by
  apply prime_of_lucas_residues _ 2 [2, 17, 89, 1116641]
  · decide
  · simp [certP2, certP17, certP89, certP1116641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31991 : Nat.Prime 31991 := by norm_num
private theorem certP940913 : Nat.Prime 940913 := by norm_num
private theorem certP722417946793 : Nat.Prime 722417946793 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 31991, 940913]
  · decide
  · simp [certP2, certP3, certP31991, certP940913]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12540800005481958050707629487717 : Nat.Prime 12540800005481958050707629487717 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 677, 632389, 3378955667, 722417946793]
  · decide
  · simp [certP2, certP3, certP677, certP632389, certP3378955667, certP722417946793]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2298 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2298*q^2) := by
  apply repeatCertificate 2298 2 1149 241127 764 1149 1 [(2,4), (61,1), (12540800005481958050707629487717,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP12540800005481958050707629487717]
  · decide +kernel
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP7993 : Nat.Prime 7993 := by norm_num
private theorem certP63749321 : Nat.Prime 63749321 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 17, 241, 389]
  · decide
  · simp [certP2, certP5, certP17, certP241, certP389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP461 : Nat.Prime 461 := by norm_num
private theorem certP1669 : Nat.Prime 1669 := by norm_num
private theorem certP3745483013 : Nat.Prime 3745483013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 461, 1217, 1669]
  · decide
  · simp [certP2, certP461, certP1217, certP1669]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP44945796157 : Nat.Prime 44945796157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3745483013]
  · decide
  · simp [certP2, certP3, certP3745483013]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP440378910746287 : Nat.Prime 440378910746287 := by
  apply prime_of_lucas_residues _ 33 [2, 3, 23, 71, 44945796157]
  · decide
  · simp [certP2, certP3, certP23, certP71, certP44945796157]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1761515642985149 : Nat.Prime 1761515642985149 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 440378910746287]
  · decide
  · simp [certP2, certP440378910746287]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2299 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2299*q^2) := by
  apply repeatCertificate 2299 1 2299 482254 1980 33659659 3 [(2,4), (41,1), (173,1), (7993,1), (63749321,1), (1761515642985149,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP173, certP7993, certP63749321, certP1761515642985149]
  · decide +kernel
private theorem certP14221 : Nat.Prime 14221 := by norm_num
private theorem certP1791847 : Nat.Prime 1791847 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 7, 14221]
  · decide
  · simp [certP2, certP3, certP7, certP14221]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28697 : Nat.Prime 28697 := by norm_num
private theorem certP3673217 : Nat.Prime 3673217 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 28697]
  · decide
  · simp [certP2, certP28697]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP621797236420062319 : Nat.Prime 621797236420062319 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 7, 7, 7, 11, 97, 127, 607, 3673217]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP97, certP127, certP607, certP3673217]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1042858919875574324121948649 : Nat.Prime 1042858919875574324121948649 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 13, 1791847, 621797236420062319]
  · decide
  · simp [certP2, certP3, certP13, certP1791847, certP621797236420062319]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2300 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2300*q^2) := by
  apply repeatCertificate 2300 2 1150 241127 880 184000000 9 [(89,1), (1042858919875574324121948649,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP89, certP1042858919875574324121948649]
  · decide +kernel
private theorem certP2111 : Nat.Prime 2111 := by norm_num
private theorem certP48023 : Nat.Prime 48023 := by norm_num
private theorem certP675167842981 : Nat.Prime 675167842981 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 3, 3, 5, 37, 2111, 48023]
  · decide
  · simp [certP2, certP3, certP5, certP37, certP2111, certP48023]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1481 : Nat.Prime 1481 := by norm_num
private theorem certP22109 : Nat.Prime 22109 := by norm_num
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP13043 : Nat.Prime 13043 := by norm_num
private theorem certP21051403 : Nat.Prime 21051403 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 269, 13043]
  · decide
  · simp [certP2, certP3, certP269, certP13043]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP82715414337706441 : Nat.Prime 82715414337706441 := by
  apply prime_of_lucas_residues _ 26 [2, 2, 2, 3, 5, 1481, 22109, 21051403]
  · decide
  · simp [certP2, certP3, certP5, certP1481, certP22109, certP21051403]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2301 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2301*q^2) := by
  apply repeatCertificate 2301 1 2301 482254 1392 186381 5 [(2,4), (73,1), (109,1), (675167842981,1), (82715414337706441,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP109, certP675167842981, certP82715414337706441]
  · decide +kernel
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP21589 : Nat.Prime 21589 := by norm_num
private theorem certP33937909 : Nat.Prime 33937909 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 131, 21589]
  · decide
  · simp [certP2, certP3, certP131, certP21589]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1553 : Nat.Prime 1553 := by norm_num
private theorem certP32621 : Nat.Prime 32621 := by norm_num
private theorem certP62189 : Nat.Prime 62189 := by norm_num
private theorem certP23631821 : Nat.Prime 23631821 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 19, 62189]
  · decide
  · simp [certP2, certP5, certP19, certP62189]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP116977513951 : Nat.Prime 116977513951 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 3, 5, 5, 11, 23631821]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP23631821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP43629680027350054575177329 : Nat.Prime 43629680027350054575177329 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 11, 59, 709, 1553, 32621, 116977513951]
  · decide
  · simp [certP2, certP11, certP59, certP709, certP1553, certP32621, certP116977513951]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2302 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2302*q^2) := by
  apply repeatCertificate 2302 2 1151 241127 1150 1151 1 [(2,4), (33937909,1), (43629680027350054575177329,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP33937909, certP43629680027350054575177329]
  · decide +kernel
private theorem certP60257 : Nat.Prime 60257 := by norm_num
private theorem certP15666821 : Nat.Prime 15666821 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 13, 60257]
  · decide
  · simp [certP2, certP5, certP13, certP60257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP215443 : Nat.Prime 215443 := by norm_num
private theorem certP5281 : Nat.Prime 5281 := by norm_num
private theorem certP172619 : Nat.Prime 172619 := by norm_num
private theorem certP40110441317 : Nat.Prime 40110441317 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 5281, 172619]
  · decide
  · simp [certP2, certP11, certP5281, certP172619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5660706362185577 : Nat.Prime 5660706362185577 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 13, 23, 59, 40110441317]
  · decide
  · simp [certP2, certP13, certP23, certP59, certP40110441317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2307406689011553026536013 : Nat.Prime 2307406689011553026536013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 43, 215443, 5660706362185577]
  · decide
  · simp [certP2, certP11, certP43, certP215443, certP5660706362185577]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2303 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2303*q^2) := by
  apply repeatCertificate 2303 1 2303 482254 1932 5529503 3 [(2,4), (15666821,1), (2307406689011553026536013,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP15666821, certP2307406689011553026536013]
  · decide +kernel
private theorem certP317777 : Nat.Prime 317777 := by norm_num
private theorem certP209917 : Nat.Prime 209917 := by norm_num
private theorem certP189764969 : Nat.Prime 189764969 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 113, 209917]
  · decide
  · simp [certP2, certP113, certP209917]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row2304 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (2304*q^2) := by
  apply repeatCertificate 2304 2 1152 241127 768 1603087953297408 6 [(5,1), (29,1), (61,1), (73,1), (229,1), (317777,1), (189764969,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP29, certP61, certP73, certP229, certP317777, certP189764969]
  · decide +kernel
theorem range2241_2304 (s : ℕ) (lo : 2241 ≤ s) (hi : s ≤ 2304) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row2241
  · exact row2242
  · exact row2243
  · exact row2244
  · exact row2245
  · exact row2246
  · exact row2247
  · exact row2248
  · exact row2249
  · exact row2250
  · exact row2251
  · exact row2252
  · exact row2253
  · exact row2254
  · exact row2255
  · exact row2256
  · exact row2257
  · exact row2258
  · exact row2259
  · exact row2260
  · exact row2261
  · exact row2262
  · exact row2263
  · exact row2264
  · exact row2265
  · exact row2266
  · exact row2267
  · exact row2268
  · exact row2269
  · exact row2270
  · exact row2271
  · exact row2272
  · exact row2273
  · exact row2274
  · exact row2275
  · exact row2276
  · exact row2277
  · exact row2278
  · exact row2279
  · exact row2280
  · exact row2281
  · exact row2282
  · exact row2283
  · exact row2284
  · exact row2285
  · exact row2286
  · exact row2287
  · exact row2288
  · exact row2289
  · exact row2290
  · exact row2291
  · exact row2292
  · exact row2293
  · exact row2294
  · exact row2295
  · exact row2296
  · exact row2297
  · exact row2298
  · exact row2299
  · exact row2300
  · exact row2301
  · exact row2302
  · exact row2303
  · exact row2304
end TotientCounterexample.RepeatedRange_2241_2304
#print axioms TotientCounterexample.RepeatedRange_2241_2304.range2241_2304
