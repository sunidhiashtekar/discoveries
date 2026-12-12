import Repeated
namespace TotientCounterexample.RepeatedRange_1665_1728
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
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP4217 : Nat.Prime 4217 := by norm_num
private theorem certP44549 : Nat.Prime 44549 := by norm_num
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP1426673 : Nat.Prime 1426673 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 13, 19, 19, 19]
  · decide
  · simp [certP2, certP13, certP19]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP1091 : Nat.Prime 1091 := by norm_num
private theorem certP4759 : Nat.Prime 4759 := by norm_num
private theorem certP40577 : Nat.Prime 40577 := by norm_num
private theorem certP386211887 : Nat.Prime 386211887 := by
  apply prime_of_lucas_residues _ 5 [2, 4759, 40577]
  · decide
  · simp [certP2, certP4759, certP40577]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20225144098417 : Nat.Prime 20225144098417 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 1091, 386211887]
  · decide
  · simp [certP2, certP3, certP1091, certP386211887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1665 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1665*q^2) := by
  apply repeatCertificate 1665 1 1665 482254 864 10924065 5 [(2,4), (197,1), (4217,1), (44549,1), (1426673,1), (20225144098417,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP197, certP4217, certP44549, certP1426673, certP20225144098417]
  · decide +kernel
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP2221 : Nat.Prime 2221 := by norm_num
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP503 : Nat.Prime 503 := by norm_num
private theorem certP593 : Nat.Prime 593 := by norm_num
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP4141903 : Nat.Prime 4141903 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 41, 113, 149]
  · decide
  · simp [certP2, certP3, certP41, certP113, certP149]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4912296959 : Nat.Prime 4912296959 := by
  apply prime_of_lucas_residues _ 11 [2, 593, 4141903]
  · decide
  · simp [certP2, certP593, certP4141903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP133368508751468953 : Nat.Prime 133368508751468953 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 13, 173, 503, 4912296959]
  · decide
  · simp [certP2, certP3, certP13, certP173, certP503, certP4912296959]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP56538473399353458415372537 : Nat.Prime 56538473399353458415372537 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 11, 241, 2221, 133368508751468953]
  · decide
  · simp [certP2, certP3, certP11, certP241, certP2221, certP133368508751468953]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1666 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1666*q^2) := by
  apply repeatCertificate 1666 2 833 241127 672 2000033 3 [(2,4), (13,1), (157,1), (56538473399353458415372537,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP157, certP56538473399353458415372537]
  · decide +kernel
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP8081 : Nat.Prime 8081 := by norm_num
private theorem certP208739 : Nat.Prime 208739 := by norm_num
private theorem certP121451029849 : Nat.Prime 121451029849 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 8081, 208739]
  · decide
  · simp [certP2, certP3, certP8081, certP208739]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15059927701277 : Nat.Prime 15059927701277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 31, 121451029849]
  · decide
  · simp [certP2, certP31, certP121451029849]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP8837 : Nat.Prime 8837 := by norm_num
private theorem certP115211 : Nat.Prime 115211 := by norm_num
private theorem certP49771153 : Nat.Prime 49771153 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 3, 115211]
  · decide
  · simp [certP2, certP3, certP115211]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP283695572101 : Nat.Prime 283695572101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 19, 49771153]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP49771153]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37154003361129878341 : Nat.Prime 37154003361129878341 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 13, 19, 8837, 283695572101]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP19, certP8837, certP283695572101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1667 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1667*q^2) := by
  apply repeatCertificate 1667 1 1667 482254 1666 1667 1 [(2,4), (73,1), (15059927701277,1), (37154003361129878341,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP15059927701277, certP37154003361129878341]
  · decide +kernel
private theorem certP10729 : Nat.Prime 10729 := by norm_num
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP516589 : Nat.Prime 516589 := by norm_num
private theorem certP13799 : Nat.Prime 13799 := by norm_num
private theorem certP83357 : Nat.Prime 83357 := by norm_num
private theorem certP186339405367 : Nat.Prime 186339405367 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 3, 3, 3, 13799, 83357]
  · decide
  · simp [certP2, certP3, certP13799, certP83357]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15190171284080724250640257 : Nat.Prime 15190171284080724250640257 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 2, 3, 3, 13, 41, 257, 516589, 186339405367]
  · decide
  · simp [certP2, certP3, certP13, certP41, certP257, certP516589, certP186339405367]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1668 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1668*q^2) := by
  apply repeatCertificate 1668 2 834 241127 552 17293824 9 [(10729,1), (15190171284080724250640257,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP10729, certP15190171284080724250640257]
  · decide +kernel
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP303341 : Nat.Prime 303341 := by norm_num
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP15737 : Nat.Prime 15737 := by norm_num
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP251 : Nat.Prime 251 := by norm_num
private theorem certP389 : Nat.Prime 389 := by norm_num
private theorem certP491 : Nat.Prime 491 := by norm_num
private theorem certP3259970933 : Nat.Prime 3259970933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 251, 389, 491]
  · decide
  · simp [certP2, certP17, certP251, certP389, certP491]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1532238498044929 : Nat.Prime 1532238498044929 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 17, 3259970933]
  · decide
  · simp [certP2, certP3, certP17, certP3259970933]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29707015484279114733137 : Nat.Prime 29707015484279114733137 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 11, 15737, 1532238498044929]
  · decide
  · simp [certP2, certP7, certP11, certP15737, certP1532238498044929]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1669 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1669*q^2) := by
  apply repeatCertificate 1669 1 1669 482254 1668 1669 1 [(2,4), (5,1), (61,1), (109,1), (137,1), (303341,1), (29707015484279114733137,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP61, certP109, certP137, certP303341, certP29707015484279114733137]
  · decide +kernel
private theorem certP5501 : Nat.Prime 5501 := by norm_num
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP263 : Nat.Prime 263 := by norm_num
private theorem certP3230167 : Nat.Prime 3230167 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 23, 89, 263]
  · decide
  · simp [certP2, certP3, certP23, certP89, certP263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12920669 : Nat.Prime 12920669 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3230167]
  · decide
  · simp [certP2, certP3230167]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP617 : Nat.Prime 617 := by norm_num
private theorem certP2281 : Nat.Prime 2281 := by norm_num
private theorem certP449 : Nat.Prime 449 := by norm_num
private theorem certP300920699 : Nat.Prime 300920699 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 149, 173, 449]
  · decide
  · simp [certP2, certP13, certP149, certP173, certP449]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP93856341866119041169 : Nat.Prime 93856341866119041169 := by
  apply prime_of_lucas_residues _ 43 [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 19, 617, 2281, 300920699]
  · decide
  · simp [certP2, certP3, certP19, certP617, certP2281, certP300920699]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1670 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1670*q^2) := by
  apply repeatCertificate 1670 2 835 241127 664 835 1 [(2,4), (41,1), (5501,1), (12920669,1), (93856341866119041169,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP5501, certP12920669, certP93856341866119041169]
  · decide +kernel
private theorem certP337 : Nat.Prime 337 := by norm_num
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP433 : Nat.Prime 433 := by norm_num
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP3313949 : Nat.Prime 3313949 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 11, 41, 167]
  · decide
  · simp [certP2, certP11, certP41, certP167]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP682807549864949 : Nat.Prime 682807549864949 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 337, 353, 433, 3313949]
  · decide
  · simp [certP2, certP337, certP353, certP433, certP3313949]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP223 : Nat.Prime 223 := by norm_num
private theorem certP3209 : Nat.Prime 3209 := by norm_num
private theorem certP5724857 : Nat.Prime 5724857 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 223, 3209]
  · decide
  · simp [certP2, certP223, certP3209]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1399 : Nat.Prime 1399 := by norm_num
private theorem certP431 : Nat.Prime 431 := by norm_num
private theorem certP3463 : Nat.Prime 3463 := by norm_num
private theorem certP2985107 : Nat.Prime 2985107 := by
  apply prime_of_lucas_residues _ 2 [2, 431, 3463]
  · decide
  · simp [certP2, certP431, certP3463]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8352329387 : Nat.Prime 8352329387 := by
  apply prime_of_lucas_residues _ 2 [2, 1399, 2985107]
  · decide
  · simp [certP2, certP1399, certP2985107]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18552565846699391693 : Nat.Prime 18552565846699391693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 97, 5724857, 8352329387]
  · decide
  · simp [certP2, certP97, certP5724857, certP8352329387]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1671 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1671*q^2) := by
  apply repeatCertificate 1671 1 1671 482254 1112 1671 1 [(2,4), (682807549864949,1), (18552565846699391693,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP682807549864949, certP18552565846699391693]
  · decide +kernel
private theorem certP953 : Nat.Prime 953 := by norm_num
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP1153 : Nat.Prime 1153 := by norm_num
private theorem certP3833 : Nat.Prime 3833 := by norm_num
private theorem certP421 : Nat.Prime 421 := by norm_num
private theorem certP1619 : Nat.Prime 1619 := by norm_num
private theorem certP2819 : Nat.Prime 2819 := by norm_num
private theorem certP15548191985453 : Nat.Prime 15548191985453 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 17, 17, 421, 1619, 2819]
  · decide
  · simp [certP2, certP7, certP17, certP421, certP1619, certP2819]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8170147096956082944703301 : Nat.Prime 8170147096956082944703301 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 29, 41, 1153, 3833, 15548191985453]
  · decide
  · simp [certP2, certP5, certP29, certP41, certP1153, certP3833, certP15548191985453]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1672 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1672*q^2) := by
  apply repeatCertificate 1672 2 836 241127 720 3424256 7 [(157,1), (953,1), (8170147096956082944703301,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP157, certP953, certP8170147096956082944703301]
  · decide +kernel
private theorem certP313 : Nat.Prime 313 := by norm_num
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP4021 : Nat.Prime 4021 := by norm_num
private theorem certP101119 : Nat.Prime 101119 := by norm_num
private theorem certP1291 : Nat.Prime 1291 := by norm_num
private theorem certP34883 : Nat.Prime 34883 := by norm_num
private theorem certP540407437 : Nat.Prime 540407437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1291, 34883]
  · decide
  · simp [certP2, certP3, certP1291, certP34883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18373852859 : Nat.Prime 18373852859 := by
  apply prime_of_lucas_residues _ 2 [2, 17, 540407437]
  · decide
  · simp [certP2, certP17, certP540407437]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP34726581903511 : Nat.Prime 34726581903511 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 3, 5, 7, 18373852859]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP18373852859]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10348521407246279 : Nat.Prime 10348521407246279 := by
  apply prime_of_lucas_residues _ 11 [2, 149, 34726581903511]
  · decide
  · simp [certP2, certP149, certP34726581903511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33829937101399980568554336841 : Nat.Prime 33829937101399980568554336841 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 67, 4021, 101119, 10348521407246279]
  · decide
  · simp [certP2, certP3, certP5, certP67, certP4021, certP101119, certP10348521407246279]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1673 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1673*q^2) := by
  apply repeatCertificate 1673 1 1673 482254 1428 4016873 5 [(2,4), (313,1), (33829937101399980568554336841,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP313, certP33829937101399980568554336841]
  · decide +kernel
private theorem certP577 : Nat.Prime 577 := by norm_num
private theorem certP10909 : Nat.Prime 10909 := by norm_num
private theorem certP118249 : Nat.Prime 118249 := by norm_num
private theorem certP592357 : Nat.Prime 592357 := by norm_num
private theorem certP2657 : Nat.Prime 2657 := by norm_num
private theorem certP1211593 : Nat.Prime 1211593 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 19, 2657]
  · decide
  · simp [certP2, certP3, certP19, certP2657]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP525353175321133 : Nat.Prime 525353175321133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 61, 592357, 1211593]
  · decide
  · simp [certP2, certP3, certP61, certP592357, certP1211593]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1674 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1674*q^2) := by
  apply repeatCertificate 1674 2 837 241127 540 444816117 5 [(2,4), (577,1), (10909,1), (118249,1), (525353175321133,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP577, certP10909, certP118249, certP525353175321133]
  · decide +kernel
private theorem certP281 : Nat.Prime 281 := by norm_num
private theorem certP47363 : Nat.Prime 47363 := by norm_num
private theorem certP212944049 : Nat.Prime 212944049 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 281, 47363]
  · decide
  · simp [certP2, certP281, certP47363]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1301 : Nat.Prime 1301 := by norm_num
private theorem certP41113 : Nat.Prime 41113 := by norm_num
private theorem certP5134849249 : Nat.Prime 5134849249 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 1301, 41113]
  · decide
  · simp [certP2, certP3, certP1301, certP41113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1321 : Nat.Prime 1321 := by norm_num
private theorem certP36779 : Nat.Prime 36779 := by norm_num
private theorem certP61568047 : Nat.Prime 61568047 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 31, 36779]
  · decide
  · simp [certP2, certP3, certP31, certP36779]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2277278922437 : Nat.Prime 2277278922437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 1321, 61568047]
  · decide
  · simp [certP2, certP7, certP1321, certP61568047]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1675 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1675*q^2) := by
  apply repeatCertificate 1675 1 1675 482254 1320 1046875 3 [(2,4), (13,1), (212944049,1), (5134849249,1), (2277278922437,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP212944049, certP5134849249, certP2277278922437]
  · decide +kernel
private theorem certP4861 : Nat.Prime 4861 := by norm_num
private theorem certP45289 : Nat.Prime 45289 := by norm_num
private theorem certP811 : Nat.Prime 811 := by norm_num
private theorem certP9733 : Nat.Prime 9733 := by norm_num
private theorem certP733 : Nat.Prime 733 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP4416703 : Nat.Prime 4416703 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 17, 19, 43, 53]
  · decide
  · simp [certP2, certP3, certP17, certP19, certP43, certP53]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP706672481 : Nat.Prime 706672481 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 2, 5, 4416703]
  · decide
  · simp [certP2, certP5, certP4416703]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3107945571439 : Nat.Prime 3107945571439 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 733, 706672481]
  · decide
  · simp [certP2, certP3, certP733, certP706672481]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP93238367143171 : Nat.Prime 93238367143171 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 3107945571439]
  · decide
  · simp [certP2, certP3, certP5, certP3107945571439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2943894404900143964693 : Nat.Prime 2943894404900143964693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 811, 9733, 93238367143171]
  · decide
  · simp [certP2, certP811, certP9733, certP93238367143171]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1676 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1676*q^2) := by
  apply repeatCertificate 1676 2 838 241127 836 1716224 12 [(5,1), (4861,1), (45289,1), (2943894404900143964693,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP4861, certP45289, certP2943894404900143964693]
  · decide +kernel
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP9857 : Nat.Prime 9857 := by norm_num
private theorem certP33589 : Nat.Prime 33589 := by norm_num
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP1949 : Nat.Prime 1949 := by norm_num
private theorem certP65065417 : Nat.Prime 65065417 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 13, 107, 1949]
  · decide
  · simp [certP2, certP3, certP13, certP107, certP1949]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP260261669 : Nat.Prime 260261669 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 65065417]
  · decide
  · simp [certP2, certP65065417]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP373 : Nat.Prime 373 := by norm_num
private theorem certP761 : Nat.Prime 761 := by norm_num
private theorem certP6777467 : Nat.Prime 6777467 := by
  apply prime_of_lucas_residues _ 2 [2, 61, 73, 761]
  · decide
  · simp [certP2, certP61, certP73, certP761]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6148084304513 : Nat.Prime 6148084304513 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 19, 373, 6777467]
  · decide
  · simp [certP2, certP19, certP373, certP6777467]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1677 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1677*q^2) := by
  apply repeatCertificate 1677 1 1677 482254 1008 135837 5 [(2,4), (233,1), (9857,1), (33589,1), (260261669,1), (6148084304513,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP233, certP9857, certP33589, certP260261669, certP6148084304513]
  · decide +kernel
private theorem certP12889 : Nat.Prime 12889 := by norm_num
private theorem certP125101 : Nat.Prime 125101 := by norm_num
private theorem certP701 : Nat.Prime 701 := by norm_num
private theorem certP3257 : Nat.Prime 3257 := by norm_num
private theorem certP5927 : Nat.Prime 5927 := by norm_num
private theorem certP3710303 : Nat.Prime 3710303 := by
  apply prime_of_lucas_residues _ 5 [2, 313, 5927]
  · decide
  · simp [certP2, certP313, certP5927]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP44523637 : Nat.Prime 44523637 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3710303]
  · decide
  · simp [certP2, certP3, certP3710303]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9617105593 : Nat.Prime 9617105593 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 44523637]
  · decide
  · simp [certP2, certP3, certP44523637]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7904650303582956361 : Nat.Prime 7904650303582956361 := by
  apply prime_of_lucas_residues _ 23 [2, 2, 2, 3, 3, 5, 701, 3257, 9617105593]
  · decide
  · simp [certP2, certP3, certP5, certP701, certP3257, certP9617105593]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1678 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1678*q^2) := by
  apply repeatCertificate 1678 2 839 241127 838 839 1 [(2,4), (73,1), (449,1), (12889,1), (125101,1), (7904650303582956361,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP449, certP12889, certP125101, certP7904650303582956361]
  · decide +kernel
private theorem certP211 : Nat.Prime 211 := by norm_num
private theorem certP18097 : Nat.Prime 18097 := by norm_num
private theorem certP152738681 : Nat.Prime 152738681 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 211, 18097]
  · decide
  · simp [certP2, certP5, certP211, certP18097]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP521 : Nat.Prime 521 := by norm_num
private theorem certP59417 : Nat.Prime 59417 := by norm_num
private theorem certP2043112963 : Nat.Prime 2043112963 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 11, 521, 59417]
  · decide
  · simp [certP2, certP3, certP11, certP521, certP59417]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8172451853 : Nat.Prime 8172451853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2043112963]
  · decide
  · simp [certP2, certP2043112963]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP49929980662529035721 : Nat.Prime 49929980662529035721 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 152738681, 8172451853]
  · decide
  · simp [certP2, certP5, certP152738681, certP8172451853]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29059248745591898789623 : Nat.Prime 29059248745591898789623 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 97, 49929980662529035721]
  · decide
  · simp [certP2, certP3, certP97, certP49929980662529035721]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1222648711866607050920186573821 : Nat.Prime 1222648711866607050920186573821 := by
  apply prime_of_lucas_residues _ 18 [2, 2, 3, 5, 7, 7, 11, 1301, 29059248745591898789623]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP11, certP1301, certP29059248745591898789623]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1679 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1679*q^2) := by
  apply repeatCertificate 1679 1 1679 482254 1584 1679 1 [(2,4), (5,1), (17,1), (337,1), (1222648711866607050920186573821,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP17, certP337, certP1222648711866607050920186573821]
  · decide +kernel
private theorem certP1913 : Nat.Prime 1913 := by norm_num
private theorem certP150659 : Nat.Prime 150659 := by norm_num
private theorem certP108474481 : Nat.Prime 108474481 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 3, 3, 5, 150659]
  · decide
  · simp [certP2, certP3, certP5, certP150659]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP89087 : Nat.Prime 89087 := by norm_num
private theorem certP239 : Nat.Prime 239 := by norm_num
private theorem certP109169 : Nat.Prime 109169 := by norm_num
private theorem certP3130966921 : Nat.Prime 3130966921 := by
  apply prime_of_lucas_residues _ 28 [2, 2, 2, 3, 5, 239, 109169]
  · decide
  · simp [certP2, certP3, certP5, certP239, certP109169]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2231427600729017 : Nat.Prime 2231427600729017 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 89087, 3130966921]
  · decide
  · simp [certP2, certP89087, certP3130966921]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1680 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1680*q^2) := by
  apply repeatCertificate 1680 2 840 241127 384 4459069440 7 [(1913,1), (108474481,1), (2231427600729017,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP1913, certP108474481, certP2231427600729017]
  · decide +kernel
private theorem certP179 : Nat.Prime 179 := by norm_num
private theorem certP2699 : Nat.Prime 2699 := by norm_num
private theorem certP4049 : Nat.Prime 4049 := by norm_num
private theorem certP62687 : Nat.Prime 62687 := by norm_num
private theorem certP2538196631 : Nat.Prime 2538196631 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 4049, 62687]
  · decide
  · simp [certP2, certP5, certP4049, certP62687]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4159 : Nat.Prime 4159 := by norm_num
private theorem certP11731 : Nat.Prime 11731 := by norm_num
private theorem certP585470749 : Nat.Prime 585470749 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 4159, 11731]
  · decide
  · simp [certP2, certP3, certP4159, certP11731]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13841826789631104155177092721 : Nat.Prime 13841826789631104155177092721 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 179, 241, 2699, 2538196631, 585470749]
  · decide
  · simp [certP2, certP5, certP179, certP241, certP2699, certP2538196631, certP585470749]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1681 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1681*q^2) := by
  apply repeatCertificate 1681 1 1681 482254 1640 4750104241 3 [(2,4), (13841826789631104155177092721,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13841826789631104155177092721]
  · decide +kernel
private theorem certP7621 : Nat.Prime 7621 := by norm_num
private theorem certP11489 : Nat.Prime 11489 := by norm_num
private theorem certP644549 : Nat.Prime 644549 := by norm_num
private theorem certP29389 : Nat.Prime 29389 := by norm_num
private theorem certP119554453 : Nat.Prime 119554453 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 113, 29389]
  · decide
  · simp [certP2, certP3, certP113, certP29389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP717326719 : Nat.Prime 717326719 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 119554453]
  · decide
  · simp [certP2, certP3, certP119554453]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP760366322141 : Nat.Prime 760366322141 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 53, 717326719]
  · decide
  · simp [certP2, certP5, certP53, certP717326719]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1682 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1682*q^2) := by
  apply repeatCertificate 1682 2 841 241127 812 594823321 3 [(2,4), (13,1), (7621,1), (11489,1), (644549,1), (760366322141,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP7621, certP11489, certP644549, certP760366322141]
  · decide +kernel
private theorem certP313037 : Nat.Prime 313037 := by norm_num
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP8219 : Nat.Prime 8219 := by norm_num
private theorem certP11783 : Nat.Prime 11783 := by norm_num
private theorem certP11903 : Nat.Prime 11903 := by norm_num
private theorem certP808217 : Nat.Prime 808217 := by norm_num
private theorem certP16164341 : Nat.Prime 16164341 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 808217]
  · decide
  · simp [certP2, certP5, certP808217]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2715609289 : Nat.Prime 2715609289 := by
  apply prime_of_lucas_residues _ 22 [2, 2, 2, 3, 7, 16164341]
  · decide
  · simp [certP2, certP3, certP7, certP16164341]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6260781870211192382519 : Nat.Prime 6260781870211192382519 := by
  apply prime_of_lucas_residues _ 13 [2, 8219, 11783, 11903, 2715609289]
  · decide
  · simp [certP2, certP8219, certP11783, certP11903, certP2715609289]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP354285124471510954541985173 : Nat.Prime 354285124471510954541985173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 43, 47, 6260781870211192382519]
  · decide
  · simp [certP2, certP7, certP43, certP47, certP6260781870211192382519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1683 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1683*q^2) := by
  apply repeatCertificate 1683 1 1683 482254 960 136323 3 [(2,4), (313037,1), (354285124471510954541985173,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP313037, certP354285124471510954541985173]
  · decide +kernel
private theorem certP4783 : Nat.Prime 4783 := by norm_num
private theorem certP5861 : Nat.Prime 5861 := by norm_num
private theorem certP313249 : Nat.Prime 313249 := by norm_num
private theorem certP175627205531741 : Nat.Prime 175627205531741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 4783, 5861, 313249]
  · decide
  · simp [certP2, certP5, certP4783, certP5861, certP313249]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2203 : Nat.Prime 2203 := by norm_num
private theorem certP189997 : Nat.Prime 189997 := by norm_num
private theorem certP46904559391 : Nat.Prime 46904559391 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5, 13, 211, 189997]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP211, certP189997]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11573043365897777 : Nat.Prime 11573043365897777 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 2203, 46904559391]
  · decide
  · simp [certP2, certP7, certP2203, certP46904559391]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1684 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1684*q^2) := by
  apply repeatCertificate 1684 2 842 241127 840 215552 9 [(13,1), (175627205531741,1), (11573043365897777,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP175627205531741, certP11573043365897777]
  · decide +kernel
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP1553 : Nat.Prime 1553 := by norm_num
private theorem certP16879 : Nat.Prime 16879 := by norm_num
private theorem certP137732641 : Nat.Prime 137732641 := by
  apply prime_of_lucas_residues _ 29 [2, 2, 2, 2, 2, 3, 5, 17, 16879]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP16879]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP409 : Nat.Prime 409 := by norm_num
private theorem certP499 : Nat.Prime 499 := by norm_num
private theorem certP25219 : Nat.Prime 25219 := by norm_num
private theorem certP14072203 : Nat.Prime 14072203 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 31, 25219]
  · decide
  · simp [certP2, certP3, certP31, certP25219]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1576086737 : Nat.Prime 1576086737 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 14072203]
  · decide
  · simp [certP2, certP7, certP14072203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP40529804898374443 : Nat.Prime 40529804898374443 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 7, 409, 499, 1576086737]
  · decide
  · simp [certP2, certP3, certP7, certP409, certP499, certP1576086737]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP437884012122037482173 : Nat.Prime 437884012122037482173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 37, 73, 40529804898374443]
  · decide
  · simp [certP2, certP37, certP73, certP40529804898374443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1685 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1685*q^2) := by
  apply repeatCertificate 1685 1 1685 482254 1344 1685 1 [(2,4), (229,1), (1553,1), (137732641,1), (437884012122037482173,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP229, certP1553, certP137732641, certP437884012122037482173]
  · decide +kernel
private theorem certP37501 : Nat.Prime 37501 := by norm_num
private theorem certP613 : Nat.Prime 613 := by norm_num
private theorem certP10559539 : Nat.Prime 10559539 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 11, 29, 613]
  · decide
  · simp [certP2, certP3, certP11, certP29, certP613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP633572341 : Nat.Prime 633572341 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 10559539]
  · decide
  · simp [certP2, certP3, certP5, certP10559539]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23269 : Nat.Prime 23269 := by norm_num
private theorem certP62131 : Nat.Prime 62131 := by norm_num
private theorem certP43967776246217839 : Nat.Prime 43967776246217839 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 7, 7, 29, 29, 41, 23269, 62131]
  · decide
  · simp [certP2, certP3, certP7, certP29, certP41, certP23269, certP62131]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP175871104984871357 : Nat.Prime 175871104984871357 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 43967776246217839]
  · decide
  · simp [certP2, certP43967776246217839]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1686 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1686*q^2) := by
  apply repeatCertificate 1686 2 843 241127 560 843 1 [(2,4), (53,1), (37501,1), (633572341,1), (175871104984871357,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP37501, certP633572341, certP175871104984871357]
  · decide +kernel
private theorem certP601 : Nat.Prime 601 := by norm_num
private theorem certP2477 : Nat.Prime 2477 := by norm_num
private theorem certP853 : Nat.Prime 853 := by norm_num
private theorem certP2273 : Nat.Prime 2273 := by norm_num
private theorem certP2749 : Nat.Prime 2749 := by norm_num
private theorem certP194707 : Nat.Prime 194707 := by norm_num
private theorem certP11682421 : Nat.Prime 11682421 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 194707]
  · decide
  · simp [certP2, certP3, certP5, certP194707]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19709281509160591 : Nat.Prime 19709281509160591 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 3, 5, 2273, 2749, 11682421]
  · decide
  · simp [certP2, certP3, certP5, certP2273, certP2749, certP11682421]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5615213720522870697083 : Nat.Prime 5615213720522870697083 := by
  apply prime_of_lucas_residues _ 5 [2, 167, 853, 19709281509160591]
  · decide
  · simp [certP2, certP167, certP853, certP19709281509160591]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP62756886348437000033635754593 : Nat.Prime 62756886348437000033635754593 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 2, 3, 47, 2477, 5615213720522870697083]
  · decide
  · simp [certP2, certP3, certP47, certP2477, certP5615213720522870697083]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1687 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1687*q^2) := by
  apply repeatCertificate 1687 1 1687 482254 1440 1687 1 [(2,4), (17,1), (41,1), (601,1), (62756886348437000033635754593,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP41, certP601, certP62756886348437000033635754593]
  · decide +kernel
private theorem certP337661 : Nat.Prime 337661 := by norm_num
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP359 : Nat.Prime 359 := by norm_num
private theorem certP643 : Nat.Prime 643 := by norm_num
private theorem certP114956827 : Nat.Prime 114956827 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 83, 359, 643]
  · decide
  · simp [certP2, certP3, certP83, certP359, certP643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4987 : Nat.Prime 4987 := by norm_num
private theorem certP9425431 : Nat.Prime 9425431 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 3, 5, 7, 4987]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP4987]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1228378720507 : Nat.Prime 1228378720507 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 29, 107, 9425431]
  · decide
  · simp [certP2, certP3, certP7, certP29, certP107, certP9425431]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP42363156019141365386701 : Nat.Prime 42363156019141365386701 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 114956827, 1228378720507]
  · decide
  · simp [certP2, certP3, certP5, certP114956827, certP1228378720507]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1688 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1688*q^2) := by
  apply repeatCertificate 1688 2 844 241127 840 13828096 8 [(29,1), (337661,1), (42363156019141365386701,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP29, certP337661, certP42363156019141365386701]
  · decide +kernel
private theorem certP1721 : Nat.Prime 1721 := by norm_num
private theorem certP3169 : Nat.Prime 3169 := by norm_num
private theorem certP5003 : Nat.Prime 5003 := by norm_num
private theorem certP951270421 : Nat.Prime 951270421 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 5, 3169, 5003]
  · decide
  · simp [certP2, certP3, certP5, certP3169, certP5003]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3889 : Nat.Prime 3889 := by norm_num
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP379 : Nat.Prime 379 := by norm_num
private theorem certP211263697 : Nat.Prime 211263697 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 3, 7, 7, 79, 379]
  · decide
  · simp [certP2, certP3, certP7, certP79, certP379]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP69014779481173 : Nat.Prime 69014779481173 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 7, 3889, 211263697]
  · decide
  · simp [certP2, certP3, certP7, certP3889, certP211263697]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1689 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1689*q^2) := by
  apply repeatCertificate 1689 1 1689 482254 1124 1689 1 [(2,4), (5,1), (29,1), (53,1), (97,1), (157,1), (1721,1), (951270421,1), (69014779481173,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP29, certP53, certP97, certP157, certP1721, certP951270421, certP69014779481173]
  · decide +kernel
private theorem certP5741 : Nat.Prime 5741 := by norm_num
private theorem certP2083 : Nat.Prime 2083 := by norm_num
private theorem certP7757093 : Nat.Prime 7757093 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 7, 19, 2083]
  · decide
  · simp [certP2, certP7, certP19, certP2083]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP787 : Nat.Prime 787 := by norm_num
private theorem certP1831 : Nat.Prime 1831 := by norm_num
private theorem certP3079 : Nat.Prime 3079 := by norm_num
private theorem certP22550597 : Nat.Prime 22550597 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1831, 3079]
  · decide
  · simp [certP2, certP1831, certP3079]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP315708359 : Nat.Prime 315708359 := by
  apply prime_of_lucas_residues _ 7 [2, 7, 22550597]
  · decide
  · simp [certP2, certP7, certP22550597]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP480029508525757 : Nat.Prime 480029508525757 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 23, 787, 315708359]
  · decide
  · simp [certP2, certP3, certP7, certP23, certP787, certP315708359]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1690 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1690*q^2) := by
  apply repeatCertificate 1690 2 845 241127 624 24134045 3 [(2,4), (421,1), (5741,1), (7757093,1), (480029508525757,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP421, certP5741, certP7757093, certP480029508525757]
  · decide +kernel
private theorem certP29537 : Nat.Prime 29537 := by norm_num
private theorem certP2963 : Nat.Prime 2963 := by norm_num
private theorem certP33941 : Nat.Prime 33941 := by norm_num
private theorem certP3620418589 : Nat.Prime 3620418589 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 2963, 33941]
  · decide
  · simp [certP2, certP3, certP2963, certP33941]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP311 : Nat.Prime 311 := by norm_num
private theorem certP7229 : Nat.Prime 7229 := by norm_num
private theorem certP8992877 : Nat.Prime 8992877 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 311, 7229]
  · decide
  · simp [certP2, certP311, certP7229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13291 : Nat.Prime 13291 := by norm_num
private theorem certP12174557 : Nat.Prime 12174557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 229, 13291]
  · decide
  · simp [certP2, certP229, certP13291]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13138115235658681 : Nat.Prime 13138115235658681 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 5, 8992877, 12174557]
  · decide
  · simp [certP2, certP3, certP5, certP8992877, certP12174557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1691 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1691*q^2) := by
  apply repeatCertificate 1691 1 1691 482254 1584 1691 1 [(2,4), (5,1), (29,1), (173,1), (29537,1), (3620418589,1), (13138115235658681,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP29, certP173, certP29537, certP3620418589, certP13138115235658681]
  · decide +kernel
private theorem certP56897 : Nat.Prime 56897 := by norm_num
private theorem certP912193 : Nat.Prime 912193 := by norm_num
private theorem certP2027 : Nat.Prime 2027 := by norm_num
private theorem certP12517 : Nat.Prime 12517 := by norm_num
private theorem certP34961 : Nat.Prime 34961 := by norm_num
private theorem certP2726959 : Nat.Prime 2726959 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 13, 34961]
  · decide
  · simp [certP2, certP3, certP13, certP34961]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP79704912317968513 : Nat.Prime 79704912317968513 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 2027, 12517, 2726959]
  · decide
  · simp [certP2, certP3, certP2027, certP12517, certP2726959]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1692 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1692*q^2) := by
  apply repeatCertificate 1692 2 846 241127 552 17542656 9 [(41,1), (56897,1), (912193,1), (79704912317968513,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP41, certP56897, certP912193, certP79704912317968513]
  · decide +kernel
private theorem certP234271 : Nat.Prime 234271 := by norm_num
private theorem certP21601 : Nat.Prime 21601 := by norm_num
private theorem certP6091483 : Nat.Prime 6091483 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 47, 21601]
  · decide
  · simp [certP2, certP3, certP47, certP21601]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP619 : Nat.Prime 619 := by norm_num
private theorem certP465523 : Nat.Prime 465523 := by norm_num
private theorem certP385843 : Nat.Prime 385843 := by norm_num
private theorem certP2446048694326403 : Nat.Prime 2446048694326403 := by
  apply prime_of_lucas_residues _ 5 [2, 11, 619, 465523, 385843]
  · decide
  · simp [certP2, certP11, certP619, certP465523, certP385843]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP153588727705655600924285142677 : Nat.Prime 153588727705655600924285142677 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 234271, 6091483, 2446048694326403]
  · decide
  · simp [certP2, certP11, certP234271, certP6091483, certP2446048694326403]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1228709821645244807394281141417 : Nat.Prime 1228709821645244807394281141417 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 153588727705655600924285142677]
  · decide
  · simp [certP2, certP153588727705655600924285142677]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1693 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1693*q^2) := by
  apply repeatCertificate 1693 1 1693 482254 1692 1693 1 [(2,4), (113,1), (313,1), (1228709821645244807394281141417,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP313, certP1228709821645244807394281141417]
  · decide +kernel
private theorem certP21589 : Nat.Prime 21589 := by norm_num
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP150329 : Nat.Prime 150329 := by norm_num
private theorem certP1202633 : Nat.Prime 1202633 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 150329]
  · decide
  · simp [certP2, certP150329]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP283821389 : Nat.Prime 283821389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 59, 1202633]
  · decide
  · simp [certP2, certP59, certP1202633]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP2917 : Nat.Prime 2917 := by norm_num
private theorem certP75619 : Nat.Prime 75619 := by norm_num
private theorem certP51293818072421 : Nat.Prime 51293818072421 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 5, 7, 11, 151, 2917, 75619]
  · decide
  · simp [certP2, certP5, certP7, certP11, certP151, certP2917, certP75619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1694 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1694*q^2) := by
  apply repeatCertificate 1694 2 847 241127 660 12400927 3 [(2,4), (61,1), (21589,1), (283821389,1), (51293818072421,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP21589, certP283821389, certP51293818072421]
  · decide +kernel
private theorem certP6337 : Nat.Prime 6337 := by norm_num
private theorem certP571 : Nat.Prime 571 := by norm_num
private theorem certP1259 : Nat.Prime 1259 := by norm_num
private theorem certP5751113 : Nat.Prime 5751113 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 571, 1259]
  · decide
  · simp [certP2, certP571, certP1259]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1031 : Nat.Prime 1031 := by norm_num
private theorem certP1289 : Nat.Prime 1289 := by norm_num
private theorem certP371699 : Nat.Prime 371699 := by norm_num
private theorem certP11724936751109977 : Nat.Prime 11724936751109977 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 23, 43, 1031, 1289, 371699]
  · decide
  · simp [certP2, certP3, certP23, certP43, certP1031, certP1289, certP371699]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1695 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1695*q^2) := by
  apply repeatCertificate 1695 1 1695 482254 896 1695 1 [(2,4), (53,1), (109,1), (3169,1), (6337,1), (5751113,1), (11724936751109977,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP109, certP3169, certP6337, certP5751113, certP11724936751109977]
  · decide +kernel
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP719 : Nat.Prime 719 := by norm_num
private theorem certP727 : Nat.Prime 727 := by norm_num
private theorem certP6272557 : Nat.Prime 6272557 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 719, 727]
  · decide
  · simp [certP2, certP3, certP719, certP727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12959 : Nat.Prime 12959 := by norm_num
private theorem certP15032441 : Nat.Prime 15032441 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 29, 12959]
  · decide
  · simp [certP2, certP5, certP29, certP12959]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP863 : Nat.Prime 863 := by norm_num
private theorem certP1193 : Nat.Prime 1193 := by norm_num
private theorem certP4093 : Nat.Prime 4093 := by norm_num
private theorem certP674237597921 : Nat.Prime 674237597921 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 863, 1193, 4093]
  · decide
  · simp [certP2, certP5, certP863, certP1193, certP4093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1696 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1696*q^2) := by
  apply repeatCertificate 1696 2 848 241127 832 889192448 6 [(101,1), (6272557,1), (15032441,1), (674237597921,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP101, certP6272557, certP15032441, certP674237597921]
  · decide +kernel
private theorem certP865121 : Nat.Prime 865121 := by norm_num
private theorem certP31289696329 : Nat.Prime 31289696329 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 11, 137, 865121]
  · decide
  · simp [certP2, certP3, certP11, certP137, certP865121]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1354843851045701 : Nat.Prime 1354843851045701 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 433, 31289696329]
  · decide
  · simp [certP2, certP5, certP433, certP31289696329]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP631 : Nat.Prime 631 := by norm_num
private theorem certP4051 : Nat.Prime 4051 := by norm_num
private theorem certP878707668199 : Nat.Prime 878707668199 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 23, 47, 53, 631, 4051]
  · decide
  · simp [certP2, certP3, certP23, certP47, certP53, certP631, certP4051]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP32380816926967249501 : Nat.Prime 32380816926967249501 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 5, 5, 19, 431, 878707668199]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP431, certP878707668199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1697 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1697*q^2) := by
  apply repeatCertificate 1697 1 1697 482254 1696 1697 1 [(2,4), (1354843851045701,1), (32380816926967249501,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1354843851045701, certP32380816926967249501]
  · decide +kernel
private theorem certP7297 : Nat.Prime 7297 := by norm_num
private theorem certP482873 : Nat.Prime 482873 := by norm_num
private theorem certP353463037 : Nat.Prime 353463037 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 61, 482873]
  · decide
  · simp [certP2, certP3, certP61, certP482873]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP423791 : Nat.Prime 423791 := by norm_num
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP1455571001 : Nat.Prime 1455571001 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 5, 13, 19, 71, 83]
  · decide
  · simp [certP2, certP5, certP13, certP19, certP71, certP83]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37844846027 : Nat.Prime 37844846027 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 1455571001]
  · decide
  · simp [certP2, certP13, certP1455571001]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP64153220570513429 : Nat.Prime 64153220570513429 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 423791, 37844846027]
  · decide
  · simp [certP2, certP423791, certP37844846027]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1698 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1698*q^2) := by
  apply repeatCertificate 1698 2 849 241127 564 68769 5 [(2,4), (17,1), (7297,1), (353463037,1), (64153220570513429,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP7297, certP353463037, certP64153220570513429]
  · decide +kernel
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP5010517 : Nat.Prime 5010517 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 7, 59, 337]
  · decide
  · simp [certP2, certP3, certP7, certP59, certP337]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15272055817 : Nat.Prime 15272055817 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 127, 5010517]
  · decide
  · simp [certP2, certP3, certP127, certP5010517]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4657 : Nat.Prime 4657 := by norm_num
private theorem certP58937 : Nat.Prime 58937 := by norm_num
private theorem certP673 : Nat.Prime 673 := by norm_num
private theorem certP757 : Nat.Prime 757 := by norm_num
private theorem certP1117 : Nat.Prime 1117 := by norm_num
private theorem certP12157 : Nat.Prime 12157 := by norm_num
private theorem certP27672635640437 : Nat.Prime 27672635640437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 673, 757, 1117, 12157]
  · decide
  · simp [certP2, certP673, certP757, certP1117, certP12157]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP577242608801495806414109 : Nat.Prime 577242608801495806414109 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 19, 4657, 58937, 27672635640437]
  · decide
  · simp [certP2, certP19, certP4657, certP58937, certP27672635640437]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1699 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1699*q^2) := by
  apply repeatCertificate 1699 1 1699 482254 1698 1699 1 [(2,4), (5,1), (15272055817,1), (577242608801495806414109,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP15272055817, certP577242608801495806414109]
  · decide +kernel
private theorem certP199 : Nat.Prime 199 := by norm_num
private theorem certP1489 : Nat.Prime 1489 := by norm_num
private theorem certP79411349 : Nat.Prime 79411349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 67, 199, 1489]
  · decide
  · simp [certP2, certP67, certP199, certP1489]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2417 : Nat.Prime 2417 := by norm_num
private theorem certP17881 : Nat.Prime 17881 := by norm_num
private theorem certP24281 : Nat.Prime 24281 := by norm_num
private theorem certP74494109 : Nat.Prime 74494109 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 59, 24281]
  · decide
  · simp [certP2, certP13, certP59, certP24281]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1340893963 : Nat.Prime 1340893963 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 74494109]
  · decide
  · simp [certP2, certP3, certP74494109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1678356746668211 : Nat.Prime 1678356746668211 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 7, 17881, 1340893963]
  · decide
  · simp [certP2, certP5, certP7, certP17881, certP1340893963]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP340753413562553542909 : Nat.Prime 340753413562553542909 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 2417, 1678356746668211]
  · decide
  · simp [certP2, certP3, certP7, certP2417, certP1678356746668211]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1700 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1700*q^2) := by
  apply repeatCertificate 1700 2 850 241127 640 136000000 9 [(79411349,1), (340753413562553542909,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP79411349, certP340753413562553542909]
  · decide +kernel
private theorem certP6000149 : Nat.Prime 6000149 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 7, 11, 11, 11, 23]
  · decide
  · simp [certP2, certP7, certP11, certP23]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20101 : Nat.Prime 20101 := by norm_num
private theorem certP14939 : Nat.Prime 14939 := by norm_num
private theorem certP3884141 : Nat.Prime 3884141 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 13, 14939]
  · decide
  · simp [certP2, certP5, certP13, certP14939]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23304847 : Nat.Prime 23304847 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3884141]
  · decide
  · simp [certP2, certP3, certP3884141]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1873802918189 : Nat.Prime 1873802918189 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 20101, 23304847]
  · decide
  · simp [certP2, certP20101, certP23304847]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP207637509962138386053349 : Nat.Prime 207637509962138386053349 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 3, 3, 3, 3, 19, 6000149, 1873802918189]
  · decide
  · simp [certP2, certP3, certP19, certP6000149, certP1873802918189]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1701 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1701*q^2) := by
  apply repeatCertificate 1701 1 1701 482254 972 5931020266101 5 [(2,4), (13,1), (207637509962138386053349,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP207637509962138386053349]
  · decide +kernel
private theorem certP42337 : Nat.Prime 42337 := by norm_num
private theorem certP467 : Nat.Prime 467 := by norm_num
private theorem certP1009 : Nat.Prime 1009 := by norm_num
private theorem certP6359 : Nat.Prime 6359 := by norm_num
private theorem certP16481 : Nat.Prime 16481 := by norm_num
private theorem certP57427 : Nat.Prime 57427 := by norm_num
private theorem certP2732701490079928651 : Nat.Prime 2732701490079928651 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 5, 5, 1009, 6359, 16481, 57427]
  · decide
  · simp [certP2, certP3, certP5, certP1009, certP6359, certP16481, certP57427]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1232781761607837572896423 : Nat.Prime 1232781761607837572896423 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 23, 467, 2732701490079928651]
  · decide
  · simp [certP2, certP3, certP7, certP23, certP467, certP2732701490079928651]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP385805344413284014840907641192993 : Nat.Prime 385805344413284014840907641192993 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 3, 7, 11, 42337, 1232781761607837572896423]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP42337, certP1232781761607837572896423]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1702 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1702*q^2) := by
  apply repeatCertificate 1702 2 851 241127 792 851 1 [(2,4), (385805344413284014840907641192993,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP385805344413284014840907641192993]
  · decide +kernel
private theorem certP53887 : Nat.Prime 53887 := by norm_num
private theorem certP94153 : Nat.Prime 94153 := by norm_num
private theorem certP58099 : Nat.Prime 58099 := by norm_num
private theorem certP26841739 : Nat.Prime 26841739 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 11, 58099]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP58099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP171592919307349380541 : Nat.Prime 171592919307349380541 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 3, 5, 7, 53887, 94153, 26841739]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP53887, certP94153, certP26841739]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1037793975970849053511969 : Nat.Prime 1037793975970849053511969 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 3, 3, 7, 171592919307349380541]
  · decide
  · simp [certP2, certP3, certP7, certP171592919307349380541]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1703 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1703*q^2) := by
  apply repeatCertificate 1703 1 1703 482254 1560 48639383 5 [(2,4), (53,1), (61,1), (353,1), (1037793975970849053511969,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP61, certP353, certP1037793975970849053511969]
  · decide +kernel
private theorem certP1013 : Nat.Prime 1013 := by norm_num
private theorem certP9901 : Nat.Prime 9901 := by norm_num
private theorem certP505513 : Nat.Prime 505513 := by norm_num
private theorem certP6066157 : Nat.Prime 6066157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 505513]
  · decide
  · simp [certP2, certP3, certP505513]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4367633041 : Nat.Prime 4367633041 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 3, 5, 6066157]
  · decide
  · simp [certP2, certP3, certP5, certP6066157]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP278641829969 : Nat.Prime 278641829969 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 19, 31, 173, 277, 617]
  · decide
  · simp [certP2, certP19, certP31, certP173, certP277, certP617]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1704 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1704*q^2) := by
  apply repeatCertificate 1704 2 852 241127 560 3489792 7 [(73,1), (1013,1), (9901,1), (4367633041,1), (278641829969,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP73, certP1013, certP9901, certP4367633041, certP278641829969]
  · decide +kernel
private theorem certP437389 : Nat.Prime 437389 := by norm_num
private theorem certP10211 : Nat.Prime 10211 := by norm_num
private theorem certP7923737 : Nat.Prime 7923737 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 97, 10211]
  · decide
  · simp [certP2, certP97, certP10211]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP824068649 : Nat.Prime 824068649 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 7923737]
  · decide
  · simp [certP2, certP13, certP7923737]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP104391368318023 : Nat.Prime 104391368318023 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 43, 491, 824068649]
  · decide
  · simp [certP2, certP3, certP43, certP491, certP824068649]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP626348209908139 : Nat.Prime 626348209908139 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 104391368318023]
  · decide
  · simp [certP2, certP3, certP104391368318023]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP119006159882546411 : Nat.Prime 119006159882546411 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 19, 626348209908139]
  · decide
  · simp [certP2, certP5, certP19, certP626348209908139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53248116177846566137841 : Nat.Prime 53248116177846566137841 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 7, 17, 47, 119006159882546411]
  · decide
  · simp [certP2, certP5, certP7, certP17, certP47, certP119006159882546411]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1956371784100619064182987520517 : Nat.Prime 1956371784100619064182987520517 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 7, 437389, 53248116177846566137841]
  · decide
  · simp [certP2, certP3, certP7, certP437389, certP53248116177846566137841]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1705 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1705*q^2) := by
  apply repeatCertificate 1705 1 1705 482254 1200 1065625 5 [(2,4), (13,1), (1956371784100619064182987520517,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP1956371784100619064182987520517]
  · decide +kernel
private theorem certP8821 : Nat.Prime 8821 := by norm_num
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP2579 : Nat.Prime 2579 := by norm_num
private theorem certP2683 : Nat.Prime 2683 := by norm_num
private theorem certP2403007 : Nat.Prime 2403007 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 19, 107, 197]
  · decide
  · simp [certP2, certP3, certP19, certP107, certP197]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4663 : Nat.Prime 4663 := by norm_num
private theorem certP72089 : Nat.Prime 72089 := by norm_num
private theorem certP1009247 : Nat.Prime 1009247 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 72089]
  · decide
  · simp [certP2, certP7, certP72089]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP800040189371 : Nat.Prime 800040189371 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 17, 4663, 1009247]
  · decide
  · simp [certP2, certP5, certP17, certP4663, certP1009247]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP50603360996286481417986477517 : Nat.Prime 50603360996286481417986477517 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 317, 2579, 2683, 2403007, 800040189371]
  · decide
  · simp [certP2, certP3, certP317, certP2579, certP2683, certP2403007, certP800040189371]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1706 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1706*q^2) := by
  apply repeatCertificate 1706 2 853 241127 852 853 1 [(2,4), (8821,1), (50603360996286481417986477517,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP8821, certP50603360996286481417986477517]
  · decide +kernel
private theorem certP277903 : Nat.Prime 277903 := by norm_num
private theorem certP61138661 : Nat.Prime 61138661 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 5, 11, 277903]
  · decide
  · simp [certP2, certP5, certP11, certP277903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP296773 : Nat.Prime 296773 := by norm_num
private theorem certP35612761 : Nat.Prime 35612761 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 5, 296773]
  · decide
  · simp [certP2, certP3, certP5, certP296773]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3461 : Nat.Prime 3461 := by norm_num
private theorem certP1439 : Nat.Prime 1439 := by norm_num
private theorem certP3090973 : Nat.Prime 3090973 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 179, 1439]
  · decide
  · simp [certP2, certP3, certP179, certP1439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12152766180209 : Nat.Prime 12152766180209 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 71, 3461, 3090973]
  · decide
  · simp [certP2, certP71, certP3461, certP3090973]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP225667216733226170252289581 : Nat.Prime 225667216733226170252289581 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 29, 29, 31, 35612761, 12152766180209]
  · decide
  · simp [certP2, certP5, certP29, certP31, certP35612761, certP12152766180209]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1707 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1707*q^2) := by
  apply repeatCertificate 1707 1 1707 482254 1136 1707 1 [(2,4), (61138661,1), (225667216733226170252289581,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61138661, certP225667216733226170252289581]
  · decide +kernel
private theorem certP1709 : Nat.Prime 1709 := by norm_num
private theorem certP163627 : Nat.Prime 163627 := by norm_num
private theorem certP120919 : Nat.Prime 120919 := by norm_num
private theorem certP17431 : Nat.Prime 17431 := by norm_num
private theorem certP69341 : Nat.Prime 69341 := by norm_num
private theorem certP8459603 : Nat.Prime 8459603 := by
  apply prime_of_lucas_residues _ 2 [2, 61, 69341]
  · decide
  · simp [certP2, certP61, certP69341]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP884756039359 : Nat.Prime 884756039359 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 17431, 8459603]
  · decide
  · simp [certP2, certP3, certP17431, certP8459603]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP54347778285811467869 : Nat.Prime 54347778285811467869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 127, 120919, 884756039359]
  · decide
  · simp [certP2, certP127, certP120919, certP884756039359]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP924847447427537197512089753 : Nat.Prime 924847447427537197512089753 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 163627, 54347778285811467869]
  · decide
  · simp [certP2, certP13, certP163627, certP54347778285811467869]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1708 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1708*q^2) := by
  apply repeatCertificate 1708 2 854 241127 720 218624 9 [(13,1), (1709,1), (924847447427537197512089753,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP1709, certP924847447427537197512089753]
  · decide +kernel
private theorem certP857 : Nat.Prime 857 := by norm_num
private theorem certP483883 : Nat.Prime 483883 := by norm_num
private theorem certP55162663 : Nat.Prime 55162663 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 19, 483883]
  · decide
  · simp [certP2, certP3, certP19, certP483883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP551626631 : Nat.Prime 551626631 := by
  apply prime_of_lucas_residues _ 17 [2, 5, 55162663]
  · decide
  · simp [certP2, certP5, certP55162663]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19858558717 : Nat.Prime 19858558717 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 551626631]
  · decide
  · simp [certP2, certP3, certP551626631]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP95819 : Nat.Prime 95819 := by norm_num
private theorem certP16903 : Nat.Prime 16903 := by norm_num
private theorem certP547319141 : Nat.Prime 547319141 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 1619, 16903]
  · decide
  · simp [certP2, certP5, certP1619, certP16903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6122311911227 : Nat.Prime 6122311911227 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 17, 47, 547319141]
  · decide
  · simp [certP2, certP7, certP17, certP47, certP547319141]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP530316959739761361353 : Nat.Prime 530316959739761361353 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 113, 95819, 6122311911227]
  · decide
  · simp [certP2, certP113, certP95819, certP6122311911227]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1709 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1709*q^2) := by
  apply repeatCertificate 1709 1 1709 482254 1708 1709 1 [(2,4), (5,1), (857,1), (19858558717,1), (530316959739761361353,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP857, certP19858558717, certP530316959739761361353]
  · decide +kernel
private theorem certP1069 : Nat.Prime 1069 := by norm_num
private theorem certP16573 : Nat.Prime 16573 := by norm_num
private theorem certP4322835029 : Nat.Prime 4322835029 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 61, 1069, 16573]
  · decide
  · simp [certP2, certP61, certP1069, certP16573]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP547 : Nat.Prime 547 := by norm_num
private theorem certP1916689 : Nat.Prime 1916689 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 73, 547]
  · decide
  · simp [certP2, certP3, certP73, certP547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP85447 : Nat.Prime 85447 := by norm_num
private theorem certP13671521 : Nat.Prime 13671521 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 85447]
  · decide
  · simp [certP2, certP5, certP85447]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP82029127 : Nat.Prime 82029127 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 13671521]
  · decide
  · simp [certP2, certP3, certP13671521]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP817502279683 : Nat.Prime 817502279683 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 11, 151, 82029127]
  · decide
  · simp [certP2, certP3, certP11, certP151, certP82029127]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6267590507773318349 : Nat.Prime 6267590507773318349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1916689, 817502279683]
  · decide
  · simp [certP2, certP1916689, certP817502279683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1710 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1710*q^2) := by
  apply repeatCertificate 1710 2 855 241127 432 5609655 5 [(2,4), (4322835029,1), (6267590507773318349,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP4322835029, certP6267590507773318349]
  · decide +kernel
private theorem certP1086913 : Nat.Prime 1086913 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 2, 2, 2, 3, 3, 3, 17, 37]
  · decide
  · simp [certP2, certP3, certP17, certP37]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP812627 : Nat.Prime 812627 := by norm_num
private theorem certP15761 : Nat.Prime 15761 := by norm_num
private theorem certP1850183791 : Nat.Prime 1850183791 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 7, 13, 43, 15761]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP13, certP43, certP15761]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP164183215945362104401 : Nat.Prime 164183215945362104401 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 3, 5, 5, 7, 13, 812627, 1850183791]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP13, certP812627, certP1850183791]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1711 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1711*q^2) := by
  apply repeatCertificate 1711 1 1711 482254 1624 1210157791 5 [(2,4), (5,1), (61,1), (1086913,1), (164183215945362104401,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP61, certP1086913, certP164183215945362104401]
  · decide +kernel
private theorem certP137153 : Nat.Prime 137153 := by norm_num
private theorem certP813401 : Nat.Prime 813401 := by norm_num
private theorem certP12113 : Nat.Prime 12113 := by norm_num
private theorem certP647 : Nat.Prime 647 := by norm_num
private theorem certP76809253 : Nat.Prime 76809253 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 13, 647, 761]
  · decide
  · simp [certP2, certP3, certP13, certP647, certP761]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP243643216194674609 : Nat.Prime 243643216194674609 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 13, 1259, 12113, 76809253]
  · decide
  · simp [certP2, certP13, certP1259, certP12113, certP76809253]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1712 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1712*q^2) := by
  apply repeatCertificate 1712 2 856 241127 848 224395264 7 [(137153,1), (813401,1), (243643216194674609,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP137153, certP813401, certP243643216194674609]
  · decide +kernel
private theorem certP829 : Nat.Prime 829 := by norm_num
private theorem certP7823 : Nat.Prime 7823 := by norm_num
private theorem certP2659 : Nat.Prime 2659 := by norm_num
private theorem certP307 : Nat.Prime 307 := by norm_num
private theorem certP10657 : Nat.Prime 10657 := by norm_num
private theorem certP531281 : Nat.Prime 531281 := by norm_num
private theorem certP8468469067993369 : Nat.Prime 8468469067993369 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 7, 29, 307, 10657, 531281]
  · decide
  · simp [certP2, certP3, certP7, certP29, certP307, certP10657, certP531281]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18194268675449849482169 : Nat.Prime 18194268675449849482169 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 101, 2659, 8468469067993369]
  · decide
  · simp [certP2, certP101, certP2659, certP8468469067993369]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3416010332353060139976194089 : Nat.Prime 3416010332353060139976194089 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 7823, 18194268675449849482169]
  · decide
  · simp [certP2, certP3, certP7823, certP18194268675449849482169]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1713 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1713*q^2) := by
  apply repeatCertificate 1713 1 1713 482254 1140 138753 5 [(2,4), (61,1), (829,1), (3416010332353060139976194089,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP829, certP3416010332353060139976194089]
  · decide +kernel
private theorem certP10771 : Nat.Prime 10771 := by norm_num
private theorem certP2714293 : Nat.Prime 2714293 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 7, 10771]
  · decide
  · simp [certP2, certP3, certP7, certP10771]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3533 : Nat.Prime 3533 := by norm_num
private theorem certP8949060737 : Nat.Prime 8949060737 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 7, 11, 257, 3533]
  · decide
  · simp [certP2, certP7, certP11, certP257, certP3533]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1093 : Nat.Prime 1093 := by norm_num
private theorem certP2728129 : Nat.Prime 2728129 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 3, 13, 1093]
  · decide
  · simp [certP2, certP3, certP13, certP1093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP46499 : Nat.Prime 46499 := by norm_num
private theorem certP7625837 : Nat.Prime 7625837 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 41, 46499]
  · decide
  · simp [certP2, certP41, certP46499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP274530133 : Nat.Prime 274530133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 7625837]
  · decide
  · simp [certP2, certP3, certP7625837]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1714 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1714*q^2) := by
  apply repeatCertificate 1714 2 857 241127 856 857 1 [(2,4), (5,2), (2714293,1), (8949060737,1), (2728129,1), (274530133,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP2714293, certP8949060737, certP2728129, certP274530133]
  · decide +kernel
private theorem certP135463 : Nat.Prime 135463 := by norm_num
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP2707 : Nat.Prime 2707 := by norm_num
private theorem certP16823459117209 : Nat.Prime 16823459117209 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 47, 103, 149, 359, 2707]
  · decide
  · simp [certP2, certP3, certP47, certP103, certP149, certP359, certP2707]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22789562423944827671 : Nat.Prime 22789562423944827671 := by
  apply prime_of_lucas_residues _ 19 [2, 5, 135463, 16823459117209]
  · decide
  · simp [certP2, certP5, certP135463, certP16823459117209]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP155000747553718959362918033 : Nat.Prime 155000747553718959362918033 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 13, 19, 1721, 22789562423944827671]
  · decide
  · simp [certP2, certP13, certP19, certP1721, certP22789562423944827671]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1715 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1715*q^2) := by
  apply repeatCertificate 1715 1 1715 482254 1176 9886633715 4 [(2,4), (17,1), (155000747553718959362918033,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP155000747553718959362918033]
  · decide +kernel
private theorem certP1297 : Nat.Prime 1297 := by norm_num
private theorem certP25943 : Nat.Prime 25943 := by norm_num
private theorem certP14839397 : Nat.Prime 14839397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 13, 25943]
  · decide
  · simp [certP2, certP11, certP13, certP25943]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27457 : Nat.Prime 27457 := by norm_num
private theorem certP28597 : Nat.Prime 28597 := by norm_num
private theorem certP616991 : Nat.Prime 616991 := by norm_num
private theorem certP11626891771260937 : Nat.Prime 11626891771260937 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 27457, 28597, 616991]
  · decide
  · simp [certP2, certP3, certP27457, certP28597, certP616991]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP116268917712609371 : Nat.Prime 116268917712609371 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 11626891771260937]
  · decide
  · simp [certP2, certP5, certP11626891771260937]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7906286404457437229 : Nat.Prime 7906286404457437229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 116268917712609371]
  · decide
  · simp [certP2, certP17, certP116268917712609371]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1716 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1716*q^2) := by
  apply repeatCertificate 1716 2 858 241127 480 17791488 9 [(1297,1), (14839397,1), (7906286404457437229,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP1297, certP14839397, certP7906286404457437229]
  · decide +kernel
private theorem certP293 : Nat.Prime 293 := by norm_num
private theorem certP563 : Nat.Prime 563 := by norm_num
private theorem certP414377009 : Nat.Prime 414377009 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 157, 293, 563]
  · decide
  · simp [certP2, certP157, certP293, certP563]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4079 : Nat.Prime 4079 := by norm_num
private theorem certP3581 : Nat.Prime 3581 := by norm_num
private theorem certP1611451 : Nat.Prime 1611451 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 3, 5, 5, 3581]
  · decide
  · simp [certP2, certP3, certP5, certP3581]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP198641 : Nat.Prime 198641 := by norm_num
private theorem certP380919283328291 : Nat.Prime 380919283328291 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 7, 17, 1611451, 198641]
  · decide
  · simp [certP2, certP5, certP7, certP17, certP1611451, certP198641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1926674498303162746361 : Nat.Prime 1926674498303162746361 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 31, 4079, 380919283328291]
  · decide
  · simp [certP2, certP5, certP31, certP4079, certP380919283328291]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1717 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1717*q^2) := by
  apply repeatCertificate 1717 1 1717 482254 1600 1717 1 [(2,4), (137,1), (337,1), (414377009,1), (1926674498303162746361,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP137, certP337, certP414377009, certP1926674498303162746361]
  · decide +kernel
private theorem certP991 : Nat.Prime 991 := by norm_num
private theorem certP9629 : Nat.Prime 9629 := by norm_num
private theorem certP4465814653 : Nat.Prime 4465814653 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 13, 991, 9629]
  · decide
  · simp [certP2, certP3, certP13, certP991, certP9629]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP373063 : Nat.Prime 373063 := by norm_num
private theorem certP49939 : Nat.Prime 49939 := by norm_num
private theorem certP133673 : Nat.Prime 133673 := by norm_num
private theorem certP360476781139 : Nat.Prime 360476781139 := by
  apply prime_of_lucas_residues _ 10 [2, 3, 3, 3, 49939, 133673]
  · decide
  · simp [certP2, certP3, certP49939, certP133673]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP102796931962933713850801 : Nat.Prime 102796931962933713850801 := by
  apply prime_of_lucas_residues _ 41 [2, 2, 2, 2, 3, 5, 5, 7, 7, 13, 373063, 360476781139]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP13, certP373063, certP360476781139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1718 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1718*q^2) := by
  apply repeatCertificate 1718 2 859 241127 858 859 1 [(2,4), (4465814653,1), (102796931962933713850801,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP4465814653, certP102796931962933713850801]
  · decide +kernel
private theorem certP15901 : Nat.Prime 15901 := by norm_num
private theorem certP41413 : Nat.Prime 41413 := by norm_num
private theorem certP322539021377 : Nat.Prime 322539021377 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 11, 13, 23, 37, 41413]
  · decide
  · simp [certP2, certP11, certP13, certP23, certP37, certP41413]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4643 : Nat.Prime 4643 := by norm_num
private theorem certP461 : Nat.Prime 461 := by norm_num
private theorem certP26039386771 : Nat.Prime 26039386771 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 37, 151, 337, 461]
  · decide
  · simp [certP2, certP3, certP5, certP37, certP151, certP337, certP461]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1822757073971 : Nat.Prime 1822757073971 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 7, 26039386771]
  · decide
  · simp [certP2, certP5, certP7, certP26039386771]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33852244377789413 : Nat.Prime 33852244377789413 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 4643, 1822757073971]
  · decide
  · simp [certP2, certP4643, certP1822757073971]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1719 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1719*q^2) := by
  apply repeatCertificate 1719 1 1719 482254 1140 139239 3 [(2,4), (15901,1), (322539021377,1), (33852244377789413,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP15901, certP322539021377, certP33852244377789413]
  · decide +kernel
private theorem certP18947 : Nat.Prime 18947 := by norm_num
private theorem certP93053 : Nat.Prime 93053 := by norm_num
private theorem certP133280742431 : Nat.Prime 133280742431 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 11, 29, 449, 93053]
  · decide
  · simp [certP2, certP5, certP11, certP29, certP449, certP93053]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15151621361040943 : Nat.Prime 15151621361040943 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 18947, 133280742431]
  · decide
  · simp [certP2, certP3, certP18947, certP133280742431]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3351538645062256591601 : Nat.Prime 3351538645062256591601 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 5, 5, 7, 79, 15151621361040943]
  · decide
  · simp [certP2, certP5, certP7, certP79, certP15151621361040943]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3525818654605493934364253 : Nat.Prime 3525818654605493934364253 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 263, 3351538645062256591601]
  · decide
  · simp [certP2, certP263, certP3351538645062256591601]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1170289727836655546694182855761 : Nat.Prime 1170289727836655546694182855761 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 3, 3, 5, 461, 3525818654605493934364253]
  · decide
  · simp [certP2, certP3, certP5, certP461, certP3525818654605493934364253]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1720 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1720*q^2) := by
  apply repeatCertificate 1720 2 860 241127 672 3522560 7 [(1170289727836655546694182855761,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP1170289727836655546694182855761]
  · decide +kernel
private theorem certP8009 : Nat.Prime 8009 := by norm_num
private theorem certP72167 : Nat.Prime 72167 := by norm_num
private theorem certP3318792758227 : Nat.Prime 3318792758227 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 3, 11, 29, 8009, 72167]
  · decide
  · simp [certP2, certP3, certP11, certP29, certP8009, certP72167]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13275171032909 : Nat.Prime 13275171032909 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3318792758227]
  · decide
  · simp [certP2, certP3318792758227]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5443 : Nat.Prime 5443 := by norm_num
private theorem certP42863 : Nat.Prime 42863 := by norm_num
private theorem certP322459 : Nat.Prime 322459 := by norm_num
private theorem certP713279309 : Nat.Prime 713279309 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 79, 322459]
  · decide
  · simp [certP2, certP7, certP79, certP322459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP34613367990434164049 : Nat.Prime 34613367990434164049 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 13, 5443, 42863, 713279309]
  · decide
  · simp [certP2, certP13, certP5443, certP42863, certP713279309]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1721 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1721*q^2) := by
  apply repeatCertificate 1721 1 1721 482254 1720 1721 1 [(2,4), (101,1), (13275171032909,1), (34613367990434164049,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP101, certP13275171032909, certP34613367990434164049]
  · decide +kernel
private theorem certP977 : Nat.Prime 977 := by norm_num
private theorem certP191689 : Nat.Prime 191689 := by norm_num
private theorem certP85399749769 : Nat.Prime 85399749769 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 19, 977, 191689]
  · decide
  · simp [certP2, certP3, certP19, certP977, certP191689]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP183569 : Nat.Prime 183569 := by norm_num
private theorem certP55343 : Nat.Prime 55343 := by norm_num
private theorem certP161822933 : Nat.Prime 161822933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 43, 55343]
  · decide
  · simp [certP2, certP17, certP43, certP55343]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP285293292979570709 : Nat.Prime 285293292979570709 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 7, 7, 7, 183569, 161822933]
  · decide
  · simp [certP2, certP7, certP183569, certP161822933]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1722 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1722*q^2) := by
  apply repeatCertificate 1722 2 861 241127 480 69741 5 [(2,4), (101,1), (85399749769,1), (285293292979570709,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP101, certP85399749769, certP285293292979570709]
  · decide +kernel
private theorem certP24421 : Nat.Prime 24421 := by norm_num
private theorem certP8596193 : Nat.Prime 8596193 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 11, 24421]
  · decide
  · simp [certP2, certP11, certP24421]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8609 : Nat.Prime 8609 := by norm_num
private theorem certP11983729 : Nat.Prime 11983729 := by
  apply prime_of_lucas_residues _ 33 [2, 2, 2, 2, 3, 29, 8609]
  · decide
  · simp [certP2, certP3, certP29, certP8609]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP54990431 : Nat.Prime 54990431 := by
  apply prime_of_lucas_residues _ 22 [2, 5, 11, 41, 89, 137]
  · decide
  · simp [certP2, certP5, certP11, certP41, certP89, certP137]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP769 : Nat.Prime 769 := by norm_num
private theorem certP12979 : Nat.Prime 12979 := by norm_num
private theorem certP7944757397 : Nat.Prime 7944757397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 199, 769, 12979]
  · decide
  · simp [certP2, certP199, certP769, certP12979]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12232797736641106997 : Nat.Prime 12232797736641106997 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 54990431, 7944757397]
  · decide
  · simp [certP2, certP7, certP54990431, certP7944757397]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1723 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1723*q^2) := by
  apply repeatCertificate 1723 1 1723 482254 1722 1723 1 [(2,4), (37,1), (8596193,1), (11983729,1), (12232797736641106997,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP8596193, certP11983729, certP12232797736641106997]
  · decide +kernel
private theorem certP27330473 : Nat.Prime 27330473 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 317, 829]
  · decide
  · simp [certP2, certP13, certP317, certP829]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP794023 : Nat.Prime 794023 := by norm_num
private theorem certP1789 : Nat.Prime 1789 := by norm_num
private theorem certP29192903 : Nat.Prime 29192903 := by
  apply prime_of_lucas_residues _ 5 [2, 41, 199, 1789]
  · decide
  · simp [certP2, certP41, certP199, certP1789]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2534063573550331390949 : Nat.Prime 2534063573550331390949 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 27330473, 794023, 29192903]
  · decide
  · simp [certP2, certP27330473, certP794023, certP29192903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1724 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1724*q^2) := by
  apply repeatCertificate 1724 2 862 241127 860 1765376 12 [(89,1), (241,2), (277,1), (2534063573550331390949,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP89, certP241, certP277, certP2534063573550331390949]
  · decide +kernel
private theorem certP8849 : Nat.Prime 8849 := by norm_num
private theorem certP1061881 : Nat.Prime 1061881 := by
  apply prime_of_lucas_residues _ 29 [2, 2, 2, 3, 5, 8849]
  · decide
  · simp [certP2, certP3, certP5, certP8849]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP52155347197 : Nat.Prime 52155347197 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 4093, 1061881]
  · decide
  · simp [certP2, certP3, certP4093, certP1061881]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2621 : Nat.Prime 2621 := by norm_num
private theorem certP143909 : Nat.Prime 143909 := by norm_num
private theorem certP3106707493 : Nat.Prime 3106707493 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 7, 257, 143909]
  · decide
  · simp [certP2, certP3, certP7, certP257, certP143909]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4511044907890762001 : Nat.Prime 4511044907890762001 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 5, 5, 277, 2621, 3106707493]
  · decide
  · simp [certP2, certP5, certP277, certP2621, certP3106707493]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1725 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1725*q^2) := by
  apply repeatCertificate 1725 1 1725 482254 880 1078125 3 [(2,4), (53,1), (52155347197,1), (4511044907890762001,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP52155347197, certP4511044907890762001]
  · decide +kernel
private theorem certP5393 : Nat.Prime 5393 := by norm_num
private theorem certP661 : Nat.Prime 661 := by norm_num
private theorem certP1087 : Nat.Prime 1087 := by norm_num
private theorem certP2874029 : Nat.Prime 2874029 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 661, 1087]
  · decide
  · simp [certP2, certP661, certP1087]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5748059 : Nat.Prime 5748059 := by
  apply prime_of_lucas_residues _ 2 [2, 2874029]
  · decide
  · simp [certP2, certP2874029]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22808298113 : Nat.Prime 22808298113 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 31, 5748059]
  · decide
  · simp [certP2, certP31, certP5748059]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP802297 : Nat.Prime 802297 := by norm_num
private theorem certP397 : Nat.Prime 397 := by norm_num
private theorem certP5347 : Nat.Prime 5347 := by norm_num
private theorem certP46511 : Nat.Prime 46511 := by norm_num
private theorem certP1184779726189 : Nat.Prime 1184779726189 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 397, 5347, 46511]
  · decide
  · simp [certP2, certP3, certP397, certP5347, certP46511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3802180879929024533 : Nat.Prime 3802180879929024533 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 802297, 1184779726189]
  · decide
  · simp [certP2, certP802297, certP1184779726189]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1726 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1726*q^2) := by
  apply repeatCertificate 1726 2 863 241127 862 863 1 [(2,4), (5393,1), (22808298113,1), (3802180879929024533,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5393, certP22808298113, certP3802180879929024533]
  · decide +kernel
private theorem certP3529 : Nat.Prime 3529 := by norm_num
private theorem certP367 : Nat.Prime 367 := by norm_num
private theorem certP46679 : Nat.Prime 46679 := by norm_num
private theorem certP223596331037 : Nat.Prime 223596331037 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 251, 367, 46679]
  · decide
  · simp [certP2, certP13, certP251, certP367, certP46679]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1281779 : Nat.Prime 1281779 := by
  apply prime_of_lucas_residues _ 2 [2, 19, 89, 379]
  · decide
  · simp [certP2, certP19, certP89, certP379]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2553223 : Nat.Prime 2553223 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 7, 31, 37, 53]
  · decide
  · simp [certP2, certP3, certP7, certP31, certP37, certP53]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18413844277 : Nat.Prime 18413844277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 601, 2553223]
  · decide
  · simp [certP2, certP3, certP601, certP2553223]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8470368367421 : Nat.Prime 8470368367421 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 23, 18413844277]
  · decide
  · simp [certP2, certP5, certP23, certP18413844277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP43428561182498087837 : Nat.Prime 43428561182498087837 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1281779, 8470368367421]
  · decide
  · simp [certP2, certP1281779, certP8470368367421]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1727 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1727*q^2) := by
  apply repeatCertificate 1727 1 1727 482254 1560 1727 1 [(2,4), (3529,1), (223596331037,1), (43428561182498087837,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP3529, certP223596331037, certP43428561182498087837]
  · decide +kernel
private theorem certP70141 : Nat.Prime 70141 := by norm_num
private theorem certP4817 : Nat.Prime 4817 := by norm_num
private theorem certP15287 : Nat.Prime 15287 := by norm_num
private theorem certP33233939 : Nat.Prime 33233939 := by
  apply prime_of_lucas_residues _ 2 [2, 1087, 15287]
  · decide
  · simp [certP2, certP1087, certP15287]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5763163829869 : Nat.Prime 5763163829869 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 4817, 33233939]
  · decide
  · simp [certP2, certP3, certP4817, certP33233939]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP645474348945329 : Nat.Prime 645474348945329 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 5763163829869]
  · decide
  · simp [certP2, certP7, certP5763163829869]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1728 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1728*q^2) := by
  apply repeatCertificate 1728 2 864 241127 576 380420285792256 7 [(197,1), (70141,1), (645474348945329,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP197, certP70141, certP645474348945329]
  · decide +kernel
theorem range1665_1728 (s : ℕ) (lo : 1665 ≤ s) (hi : s ≤ 1728) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row1665
  · exact row1666
  · exact row1667
  · exact row1668
  · exact row1669
  · exact row1670
  · exact row1671
  · exact row1672
  · exact row1673
  · exact row1674
  · exact row1675
  · exact row1676
  · exact row1677
  · exact row1678
  · exact row1679
  · exact row1680
  · exact row1681
  · exact row1682
  · exact row1683
  · exact row1684
  · exact row1685
  · exact row1686
  · exact row1687
  · exact row1688
  · exact row1689
  · exact row1690
  · exact row1691
  · exact row1692
  · exact row1693
  · exact row1694
  · exact row1695
  · exact row1696
  · exact row1697
  · exact row1698
  · exact row1699
  · exact row1700
  · exact row1701
  · exact row1702
  · exact row1703
  · exact row1704
  · exact row1705
  · exact row1706
  · exact row1707
  · exact row1708
  · exact row1709
  · exact row1710
  · exact row1711
  · exact row1712
  · exact row1713
  · exact row1714
  · exact row1715
  · exact row1716
  · exact row1717
  · exact row1718
  · exact row1719
  · exact row1720
  · exact row1721
  · exact row1722
  · exact row1723
  · exact row1724
  · exact row1725
  · exact row1726
  · exact row1727
  · exact row1728
end TotientCounterexample.RepeatedRange_1665_1728
#print axioms TotientCounterexample.RepeatedRange_1665_1728.range1665_1728
