import Repeated
namespace TotientCounterexample.RepeatedRange_193_256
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
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP569 : Nat.Prime 569 := by norm_num
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP769 : Nat.Prime 769 := by norm_num
private theorem certP2293 : Nat.Prime 2293 := by norm_num
private theorem certP5113 : Nat.Prime 5113 := by norm_num
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP163 : Nat.Prime 163 := by norm_num
private theorem certP101501 : Nat.Prime 101501 := by norm_num
private theorem certP3805272491 : Nat.Prime 3805272491 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 23, 163, 101501]
  · decide
  · simp [certP2, certP5, certP23, certP163, certP101501]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP106422569942260586072323 : Nat.Prime 106422569942260586072323 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 11, 47, 769, 2293, 5113, 3805272491]
  · decide
  · simp [certP2, certP3, certP11, certP47, certP769, certP2293, certP5113, certP3805272491]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4256902797690423442892921 : Nat.Prime 4256902797690423442892921 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 106422569942260586072323]
  · decide
  · simp [certP2, certP5, certP106422569942260586072323]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row193 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (193*q^2) := by
  apply repeatCertificate 193 1 193 482254 192 193 1 [(2,4), (13,1), (229,1), (569,1), (4256902797690423442892921,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP229, certP569, certP4256902797690423442892921]
  · decide +kernel
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP463 : Nat.Prime 463 := by norm_num
private theorem certP86951 : Nat.Prime 86951 := by norm_num
private theorem certP966199513 : Nat.Prime 966199513 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 463, 86951]
  · decide
  · simp [certP2, certP3, certP463, certP86951]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP47533 : Nat.Prime 47533 := by norm_num
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP10781 : Nat.Prime 10781 := by norm_num
private theorem certP70459 : Nat.Prime 70459 := by norm_num
private theorem certP92673454439 : Nat.Prime 92673454439 := by
  apply prime_of_lucas_residues _ 11 [2, 61, 10781, 70459]
  · decide
  · simp [certP2, certP61, certP10781, certP70459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP370023974027314909 : Nat.Prime 370023974027314909 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 47533, 92673454439]
  · decide
  · simp [certP2, certP3, certP7, certP47533, certP92673454439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row194 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (194*q^2) := by
  apply repeatCertificate 194 2 97 241127 96 97 1 [(2,4), (5,1), (41,1), (966199513,1), (370023974027314909,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP41, certP966199513, certP370023974027314909]
  · decide +kernel
private theorem certP1229 : Nat.Prime 1229 := by norm_num
private theorem certP1789 : Nat.Prime 1789 := by norm_num
private theorem certP29401 : Nat.Prime 29401 := by norm_num
private theorem certP66853 : Nat.Prime 66853 := by norm_num
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP1987 : Nat.Prime 1987 := by norm_num
private theorem certP913943 : Nat.Prime 913943 := by norm_num
private theorem certP3632009483 : Nat.Prime 3632009483 := by
  apply prime_of_lucas_residues _ 2 [2, 1987, 913943]
  · decide
  · simp [certP2, certP1987, certP913943]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3385032838157 : Nat.Prime 3385032838157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 233, 3632009483]
  · decide
  · simp [certP2, certP233, certP3632009483]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row195 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (195*q^2) := by
  apply repeatCertificate 195 1 195 482254 96 15795 5 [(2,4), (1229,1), (1789,1), (29401,1), (66853,1), (3385032838157,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1229, certP1789, certP29401, certP66853, certP3385032838157]
  · decide +kernel
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP797 : Nat.Prime 797 := by norm_num
private theorem certP571973 : Nat.Prime 571973 := by norm_num
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP103837 : Nat.Prime 103837 := by norm_num
private theorem certP1760660173 : Nat.Prime 1760660173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 157, 103837]
  · decide
  · simp [certP2, certP3, certP157, certP103837]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row196 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (196*q^2) := by
  apply repeatCertificate 196 2 98 241127 84 481890304 12 [(5,2), (37,1), (257,1), (797,1), (571973,1), (1760660173,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP37, certP257, certP797, certP571973, certP1760660173]
  · decide +kernel
private theorem certP2549 : Nat.Prime 2549 := by norm_num
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP2083 : Nat.Prime 2083 := by norm_num
private theorem certP29607763 : Nat.Prime 29607763 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 23, 103, 2083]
  · decide
  · simp [certP2, certP3, certP23, certP103, certP2083]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1184310521 : Nat.Prime 1184310521 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 29607763]
  · decide
  · simp [certP2, certP5, certP29607763]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37897936673 : Nat.Prime 37897936673 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 1184310521]
  · decide
  · simp [certP2, certP1184310521]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP58733 : Nat.Prime 58733 := by norm_num
private theorem certP265399 : Nat.Prime 265399 := by norm_num
private theorem certP1061597 : Nat.Prime 1061597 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 265399]
  · decide
  · simp [certP2, certP265399]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6235077660100001 : Nat.Prime 6235077660100001 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 2, 5, 5, 5, 5, 5, 58733, 1061597]
  · decide
  · simp [certP2, certP5, certP58733, certP1061597]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row197 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (197*q^2) := by
  apply repeatCertificate 197 1 197 482254 196 197 1 [(2,4), (13,1), (2549,1), (37897936673,1), (6235077660100001,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP2549, certP37897936673, certP6235077660100001]
  · decide +kernel
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP593 : Nat.Prime 593 := by norm_num
private theorem certP607 : Nat.Prime 607 := by norm_num
private theorem certP1499 : Nat.Prime 1499 := by norm_num
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP389 : Nat.Prime 389 := by norm_num
private theorem certP7951 : Nat.Prime 7951 := by norm_num
private theorem certP4014634823 : Nat.Prime 4014634823 := by
  apply prime_of_lucas_residues _ 5 [2, 11, 59, 389, 7951]
  · decide
  · simp [certP2, certP11, certP59, certP389, certP7951]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16187007606337 : Nat.Prime 16187007606337 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 2, 3, 3, 7, 4014634823]
  · decide
  · simp [certP2, certP3, certP7, certP4014634823]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP176741338943433503293 : Nat.Prime 176741338943433503293 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 607, 1499, 16187007606337]
  · decide
  · simp [certP2, certP3, certP607, certP1499, certP16187007606337]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row198 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (198*q^2) := by
  apply repeatCertificate 198 2 99 241127 60 8019 3 [(2,4), (41,1), (109,1), (593,1), (176741338943433503293,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP109, certP593, certP176741338943433503293]
  · decide +kernel
private theorem certP2897 : Nat.Prime 2897 := by norm_num
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP1263193 : Nat.Prime 1263193 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 7, 73, 103]
  · decide
  · simp [certP2, certP3, certP7, certP73, certP103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6883 : Nat.Prime 6883 := by norm_num
private theorem certP31271 : Nat.Prime 31271 := by norm_num
private theorem certP19801922957 : Nat.Prime 19801922957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 6883, 31271]
  · decide
  · simp [certP2, certP23, certP6883, certP31271]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP930301 : Nat.Prime 930301 := by norm_num
private theorem certP16745419 : Nat.Prime 16745419 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 930301]
  · decide
  · simp [certP2, certP3, certP930301]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP200945029 : Nat.Prime 200945029 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 16745419]
  · decide
  · simp [certP2, certP3, certP16745419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22505843249 : Nat.Prime 22505843249 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 7, 200945029]
  · decide
  · simp [certP2, certP7, certP200945029]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row199 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (199*q^2) := by
  apply repeatCertificate 199 1 199 482254 198 199 1 [(2,4), (5,1), (2897,1), (1263193,1), (19801922957,1), (22505843249,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP2897, certP1263193, certP19801922957, certP22505843249]
  · decide +kernel
private theorem certP12037 : Nat.Prime 12037 := by norm_num
private theorem certP105437 : Nat.Prime 105437 := by norm_num
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP283 : Nat.Prime 283 := by norm_num
private theorem certP383 : Nat.Prime 383 := by norm_num
private theorem certP236071243 : Nat.Prime 236071243 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 11, 11, 283, 383]
  · decide
  · simp [certP2, certP3, certP11, certP283, certP383]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP279823742892649 : Nat.Prime 279823742892649 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 101, 163, 236071243]
  · decide
  · simp [certP2, certP3, certP101, certP163, certP236071243]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row200 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (200*q^2) := by
  apply repeatCertificate 200 2 100 241127 80 256000000 7 [(12037,1), (105437,1), (279823742892649,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP12037, certP105437, certP279823742892649]
  · decide +kernel
private theorem certP1009 : Nat.Prime 1009 := by norm_num
private theorem certP7001 : Nat.Prime 7001 := by norm_num
private theorem certP4200601 : Nat.Prime 4200601 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 5, 7001]
  · decide
  · simp [certP2, certP3, certP5, certP7001]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP333451 : Nat.Prime 333451 := by norm_num
private theorem certP5419 : Nat.Prime 5419 := by norm_num
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP727 : Nat.Prime 727 := by norm_num
private theorem certP3584111 : Nat.Prime 3584111 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 17, 29, 727]
  · decide
  · simp [certP2, certP5, certP17, certP29, certP727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP932270280433 : Nat.Prime 932270280433 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 5419, 3584111]
  · decide
  · simp [certP2, certP3, certP5419, certP3584111]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7460794974735942793 : Nat.Prime 7460794974735942793 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 333451, 932270280433]
  · decide
  · simp [certP2, certP3, certP333451, certP932270280433]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row201 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (201*q^2) := by
  apply repeatCertificate 201 1 201 482254 132 16281 5 [(2,4), (1009,1), (4200601,1), (7460794974735942793,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1009, certP4200601, certP7460794974735942793]
  · decide +kernel
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP8677 : Nat.Prime 8677 := by norm_num
private theorem certP881 : Nat.Prime 881 := by norm_num
private theorem certP90659 : Nat.Prime 90659 := by norm_num
private theorem certP719 : Nat.Prime 719 := by norm_num
private theorem certP145777 : Nat.Prime 145777 := by norm_num
private theorem certP194534158529 : Nat.Prime 194534158529 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 2, 2, 29, 719, 145777]
  · decide
  · simp [certP2, certP29, certP719, certP145777]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP72529310833784737382389 : Nat.Prime 72529310833784737382389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 389, 881, 90659, 194534158529]
  · decide
  · simp [certP2, certP3, certP389, certP881, certP90659, certP194534158529]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row202 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (202*q^2) := by
  apply repeatCertificate 202 2 101 241127 100 101 1 [(2,4), (137,1), (8677,1), (72529310833784737382389,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP137, certP8677, certP72529310833784737382389]
  · decide +kernel
private theorem certP11657 : Nat.Prime 11657 := by norm_num
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP641 : Nat.Prime 641 := by norm_num
private theorem certP5471 : Nat.Prime 5471 := by norm_num
private theorem certP40778361109 : Nat.Prime 40778361109 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 17, 19, 641, 5471]
  · decide
  · simp [certP2, certP3, certP17, certP19, certP641, certP5471]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP252409 : Nat.Prime 252409 := by norm_num
private theorem certP693619933 : Nat.Prime 693619933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 229, 252409]
  · decide
  · simp [certP2, certP3, certP229, certP252409]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4397550375221 : Nat.Prime 4397550375221 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 317, 693619933]
  · decide
  · simp [certP2, certP5, certP317, certP693619933]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row203 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (203*q^2) := by
  apply repeatCertificate 203 1 203 482254 168 487403 5 [(2,4), (11657,1), (40778361109,1), (4397550375221,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP11657, certP40778361109, certP4397550375221]
  · decide +kernel
private theorem certP461 : Nat.Prime 461 := by norm_num
private theorem certP8081 : Nat.Prime 8081 := by norm_num
private theorem certP3733 : Nat.Prime 3733 := by norm_num
private theorem certP15497 : Nat.Prime 15497 := by norm_num
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP8893 : Nat.Prime 8893 := by norm_num
private theorem certP4237247711 : Nat.Prime 4237247711 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 29, 31, 53, 8893]
  · decide
  · simp [certP2, certP5, certP29, certP31, certP53, certP8893]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8474495423 : Nat.Prime 8474495423 := by
  apply prime_of_lucas_residues _ 5 [2, 4237247711]
  · decide
  · simp [certP2, certP4237247711]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP149036641757276386193 : Nat.Prime 149036641757276386193 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 19, 3733, 15497, 8474495423]
  · decide
  · simp [certP2, certP19, certP3733, certP15497, certP8474495423]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row204 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (204*q^2) := by
  apply repeatCertificate 204 2 102 241127 64 26112 9 [(5,1), (461,1), (8081,1), (149036641757276386193,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP461, certP8081, certP149036641757276386193]
  · decide +kernel
private theorem certP349 : Nat.Prime 349 := by norm_num
private theorem certP3491 : Nat.Prime 3491 := by norm_num
private theorem certP4363 : Nat.Prime 4363 := by norm_num
private theorem certP5099 : Nat.Prime 5099 := by norm_num
private theorem certP61922257 : Nat.Prime 61922257 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 11, 23, 5099]
  · decide
  · simp [certP2, certP3, certP11, certP23, certP5099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22663546063 : Nat.Prime 22663546063 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 61, 61922257]
  · decide
  · simp [certP2, certP3, certP61, certP61922257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP35899056963793 : Nat.Prime 35899056963793 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 11, 22663546063]
  · decide
  · simp [certP2, certP3, certP11, certP22663546063]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4041848772900181296116449 : Nat.Prime 4041848772900181296116449 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 2, 3, 7, 11, 3491, 4363, 35899056963793]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP3491, certP4363, certP35899056963793]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row205 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (205*q^2) := by
  apply repeatCertificate 205 1 205 482254 160 640625 6 [(2,4), (349,1), (4041848772900181296116449,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP349, certP4041848772900181296116449]
  · decide +kernel
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP1367 : Nat.Prime 1367 := by norm_num
private theorem certP1361533 : Nat.Prime 1361533 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 83, 1367]
  · decide
  · simp [certP2, certP3, certP83, certP1367]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP114368773 : Nat.Prime 114368773 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 1361533]
  · decide
  · simp [certP2, certP3, certP7, certP1361533]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP683401 : Nat.Prime 683401 := by norm_num
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP617 : Nat.Prime 617 := by norm_num
private theorem certP130189469 : Nat.Prime 130189469 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 29, 107, 617]
  · decide
  · simp [certP2, certP17, certP29, certP107, certP617]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4506590157077702989 : Nat.Prime 4506590157077702989 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 7, 67, 683401, 130189469]
  · decide
  · simp [certP2, certP3, certP7, certP67, certP683401, certP130189469]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row206 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (206*q^2) := by
  apply repeatCertificate 206 2 103 241127 102 103 1 [(2,4), (181,1), (114368773,1), (4506590157077702989,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP181, certP114368773, certP4506590157077702989]
  · decide +kernel
private theorem certP883 : Nat.Prime 883 := by norm_num
private theorem certP55663 : Nat.Prime 55663 := by norm_num
private theorem certP491504291 : Nat.Prime 491504291 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 883, 55663]
  · decide
  · simp [certP2, certP5, certP883, certP55663]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33422291789 : Nat.Prime 33422291789 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 491504291]
  · decide
  · simp [certP2, certP17, certP491504291]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP414269 : Nat.Prime 414269 := by norm_num
private theorem certP4971229 : Nat.Prime 4971229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 414269]
  · decide
  · simp [certP2, certP3, certP414269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP49712291 : Nat.Prime 49712291 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 4971229]
  · decide
  · simp [certP2, certP5, certP4971229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12328648169 : Nat.Prime 12328648169 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 31, 49712291]
  · decide
  · simp [certP2, certP31, certP49712291]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4243175497621069 : Nat.Prime 4243175497621069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 23, 29, 43, 12328648169]
  · decide
  · simp [certP2, certP3, certP23, certP29, certP43, certP12328648169]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row207 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (207*q^2) := by
  apply repeatCertificate 207 1 207 482254 132 16767 3 [(2,4), (233,1), (33422291789,1), (4243175497621069,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP233, certP33422291789, certP4243175497621069]
  · decide +kernel
private theorem certP226013 : Nat.Prime 226013 := by norm_num
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP467 : Nat.Prime 467 := by norm_num
private theorem certP63097 : Nat.Prime 63097 := by norm_num
private theorem certP32943322283 : Nat.Prime 32943322283 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 43, 467, 63097]
  · decide
  · simp [certP2, certP13, certP43, certP467, certP63097]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3157933696719466801 : Nat.Prime 3157933696719466801 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 5, 5, 17, 37, 127, 32943322283]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP37, certP127, certP32943322283]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row208 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (208*q^2) := by
  apply repeatCertificate 208 2 104 241127 96 6815744 7 [(29,1), (226013,1), (3157933696719466801,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP29, certP226013, certP3157933696719466801]
  · decide +kernel
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP409 : Nat.Prime 409 := by norm_num
private theorem certP4359941 : Nat.Prime 4359941 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 13, 41, 409]
  · decide
  · simp [certP2, certP5, certP13, certP41, certP409]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12330488660213 : Nat.Prime 12330488660213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 37, 97, 197, 4359941]
  · decide
  · simp [certP2, certP37, certP97, certP197, certP4359941]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP68141 : Nat.Prime 68141 := by norm_num
private theorem certP83059 : Nat.Prime 83059 := by norm_num
private theorem certP183394273 : Nat.Prime 183394273 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 23, 83059]
  · decide
  · simp [certP2, certP3, certP23, certP83059]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP171657039529 : Nat.Prime 171657039529 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 13, 183394273]
  · decide
  · simp [certP2, certP3, certP13, certP183394273]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP514662822544005917 : Nat.Prime 514662822544005917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 68141, 171657039529]
  · decide
  · simp [certP2, certP11, certP68141, certP171657039529]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row209 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (209*q^2) := by
  apply repeatCertificate 209 1 209 482254 180 209 1 [(2,4), (12330488660213,1), (514662822544005917,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP12330488660213, certP514662822544005917]
  · decide +kernel
private theorem certP6073 : Nat.Prime 6073 := by norm_num
private theorem certP12461797 : Nat.Prime 12461797 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 19, 6073]
  · decide
  · simp [certP2, certP3, certP19, certP6073]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP823 : Nat.Prime 823 := by norm_num
private theorem certP1381 : Nat.Prime 1381 := by norm_num
private theorem certP1762157 : Nat.Prime 1762157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 29, 1381]
  · decide
  · simp [certP2, certP11, certP29, certP1381]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP669619661 : Nat.Prime 669619661 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 19, 1762157]
  · decide
  · simp [certP2, certP5, certP19, certP1762157]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP96993068656529 : Nat.Prime 96993068656529 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 11, 823, 669619661]
  · decide
  · simp [certP2, certP11, certP823, certP669619661]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row210 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (210*q^2) := by
  apply repeatCertificate 210 2 105 241127 48 8505 5 [(2,4), (13,1), (37,1), (797,1), (12461797,1), (96993068656529,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP37, certP797, certP12461797, certP96993068656529]
  · decide +kernel
private theorem certP7519121 : Nat.Prime 7519121 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 5, 7, 29, 463]
  · decide
  · simp [certP2, certP5, certP7, certP29, certP463]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP281 : Nat.Prime 281 := by norm_num
private theorem certP18301 : Nat.Prime 18301 := by norm_num
private theorem certP1920521 : Nat.Prime 1920521 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 7, 19, 19, 19]
  · decide
  · simp [certP2, certP5, certP7, certP19]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP126754387 : Nat.Prime 126754387 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 11, 1920521]
  · decide
  · simp [certP2, certP3, certP11, certP1920521]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2667691841960051 : Nat.Prime 2667691841960051 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 5, 23, 18301, 126754387]
  · decide
  · simp [certP2, certP5, certP23, certP18301, certP126754387]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33463099634852166135841 : Nat.Prime 33463099634852166135841 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 3, 5, 31, 281, 2667691841960051]
  · decide
  · simp [certP2, certP3, certP5, certP31, certP281, certP2667691841960051]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row211 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (211*q^2) := by
  apply repeatCertificate 211 1 211 482254 210 211 1 [(2,4), (41,1), (7519121,1), (33463099634852166135841,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP7519121, certP33463099634852166135841]
  · decide +kernel
private theorem certP8069 : Nat.Prime 8069 := by norm_num
private theorem certP309457 : Nat.Prime 309457 := by norm_num
private theorem certP1481 : Nat.Prime 1481 := by norm_num
private theorem certP33149 : Nat.Prime 33149 := by norm_num
private theorem certP51787 : Nat.Prime 51787 := by norm_num
private theorem certP151273623271928501 : Nat.Prime 151273623271928501 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 5, 7, 17, 1481, 33149, 51787]
  · decide
  · simp [certP2, certP5, certP7, certP17, certP1481, certP33149, certP51787]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row212 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (212*q^2) := by
  apply repeatCertificate 212 2 106 241127 104 27136 9 [(17,1), (8069,1), (309457,1), (151273623271928501,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP8069, certP309457, certP151273623271928501]
  · decide +kernel
private theorem certP54193 : Nat.Prime 54193 := by norm_num
private theorem certP4552213 : Nat.Prime 4552213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 54193]
  · decide
  · simp [certP2, certP3, certP7, certP54193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP877 : Nat.Prime 877 := by norm_num
private theorem certP121343 : Nat.Prime 121343 := by norm_num
private theorem certP1277013733 : Nat.Prime 1277013733 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 877, 121343]
  · decide
  · simp [certP2, certP3, certP877, certP121343]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP307 : Nat.Prime 307 := by norm_num
private theorem certP5189 : Nat.Prime 5189 := by norm_num
private theorem certP18781741171 : Nat.Prime 18781741171 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 5, 131, 307, 5189]
  · decide
  · simp [certP2, certP3, certP5, certP131, certP307, certP5189]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP383752662480296021489 : Nat.Prime 383752662480296021489 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 1277013733, 18781741171]
  · decide
  · simp [certP2, certP1277013733, certP18781741171]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row213 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (213*q^2) := by
  apply repeatCertificate 213 1 213 482254 140 213 1 [(2,4), (17,1), (109,1), (4552213,1), (383752662480296021489,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP109, certP4552213, certP383752662480296021489]
  · decide +kernel
private theorem certP10369 : Nat.Prime 10369 := by norm_num
private theorem certP121853 : Nat.Prime 121853 := by norm_num
private theorem certP23395777 : Nat.Prime 23395777 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 3, 121853]
  · decide
  · simp [certP2, certP3, certP121853]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7229 : Nat.Prime 7229 := by norm_num
private theorem certP3701 : Nat.Prime 3701 := by norm_num
private theorem certP2575897 : Nat.Prime 2575897 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 29, 3701]
  · decide
  · simp [certP2, certP3, certP29, certP3701]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10303589 : Nat.Prime 10303589 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2575897]
  · decide
  · simp [certP2, certP2575897]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP144250247 : Nat.Prime 144250247 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 10303589]
  · decide
  · simp [certP2, certP7, certP10303589]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2019503459 : Nat.Prime 2019503459 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 144250247]
  · decide
  · simp [certP2, certP7, certP144250247]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17927560340276309 : Nat.Prime 17927560340276309 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 307, 7229, 2019503459]
  · decide
  · simp [certP2, certP307, certP7229, certP2019503459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row214 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (214*q^2) := by
  apply repeatCertificate 214 2 107 241127 106 107 1 [(2,4), (5,2), (10369,1), (23395777,1), (17927560340276309,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP10369, certP23395777, certP17927560340276309]
  · decide +kernel
private theorem certP7207 : Nat.Prime 7207 := by norm_num
private theorem certP2421553 : Nat.Prime 2421553 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 7, 7207]
  · decide
  · simp [certP2, certP3, certP7, certP7207]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP113453 : Nat.Prime 113453 := by norm_num
private theorem certP29497781 : Nat.Prime 29497781 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 13, 113453]
  · decide
  · simp [certP2, certP5, certP13, certP113453]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP991 : Nat.Prime 991 := by norm_num
private theorem certP1249 : Nat.Prime 1249 := by norm_num
private theorem certP145799 : Nat.Prime 145799 := by norm_num
private theorem certP1166393 : Nat.Prime 1166393 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 145799]
  · decide
  · simp [certP2, certP145799]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2332787 : Nat.Prime 2332787 := by
  apply prime_of_lucas_residues _ 2 [2, 1166393]
  · decide
  · simp [certP2, certP1166393]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17324568625999 : Nat.Prime 17324568625999 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 991, 1249, 2332787]
  · decide
  · simp [certP2, certP3, certP991, certP1249, certP2332787]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP74911434738819677 : Nat.Prime 74911434738819677 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 23, 47, 17324568625999]
  · decide
  · simp [certP2, certP23, certP47, certP17324568625999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row215 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (215*q^2) := by
  apply repeatCertificate 215 1 215 482254 168 215 1 [(2,4), (2421553,1), (29497781,1), (74911434738819677,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2421553, certP29497781, certP74911434738819677]
  · decide +kernel
private theorem certP661 : Nat.Prime 661 := by norm_num
private theorem certP709 : Nat.Prime 709 := by norm_num
private theorem certP100747 : Nat.Prime 100747 := by norm_num
private theorem certP285718493 : Nat.Prime 285718493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 709, 100747]
  · decide
  · simp [certP2, certP709, certP100747]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP360229 : Nat.Prime 360229 := by norm_num
private theorem certP125359693 : Nat.Prime 125359693 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 29, 360229]
  · decide
  · simp [certP2, certP3, certP29, certP360229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row216 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (216*q^2) := by
  apply repeatCertificate 216 2 108 241127 72 11609505792 8 [(13,1), (29,1), (661,1), (285718493,1), (125359693,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP29, certP661, certP285718493, certP125359693]
  · decide +kernel
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP4507 : Nat.Prime 4507 := by norm_num
private theorem certP338719079 : Nat.Prime 338719079 := by
  apply prime_of_lucas_residues _ 17 [2, 53, 709, 4507]
  · decide
  · simp [certP2, certP53, certP709, certP4507]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6096943423 : Nat.Prime 6096943423 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 338719079]
  · decide
  · simp [certP2, certP3, certP338719079]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24387773693 : Nat.Prime 24387773693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 6096943423]
  · decide
  · simp [certP2, certP6096943423]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP209851 : Nat.Prime 209851 := by norm_num
private theorem certP3643 : Nat.Prime 3643 := by norm_num
private theorem certP12071 : Nat.Prime 12071 := by norm_num
private theorem certP87949307 : Nat.Prime 87949307 := by
  apply prime_of_lucas_residues _ 2 [2, 3643, 12071]
  · decide
  · simp [certP2, certP3643, certP12071]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP58395575073585149 : Nat.Prime 58395575073585149 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 113, 209851, 87949307]
  · decide
  · simp [certP2, certP7, certP113, certP209851, certP87949307]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row217 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (217*q^2) := by
  apply repeatCertificate 217 1 217 482254 180 217 1 [(2,4), (41,1), (113,1), (24387773693,1), (58395575073585149,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP113, certP24387773693, certP58395575073585149]
  · decide +kernel
private theorem certP239 : Nat.Prime 239 := by norm_num
private theorem certP1152937 : Nat.Prime 1152937 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 67, 239]
  · decide
  · simp [certP2, certP3, certP67, certP239]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4611749 : Nat.Prime 4611749 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1152937]
  · decide
  · simp [certP2, certP1152937]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP25033 : Nat.Prime 25033 := by norm_num
private theorem certP50411 : Nat.Prime 50411 := by norm_num
private theorem certP941 : Nat.Prime 941 := by norm_num
private theorem certP1663 : Nat.Prime 1663 := by norm_num
private theorem certP21908363 : Nat.Prime 21908363 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 941, 1663]
  · decide
  · simp [certP2, certP7, certP941, certP1663]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP569617439 : Nat.Prime 569617439 := by
  apply prime_of_lucas_residues _ 19 [2, 13, 21908363]
  · decide
  · simp [certP2, certP13, certP21908363]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP347909950816797675989 : Nat.Prime 347909950816797675989 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 11, 11, 25033, 50411, 569617439]
  · decide
  · simp [certP2, certP11, certP25033, certP50411, certP569617439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row218 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (218*q^2) := by
  apply repeatCertificate 218 2 109 241127 108 109 1 [(2,4), (73,1), (4611749,1), (347909950816797675989,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP4611749, certP347909950816797675989]
  · decide +kernel
private theorem certP557 : Nat.Prime 557 := by norm_num
private theorem certP98737 : Nat.Prime 98737 := by norm_num
private theorem certP12243389 : Nat.Prime 12243389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 31, 98737]
  · decide
  · simp [certP2, certP31, certP98737]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17686662635513 : Nat.Prime 17686662635513 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 17, 67, 181, 557, 1481]
  · decide
  · simp [certP2, certP13, certP17, certP67, certP181, certP557, certP1481]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP866178763033403494229 : Nat.Prime 866178763033403494229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 12243389, 17686662635513]
  · decide
  · simp [certP2, certP12243389, certP17686662635513]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1929846284038422985142213 : Nat.Prime 1929846284038422985142213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 557, 866178763033403494229]
  · decide
  · simp [certP2, certP557, certP866178763033403494229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row219 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (219*q^2) := by
  apply repeatCertificate 219 1 219 482254 144 17739 5 [(2,4), (5,1), (41,1), (113,1), (1929846284038422985142213,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP41, certP113, certP1929846284038422985142213]
  · decide +kernel
private theorem certP863 : Nat.Prime 863 := by norm_num
private theorem certP1993 : Nat.Prime 1993 := by norm_num
private theorem certP5527 : Nat.Prime 5527 := by norm_num
private theorem certP5783 : Nat.Prime 5783 := by norm_num
private theorem certP255701129 : Nat.Prime 255701129 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5527, 5783]
  · decide
  · simp [certP2, certP5527, certP5783]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP76441852514551 : Nat.Prime 76441852514551 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 5, 5, 1993, 255701129]
  · decide
  · simp [certP2, certP3, certP5, certP1993, certP255701129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP227198333671878074773 : Nat.Prime 227198333671878074773 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 7, 41, 863, 76441852514551]
  · decide
  · simp [certP2, certP3, certP7, certP41, certP863, certP76441852514551]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP425315280633755755975057 : Nat.Prime 425315280633755755975057 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 3, 3, 13, 227198333671878074773]
  · decide
  · simp [certP2, certP3, certP13, certP227198333671878074773]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row220 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (220*q^2) := by
  apply repeatCertificate 220 2 110 241127 80 17600000 9 [(17,1), (425315280633755755975057,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP425315280633755755975057]
  · decide +kernel
private theorem certP179 : Nat.Prime 179 := by norm_num
private theorem certP619 : Nat.Prime 619 := by norm_num
private theorem certP534077 : Nat.Prime 534077 := by norm_num
private theorem certP337 : Nat.Prime 337 := by norm_num
private theorem certP66029 : Nat.Prime 66029 := by norm_num
private theorem certP180787403 : Nat.Prime 180787403 := by
  apply prime_of_lucas_residues _ 2 [2, 37, 37, 66029]
  · decide
  · simp [certP2, certP37, certP66029]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5970684771479 : Nat.Prime 5970684771479 := by
  apply prime_of_lucas_residues _ 14 [2, 7, 7, 337, 180787403]
  · decide
  · simp [certP2, certP7, certP337, certP180787403]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8479747879455824069430793 : Nat.Prime 8479747879455824069430793 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 179, 619, 534077, 5970684771479]
  · decide
  · simp [certP2, certP3, certP179, certP619, certP534077, certP5970684771479]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row221 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (221*q^2) := by
  apply repeatCertificate 221 1 221 482254 192 221 1 [(2,4), (37,1), (101,1), (257,1), (8479747879455824069430793,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP101, certP257, certP8479747879455824069430793]
  · decide +kernel
private theorem certP433 : Nat.Prime 433 := by norm_num
private theorem certP23189 : Nat.Prime 23189 := by norm_num
private theorem certP355361 : Nat.Prime 355361 := by norm_num
private theorem certP21321661 : Nat.Prime 21321661 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 5, 355361]
  · decide
  · simp [certP2, certP3, certP5, certP355361]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2557 : Nat.Prime 2557 := by norm_num
private theorem certP7559 : Nat.Prime 7559 := by norm_num
private theorem certP3733002716369 : Nat.Prime 3733002716369 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2557, 7559, 12071]
  · decide
  · simp [certP2, certP2557, certP7559, certP12071]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row222 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (222*q^2) := by
  apply repeatCertificate 222 2 111 241127 72 8991 5 [(2,4), (433,1), (23189,1), (21321661,1), (3733002716369,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP433, certP23189, certP21321661, certP3733002716369]
  · decide +kernel
private theorem certP6917 : Nat.Prime 6917 := by norm_num
private theorem certP51307 : Nat.Prime 51307 := by norm_num
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP223 : Nat.Prime 223 := by norm_num
private theorem certP109013 : Nat.Prime 109013 := by norm_num
private theorem certP1308157 : Nat.Prime 1308157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 109013]
  · decide
  · simp [certP2, certP3, certP109013]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP204072493 : Nat.Prime 204072493 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 13, 1308157]
  · decide
  · simp [certP2, certP3, certP13, certP1308157]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP775459147600561 : Nat.Prime 775459147600561 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 5, 71, 223, 204072493]
  · decide
  · simp [certP2, certP3, certP5, certP71, certP223, certP204072493]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP349015551315470092637 : Nat.Prime 349015551315470092637 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 53, 193, 775459147600561]
  · decide
  · simp [certP2, certP11, certP53, certP193, certP775459147600561]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP143255527130742592343412473 : Nat.Prime 143255527130742592343412473 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 51307, 349015551315470092637]
  · decide
  · simp [certP2, certP51307, certP349015551315470092637]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row223 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (223*q^2) := by
  apply repeatCertificate 223 1 223 482254 222 223 1 [(2,4), (13,1), (6917,1), (143255527130742592343412473,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP6917, certP143255527130742592343412473]
  · decide +kernel
private theorem certP210173 : Nat.Prime 210173 := by norm_num
private theorem certP201497 : Nat.Prime 201497 := by norm_num
private theorem certP1089695777 : Nat.Prime 1089695777 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 13, 13, 201497]
  · decide
  · simp [certP2, certP13, certP201497]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9619034482655683 : Nat.Prime 9619034482655683 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 210173, 1089695777]
  · decide
  · simp [certP2, certP3, certP7, certP210173, certP1089695777]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP271603057652265865189 : Nat.Prime 271603057652265865189 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 181, 9619034482655683]
  · decide
  · simp [certP2, certP3, certP13, certP181, certP9619034482655683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row224 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (224*q^2) := by
  apply repeatCertificate 224 2 112 241127 96 469762048 7 [(5,1), (281,1), (271603057652265865189,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP281, certP271603057652265865189]
  · decide +kernel
private theorem certP1493 : Nat.Prime 1493 := by norm_num
private theorem certP67493 : Nat.Prime 67493 := by norm_num
private theorem certP2329858361 : Nat.Prime 2329858361 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 863, 67493]
  · decide
  · simp [certP2, certP5, certP863, certP67493]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP47743 : Nat.Prime 47743 := by norm_num
private theorem certP443 : Nat.Prime 443 := by norm_num
private theorem certP1268753 : Nat.Prime 1268753 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 179, 443]
  · decide
  · simp [certP2, certP179, certP443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP484592595833 : Nat.Prime 484592595833 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 47743, 1268753]
  · decide
  · simp [certP2, certP47743, certP1268753]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row225 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (225*q^2) := by
  apply repeatCertificate 225 1 225 482254 120 11390625 3 [(2,4), (29,1), (1493,1), (2329858361,1), (484592595833,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP1493, certP2329858361, certP484592595833]
  · decide +kernel
private theorem certP180317 : Nat.Prime 180317 := by norm_num
private theorem certP28477 : Nat.Prime 28477 := by norm_num
private theorem certP66373 : Nat.Prime 66373 := by norm_num
private theorem certP394653859 : Nat.Prime 394653859 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 991, 66373]
  · decide
  · simp [certP2, certP3, certP991, certP66373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP851663027723 : Nat.Prime 851663027723 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 83, 394653859]
  · decide
  · simp [certP2, certP13, certP83, certP394653859]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1703326055447 : Nat.Prime 1703326055447 := by
  apply prime_of_lucas_residues _ 5 [2, 851663027723]
  · decide
  · simp [certP2, certP851663027723]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10320736866348045591359141 : Nat.Prime 10320736866348045591359141 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 59, 180317, 28477, 1703326055447]
  · decide
  · simp [certP2, certP5, certP59, certP180317, certP28477, certP1703326055447]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row226 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (226*q^2) := by
  apply repeatCertificate 226 2 113 241127 112 113 1 [(2,4), (13,1), (1009,1), (10320736866348045591359141,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP1009, certP10320736866348045591359141]
  · decide +kernel
private theorem certP94477 : Nat.Prime 94477 := by norm_num
private theorem certP42719 : Nat.Prime 42719 := by norm_num
private theorem certP9569057 : Nat.Prime 9569057 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 7, 42719]
  · decide
  · simp [certP2, certP7, certP42719]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2791 : Nat.Prime 2791 := by norm_num
private theorem certP2595631 : Nat.Prime 2595631 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 5, 31, 2791]
  · decide
  · simp [certP2, certP3, certP5, certP31, certP2791]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5042885349517 : Nat.Prime 5042885349517 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 101, 229, 2595631]
  · decide
  · simp [certP2, certP3, certP7, certP101, certP229, certP2595631]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20171541398069 : Nat.Prime 20171541398069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5042885349517]
  · decide
  · simp [certP2, certP5042885349517]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP140393928130560241 : Nat.Prime 140393928130560241 := by
  apply prime_of_lucas_residues _ 23 [2, 2, 2, 2, 3, 5, 29, 20171541398069]
  · decide
  · simp [certP2, certP3, certP5, certP29, certP20171541398069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row227 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (227*q^2) := by
  apply repeatCertificate 227 1 227 482254 226 227 1 [(2,4), (109,1), (94477,1), (9569057,1), (140393928130560241,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP109, certP94477, certP9569057, certP140393928130560241]
  · decide +kernel
private theorem certP1913 : Nat.Prime 1913 := by norm_num
private theorem certP9767 : Nat.Prime 9767 := by norm_num
private theorem certP7579193 : Nat.Prime 7579193 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 97, 9767]
  · decide
  · simp [certP2, certP97, certP9767]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1117 : Nat.Prime 1117 := by norm_num
private theorem certP3413 : Nat.Prime 3413 := by norm_num
private theorem certP22873927 : Nat.Prime 22873927 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 1117, 3413]
  · decide
  · simp [certP2, certP3, certP1117, certP3413]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP67935563191 : Nat.Prime 67935563191 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 5, 11, 22873927]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP22873927]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3715803564294937 : Nat.Prime 3715803564294937 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 43, 53, 67935563191]
  · decide
  · simp [certP2, certP3, certP43, certP53, certP67935563191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row228 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (228*q^2) := by
  apply repeatCertificate 228 2 114 241127 72 2363904 9 [(1913,1), (7579193,1), (3715803564294937,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP1913, certP7579193, certP3715803564294937]
  · decide +kernel
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP9461 : Nat.Prime 9461 := by norm_num
private theorem certP4283 : Nat.Prime 4283 := by norm_num
private theorem certP1216373 : Nat.Prime 1216373 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 71, 4283]
  · decide
  · simp [certP2, certP71, certP4283]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP601 : Nat.Prime 601 := by norm_num
private theorem certP6366251 : Nat.Prime 6366251 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 5, 5, 5, 11, 463]
  · decide
  · simp [certP2, certP5, certP11, certP463]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP43048589263 : Nat.Prime 43048589263 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 7, 23, 6366251]
  · decide
  · simp [certP2, certP3, certP7, certP23, certP6366251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP172194357053 : Nat.Prime 172194357053 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 43048589263]
  · decide
  · simp [certP2, certP43048589263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3311641874843297 : Nat.Prime 3311641874843297 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 601, 172194357053]
  · decide
  · simp [certP2, certP601, certP172194357053]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row229 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (229*q^2) := by
  apply repeatCertificate 229 1 229 482254 228 229 1 [(2,4), (5,2), (13,2), (89,1), (9461,1), (1216373,1), (3311641874843297,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP89, certP9461, certP1216373, certP3311641874843297]
  · decide +kernel
private theorem certP285953 : Nat.Prime 285953 := by norm_num
private theorem certP388621 : Nat.Prime 388621 := by norm_num
private theorem certP38862101 : Nat.Prime 38862101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 388621]
  · decide
  · simp [certP2, certP5, certP388621]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1963691 : Nat.Prime 1963691 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 131, 1499]
  · decide
  · simp [certP2, certP5, certP131, certP1499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4186589213 : Nat.Prime 4186589213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 41, 1963691]
  · decide
  · simp [certP2, certP13, certP41, certP1963691]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10399 : Nat.Prime 10399 := by norm_num
private theorem certP1996609 : Nat.Prime 1996609 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 3, 10399]
  · decide
  · simp [certP2, certP3, certP10399]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row230 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (230*q^2) := by
  apply repeatCertificate 230 2 115 241127 88 115 1 [(2,4), (285953,1), (38862101,1), (4186589213,1), (1996609,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP285953, certP38862101, certP4186589213, certP1996609]
  · decide +kernel
private theorem certP12601 : Nat.Prime 12601 := by norm_num
private theorem certP8763841 : Nat.Prime 8763841 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 2, 3, 3, 5, 17, 179]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP179]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9815501921 : Nat.Prime 9815501921 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 2, 5, 7, 8763841]
  · decide
  · simp [certP2, certP5, certP7, certP8763841]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP78524015369 : Nat.Prime 78524015369 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 9815501921]
  · decide
  · simp [certP2, certP9815501921]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP479 : Nat.Prime 479 := by norm_num
private theorem certP5381 : Nat.Prime 5381 := by norm_num
private theorem certP393521 : Nat.Prime 393521 := by norm_num
private theorem certP32457599487329 : Nat.Prime 32457599487329 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 479, 5381, 393521]
  · decide
  · simp [certP2, certP479, certP5381, certP393521]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row231 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (231*q^2) := by
  apply repeatCertificate 231 1 231 482254 120 18711 5 [(2,4), (12601,1), (78524015369,1), (32457599487329,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP12601, certP78524015369, certP32457599487329]
  · decide +kernel
private theorem certP1515899521 : Nat.Prime 1515899521 := by
  apply prime_of_lucas_residues _ 23 [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 17, 113, 137]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP113, certP137]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP195929 : Nat.Prime 195929 := by norm_num
private theorem certP2351149 : Nat.Prime 2351149 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 195929]
  · decide
  · simp [certP2, certP3, certP195929]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2772766443277 : Nat.Prime 2772766443277 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 17, 41, 47, 2351149]
  · decide
  · simp [certP2, certP3, certP17, certP41, certP47, certP2351149]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP453949414906515620794237 : Nat.Prime 453949414906515620794237 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 3, 1515899521, 2772766443277]
  · decide
  · simp [certP2, certP3, certP1515899521, certP2772766443277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row232 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (232*q^2) := by
  apply repeatCertificate 232 2 116 241127 112 475136 7 [(1229,1), (453949414906515620794237,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP1229, certP453949414906515620794237]
  · decide +kernel
private theorem certP7013 : Nat.Prime 7013 := by norm_num
private theorem certP322193 : Nat.Prime 322193 := by norm_num
private theorem certP17123 : Nat.Prime 17123 := by norm_num
private theorem certP4019 : Nat.Prime 4019 := by norm_num
private theorem certP35495809 : Nat.Prime 35495809 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 2, 3, 23, 4019]
  · decide
  · simp [certP2, certP3, certP23, certP4019]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP544584084806273 : Nat.Prime 544584084806273 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 7, 17123, 35495809]
  · decide
  · simp [certP2, certP7, certP17123, certP35495809]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row233 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (233*q^2) := by
  apply repeatCertificate 233 1 233 482254 232 233 1 [(2,4), (37,1), (569,1), (593,1), (7013,1), (322193,1), (544584084806273,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP569, certP593, certP7013, certP322193, certP544584084806273]
  · decide +kernel
private theorem certP72977 : Nat.Prime 72977 := by norm_num
private theorem certP76249 : Nat.Prime 76249 := by norm_num
private theorem certP602909 : Nat.Prime 602909 := by norm_num
private theorem certP3943 : Nat.Prime 3943 := by norm_num
private theorem certP11395271 : Nat.Prime 11395271 := by
  apply prime_of_lucas_residues _ 23 [2, 5, 17, 17, 3943]
  · decide
  · simp [certP2, certP5, certP17, certP3943]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP136743253 : Nat.Prime 136743253 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 11395271]
  · decide
  · simp [certP2, certP3, certP11395271]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row234 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (234*q^2) := by
  apply repeatCertificate 234 2 117 241127 72 767637 5 [(2,4), (5,2), (72977,1), (76249,1), (602909,1), (136743253,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP72977, certP76249, certP602909, certP136743253]
  · decide +kernel
private theorem certP42773 : Nat.Prime 42773 := by norm_num
private theorem certP486509 : Nat.Prime 486509 := by norm_num
private theorem certP14813 : Nat.Prime 14813 := by norm_num
private theorem certP4206893 : Nat.Prime 4206893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 71, 14813]
  · decide
  · simp [certP2, certP71, certP14813]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP2203 : Nat.Prime 2203 := by norm_num
private theorem certP1402165441 : Nat.Prime 1402165441 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 3, 3, 5, 13, 17, 2203]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP17, certP2203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP87747513297781 : Nat.Prime 87747513297781 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 7, 149, 1402165441]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP149, certP1402165441]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row235 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (235*q^2) := by
  apply repeatCertificate 235 1 235 482254 184 235 1 [(2,4), (42773,1), (486509,1), (4206893,1), (87747513297781,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP42773, certP486509, certP4206893, certP87747513297781]
  · decide +kernel
private theorem certP323201 : Nat.Prime 323201 := by norm_num
private theorem certP397 : Nat.Prime 397 := by norm_num
private theorem certP16683529 : Nat.Prime 16683529 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 17, 103, 397]
  · decide
  · simp [certP2, certP3, certP17, certP103, certP397]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3167 : Nat.Prime 3167 := by norm_num
private theorem certP6991 : Nat.Prime 6991 := by norm_num
private theorem certP207677861861 : Nat.Prime 207677861861 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 67, 3167, 6991]
  · decide
  · simp [certP2, certP5, certP7, certP67, certP3167, certP6991]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row236 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (236*q^2) := by
  apply repeatCertificate 236 2 118 241127 116 241664 12 [(5,1), (13,1), (17,1), (323201,1), (16683529,1), (207677861861,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP13, certP17, certP323201, certP16683529, certP207677861861]
  · decide +kernel
private theorem certP857 : Nat.Prime 857 := by norm_num
private theorem certP18289 : Nat.Prime 18289 := by norm_num
private theorem certP419 : Nat.Prime 419 := by norm_num
private theorem certP2861 : Nat.Prime 2861 := by norm_num
private theorem certP134261009 : Nat.Prime 134261009 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 419, 2861]
  · decide
  · simp [certP2, certP7, certP419, certP2861]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6547 : Nat.Prime 6547 := by norm_num
private theorem certP1749031051 : Nat.Prime 1749031051 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 5, 5, 13, 137, 6547]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP137, certP6547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP83953490449 : Nat.Prime 83953490449 := by
  apply prime_of_lucas_residues _ 29 [2, 2, 2, 2, 3, 1749031051]
  · decide
  · simp [certP2, certP3, certP1749031051]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP135260164041055236493 : Nat.Prime 135260164041055236493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 134261009, 83953490449]
  · decide
  · simp [certP2, certP3, certP134261009, certP83953490449]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row237 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (237*q^2) := by
  apply repeatCertificate 237 1 237 482254 156 19197 5 [(2,4), (29,1), (857,1), (18289,1), (135260164041055236493,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP857, certP18289, certP135260164041055236493]
  · decide +kernel
private theorem certP26153 : Nat.Prime 26153 := by norm_num
private theorem certP4013 : Nat.Prime 4013 := by norm_num
private theorem certP425197 : Nat.Prime 425197 := by norm_num
private theorem certP457 : Nat.Prime 457 := by norm_num
private theorem certP12721 : Nat.Prime 12721 := by norm_num
private theorem certP453452767 : Nat.Prime 453452767 := by
  apply prime_of_lucas_residues _ 21 [2, 3, 13, 457, 12721]
  · decide
  · simp [certP2, certP3, certP13, certP457, certP12721]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15709885238015370355249 : Nat.Prime 15709885238015370355249 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 3, 3, 3, 47, 4013, 425197, 453452767]
  · decide
  · simp [certP2, certP3, certP47, certP4013, certP425197, certP453452767]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row238 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (238*q^2) := by
  apply repeatCertificate 238 2 119 241127 96 119 1 [(2,4), (281,1), (26153,1), (15709885238015370355249,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP281, certP26153, certP15709885238015370355249]
  · decide +kernel
private theorem certP521 : Nat.Prime 521 := by norm_num
private theorem certP1259 : Nat.Prime 1259 := by norm_num
private theorem certP1907 : Nat.Prime 1907 := by norm_num
private theorem certP227659372487 : Nat.Prime 227659372487 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 13, 521, 1259, 1907]
  · decide
  · simp [certP2, certP7, certP13, certP521, certP1259, certP1907]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7759 : Nat.Prime 7759 := by norm_num
private theorem certP102279139 : Nat.Prime 102279139 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 13, 13, 13, 7759]
  · decide
  · simp [certP2, certP3, certP13, certP7759]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3740208195367849 : Nat.Prime 3740208195367849 := by
  apply prime_of_lucas_residues _ 22 [2, 2, 2, 3, 17, 47, 1907, 102279139]
  · decide
  · simp [certP2, certP3, certP17, certP47, certP1907, certP102279139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3402567829109804097085981970149 : Nat.Prime 3402567829109804097085981970149 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 37, 227659372487, 3740208195367849]
  · decide
  · simp [certP2, certP3, certP37, certP227659372487, certP3740208195367849]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row239 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (239*q^2) := by
  apply repeatCertificate 239 1 239 482254 238 239 1 [(2,4), (5,1), (3402567829109804097085981970149,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP3402567829109804097085981970149]
  · decide +kernel
private theorem certP625169 : Nat.Prime 625169 := by norm_num
private theorem certP123203 : Nat.Prime 123203 := by norm_num
private theorem certP2464061 : Nat.Prime 2464061 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 123203]
  · decide
  · simp [certP2, certP5, certP123203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP263 : Nat.Prime 263 := by norm_num
private theorem certP264841001 : Nat.Prime 264841001 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 5, 19, 53, 263]
  · decide
  · simp [certP2, certP5, certP19, certP53, certP263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12712368049 : Nat.Prime 12712368049 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 264841001]
  · decide
  · simp [certP2, certP3, certP264841001]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row240 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (240*q^2) := by
  apply repeatCertificate 240 2 120 241127 64 7864320 7 [(17,1), (53,1), (625169,1), (2464061,1), (12712368049,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP53, certP625169, certP2464061, certP12712368049]
  · decide +kernel
private theorem certP707669 : Nat.Prime 707669 := by norm_num
private theorem certP3702524209 : Nat.Prime 3702524209 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 109, 707669]
  · decide
  · simp [certP2, certP3, certP109, certP707669]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1471 : Nat.Prime 1471 := by norm_num
private theorem certP1209163 : Nat.Prime 1209163 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 137, 1471]
  · decide
  · simp [certP2, certP3, certP137, certP1471]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19346609 : Nat.Prime 19346609 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 1209163]
  · decide
  · simp [certP2, certP1209163]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13902949 : Nat.Prime 13902949 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 23, 29, 193]
  · decide
  · simp [certP2, certP3, certP23, certP29, certP193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP583923859 : Nat.Prime 583923859 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 7, 13902949]
  · decide
  · simp [certP2, certP3, certP7, certP13902949]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP293720611231947407 : Nat.Prime 293720611231947407 := by
  apply prime_of_lucas_residues _ 5 [2, 13, 19346609, 583923859]
  · decide
  · simp [certP2, certP13, certP19346609, certP583923859]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14098589339133475537 : Nat.Prime 14098589339133475537 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 293720611231947407]
  · decide
  · simp [certP2, certP3, certP293720611231947407]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row241 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (241*q^2) := by
  apply repeatCertificate 241 1 241 482254 240 241 1 [(2,4), (337,1), (3702524209,1), (14098589339133475537,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP337, certP3702524209, certP14098589339133475537]
  · decide +kernel
private theorem certP18542129 : Nat.Prime 18542129 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 11, 137, 769]
  · decide
  · simp [certP2, certP11, certP137, certP769]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3109 : Nat.Prime 3109 := by norm_num
private theorem certP77977 : Nat.Prime 77977 := by norm_num
private theorem certP67499 : Nat.Prime 67499 := by norm_num
private theorem certP42807742255770313 : Nat.Prime 42807742255770313 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 109, 3109, 77977, 67499]
  · decide
  · simp [certP2, certP3, certP109, certP3109, certP77977, certP67499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row242 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (242*q^2) := by
  apply repeatCertificate 242 2 121 241127 110 1771561 3 [(2,4), (13,1), (18542129,1), (42807742255770313,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP18542129, certP42807742255770313]
  · decide +kernel
private theorem certP10061 : Nat.Prime 10061 := by norm_num
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP17093 : Nat.Prime 17093 := by norm_num
private theorem certP1129 : Nat.Prime 1129 := by norm_num
private theorem certP26321507 : Nat.Prime 26321507 := by
  apply prime_of_lucas_residues _ 2 [2, 1129, 11657]
  · decide
  · simp [certP2, certP1129, certP11657]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3811667334247273 : Nat.Prime 3811667334247273 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 353, 17093, 26321507]
  · decide
  · simp [certP2, certP3, certP353, certP17093, certP26321507]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP320180056076770933 : Nat.Prime 320180056076770933 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 7, 3811667334247273]
  · decide
  · simp [certP2, certP3, certP7, certP3811667334247273]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row243 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (243*q^2) := by
  apply repeatCertificate 243 1 243 482254 162 10460353203 5 [(2,4), (41,1), (10061,1), (320180056076770933,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP10061, certP320180056076770933]
  · decide +kernel
private theorem certP3821 : Nat.Prime 3821 := by norm_num
private theorem certP222107 : Nat.Prime 222107 := by norm_num
private theorem certP3394683389 : Nat.Prime 3394683389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3821, 222107]
  · decide
  · simp [certP2, certP3821, certP222107]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP34259 : Nat.Prime 34259 := by norm_num
private theorem certP86127127 : Nat.Prime 86127127 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 419, 34259]
  · decide
  · simp [certP2, certP3, certP419, certP34259]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP344508509 : Nat.Prime 344508509 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 86127127]
  · decide
  · simp [certP2, certP86127127]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP293 : Nat.Prime 293 := by norm_num
private theorem certP17729 : Nat.Prime 17729 := by norm_num
private theorem certP2420682203 : Nat.Prime 2420682203 := by
  apply prime_of_lucas_residues _ 2 [2, 233, 293, 17729]
  · decide
  · simp [certP2, certP233, certP293, certP17729]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3335782466073461309 : Nat.Prime 3335782466073461309 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 344508509, 2420682203]
  · decide
  · simp [certP2, certP344508509, certP2420682203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row244 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (244*q^2) := by
  apply repeatCertificate 244 2 122 241127 120 31232 9 [(3394683389,1), (3335782466073461309,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP3394683389, certP3335782466073461309]
  · decide +kernel
private theorem certP15797 : Nat.Prime 15797 := by norm_num
private theorem certP1706077 : Nat.Prime 1706077 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 15797]
  · decide
  · simp [certP2, certP3, certP15797]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5981 : Nat.Prime 5981 := by norm_num
private theorem certP24406819 : Nat.Prime 24406819 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 23, 47, 53, 71]
  · decide
  · simp [certP2, certP3, certP23, certP47, certP53, certP71]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP124372561142029 : Nat.Prime 124372561142029 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 71, 5981, 24406819]
  · decide
  · simp [certP2, certP3, certP71, certP5981, certP24406819]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1834246531722643693 : Nat.Prime 1834246531722643693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1229, 124372561142029]
  · decide
  · simp [certP2, certP3, certP1229, certP124372561142029]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row245 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (245*q^2) := by
  apply repeatCertificate 245 1 245 482254 168 588245 3 [(2,4), (29,2), (1706077,1), (1834246531722643693,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP1706077, certP1834246531722643693]
  · decide +kernel
private theorem certP18773 : Nat.Prime 18773 := by norm_num
private theorem certP739 : Nat.Prime 739 := by norm_num
private theorem certP577 : Nat.Prime 577 := by norm_num
private theorem certP43661 : Nat.Prime 43661 := by norm_num
private theorem certP352693559 : Nat.Prime 352693559 := by
  apply prime_of_lucas_residues _ 7 [2, 7, 577, 43661]
  · decide
  · simp [certP2, certP7, certP577, certP43661]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27510097603 : Nat.Prime 27510097603 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 13, 352693559]
  · decide
  · simp [certP2, certP3, certP13, certP352693559]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1585737046032127 : Nat.Prime 1585737046032127 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 13, 739, 27510097603]
  · decide
  · simp [certP2, certP3, certP13, certP739, certP27510097603]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4202881867440838300357 : Nat.Prime 4202881867440838300357 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 11, 23, 97, 1585737046032127]
  · decide
  · simp [certP2, certP3, certP11, certP23, certP97, certP1585737046032127]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row246 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (246*q^2) := by
  apply repeatCertificate 246 2 123 241127 80 123 1 [(2,4), (17,1), (73,1), (18773,1), (4202881867440838300357,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP73, certP18773, certP4202881867440838300357]
  · decide +kernel
private theorem certP613 : Nat.Prime 613 := by norm_num
private theorem certP633407 : Nat.Prime 633407 := by norm_num
private theorem certP430716761 : Nat.Prime 430716761 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 17, 633407]
  · decide
  · simp [certP2, certP5, certP17, certP633407]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1109 : Nat.Prime 1109 := by norm_num
private theorem certP2071613 : Nat.Prime 2071613 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 467, 1109]
  · decide
  · simp [certP2, certP467, certP1109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP165729041 : Nat.Prime 165729041 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 2071613]
  · decide
  · simp [certP2, certP5, certP2071613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP56614823 : Nat.Prime 56614823 := by
  apply prime_of_lucas_residues _ 5 [2, 11, 23, 127, 881]
  · decide
  · simp [certP2, certP11, certP23, certP127, certP881]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP339688939 : Nat.Prime 339688939 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 56614823]
  · decide
  · simp [certP2, certP3, certP56614823]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP450370576790219993 : Nat.Prime 450370576790219993 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 165729041, 339688939]
  · decide
  · simp [certP2, certP165729041, certP339688939]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row247 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (247*q^2) := by
  apply repeatCertificate 247 1 247 482254 216 247 1 [(2,4), (109,1), (613,1), (430716761,1), (450370576790219993,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP109, certP613, certP430716761, certP450370576790219993]
  · decide +kernel
private theorem certP174337 : Nat.Prime 174337 := by norm_num
private theorem certP3547 : Nat.Prime 3547 := by norm_num
private theorem certP389173 : Nat.Prime 389173 := by norm_num
private theorem certP1733 : Nat.Prime 1733 := by norm_num
private theorem certP2384609 : Nat.Prime 2384609 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 43, 1733]
  · decide
  · simp [certP2, certP43, certP1733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28615309 : Nat.Prime 28615309 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 2384609]
  · decide
  · simp [certP2, certP3, certP2384609]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP158001904554495917 : Nat.Prime 158001904554495917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3547, 389173, 28615309]
  · decide
  · simp [certP2, certP3547, certP389173, certP28615309]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row248 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (248*q^2) := by
  apply repeatCertificate 248 2 124 241127 120 2031616 8 [(29,1), (229,1), (174337,1), (158001904554495917,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP29, certP229, certP174337, certP158001904554495917]
  · decide +kernel
private theorem certP6317 : Nat.Prime 6317 := by norm_num
private theorem certP2777 : Nat.Prime 2777 := by norm_num
private theorem certP59197 : Nat.Prime 59197 := by norm_num
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP53997607 : Nat.Prime 53997607 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 13, 23, 79, 127]
  · decide
  · simp [certP2, certP3, certP13, certP23, certP79, certP127]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP971956927 : Nat.Prime 971956927 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 53997607]
  · decide
  · simp [certP2, certP3, certP53997607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1726108026228571 : Nat.Prime 1726108026228571 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 59197, 971956927]
  · decide
  · simp [certP2, certP3, certP5, certP59197, certP971956927]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP613555454571102933377 : Nat.Prime 613555454571102933377 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2777, 1726108026228571]
  · decide
  · simp [certP2, certP2777, certP1726108026228571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row249 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (249*q^2) := by
  apply repeatCertificate 249 1 249 482254 164 249 1 [(2,4), (5,1), (53,1), (61,1), (97,1), (6317,1), (613555454571102933377,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP53, certP61, certP97, certP6317, certP613555454571102933377]
  · decide +kernel
private theorem certP5491753 : Nat.Prime 5491753 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 7, 97, 337]
  · decide
  · simp [certP2, certP3, certP7, certP97, certP337]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP55243 : Nat.Prime 55243 := by norm_num
private theorem certP182047 : Nat.Prime 182047 := by norm_num
private theorem certP59435820508111 : Nat.Prime 59435820508111 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 5, 197, 55243, 182047]
  · decide
  · simp [certP2, certP3, certP5, certP197, certP55243, certP182047]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8083271589103097 : Nat.Prime 8083271589103097 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 59435820508111]
  · decide
  · simp [certP2, certP17, certP59435820508111]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP64666172712824777 : Nat.Prime 64666172712824777 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 8083271589103097]
  · decide
  · simp [certP2, certP8083271589103097]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row250 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (250*q^2) := by
  apply repeatCertificate 250 2 125 241127 100 48828125 4 [(2,4), (5491753,1), (64666172712824777,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5491753, certP64666172712824777]
  · decide +kernel
private theorem certP3121 : Nat.Prime 3121 := by norm_num
private theorem certP54869 : Nat.Prime 54869 := by norm_num
private theorem certP63018582833 : Nat.Prime 63018582833 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 23, 3121, 54869]
  · decide
  · simp [certP2, certP23, certP3121, certP54869]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8231 : Nat.Prime 8231 := by norm_num
private theorem certP8969 : Nat.Prime 8969 := by norm_num
private theorem certP1997 : Nat.Prime 1997 := by norm_num
private theorem certP81385739 : Nat.Prime 81385739 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 41, 71, 1997]
  · decide
  · simp [certP2, certP7, certP41, certP71, certP1997]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP328624927967140220617 : Nat.Prime 328624927967140220617 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 43, 53, 8231, 8969, 81385739]
  · decide
  · simp [certP2, certP3, certP43, certP53, certP8231, certP8969, certP81385739]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row251 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (251*q^2) := by
  apply repeatCertificate 251 1 251 482254 250 251 1 [(2,4), (63018582833,1), (328624927967140220617,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP63018582833, certP328624927967140220617]
  · decide +kernel
private theorem certP73309 : Nat.Prime 73309 := by norm_num
private theorem certP224069 : Nat.Prime 224069 := by norm_num
private theorem certP18379 : Nat.Prime 18379 := by norm_num
private theorem certP236893 : Nat.Prime 236893 := by norm_num
private theorem certP2842717 : Nat.Prime 2842717 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 236893]
  · decide
  · simp [certP2, certP3, certP236893]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11370869 : Nat.Prime 11370869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2842717]
  · decide
  · simp [certP2, certP2842717]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4179704027021 : Nat.Prime 4179704027021 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 18379, 11370869]
  · decide
  · simp [certP2, certP5, certP18379, certP11370869]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row252 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (252*q^2) := by
  apply repeatCertificate 252 2 126 241127 72 211631616 9 [(13,1), (73309,1), (224069,1), (4179704027021,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP73309, certP224069, certP4179704027021]
  · decide +kernel
private theorem certP464213 : Nat.Prime 464213 := by norm_num
private theorem certP83299 : Nat.Prime 83299 := by norm_num
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP2153 : Nat.Prime 2153 := by norm_num
private theorem certP19506181 : Nat.Prime 19506181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 151, 2153]
  · decide
  · simp [certP2, certP3, certP5, certP151, certP2153]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4096532084173 : Nat.Prime 4096532084173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 37, 43, 19506181]
  · decide
  · simp [certP2, certP3, certP11, certP37, certP43, certP19506181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16386128336693 : Nat.Prime 16386128336693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 4096532084173]
  · decide
  · simp [certP2, certP4096532084173]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP229405796713703 : Nat.Prime 229405796713703 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 16386128336693]
  · decide
  · simp [certP2, certP7, certP16386128336693]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2063801533729112589277 : Nat.Prime 2063801533729112589277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 83299, 229405796713703]
  · decide
  · simp [certP2, certP3, certP83299, certP229405796713703]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row253 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (253*q^2) := by
  apply repeatCertificate 253 1 253 482254 220 3704173 5 [(2,4), (464213,1), (2063801533729112589277,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP464213, certP2063801533729112589277]
  · decide +kernel
private theorem certP233021 : Nat.Prime 233021 := by norm_num
private theorem certP1201 : Nat.Prime 1201 := by norm_num
private theorem certP5653 : Nat.Prime 5653 := by norm_num
private theorem certP18427 : Nat.Prime 18427 := by norm_num
private theorem certP1732139 : Nat.Prime 1732139 := by
  apply prime_of_lucas_residues _ 2 [2, 47, 18427]
  · decide
  · simp [certP2, certP47, certP18427]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5816318369599 : Nat.Prime 5816318369599 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 11, 5653, 1732139]
  · decide
  · simp [certP2, certP3, certP11, certP5653, certP1732139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP72871675711219778369 : Nat.Prime 72871675711219778369 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 163, 1201, 5816318369599]
  · decide
  · simp [certP2, certP163, certP1201, certP5816318369599]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row254 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (254*q^2) := by
  apply repeatCertificate 254 2 127 241127 126 127 1 [(2,4), (5,1), (2549,1), (233021,1), (72871675711219778369,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP2549, certP233021, certP72871675711219778369]
  · decide +kernel
private theorem certP1693 : Nat.Prime 1693 := by norm_num
private theorem certP437501 : Nat.Prime 437501 := by norm_num
private theorem certP55927 : Nat.Prime 55927 := by norm_num
private theorem certP7573 : Nat.Prime 7573 := by norm_num
private theorem certP88339 : Nat.Prime 88339 := by norm_num
private theorem certP167247811751 : Nat.Prime 167247811751 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 5, 5, 7573, 88339]
  · decide
  · simp [certP2, certP5, certP7573, certP88339]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP56122010206789063 : Nat.Prime 56122010206789063 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 55927, 167247811751]
  · decide
  · simp [certP2, certP3, certP55927, certP167247811751]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3601535253193721247428475215761 : Nat.Prime 3601535253193721247428475215761 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 5, 19, 19, 1693, 437501, 56122010206789063]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP1693, certP437501, certP56122010206789063]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row255 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (255*q^2) := by
  apply repeatCertificate 255 1 255 482254 128 255 1 [(2,4), (3601535253193721247428475215761,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP3601535253193721247428475215761]
  · decide +kernel
private theorem certP1361 : Nat.Prime 1361 := by norm_num
private theorem certP101161 : Nat.Prime 101161 := by norm_num
private theorem certP2221 : Nat.Prime 2221 := by norm_num
private theorem certP30389 : Nat.Prime 30389 := by norm_num
private theorem certP2159807009 : Nat.Prime 2159807009 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2221, 30389]
  · decide
  · simp [certP2, certP2221, certP30389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row256 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (256*q^2) := by
  apply repeatCertificate 256 2 128 241127 128 34359738368 5 [(37,1), (1229,1), (1361,1), (101161,1), (2159807009,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP37, certP1229, certP1361, certP101161, certP2159807009]
  · decide +kernel
theorem range193_256 (s : ℕ) (lo : 193 ≤ s) (hi : s ≤ 256) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row193
  · exact row194
  · exact row195
  · exact row196
  · exact row197
  · exact row198
  · exact row199
  · exact row200
  · exact row201
  · exact row202
  · exact row203
  · exact row204
  · exact row205
  · exact row206
  · exact row207
  · exact row208
  · exact row209
  · exact row210
  · exact row211
  · exact row212
  · exact row213
  · exact row214
  · exact row215
  · exact row216
  · exact row217
  · exact row218
  · exact row219
  · exact row220
  · exact row221
  · exact row222
  · exact row223
  · exact row224
  · exact row225
  · exact row226
  · exact row227
  · exact row228
  · exact row229
  · exact row230
  · exact row231
  · exact row232
  · exact row233
  · exact row234
  · exact row235
  · exact row236
  · exact row237
  · exact row238
  · exact row239
  · exact row240
  · exact row241
  · exact row242
  · exact row243
  · exact row244
  · exact row245
  · exact row246
  · exact row247
  · exact row248
  · exact row249
  · exact row250
  · exact row251
  · exact row252
  · exact row253
  · exact row254
  · exact row255
  · exact row256
end TotientCounterexample.RepeatedRange_193_256
#print axioms TotientCounterexample.RepeatedRange_193_256.range193_256
