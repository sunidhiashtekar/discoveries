import Repeated
namespace TotientCounterexample.RepeatedRange_641_704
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
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP271 : Nat.Prime 271 := by norm_num
private theorem certP25053409 : Nat.Prime 25053409 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 3, 3, 107, 271]
  · decide
  · simp [certP2, certP3, certP107, certP271]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP356467 : Nat.Prime 356467 := by norm_num
private theorem certP2138803 : Nat.Prime 2138803 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 356467]
  · decide
  · simp [certP2, certP3, certP356467]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP85552121 : Nat.Prime 85552121 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 2138803]
  · decide
  · simp [certP2, certP5, certP2138803]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP109387 : Nat.Prime 109387 := by norm_num
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP29179 : Nat.Prime 29179 := by norm_num
private theorem certP939797233 : Nat.Prime 939797233 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 11, 61, 29179]
  · decide
  · simp [certP2, certP3, certP11, certP61, certP29179]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22555133593 : Nat.Prime 22555133593 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 939797233]
  · decide
  · simp [certP2, certP3, certP939797233]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP414496050920698489 : Nat.Prime 414496050920698489 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 7, 109387, 22555133593]
  · decide
  · simp [certP2, certP3, certP7, certP109387, certP22555133593]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row641 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (641*q^2) := by
  apply repeatCertificate 641 1 641 482254 640 641 1 [(2,4), (25053409,1), (85552121,1), (414496050920698489,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP25053409, certP85552121, certP414496050920698489]
  · decide +kernel
private theorem certP541 : Nat.Prime 541 := by norm_num
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP111641 : Nat.Prime 111641 := by norm_num
private theorem certP556642027 : Nat.Prime 556642027 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 277, 111641]
  · decide
  · simp [certP2, certP3, certP277, certP111641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP59024093974973 : Nat.Prime 59024093974973 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 7, 541, 556642027]
  · decide
  · simp [certP2, certP7, certP541, certP556642027]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP673 : Nat.Prime 673 := by norm_num
private theorem certP26683 : Nat.Prime 26683 := by norm_num
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP3762001 : Nat.Prime 3762001 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 3, 5, 5, 5, 11, 19]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP19]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP218196059 : Nat.Prime 218196059 := by
  apply prime_of_lucas_residues _ 2 [2, 29, 3762001]
  · decide
  · simp [certP2, certP29, certP3762001]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP78365808453317621 : Nat.Prime 78365808453317621 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 673, 26683, 218196059]
  · decide
  · simp [certP2, certP5, certP673, certP26683, certP218196059]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row642 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (642*q^2) := by
  apply repeatCertificate 642 2 321 241127 212 321 1 [(2,4), (59024093974973,1), (78365808453317621,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP59024093974973, certP78365808453317621]
  · decide +kernel
private theorem certP64969 : Nat.Prime 64969 := by norm_num
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP373 : Nat.Prime 373 := by norm_num
private theorem certP65111 : Nat.Prime 65111 := by norm_num
private theorem certP48572807 : Nat.Prime 48572807 := by
  apply prime_of_lucas_residues _ 5 [2, 373, 65111]
  · decide
  · simp [certP2, certP373, certP65111]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP388582457 : Nat.Prime 388582457 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 48572807]
  · decide
  · simp [certP2, certP48572807]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP63727522949 : Nat.Prime 63727522949 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 41, 388582457]
  · decide
  · simp [certP2, certP41, certP388582457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP43609 : Nat.Prime 43609 := by norm_num
private theorem certP1482707 : Nat.Prime 1482707 := by
  apply prime_of_lucas_residues _ 2 [2, 17, 43609]
  · decide
  · simp [certP2, certP17, certP43609]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP204613567 : Nat.Prime 204613567 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 23, 1482707]
  · decide
  · simp [certP2, certP3, certP23, certP1482707]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP143651 : Nat.Prime 143651 := by norm_num
private theorem certP265467049 : Nat.Prime 265467049 := by
  apply prime_of_lucas_residues _ 38 [2, 2, 2, 3, 7, 11, 143651]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP143651]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP217272639267415133 : Nat.Prime 217272639267415133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 204613567, 265467049]
  · decide
  · simp [certP2, certP204613567, certP265467049]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row643 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (643*q^2) := by
  apply repeatCertificate 643 1 643 482254 642 643 1 [(2,4), (64969,1), (63727522949,1), (217272639267415133,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP64969, certP63727522949, certP217272639267415133]
  · decide +kernel
private theorem certP81701 : Nat.Prime 81701 := by norm_num
private theorem certP246941 : Nat.Prime 246941 := by norm_num
private theorem certP8889877 : Nat.Prime 8889877 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 246941]
  · decide
  · simp [certP2, certP3, certP246941]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP12979 : Nat.Prime 12979 := by norm_num
private theorem certP35537 : Nat.Prime 35537 := by norm_num
private theorem certP37683799338547 : Nat.Prime 37683799338547 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 17, 89, 12979, 35537]
  · decide
  · simp [certP2, certP3, certP17, certP89, certP12979, certP35537]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1340017364049456754877 : Nat.Prime 1340017364049456754877 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 8889877, 37683799338547]
  · decide
  · simp [certP2, certP8889877, certP37683799338547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row644 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (644*q^2) := by
  apply repeatCertificate 644 2 322 241127 264 82432 9 [(5,3), (29,1), (81701,1), (1340017364049456754877,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP29, certP81701, certP1340017364049456754877]
  · decide +kernel
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP919 : Nat.Prime 919 := by norm_num
private theorem certP4078523 : Nat.Prime 4078523 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 317, 919]
  · decide
  · simp [certP2, certP7, certP317, certP919]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8157047 : Nat.Prime 8157047 := by
  apply prime_of_lucas_residues _ 5 [2, 4078523]
  · decide
  · simp [certP2, certP4078523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP65256377 : Nat.Prime 65256377 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 8157047]
  · decide
  · simp [certP2, certP8157047]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7789001158721 : Nat.Prime 7789001158721 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 5, 373, 65256377]
  · decide
  · simp [certP2, certP5, certP373, certP65256377]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP563 : Nat.Prime 563 := by norm_num
private theorem certP1627 : Nat.Prime 1627 := by norm_num
private theorem certP745837 : Nat.Prime 745837 := by norm_num
private theorem certP6148686940533001 : Nat.Prime 6148686940533001 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 5, 5, 5, 563, 1627, 745837]
  · decide
  · simp [certP2, certP3, certP5, certP563, certP1627, certP745837]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row645 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (645*q^2) := by
  apply repeatCertificate 645 1 645 482254 336 52245 5 [(2,4), (41,1), (7789001158721,1), (6148686940533001,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP7789001158721, certP6148686940533001]
  · decide +kernel
private theorem certP3313 : Nat.Prime 3313 := by norm_num
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP1861 : Nat.Prime 1861 := by norm_num
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP557 : Nat.Prime 557 := by norm_num
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP139 : Nat.Prime 139 := by norm_num
private theorem certP3457 : Nat.Prime 3457 := by norm_num
private theorem certP151845269 : Nat.Prime 151845269 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 79, 139, 3457]
  · decide
  · simp [certP2, certP79, certP139, certP3457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP81996445261 : Nat.Prime 81996445261 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 5, 151845269]
  · decide
  · simp [certP2, certP3, certP5, certP151845269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8454804344320990241 : Nat.Prime 8454804344320990241 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 13, 89, 557, 81996445261]
  · decide
  · simp [certP2, certP5, certP13, certP89, certP557, certP81996445261]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2236297507672205537510470129 : Nat.Prime 2236297507672205537510470129 := by
  apply prime_of_lucas_residues _ 29 [2, 2, 2, 2, 3, 3, 3, 7, 47, 1861, 8454804344320990241]
  · decide
  · simp [certP2, certP3, certP7, certP47, certP1861, certP8454804344320990241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row646 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (646*q^2) := by
  apply repeatCertificate 646 2 323 241127 288 323 1 [(2,4), (3313,1), (2236297507672205537510470129,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP3313, certP2236297507672205537510470129]
  · decide +kernel
private theorem certP6469 : Nat.Prime 6469 := by norm_num
private theorem certP17909 : Nat.Prime 17909 := by norm_num
private theorem certP1721 : Nat.Prime 1721 := by norm_num
private theorem certP59890801 : Nat.Prime 59890801 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 5, 5, 29, 1721]
  · decide
  · simp [certP2, certP3, certP5, certP29, certP1721]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP971 : Nat.Prime 971 := by norm_num
private theorem certP828011 : Nat.Prime 828011 := by norm_num
private theorem certP4823992087 : Nat.Prime 4823992087 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 971, 828011]
  · decide
  · simp [certP2, certP3, certP971, certP828011]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1929596834801 : Nat.Prime 1929596834801 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 5, 5, 4823992087]
  · decide
  · simp [certP2, certP5, certP4823992087]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7960124090982267438596881 : Nat.Prime 7960124090982267438596881 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 5, 7, 41, 59890801, 1929596834801]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP41, certP59890801, certP1929596834801]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row647 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (647*q^2) := by
  apply repeatCertificate 647 1 647 482254 646 647 1 [(2,4), (6469,1), (17909,1), (7960124090982267438596881,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP6469, certP17909, certP7960124090982267438596881]
  · decide +kernel
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP12611 : Nat.Prime 12611 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP1823 : Nat.Prime 1823 := by norm_num
private theorem certP1644347 : Nat.Prime 1644347 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 41, 1823]
  · decide
  · simp [certP2, certP11, certP41, certP1823]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP390516445890631 : Nat.Prime 390516445890631 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5, 43, 109, 563, 1644347]
  · decide
  · simp [certP2, certP3, certP5, certP43, certP109, certP563, certP1644347]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8923742853217666544293 : Nat.Prime 8923742853217666544293 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 151, 12611, 390516445890631]
  · decide
  · simp [certP2, certP3, certP151, certP12611, certP390516445890631]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row648 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (648*q^2) := by
  apply repeatCertificate 648 2 324 241127 216 2821109907456 8 [(8923742853217666544293,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP8923742853217666544293]
  · decide +kernel
private theorem certP6869 : Nat.Prime 6869 := by norm_num
private theorem certP8581 : Nat.Prime 8581 := by norm_num
private theorem certP231293 : Nat.Prime 231293 := by norm_num
private theorem certP989743 : Nat.Prime 989743 := by norm_num
private theorem certP98974301 : Nat.Prime 98974301 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 5, 5, 989743]
  · decide
  · simp [certP2, certP5, certP989743]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP607 : Nat.Prime 607 := by norm_num
private theorem certP1871 : Nat.Prime 1871 := by norm_num
private theorem certP16794097 : Nat.Prime 16794097 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 11, 17, 1871]
  · decide
  · simp [certP2, certP3, certP11, certP17, certP1871]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP489312810193 : Nat.Prime 489312810193 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 607, 16794097]
  · decide
  · simp [certP2, certP3, certP607, certP16794097]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row649 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (649*q^2) := by
  apply repeatCertificate 649 1 649 482254 580 649 1 [(2,4), (6869,1), (8581,1), (231293,1), (98974301,1), (489312810193,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP6869, certP8581, certP231293, certP98974301, certP489312810193]
  · decide +kernel
private theorem certP659 : Nat.Prime 659 := by norm_num
private theorem certP67021 : Nat.Prime 67021 := by norm_num
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP1109 : Nat.Prime 1109 := by norm_num
private theorem certP167556593 : Nat.Prime 167556593 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 19, 71, 1109]
  · decide
  · simp [certP2, certP7, certP19, certP71, certP1109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3425526987293 : Nat.Prime 3425526987293 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 19, 269, 167556593]
  · decide
  · simp [certP2, certP19, certP269, certP167556593]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP41106323847517 : Nat.Prime 41106323847517 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 3425526987293]
  · decide
  · simp [certP2, certP3, certP3425526987293]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20717587219148569 : Nat.Prime 20717587219148569 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 7, 41106323847517]
  · decide
  · simp [certP2, certP3, certP7, certP41106323847517]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9003898537497670830777367441 : Nat.Prime 9003898537497670830777367441 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 2, 3, 5, 41, 659, 67021, 20717587219148569]
  · decide
  · simp [certP2, certP3, certP5, certP41, certP659, certP67021, certP20717587219148569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row650 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (650*q^2) := by
  apply repeatCertificate 650 2 325 241127 240 203125 3 [(2,4), (9003898537497670830777367441,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP9003898537497670830777367441]
  · decide +kernel
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP389 : Nat.Prime 389 := by norm_num
private theorem certP37013 : Nat.Prime 37013 := by norm_num
private theorem certP22109 : Nat.Prime 22109 := by norm_num
private theorem certP7605497 : Nat.Prime 7605497 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 43, 22109]
  · decide
  · simp [certP2, certP43, certP22109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP569 : Nat.Prime 569 := by norm_num
private theorem certP3037 : Nat.Prime 3037 := by norm_num
private theorem certP3456107 : Nat.Prime 3456107 := by
  apply prime_of_lucas_residues _ 2 [2, 569, 3037]
  · decide
  · simp [certP2, certP569, certP3037]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP36587 : Nat.Prime 36587 := by norm_num
private theorem certP5049007 : Nat.Prime 5049007 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 23, 36587]
  · decide
  · simp [certP2, certP3, certP23, certP36587]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP209398901228989 : Nat.Prime 209398901228989 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3456107, 5049007]
  · decide
  · simp [certP2, certP3, certP3456107, certP5049007]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row651 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (651*q^2) := by
  apply repeatCertificate 651 1 651 482254 360 52731 5 [(2,4), (101,1), (389,1), (37013,1), (7605497,1), (209398901228989,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP101, certP389, certP37013, certP7605497, certP209398901228989]
  · decide +kernel
private theorem certP6569 : Nat.Prime 6569 := by norm_num
private theorem certP298733 : Nat.Prime 298733 := by norm_num
private theorem certP122480531 : Nat.Prime 122480531 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 41, 298733]
  · decide
  · simp [certP2, certP5, certP41, certP298733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP2630921 : Nat.Prime 2630921 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 17, 53, 73]
  · decide
  · simp [certP2, certP5, certP17, certP53, certP73]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28863471223903 : Nat.Prime 28863471223903 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 23, 41, 277, 2630921]
  · decide
  · simp [certP2, certP3, certP7, certP23, certP41, certP277, certP2630921]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP92891264198012235820586069 : Nat.Prime 92891264198012235820586069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 6569, 122480531, 28863471223903]
  · decide
  · simp [certP2, certP6569, certP122480531, certP28863471223903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row652 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (652*q^2) := by
  apply repeatCertificate 652 2 326 241127 324 667648 12 [(13,1), (61,1), (92891264198012235820586069,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP61, certP92891264198012235820586069]
  · decide +kernel
private theorem certP24733 : Nat.Prime 24733 := by norm_num
private theorem certP70937 : Nat.Prime 70937 := by norm_num
private theorem certP347 : Nat.Prime 347 := by norm_num
private theorem certP28499 : Nat.Prime 28499 := by norm_num
private theorem certP9730926553 : Nat.Prime 9730926553 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 41, 347, 28499]
  · decide
  · simp [certP2, certP3, certP41, certP347, certP28499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2281 : Nat.Prime 2281 := by norm_num
private theorem certP311683 : Nat.Prime 311683 := by norm_num
private theorem certP9350491 : Nat.Prime 9350491 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 311683]
  · decide
  · simp [certP2, certP3, certP5, certP311683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP767824918957 : Nat.Prime 767824918957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 2281, 9350491]
  · decide
  · simp [certP2, certP3, certP2281, certP9350491]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row653 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (653*q^2) := by
  apply repeatCertificate 653 1 653 482254 652 653 1 [(2,4), (73,1), (24733,1), (70937,1), (9730926553,1), (767824918957,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP24733, certP70937, certP9730926553, certP767824918957]
  · decide +kernel
private theorem certP51581 : Nat.Prime 51581 := by norm_num
private theorem certP496841 : Nat.Prime 496841 := by norm_num
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP6791 : Nat.Prime 6791 := by norm_num
private theorem certP1619 : Nat.Prime 1619 := by norm_num
private theorem certP76543 : Nat.Prime 76543 := by norm_num
private theorem certP743538703 : Nat.Prime 743538703 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 1619, 76543]
  · decide
  · simp [certP2, certP3, certP1619, certP76543]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28236084488952217 : Nat.Prime 28236084488952217 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 233, 6791, 743538703]
  · decide
  · simp [certP2, certP3, certP233, certP6791, certP743538703]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row654 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (654*q^2) := by
  apply repeatCertificate 654 2 327 241127 216 26487 5 [(2,4), (5,1), (17,1), (51581,1), (496841,1), (28236084488952217,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP17, certP51581, certP496841, certP28236084488952217]
  · decide +kernel
private theorem certP23917 : Nat.Prime 23917 := by norm_num
private theorem certP375413 : Nat.Prime 375413 := by norm_num
private theorem certP370157219 : Nat.Prime 370157219 := by
  apply prime_of_lucas_residues _ 2 [2, 17, 29, 375413]
  · decide
  · simp [certP2, certP17, certP29, certP375413]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4441886629 : Nat.Prime 4441886629 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 370157219]
  · decide
  · simp [certP2, certP3, certP370157219]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1117 : Nat.Prime 1117 := by norm_num
private theorem certP1993 : Nat.Prime 1993 := by norm_num
private theorem certP400069 : Nat.Prime 400069 := by norm_num
private theorem certP4000691 : Nat.Prime 4000691 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 400069]
  · decide
  · simp [certP2, certP5, certP400069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP427500589971409 : Nat.Prime 427500589971409 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 3, 1117, 1993, 4000691]
  · decide
  · simp [certP2, certP3, certP1117, certP1993, certP4000691]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row655 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (655*q^2) := by
  apply repeatCertificate 655 1 655 482254 520 409375 5 [(2,4), (17,1), (23917,1), (4441886629,1), (427500589971409,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP23917, certP4441886629, certP427500589971409]
  · decide +kernel
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP113437 : Nat.Prime 113437 := by norm_num
private theorem certP2041867 : Nat.Prime 2041867 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 113437]
  · decide
  · simp [certP2, certP3, certP113437]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP240940307 : Nat.Prime 240940307 := by
  apply prime_of_lucas_residues _ 2 [2, 59, 2041867]
  · decide
  · simp [certP2, certP59, certP2041867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP227447649809 : Nat.Prime 227447649809 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 59, 240940307]
  · decide
  · simp [certP2, certP59, certP240940307]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7703 : Nat.Prime 7703 := by norm_num
private theorem certP3050389 : Nat.Prime 3050389 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 11, 7703]
  · decide
  · simp [certP2, certP3, certP11, certP7703]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP100736046337 : Nat.Prime 100736046337 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 43, 3050389]
  · decide
  · simp [certP2, certP3, certP43, certP3050389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9999462903595969 : Nat.Prime 9999462903595969 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 3, 11, 47, 100736046337]
  · decide
  · simp [certP2, certP3, certP11, certP47, certP100736046337]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row656 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (656*q^2) := by
  apply repeatCertificate 656 2 328 241127 320 21495808 7 [(227447649809,1), (9999462903595969,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP227447649809, certP9999462903595969]
  · decide +kernel
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP491 : Nat.Prime 491 := by norm_num
private theorem certP117851 : Nat.Prime 117851 := by norm_num
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP78643 : Nat.Prime 78643 := by norm_num
private theorem certP50951918583829 : Nat.Prime 50951918583829 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 37, 47, 79, 131, 78643]
  · decide
  · simp [certP2, certP3, certP37, certP47, certP79, certP131, certP78643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1208612627596876326740069149 : Nat.Prime 1208612627596876326740069149 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 59, 193, 491, 117851, 50951918583829]
  · decide
  · simp [certP2, certP3, certP59, certP193, certP491, certP117851, certP50951918583829]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row657 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (657*q^2) := by
  apply repeatCertificate 657 1 657 482254 432 4310577 5 [(2,4), (37,1), (1208612627596876326740069149,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP1208612627596876326740069149]
  · decide +kernel
private theorem certP457 : Nat.Prime 457 := by norm_num
private theorem certP1453 : Nat.Prime 1453 := by norm_num
private theorem certP15077 : Nat.Prime 15077 := by norm_num
private theorem certP16561 : Nat.Prime 16561 := by norm_num
private theorem certP859 : Nat.Prime 859 := by norm_num
private theorem certP10613 : Nat.Prime 10613 := by norm_num
private theorem certP22521001889647 : Nat.Prime 22521001889647 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 3, 3, 13, 17, 23, 859, 10613]
  · decide
  · simp [certP2, certP3, certP13, certP17, certP23, certP859, certP10613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3333108279667757 : Nat.Prime 3333108279667757 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 37, 22521001889647]
  · decide
  · simp [certP2, certP37, certP22521001889647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row658 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (658*q^2) := by
  apply repeatCertificate 658 2 329 241127 276 329 1 [(2,4), (13,1), (457,1), (1453,1), (15077,1), (16561,1), (3333108279667757,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP457, certP1453, certP15077, certP16561, certP3333108279667757]
  · decide +kernel
private theorem certP1433 : Nat.Prime 1433 := by norm_num
private theorem certP65393 : Nat.Prime 65393 := by norm_num
private theorem certP3529 : Nat.Prime 3529 := by norm_num
private theorem certP1693921 : Nat.Prime 1693921 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 2, 3, 5, 3529]
  · decide
  · simp [certP2, certP3, certP5, certP3529]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP307 : Nat.Prime 307 := by norm_num
private theorem certP1777 : Nat.Prime 1777 := by norm_num
private theorem certP9819703 : Nat.Prime 9819703 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 307, 1777]
  · decide
  · simp [certP2, certP3, certP307, certP1777]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP746297429 : Nat.Prime 746297429 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 19, 9819703]
  · decide
  · simp [certP2, certP19, certP9819703]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP421 : Nat.Prime 421 := by norm_num
private theorem certP497597 : Nat.Prime 497597 := by norm_num
private theorem certP1675906697 : Nat.Prime 1675906697 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 421, 497597]
  · decide
  · simp [certP2, certP421, certP497597]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row659 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (659*q^2) := by
  apply repeatCertificate 659 1 659 482254 658 659 1 [(2,4), (5,1), (1433,1), (65393,1), (1693921,1), (746297429,1), (1675906697,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP1433, certP65393, certP1693921, certP746297429, certP1675906697]
  · decide +kernel
private theorem certP281 : Nat.Prime 281 := by norm_num
private theorem certP2221 : Nat.Prime 2221 := by norm_num
private theorem certP16921 : Nat.Prime 16921 := by norm_num
private theorem certP719197 : Nat.Prime 719197 := by norm_num
private theorem certP927089 : Nat.Prime 927089 := by norm_num
private theorem certP1796698483 : Nat.Prime 1796698483 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 17, 19, 927089]
  · decide
  · simp [certP2, certP3, certP17, certP19, certP927089]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP36181044448588229 : Nat.Prime 36181044448588229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 719197, 1796698483]
  · decide
  · simp [certP2, certP7, certP719197, certP1796698483]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row660 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (660*q^2) := by
  apply repeatCertificate 660 2 330 241127 160 52800000 9 [(281,1), (2221,1), (16921,1), (36181044448588229,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP281, certP2221, certP16921, certP36181044448588229]
  · decide +kernel
private theorem certP122477 : Nat.Prime 122477 := by norm_num
private theorem certP664849 : Nat.Prime 664849 := by norm_num
private theorem certP79769 : Nat.Prime 79769 := by norm_num
private theorem certP40841729 : Nat.Prime 40841729 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 79769]
  · decide
  · simp [certP2, certP79769]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP251477 : Nat.Prime 251477 := by norm_num
private theorem certP66389929 : Nat.Prime 66389929 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 11, 251477]
  · decide
  · simp [certP2, certP3, certP11, certP251477]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2326449401173532779 : Nat.Prime 2326449401173532779 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 11, 13, 40841729, 66389929]
  · decide
  · simp [certP2, certP3, certP11, certP13, certP40841729, certP66389929]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP55834785628164786697 : Nat.Prime 55834785628164786697 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 2326449401173532779]
  · decide
  · simp [certP2, certP3, certP2326449401173532779]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row661 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (661*q^2) := by
  apply repeatCertificate 661 1 661 482254 660 661 1 [(2,4), (13,1), (17,1), (122477,1), (664849,1), (55834785628164786697,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP17, certP122477, certP664849, certP55834785628164786697]
  · decide +kernel
private theorem certP701 : Nat.Prime 701 := by norm_num
private theorem certP5113 : Nat.Prime 5113 := by norm_num
private theorem certP381793 : Nat.Prime 381793 := by norm_num
private theorem certP131249 : Nat.Prime 131249 := by norm_num
private theorem certP509 : Nat.Prime 509 := by norm_num
private theorem certP931577 : Nat.Prime 931577 := by norm_num
private theorem certP4741726931 : Nat.Prime 4741726931 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 509, 931577]
  · decide
  · simp [certP2, certP5, certP509, certP931577]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2489387671867277 : Nat.Prime 2489387671867277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 131249, 4741726931]
  · decide
  · simp [certP2, certP131249, certP4741726931]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14384275743368603742639651281 : Nat.Prime 14384275743368603742639651281 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 37, 5113, 381793, 2489387671867277]
  · decide
  · simp [certP2, certP5, certP37, certP5113, certP381793, certP2489387671867277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row662 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (662*q^2) := by
  apply repeatCertificate 662 2 331 241127 330 331 1 [(2,4), (701,1), (14384275743368603742639651281,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP701, certP14384275743368603742639651281]
  · decide +kernel
private theorem certP12517 : Nat.Prime 12517 := by norm_num
private theorem certP13381 : Nat.Prime 13381 := by norm_num
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP613 : Nat.Prime 613 := by norm_num
private theorem certP81629533 : Nat.Prime 81629533 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 3, 3, 3, 3, 137, 613]
  · decide
  · simp [certP2, certP3, certP137, certP613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1306072529 : Nat.Prime 1306072529 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 81629533]
  · decide
  · simp [certP2, certP81629533]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP179 : Nat.Prime 179 := by norm_num
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP25793 : Nat.Prime 25793 := by norm_num
private theorem certP802317059 : Nat.Prime 802317059 := by
  apply prime_of_lucas_residues _ 2 [2, 103, 151, 25793]
  · decide
  · simp [certP2, certP103, certP151, certP25793]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12638098313369 : Nat.Prime 12638098313369 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 179, 802317059]
  · decide
  · simp [certP2, certP11, certP179, certP802317059]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row663 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (663*q^2) := by
  apply repeatCertificate 663 1 663 482254 384 53703 5 [(2,4), (12517,1), (13381,1), (1306072529,1), (12638098313369,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP12517, certP13381, certP1306072529, certP12638098313369]
  · decide +kernel
private theorem certP78437 : Nat.Prime 78437 := by norm_num
private theorem certP181061 : Nat.Prime 181061 := by norm_num
private theorem certP7591 : Nat.Prime 7591 := by norm_num
private theorem certP15061 : Nat.Prime 15061 := by norm_num
private theorem certP173729 : Nat.Prime 173729 := by norm_num
private theorem certP27568591985384453 : Nat.Prime 27568591985384453 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 347, 7591, 15061, 173729]
  · decide
  · simp [certP2, certP347, certP7591, certP15061, certP173729]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row664 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (664*q^2) := by
  apply repeatCertificate 664 2 332 241127 328 5439488 8 [(5,2), (78437,1), (181061,1), (27568591985384453,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP78437, certP181061, certP27568591985384453]
  · decide +kernel
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP98317 : Nat.Prime 98317 := by norm_num
private theorem certP133349 : Nat.Prime 133349 := by norm_num
private theorem certP21767 : Nat.Prime 21767 := by norm_num
private theorem certP2786177 : Nat.Prime 2786177 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 21767]
  · decide
  · simp [certP2, certP21767]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17839 : Nat.Prime 17839 := by norm_num
private theorem certP229553 : Nat.Prime 229553 := by norm_num
private theorem certP229319774153 : Nat.Prime 229319774153 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 17839, 229553]
  · decide
  · simp [certP2, certP7, certP17839, certP229553]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row665 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (665*q^2) := by
  apply repeatCertificate 665 1 665 482254 432 665 1 [(2,4), (181,1), (197,1), (98317,1), (133349,1), (2786177,1), (229319774153,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP181, certP197, certP98317, certP133349, certP2786177, certP229319774153]
  · decide +kernel
private theorem certP8377 : Nat.Prime 8377 := by norm_num
private theorem certP94253 : Nat.Prime 94253 := by norm_num
private theorem certP494933 : Nat.Prime 494933 := by norm_num
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP28729 : Nat.Prime 28729 := by norm_num
private theorem certP12698219 : Nat.Prime 12698219 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 17, 28729]
  · decide
  · simp [certP2, certP13, certP17, certP28729]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP408933444677 : Nat.Prime 408933444677 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 83, 97, 12698219]
  · decide
  · simp [certP2, certP83, certP97, certP12698219]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row666 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (666*q^2) := by
  apply repeatCertificate 666 2 333 241127 216 2184813 5 [(2,4), (5,1), (8377,1), (94253,1), (494933,1), (408933444677,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP8377, certP94253, certP494933, certP408933444677]
  · decide +kernel
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP379 : Nat.Prime 379 := by norm_num
private theorem certP36938857 : Nat.Prime 36938857 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 31, 131, 379]
  · decide
  · simp [certP2, certP3, certP31, certP131, certP379]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP44266709 : Nat.Prime 44266709 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 17, 149, 257]
  · decide
  · simp [certP2, certP17, certP149, certP257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2917 : Nat.Prime 2917 := by norm_num
private theorem certP13933 : Nat.Prime 13933 := by norm_num
private theorem certP8803910278699 : Nat.Prime 8803910278699 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 79, 457, 2917, 13933]
  · decide
  · simp [certP2, certP3, certP79, certP457, certP2917, certP13933]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP498336537415478197 : Nat.Prime 498336537415478197 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 53, 89, 8803910278699]
  · decide
  · simp [certP2, certP3, certP53, certP89, certP8803910278699]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row667 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (667*q^2) := by
  apply repeatCertificate 667 1 667 482254 616 667 1 [(2,4), (36938857,1), (44266709,1), (498336537415478197,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP36938857, certP44266709, certP498336537415478197]
  · decide +kernel
private theorem certP1381 : Nat.Prime 1381 := by norm_num
private theorem certP313 : Nat.Prime 313 := by norm_num
private theorem certP757338557 : Nat.Prime 757338557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 19, 31, 79, 313]
  · decide
  · simp [certP2, certP13, certP19, certP31, certP79, certP313]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP78763209929 : Nat.Prime 78763209929 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 757338557]
  · decide
  · simp [certP2, certP13, certP757338557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13397 : Nat.Prime 13397 := by norm_num
private theorem certP275573 : Nat.Prime 275573 := by norm_num
private theorem certP1653439 : Nat.Prime 1653439 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 275573]
  · decide
  · simp [certP2, certP3, certP275573]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP535714237 : Nat.Prime 535714237 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 1653439]
  · decide
  · simp [certP2, certP3, certP1653439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP57415709064713 : Nat.Prime 57415709064713 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13397, 535714237]
  · decide
  · simp [certP2, certP13397, certP535714237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row668 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (668*q^2) := by
  apply repeatCertificate 668 2 334 241127 332 684032 12 [(13,1), (1381,1), (78763209929,1), (57415709064713,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP1381, certP78763209929, certP57415709064713]
  · decide +kernel
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP5519 : Nat.Prime 5519 := by norm_num
private theorem certP42169 : Nat.Prime 42169 := by norm_num
private theorem certP71681058989 : Nat.Prime 71681058989 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 11, 5519, 42169]
  · decide
  · simp [certP2, certP7, certP11, certP5519, certP42169]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP197803 : Nat.Prime 197803 := by norm_num
private theorem certP191 : Nat.Prime 191 := by norm_num
private theorem certP42167453 : Nat.Prime 42167453 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 97, 191, 569]
  · decide
  · simp [certP2, certP97, certP191, certP569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP100090184469109 : Nat.Prime 100090184469109 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 197803, 42167453]
  · decide
  · simp [certP2, certP3, certP197803, certP42167453]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP70863850604129173 : Nat.Prime 70863850604129173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 59, 100090184469109]
  · decide
  · simp [certP2, certP3, certP59, certP100090184469109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row669 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (669*q^2) := by
  apply repeatCertificate 669 1 669 482254 444 54189 5 [(2,4), (5,1), (157,1), (71681058989,1), (70863850604129173,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP157, certP71681058989, certP70863850604129173]
  · decide +kernel
private theorem certP1217 : Nat.Prime 1217 := by norm_num
private theorem certP15641 : Nat.Prime 15641 := by norm_num
private theorem certP674867 : Nat.Prime 674867 := by norm_num
private theorem certP875977367 : Nat.Prime 875977367 := by
  apply prime_of_lucas_residues _ 5 [2, 11, 59, 674867]
  · decide
  · simp [certP2, certP11, certP59, certP674867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP451093 : Nat.Prime 451093 := by norm_num
private theorem certP13597747393 : Nat.Prime 13597747393 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 3, 157, 451093]
  · decide
  · simp [certP2, certP3, certP157, certP451093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8957311856755343181713 : Nat.Prime 8957311856755343181713 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 47, 875977367, 13597747393]
  · decide
  · simp [certP2, certP47, certP875977367, certP13597747393]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row670 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (670*q^2) := by
  apply repeatCertificate 670 2 335 241127 264 335 1 [(2,4), (41,1), (1217,1), (15641,1), (8957311856755343181713,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP1217, certP15641, certP8957311856755343181713]
  · decide +kernel
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP847993 : Nat.Prime 847993 := by norm_num
private theorem certP19164641801 : Nat.Prime 19164641801 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 113, 847993]
  · decide
  · simp [certP2, certP5, certP113, certP847993]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8219 : Nat.Prime 8219 := by norm_num
private theorem certP439 : Nat.Prime 439 := by norm_num
private theorem certP1393387 : Nat.Prime 1393387 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 23, 23, 439]
  · decide
  · simp [certP2, certP3, certP23, certP439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4874067727 : Nat.Prime 4874067727 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 11, 53, 1393387]
  · decide
  · simp [certP2, certP3, certP11, certP53, certP1393387]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19496270909 : Nat.Prime 19496270909 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 4874067727]
  · decide
  · simp [certP2, certP4874067727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19228782072128521 : Nat.Prime 19228782072128521 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 5, 8219, 19496270909]
  · decide
  · simp [certP2, certP3, certP5, certP8219, certP19496270909]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2076708463789880269 : Nat.Prime 2076708463789880269 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 19228782072128521]
  · decide
  · simp [certP2, certP3, certP19228782072128521]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row671 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (671*q^2) := by
  apply repeatCertificate 671 1 671 482254 600 671 1 [(2,4), (17,1), (1117,1), (19164641801,1), (2076708463789880269,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP1117, certP19164641801, certP2076708463789880269]
  · decide +kernel
private theorem certP20047 : Nat.Prime 20047 := by norm_num
private theorem certP283 : Nat.Prime 283 := by norm_num
private theorem certP46643 : Nat.Prime 46643 := by norm_num
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP991 : Nat.Prime 991 := by norm_num
private theorem certP12908767 : Nat.Prime 12908767 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 13, 167, 991]
  · decide
  · simp [certP2, certP3, certP13, certP167, certP991]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1204207238363 : Nat.Prime 1204207238363 := by
  apply prime_of_lucas_residues _ 2 [2, 46643, 12908767]
  · decide
  · simp [certP2, certP46643, certP12908767]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP681581296913459 : Nat.Prime 681581296913459 := by
  apply prime_of_lucas_residues _ 2 [2, 283, 1204207238363]
  · decide
  · simp [certP2, certP283, certP1204207238363]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30770562903772701514397 : Nat.Prime 30770562903772701514397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 563, 20047, 681581296913459]
  · decide
  · simp [certP2, certP563, certP20047, certP681581296913459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row672 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (672*q^2) := by
  apply repeatCertificate 672 2 336 241127 192 28538044416 6 [(29,1), (30770562903772701514397,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP29, certP30770562903772701514397]
  · decide +kernel
private theorem certP7424401 : Nat.Prime 7424401 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 5, 5, 23, 269]
  · decide
  · simp [certP2, certP3, certP5, certP23, certP269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24379 : Nat.Prime 24379 := by norm_num
private theorem certP3364303 : Nat.Prime 3364303 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 23, 24379]
  · decide
  · simp [certP2, certP3, certP23, certP24379]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1325535383 : Nat.Prime 1325535383 := by
  apply prime_of_lucas_residues _ 5 [2, 197, 3364303]
  · decide
  · simp [certP2, certP197, certP3364303]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP834107 : Nat.Prime 834107 := by norm_num
private theorem certP175848906696721 : Nat.Prime 175848906696721 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 5, 613, 1433, 834107]
  · decide
  · simp [certP2, certP3, certP5, certP613, certP1433, certP834107]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1079883754432926882468509917846033 : Nat.Prime 1079883754432926882468509917846033 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 13, 7424401, 1325535383, 175848906696721]
  · decide
  · simp [certP2, certP3, certP13, certP7424401, certP1325535383, certP175848906696721]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row673 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (673*q^2) := by
  apply repeatCertificate 673 1 673 482254 672 673 1 [(2,4), (1079883754432926882468509917846033,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1079883754432926882468509917846033]
  · decide +kernel
private theorem certP601 : Nat.Prime 601 := by norm_num
private theorem certP53576641 : Nat.Prime 53576641 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 13, 53]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP53]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP311 : Nat.Prime 311 := by norm_num
private theorem certP5449 : Nat.Prime 5449 := by norm_num
private theorem certP3389279 : Nat.Prime 3389279 := by
  apply prime_of_lucas_residues _ 11 [2, 311, 5449]
  · decide
  · simp [certP2, certP311, certP5449]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17683 : Nat.Prime 17683 := by norm_num
private theorem certP41028697823 : Nat.Prime 41028697823 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 53, 53, 59, 17683]
  · decide
  · simp [certP2, certP7, certP53, certP59, certP17683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP67303928701558374629 : Nat.Prime 67303928701558374629 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 11, 3389279, 41028697823]
  · decide
  · simp [certP2, certP11, certP3389279, certP41028697823]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row674 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (674*q^2) := by
  apply repeatCertificate 674 2 337 241127 336 337 1 [(2,4), (5,1), (601,1), (53576641,1), (67303928701558374629,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP601, certP53576641, certP67303928701558374629]
  · decide +kernel
private theorem certP4723 : Nat.Prime 4723 := by norm_num
private theorem certP8419 : Nat.Prime 8419 := by norm_num
private theorem certP159051749 : Nat.Prime 159051749 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 4723, 8419]
  · decide
  · simp [certP2, certP4723, certP8419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP19919 : Nat.Prime 19919 := by norm_num
private theorem certP330139 : Nat.Prime 330139 := by norm_num
private theorem certP4339347017 : Nat.Prime 4339347017 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 31, 53, 330139]
  · decide
  · simp [certP2, certP31, certP53, certP330139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP307364471691651389 : Nat.Prime 307364471691651389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 127, 19919, 4339347017]
  · decide
  · simp [certP2, certP7, certP127, certP19919, certP4339347017]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row675 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (675*q^2) := by
  apply repeatCertificate 675 1 675 482254 360 2767921875 4 [(2,4), (159051749,1), (307364471691651389,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP159051749, certP307364471691651389]
  · decide +kernel
private theorem certP13877 : Nat.Prime 13877 := by norm_num
private theorem certP4454313673 : Nat.Prime 4454313673 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 37, 127, 127, 311]
  · decide
  · simp [certP2, certP3, certP37, certP127, certP311]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP337 : Nat.Prime 337 := by norm_num
private theorem certP337031 : Nat.Prime 337031 := by norm_num
private theorem certP334832209757 : Nat.Prime 334832209757 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 67, 337, 337031]
  · decide
  · simp [certP2, certP11, certP67, certP337, certP337031]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row676 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (676*q^2) := by
  apply repeatCertificate 676 2 338 241127 312 2471326208 9 [(13877,1), (4454313673,1), (334832209757,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13877, certP4454313673, certP334832209757]
  · decide +kernel
private theorem certP1097 : Nat.Prime 1097 := by norm_num
private theorem certP13757 : Nat.Prime 13757 := by norm_num
private theorem certP104527 : Nat.Prime 104527 := by norm_num
private theorem certP13170402001 : Nat.Prime 13170402001 := by
  apply prime_of_lucas_residues _ 38 [2, 2, 2, 2, 3, 3, 5, 5, 5, 7, 104527]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP104527]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9403 : Nat.Prime 9403 := by norm_num
private theorem certP383 : Nat.Prime 383 := by norm_num
private theorem certP4271 : Nat.Prime 4271 := by norm_num
private theorem certP153764543 : Nat.Prime 153764543 := by
  apply prime_of_lucas_residues _ 5 [2, 47, 383, 4271]
  · decide
  · simp [certP2, certP47, certP383, certP4271]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP150368191774217 : Nat.Prime 150368191774217 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 9403, 153764543]
  · decide
  · simp [certP2, certP13, certP9403, certP153764543]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row677 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (677*q^2) := by
  apply repeatCertificate 677 1 677 482254 676 677 1 [(2,4), (37,1), (1097,1), (13757,1), (13170402001,1), (150368191774217,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP1097, certP13757, certP13170402001, certP150368191774217]
  · decide +kernel
private theorem certP75577 : Nat.Prime 75577 := by norm_num
private theorem certP1129 : Nat.Prime 1129 := by norm_num
private theorem certP5639 : Nat.Prime 5639 := by norm_num
private theorem certP4329173081 : Nat.Prime 4329173081 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 17, 1129, 5639]
  · decide
  · simp [certP2, certP5, certP17, certP1129, certP5639]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29201 : Nat.Prime 29201 := by norm_num
private theorem certP239873 : Nat.Prime 239873 := by norm_num
private theorem certP28018125893 : Nat.Prime 28018125893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 29201, 239873]
  · decide
  · simp [certP2, certP29201, certP239873]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row678 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (678*q^2) := by
  apply repeatCertificate 678 2 339 241127 224 339 1 [(2,4), (17,2), (41,1), (53,1), (75577,1), (4329173081,1), (28018125893,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP41, certP53, certP75577, certP4329173081, certP28018125893]
  · decide +kernel
private theorem certP349 : Nat.Prime 349 := by norm_num
private theorem certP761 : Nat.Prime 761 := by norm_num
private theorem certP30229597 : Nat.Prime 30229597 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 67, 83, 151]
  · decide
  · simp [certP2, certP3, certP67, certP83, certP151]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53017 : Nat.Prime 53017 := by norm_num
private theorem certP1039 : Nat.Prime 1039 := by norm_num
private theorem certP12269 : Nat.Prime 12269 := by norm_num
private theorem certP1172769173 : Nat.Prime 1172769173 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 23, 1039, 12269]
  · decide
  · simp [certP2, certP23, certP1039, certP12269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7036615039 : Nat.Prime 7036615039 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 1172769173]
  · decide
  · simp [certP2, certP3, certP1172769173]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7311989355354818795380261693 : Nat.Prime 7311989355354818795380261693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 71, 761, 30229597, 53017, 7036615039]
  · decide
  · simp [certP2, certP3, certP71, certP761, certP30229597, certP53017, certP7036615039]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row679 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (679*q^2) := by
  apply repeatCertificate 679 1 679 482254 576 679 1 [(2,4), (5,1), (53,1), (349,1), (7311989355354818795380261693,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP53, certP349, certP7311989355354818795380261693]
  · decide +kernel
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP6173 : Nat.Prime 6173 := by norm_num
private theorem certP163 : Nat.Prime 163 := by norm_num
private theorem certP2909 : Nat.Prime 2909 := by norm_num
private theorem certP17070013 : Nat.Prime 17070013 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 163, 2909]
  · decide
  · simp [certP2, certP3, certP163, certP2909]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP773 : Nat.Prime 773 := by norm_num
private theorem certP2411 : Nat.Prime 2411 := by norm_num
private theorem certP3746043031 : Nat.Prime 3746043031 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 5, 67, 773, 2411]
  · decide
  · simp [certP2, certP3, certP5, certP67, certP773, certP2411]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1066003973245609 : Nat.Prime 1066003973245609 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 71, 167, 3746043031]
  · decide
  · simp [certP2, certP3, certP71, certP167, certP3746043031]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row680 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (680*q^2) := by
  apply repeatCertificate 680 2 340 241127 256 1392640 7 [(241,1), (6173,1), (17070013,1), (1066003973245609,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP241, certP6173, certP17070013, certP1066003973245609]
  · decide +kernel
private theorem certP14561 : Nat.Prime 14561 := by norm_num
private theorem certP25074043 : Nat.Prime 25074043 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 41, 14561]
  · decide
  · simp [certP2, certP3, certP7, certP41, certP14561]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP158568247933 : Nat.Prime 158568247933 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 17, 31, 25074043]
  · decide
  · simp [certP2, certP3, certP17, certP31, certP25074043]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16741 : Nat.Prime 16741 := by norm_num
private theorem certP626947 : Nat.Prime 626947 := by norm_num
private theorem certP1471 : Nat.Prime 1471 := by norm_num
private theorem certP124949683 : Nat.Prime 124949683 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 11, 11, 13, 1471]
  · decide
  · simp [certP2, certP3, certP11, certP13, certP1471]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2187476670379488230389 : Nat.Prime 2187476670379488230389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 139, 16741, 626947, 124949683]
  · decide
  · simp [certP2, certP3, certP139, certP16741, certP626947, certP124949683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row681 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (681*q^2) := by
  apply repeatCertificate 681 1 681 482254 452 681 1 [(2,4), (158568247933,1), (2187476670379488230389,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP158568247933, certP2187476670379488230389]
  · decide +kernel
private theorem certP71693 : Nat.Prime 71693 := by norm_num
private theorem certP1321 : Nat.Prime 1321 := by norm_num
private theorem certP100987 : Nat.Prime 100987 := by norm_num
private theorem certP3571 : Nat.Prime 3571 := by norm_num
private theorem certP109800013 : Nat.Prime 109800013 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 7, 19, 89, 773]
  · decide
  · simp [certP2, certP3, certP7, certP19, certP89, certP773]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9410300314153 : Nat.Prime 9410300314153 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3571, 109800013]
  · decide
  · simp [certP2, certP3, certP3571, certP109800013]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3058081503010133161161517 : Nat.Prime 3058081503010133161161517 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 3, 7, 29, 1321, 100987, 9410300314153]
  · decide
  · simp [certP2, certP3, certP7, certP29, certP1321, certP100987, certP9410300314153]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row682 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (682*q^2) := by
  apply repeatCertificate 682 2 341 241127 300 341 1 [(2,4), (41,1), (71693,1), (3058081503010133161161517,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP71693, certP3058081503010133161161517]
  · decide +kernel
private theorem certP2957 : Nat.Prime 2957 := by norm_num
private theorem certP1901 : Nat.Prime 1901 := by norm_num
private theorem certP211723 : Nat.Prime 211723 := by norm_num
private theorem certP307498863173 : Nat.Prime 307498863173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 191, 1901, 211723]
  · decide
  · simp [certP2, certP191, certP1901, certP211723]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17219936337689 : Nat.Prime 17219936337689 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 307498863173]
  · decide
  · simp [certP2, certP7, certP307498863173]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP65983 : Nat.Prime 65983 := by norm_num
private theorem certP26393201 : Nat.Prime 26393201 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 5, 65983]
  · decide
  · simp [certP2, certP5, certP65983]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP953 : Nat.Prime 953 := by norm_num
private theorem certP3727 : Nat.Prime 3727 := by norm_num
private theorem certP42621973 : Nat.Prime 42621973 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 953, 3727]
  · decide
  · simp [certP2, certP3, certP953, certP3727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22498606008111461 : Nat.Prime 22498606008111461 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 26393201, 42621973]
  · decide
  · simp [certP2, certP5, certP26393201, certP42621973]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row683 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (683*q^2) := by
  apply repeatCertificate 683 1 683 482254 682 683 1 [(2,4), (2957,1), (17219936337689,1), (22498606008111461,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2957, certP17219936337689, certP22498606008111461]
  · decide +kernel
private theorem certP23057 : Nat.Prime 23057 := by norm_num
private theorem certP299317 : Nat.Prime 299317 := by norm_num
private theorem certP691651 : Nat.Prime 691651 := by norm_num
private theorem certP816148181 : Nat.Prime 816148181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 59, 691651]
  · decide
  · simp [certP2, certP5, certP59, certP691651]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23940128459052947 : Nat.Prime 23940128459052947 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 7, 299317, 816148181]
  · decide
  · simp [certP2, certP7, certP299317, certP816148181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27483267470992783157 : Nat.Prime 27483267470992783157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 41, 23940128459052947]
  · decide
  · simp [certP2, certP7, certP41, certP23940128459052947]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row684 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (684*q^2) := by
  apply repeatCertificate 684 2 342 241127 216 574428672 9 [(5,1), (17,1), (23057,1), (27483267470992783157,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP17, certP23057, certP27483267470992783157]
  · decide +kernel
private theorem certP479 : Nat.Prime 479 := by norm_num
private theorem certP50737597 : Nat.Prime 50737597 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 3, 7, 13, 97, 479]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP97, certP479]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP449 : Nat.Prime 449 := by norm_num
private theorem certP4201 : Nat.Prime 4201 := by norm_num
private theorem certP25105177 : Nat.Prime 25105177 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 83, 4201]
  · decide
  · simp [certP2, certP3, certP83, certP4201]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP34583 : Nat.Prime 34583 := by norm_num
private theorem certP53503 : Nat.Prime 53503 := by norm_num
private theorem certP1043308501 : Nat.Prime 1043308501 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 5, 5, 5, 13, 53503]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP53503]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11387884946157775344835253 : Nat.Prime 11387884946157775344835253 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 449, 25105177, 34583, 1043308501]
  · decide
  · simp [certP2, certP7, certP449, certP25105177, certP34583, certP1043308501]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row685 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (685*q^2) := by
  apply repeatCertificate 685 1 685 482254 544 685 1 [(2,4), (50737597,1), (11387884946157775344835253,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP50737597, certP11387884946157775344835253]
  · decide +kernel
private theorem certP941 : Nat.Prime 941 := by norm_num
private theorem certP2297 : Nat.Prime 2297 := by norm_num
private theorem certP5851 : Nat.Prime 5851 := by norm_num
private theorem certP9829681 : Nat.Prime 9829681 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 2, 3, 5, 7, 5851]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP5851]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33457 : Nat.Prime 33457 := by norm_num
private theorem certP14252683 : Nat.Prime 14252683 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 71, 33457]
  · decide
  · simp [certP2, certP3, certP71, certP33457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP513096589 : Nat.Prime 513096589 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 14252683]
  · decide
  · simp [certP2, certP3, certP14252683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14366704493 : Nat.Prime 14366704493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 513096589]
  · decide
  · simp [certP2, certP7, certP513096589]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row686 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (686*q^2) := by
  apply repeatCertificate 686 2 343 241127 294 1977326743 4 [(2,4), (5,1), (941,1), (2297,1), (9829681,1), (14366704493,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP941, certP2297, certP9829681, certP14366704493]
  · decide +kernel
private theorem certP461 : Nat.Prime 461 := by norm_num
private theorem certP12401 : Nat.Prime 12401 := by norm_num
private theorem certP36767 : Nat.Prime 36767 := by norm_num
private theorem certP289577 : Nat.Prime 289577 := by norm_num
private theorem certP739 : Nat.Prime 739 := by norm_num
private theorem certP1427749 : Nat.Prime 1427749 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 7, 23, 739]
  · decide
  · simp [certP2, certP3, certP7, certP23, certP739]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP775890216883932760777621 : Nat.Prime 775890216883932760777621 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 17, 163, 307, 36767, 289577, 1427749]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP163, certP307, certP36767, certP289577, certP1427749]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row687 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (687*q^2) := by
  apply repeatCertificate 687 1 687 482254 456 55647 5 [(2,4), (461,1), (12401,1), (775890216883932760777621,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP461, certP12401, certP775890216883932760777621]
  · decide +kernel
private theorem certP521 : Nat.Prime 521 := by norm_num
private theorem certP2467 : Nat.Prime 2467 := by norm_num
private theorem certP2338717 : Nat.Prime 2338717 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 79, 2467]
  · decide
  · simp [certP2, certP3, certP79, certP2467]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9354869 : Nat.Prime 9354869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2338717]
  · decide
  · simp [certP2, certP2338717]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP67121 : Nat.Prime 67121 := by norm_num
private theorem certP151156493 : Nat.Prime 151156493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 563, 67121]
  · decide
  · simp [certP2, certP563, certP67121]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3853 : Nat.Prime 3853 := by norm_num
private theorem certP935878289 : Nat.Prime 935878289 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 17, 19, 47, 3853]
  · decide
  · simp [certP2, certP17, certP19, certP47, certP3853]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row688 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (688*q^2) := by
  apply repeatCertificate 688 2 344 241127 336 90177536 7 [(521,1), (9354869,1), (151156493,1), (935878289,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP521, certP9354869, certP151156493, certP935878289]
  · decide +kernel
private theorem certP111611 : Nat.Prime 111611 := by norm_num
private theorem certP6696661 : Nat.Prime 6696661 := by
  apply prime_of_lucas_residues _ 18 [2, 2, 3, 5, 111611]
  · decide
  · simp [certP2, certP3, certP5, certP111611]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1640657 : Nat.Prime 1640657 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 41, 41, 61]
  · decide
  · simp [certP2, certP41, certP61]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP32813141 : Nat.Prime 32813141 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 1640657]
  · decide
  · simp [certP2, certP5, certP1640657]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1831 : Nat.Prime 1831 := by norm_num
private theorem certP9173 : Nat.Prime 9173 := by norm_num
private theorem certP33591527 : Nat.Prime 33591527 := by
  apply prime_of_lucas_residues _ 5 [2, 1831, 9173]
  · decide
  · simp [certP2, certP1831, certP9173]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP105815377138205473 : Nat.Prime 105815377138205473 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 32813141, 33591527]
  · decide
  · simp [certP2, certP3, certP32813141, certP33591527]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row689 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (689*q^2) := by
  apply repeatCertificate 689 1 689 482254 624 19678529 5 [(2,4), (5,1), (89,1), (97,1), (6696661,1), (105815377138205473,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP89, certP97, certP6696661, certP105815377138205473]
  · decide +kernel
private theorem certP5521 : Nat.Prime 5521 := by norm_num
private theorem certP883 : Nat.Prime 883 := by norm_num
private theorem certP4003 : Nat.Prime 4003 := by norm_num
private theorem certP5839 : Nat.Prime 5839 := by norm_num
private theorem certP97628081 : Nat.Prime 97628081 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 5, 11, 19, 5839]
  · decide
  · simp [certP2, certP5, certP11, certP19, certP5839]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP585768487 : Nat.Prime 585768487 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 97628081]
  · decide
  · simp [certP2, certP3, certP97628081]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP332716500617 : Nat.Prime 332716500617 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 71, 585768487]
  · decide
  · simp [certP2, certP71, certP585768487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7056216277136270599 : Nat.Prime 7056216277136270599 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 883, 4003, 332716500617]
  · decide
  · simp [certP2, certP3, certP883, certP4003, certP332716500617]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP860751131323212541764895201 : Nat.Prime 860751131323212541764895201 := by
  apply prime_of_lucas_residues _ 29 [2, 2, 2, 2, 2, 3, 5, 5, 7, 53, 137, 7056216277136270599]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP53, certP137, certP7056216277136270599]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row690 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (690*q^2) := by
  apply repeatCertificate 690 2 345 241127 176 345 1 [(2,4), (5521,1), (860751131323212541764895201,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5521, certP860751131323212541764895201]
  · decide +kernel
private theorem certP4297 : Nat.Prime 4297 := by norm_num
private theorem certP5569 : Nat.Prime 5569 := by norm_num
private theorem certP68389 : Nat.Prime 68389 := by norm_num
private theorem certP115303 : Nat.Prime 115303 := by norm_num
private theorem certP65030893 : Nat.Prime 65030893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 47, 115303]
  · decide
  · simp [certP2, certP3, certP47, certP115303]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27751 : Nat.Prime 27751 := by norm_num
private theorem certP867573851797 : Nat.Prime 867573851797 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 17, 23, 2221, 27751]
  · decide
  · simp [certP2, certP3, certP17, certP23, certP2221, certP27751]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row691 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (691*q^2) := by
  apply repeatCertificate 691 1 691 482254 690 691 1 [(2,4), (13,1), (4297,1), (5569,1), (68389,1), (65030893,1), (867573851797,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP4297, certP5569, certP68389, certP65030893, certP867573851797]
  · decide +kernel
private theorem certP362053 : Nat.Prime 362053 := by norm_num
private theorem certP1399 : Nat.Prime 1399 := by norm_num
private theorem certP3119 : Nat.Prime 3119 := by norm_num
private theorem certP820334429 : Nat.Prime 820334429 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 47, 1399, 3119]
  · decide
  · simp [certP2, certP47, certP1399, certP3119]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP81917681 : Nat.Prime 81917681 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 13, 13, 73, 83]
  · decide
  · simp [certP2, certP5, certP13, certP73, certP83]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP163835363 : Nat.Prime 163835363 := by
  apply prime_of_lucas_residues _ 2 [2, 81917681]
  · decide
  · simp [certP2, certP81917681]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP327670727 : Nat.Prime 327670727 := by
  apply prime_of_lucas_residues _ 5 [2, 163835363]
  · decide
  · simp [certP2, certP163835363]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP228714167447 : Nat.Prime 228714167447 := by
  apply prime_of_lucas_residues _ 5 [2, 349, 327670727]
  · decide
  · simp [certP2, certP349, certP327670727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2519515268596153 : Nat.Prime 2519515268596153 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 3, 17, 228714167447]
  · decide
  · simp [certP2, certP3, certP17, certP228714167447]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row692 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (692*q^2) := by
  apply repeatCertificate 692 2 346 241127 344 88576 9 [(362053,1), (820334429,1), (2519515268596153,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP362053, certP820334429, certP2519515268596153]
  · decide +kernel
private theorem certP5393 : Nat.Prime 5393 := by norm_num
private theorem certP223 : Nat.Prime 223 := by norm_num
private theorem certP4554553 : Nat.Prime 4554553 := by
  apply prime_of_lucas_residues _ 53 [2, 2, 2, 3, 23, 37, 223]
  · decide
  · simp [certP2, certP3, certP23, certP37, certP223]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP94849 : Nat.Prime 94849 := by norm_num
private theorem certP7967317 : Nat.Prime 7967317 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 94849]
  · decide
  · simp [certP2, certP3, certP7, certP94849]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2266177 : Nat.Prime 2266177 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 2, 3, 11, 29, 37]
  · decide
  · simp [certP2, certP3, certP11, certP29, certP37]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9653914021 : Nat.Prime 9653914021 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 5, 71, 2266177]
  · decide
  · simp [certP2, certP3, certP5, certP71, certP2266177]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row693 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (693*q^2) := by
  apply repeatCertificate 693 1 693 482254 360 4546773 5 [(2,4), (17,1), (5393,1), (4554553,1), (7967317,1), (9653914021,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP5393, certP4554553, certP7967317, certP9653914021]
  · decide +kernel
private theorem certP25321 : Nat.Prime 25321 := by norm_num
private theorem certP51349 : Nat.Prime 51349 := by norm_num
private theorem certP36046999 : Nat.Prime 36046999 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 13, 51349]
  · decide
  · simp [certP2, certP3, certP13, certP51349]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5407 : Nat.Prime 5407 := by norm_num
private theorem certP44647 : Nat.Prime 44647 := by norm_num
private theorem certP128428167029 : Nat.Prime 128428167029 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 19, 5407, 44647]
  · decide
  · simp [certP2, certP7, certP19, certP5407, certP44647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP616818660228019018784099 : Nat.Prime 616818660228019018784099 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 31, 307, 36046999, 128428167029]
  · decide
  · simp [certP2, certP7, certP31, certP307, certP36046999, certP128428167029]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7401823922736228225409189 : Nat.Prime 7401823922736228225409189 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 616818660228019018784099]
  · decide
  · simp [certP2, certP3, certP616818660228019018784099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row694 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (694*q^2) := by
  apply repeatCertificate 694 2 347 241127 346 347 1 [(2,4), (5,1), (13,1), (25321,1), (7401823922736228225409189,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP25321, certP7401823922736228225409189]
  · decide +kernel
private theorem certP1613 : Nat.Prime 1613 := by norm_num
private theorem certP6053 : Nat.Prime 6053 := by norm_num
private theorem certP577 : Nat.Prime 577 := by norm_num
private theorem certP2544571 : Nat.Prime 2544571 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 5, 7, 7, 577]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP577]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP732836449 : Nat.Prime 732836449 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 3, 3, 2544571]
  · decide
  · simp [certP2, certP3, certP2544571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6067 : Nat.Prime 6067 := by norm_num
private theorem certP2645213 : Nat.Prime 2645213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 109, 6067]
  · decide
  · simp [certP2, certP109, certP6067]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP441359 : Nat.Prime 441359 := by norm_num
private theorem certP207438731 : Nat.Prime 207438731 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 47, 441359]
  · decide
  · simp [certP2, certP5, certP47, certP441359]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6584635535336437 : Nat.Prime 6584635535336437 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 2645213, 207438731]
  · decide
  · simp [certP2, certP3, certP2645213, certP207438731]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row695 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (695*q^2) := by
  apply repeatCertificate 695 1 695 482254 552 695 1 [(2,4), (13,1), (1613,1), (6053,1), (732836449,1), (6584635535336437,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP1613, certP6053, certP732836449, certP6584635535336437]
  · decide +kernel
private theorem certP1289 : Nat.Prime 1289 := by norm_num
private theorem certP151531 : Nat.Prime 151531 := by norm_num
private theorem certP795703 : Nat.Prime 795703 := by norm_num
private theorem certP932516773780063 : Nat.Prime 932516773780063 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 1289, 151531, 795703]
  · decide
  · simp [certP2, certP3, certP1289, certP151531, certP795703]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP988467780206866781 : Nat.Prime 988467780206866781 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 53, 932516773780063]
  · decide
  · simp [certP2, certP5, certP53, certP932516773780063]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11861613362482401373 : Nat.Prime 11861613362482401373 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 988467780206866781]
  · decide
  · simp [certP2, certP3, certP988467780206866781]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9291201746832464995470901 : Nat.Prime 9291201746832464995470901 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 7, 373, 11861613362482401373]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP373, certP11861613362482401373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row696 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (696*q^2) := by
  apply repeatCertificate 696 2 348 241127 224 1425408 7 [(5,1), (521,1), (9291201746832464995470901,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP521, certP9291201746832464995470901]
  · decide +kernel
private theorem certP937 : Nat.Prime 937 := by norm_num
private theorem certP93047 : Nat.Prime 93047 := by norm_num
private theorem certP364129 : Nat.Prime 364129 := by norm_num
private theorem certP29287 : Nat.Prime 29287 := by norm_num
private theorem certP49905049 : Nat.Prime 49905049 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 71, 29287]
  · decide
  · simp [certP2, certP3, certP71, certP29287]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP70979346044075827 : Nat.Prime 70979346044075827 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 7, 31, 364129, 49905049]
  · decide
  · simp [certP2, certP3, certP7, certP31, certP364129, certP49905049]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1683227678428851101299012817 : Nat.Prime 1683227678428851101299012817 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 17, 937, 93047, 70979346044075827]
  · decide
  · simp [certP2, certP17, certP937, certP93047, certP70979346044075827]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row697 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (697*q^2) := by
  apply repeatCertificate 697 1 697 482254 640 697 1 [(2,4), (13,1), (181,1), (241,1), (1683227678428851101299012817,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP181, certP241, certP1683227678428851101299012817]
  · decide +kernel
private theorem certP1873 : Nat.Prime 1873 := by norm_num
private theorem certP8513 : Nat.Prime 8513 := by norm_num
private theorem certP367 : Nat.Prime 367 := by norm_num
private theorem certP631 : Nat.Prime 631 := by norm_num
private theorem certP24097 : Nat.Prime 24097 := by norm_num
private theorem certP261799 : Nat.Prime 261799 := by norm_num
private theorem certP87103 : Nat.Prime 87103 := by norm_num
private theorem certP547283479129 : Nat.Prime 547283479129 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 261799, 87103]
  · decide
  · simp [certP2, certP3, certP261799, certP87103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP781827072444426564096257 : Nat.Prime 781827072444426564096257 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 367, 631, 24097, 547283479129]
  · decide
  · simp [certP2, certP367, certP631, certP24097, certP547283479129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row698 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (698*q^2) := by
  apply repeatCertificate 698 2 349 241127 348 349 1 [(2,4), (1873,1), (8513,1), (781827072444426564096257,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1873, certP8513, certP781827072444426564096257]
  · decide +kernel
private theorem certP60493 : Nat.Prime 60493 := by norm_num
private theorem certP540367 : Nat.Prime 540367 := by norm_num
private theorem certP12899 : Nat.Prime 12899 := by norm_num
private theorem certP8157740369 : Nat.Prime 8157740369 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 29, 29, 47, 12899]
  · decide
  · simp [certP2, certP29, certP47, certP12899]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4552019125903 : Nat.Prime 4552019125903 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 31, 8157740369]
  · decide
  · simp [certP2, certP3, certP31, certP8157740369]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP171415661499048901795998337 : Nat.Prime 171415661499048901795998337 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 60493, 540367, 4552019125903]
  · decide
  · simp [certP2, certP3, certP60493, certP540367, certP4552019125903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row699 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (699*q^2) := by
  apply repeatCertificate 699 1 699 482254 464 699 1 [(2,4), (5,1), (197,1), (2281,1), (171415661499048901795998337,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP197, certP2281, certP171415661499048901795998337]
  · decide +kernel
private theorem certP3001 : Nat.Prime 3001 := by norm_num
private theorem certP709 : Nat.Prime 709 := by norm_num
private theorem certP215345989 : Nat.Prime 215345989 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 11, 13, 59, 709]
  · decide
  · simp [certP2, certP3, certP11, certP13, certP59, certP709]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP809 : Nat.Prime 809 := by norm_num
private theorem certP215687 : Nat.Prime 215687 := by norm_num
private theorem certP1725497 : Nat.Prime 1725497 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 215687]
  · decide
  · simp [certP2, certP215687]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3397686495683 : Nat.Prime 3397686495683 := by
  apply prime_of_lucas_residues _ 2 [2, 809, 1217, 1725497]
  · decide
  · simp [certP2, certP809, certP1217, certP1725497]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP81544475896393 : Nat.Prime 81544475896393 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 3397686495683]
  · decide
  · simp [certP2, certP3, certP3397686495683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row700 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (700*q^2) := by
  apply repeatCertificate 700 2 350 241127 240 56000000 9 [(13,1), (3001,1), (215345989,1), (81544475896393,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP3001, certP215345989, certP81544475896393]
  · decide +kernel
private theorem certP330877 : Nat.Prime 330877 := by norm_num
private theorem certP11801 : Nat.Prime 11801 := by norm_num
private theorem certP1694821 : Nat.Prime 1694821 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 47, 601]
  · decide
  · simp [certP2, certP3, certP5, certP47, certP601]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP426731 : Nat.Prime 426731 := by norm_num
private theorem certP276521689 : Nat.Prime 276521689 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 3, 3, 3, 426731]
  · decide
  · simp [certP2, certP3, certP426731]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3318260269 : Nat.Prime 3318260269 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 276521689]
  · decide
  · simp [certP2, certP3, certP276521689]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP169125089390393 : Nat.Prime 169125089390393 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 23, 277, 3318260269]
  · decide
  · simp [certP2, certP23, certP277, certP3318260269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP48031525386871613 : Nat.Prime 48031525386871613 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 71, 169125089390393]
  · decide
  · simp [certP2, certP71, certP169125089390393]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3842633967651138738104150693 : Nat.Prime 3842633967651138738104150693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11801, 1694821, 48031525386871613]
  · decide
  · simp [certP2, certP11801, certP1694821, certP48031525386871613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row701 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (701*q^2) := by
  apply repeatCertificate 701 1 701 482254 700 701 1 [(2,4), (330877,1), (3842633967651138738104150693,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP330877, certP3842633967651138738104150693]
  · decide +kernel
private theorem certP1621 : Nat.Prime 1621 := by norm_num
private theorem certP548861 : Nat.Prime 548861 := by norm_num
private theorem certP463 : Nat.Prime 463 := by norm_num
private theorem certP13841 : Nat.Prime 13841 := by norm_num
private theorem certP66774530586977 : Nat.Prime 66774530586977 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 59, 463, 5519, 13841]
  · decide
  · simp [certP2, certP59, certP463, certP5519, certP13841]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row702 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (702*q^2) := by
  apply repeatCertificate 702 2 351 241127 216 186535791 5 [(2,4), (193,1), (1621,1), (548861,1), (66774530586977,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP193, certP1621, certP548861, certP66774530586977]
  · decide +kernel
private theorem certP3533 : Nat.Prime 3533 := by norm_num
private theorem certP1674643 : Nat.Prime 1674643 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 79, 3533]
  · decide
  · simp [certP2, certP3, certP79, certP3533]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1607657281 : Nat.Prime 1607657281 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 2, 3, 5, 1674643]
  · decide
  · simp [certP2, certP3, certP5, certP1674643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27883 : Nat.Prime 27883 := by norm_num
private theorem certP1505683 : Nat.Prime 1505683 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 27883]
  · decide
  · simp [certP2, certP3, certP27883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5589095297 : Nat.Prime 5589095297 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 29, 1505683]
  · decide
  · simp [certP2, certP29, certP1505683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP804371 : Nat.Prime 804371 := by norm_num
private theorem certP11906299543 : Nat.Prime 11906299543 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 2467, 804371]
  · decide
  · simp [certP2, certP3, certP2467, certP804371]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP190500792689 : Nat.Prime 190500792689 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 11906299543]
  · decide
  · simp [certP2, certP11906299543]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1524006341513 : Nat.Prime 1524006341513 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 190500792689]
  · decide
  · simp [certP2, certP190500792689]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row703 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (703*q^2) := by
  apply repeatCertificate 703 1 703 482254 648 703 1 [(2,4), (73,1), (1607657281,1), (5589095297,1), (1524006341513,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP1607657281, certP5589095297, certP1524006341513]
  · decide +kernel
private theorem certP30689 : Nat.Prime 30689 := by norm_num
private theorem certP1657207 : Nat.Prime 1657207 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 30689]
  · decide
  · simp [certP2, certP3, certP30689]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP42557075761 : Nat.Prime 42557075761 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 5, 107, 1657207]
  · decide
  · simp [certP2, certP3, certP5, certP107, certP1657207]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP32309 : Nat.Prime 32309 := by norm_num
private theorem certP3529693633 : Nat.Prime 3529693633 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 3, 569, 32309]
  · decide
  · simp [certP2, certP3, certP569, certP32309]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1143620737093 : Nat.Prime 1143620737093 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 3529693633]
  · decide
  · simp [certP2, certP3, certP3529693633]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row704 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (704*q^2) := by
  apply repeatCertificate 704 2 352 241127 320 23622320128 7 [(53,1), (42557075761,1), (1143620737093,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP53, certP42557075761, certP1143620737093]
  · decide +kernel
theorem range641_704 (s : ℕ) (lo : 641 ≤ s) (hi : s ≤ 704) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row641
  · exact row642
  · exact row643
  · exact row644
  · exact row645
  · exact row646
  · exact row647
  · exact row648
  · exact row649
  · exact row650
  · exact row651
  · exact row652
  · exact row653
  · exact row654
  · exact row655
  · exact row656
  · exact row657
  · exact row658
  · exact row659
  · exact row660
  · exact row661
  · exact row662
  · exact row663
  · exact row664
  · exact row665
  · exact row666
  · exact row667
  · exact row668
  · exact row669
  · exact row670
  · exact row671
  · exact row672
  · exact row673
  · exact row674
  · exact row675
  · exact row676
  · exact row677
  · exact row678
  · exact row679
  · exact row680
  · exact row681
  · exact row682
  · exact row683
  · exact row684
  · exact row685
  · exact row686
  · exact row687
  · exact row688
  · exact row689
  · exact row690
  · exact row691
  · exact row692
  · exact row693
  · exact row694
  · exact row695
  · exact row696
  · exact row697
  · exact row698
  · exact row699
  · exact row700
  · exact row701
  · exact row702
  · exact row703
  · exact row704
end TotientCounterexample.RepeatedRange_641_704
#print axioms TotientCounterexample.RepeatedRange_641_704.range641_704
