import Repeated
namespace TotientCounterexample.RepeatedRange_1921_1984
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
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP521 : Nat.Prime 521 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP18211 : Nat.Prime 18211 := by norm_num
private theorem certP6301007 : Nat.Prime 6301007 := by
  apply prime_of_lucas_residues _ 5 [2, 173, 18211]
  · decide
  · simp [certP2, certP173, certP18211]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP529284589 : Nat.Prime 529284589 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 6301007]
  · decide
  · simp [certP2, certP3, certP7, certP6301007]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12157 : Nat.Prime 12157 := by norm_num
private theorem certP209089 : Nat.Prime 209089 := by norm_num
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP128291 : Nat.Prime 128291 := by norm_num
private theorem certP3335567 : Nat.Prime 3335567 := by
  apply prime_of_lucas_residues _ 5 [2, 13, 128291]
  · decide
  · simp [certP2, certP13, certP128291]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP610463591237137753 : Nat.Prime 610463591237137753 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 12157, 209089, 3335567]
  · decide
  · simp [certP2, certP3, certP12157, certP209089, certP3335567]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1921 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1921*q^2) := by
  apply repeatCertificate 1921 1 1921 482254 1792 1921 1 [(2,4), (53,1), (73,1), (89,1), (521,1), (529284589,1), (610463591237137753,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP73, certP89, certP521, certP529284589, certP610463591237137753]
  · decide +kernel
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP4409 : Nat.Prime 4409 := by norm_num
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP9619 : Nat.Prime 9619 := by norm_num
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP1831 : Nat.Prime 1831 := by norm_num
private theorem certP15871109 : Nat.Prime 15871109 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 197, 1831]
  · decide
  · simp [certP2, certP11, certP197, certP1831]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31742219 : Nat.Prime 31742219 := by
  apply prime_of_lucas_residues _ 2 [2, 15871109]
  · decide
  · simp [certP2, certP15871109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP485472163251991 : Nat.Prime 485472163251991 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 53, 9619, 31742219]
  · decide
  · simp [certP2, certP3, certP5, certP53, certP9619, certP31742219]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33983051427639371 : Nat.Prime 33983051427639371 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 7, 485472163251991]
  · decide
  · simp [certP2, certP5, certP7, certP485472163251991]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP56280222368989789306850137 : Nat.Prime 56280222368989789306850137 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 37, 47, 4409, 33983051427639371]
  · decide
  · simp [certP2, certP3, certP37, certP47, certP4409, certP33983051427639371]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1922 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1922*q^2) := by
  apply repeatCertificate 1922 2 961 241127 930 887503681 3 [(2,4), (13,1), (56280222368989789306850137,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP56280222368989789306850137]
  · decide +kernel
private theorem certP839497 : Nat.Prime 839497 := by norm_num
private theorem certP33029 : Nat.Prime 33029 := by norm_num
private theorem certP46570891 : Nat.Prime 46570891 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 47, 33029]
  · decide
  · simp [certP2, certP3, certP5, certP47, certP33029]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP156384493127309 : Nat.Prime 156384493127309 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 839497, 46570891]
  · decide
  · simp [certP2, certP839497, certP46570891]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP1259 : Nat.Prime 1259 := by norm_num
private theorem certP2470159 : Nat.Prime 2470159 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 109, 1259]
  · decide
  · simp [certP2, certP3, certP109, certP1259]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP443 : Nat.Prime 443 := by norm_num
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP60167 : Nat.Prime 60167 := by norm_num
private theorem certP13718077 : Nat.Prime 13718077 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 19, 60167]
  · decide
  · simp [certP2, certP3, certP19, certP60167]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12154216223 : Nat.Prime 12154216223 := by
  apply prime_of_lucas_residues _ 5 [2, 443, 13718077]
  · decide
  · simp [certP2, certP443, certP13718077]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3842924363672250497 : Nat.Prime 3842924363672250497 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2470159, 12154216223]
  · decide
  · simp [certP2, certP2470159, certP12154216223]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1923 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1923*q^2) := by
  apply repeatCertificate 1923 1 1923 482254 1280 1923 1 [(2,4), (37,1), (156384493127309,1), (3842924363672250497,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP156384493127309, certP3842924363672250497]
  · decide +kernel
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP1997 : Nat.Prime 1997 := by norm_num
private theorem certP3275081 : Nat.Prime 3275081 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 41, 1997]
  · decide
  · simp [certP2, certP5, certP41, certP1997]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP439903 : Nat.Prime 439903 := by norm_num
private theorem certP834056089 : Nat.Prime 834056089 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 79, 439903]
  · decide
  · simp [certP2, certP3, certP79, certP439903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP457 : Nat.Prime 457 := by norm_num
private theorem certP1261321 : Nat.Prime 1261321 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 5, 23, 457]
  · decide
  · simp [certP2, certP3, certP5, certP23, certP457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP405667 : Nat.Prime 405667 := by norm_num
private theorem certP35698697 : Nat.Prime 35698697 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 405667]
  · decide
  · simp [certP2, certP11, certP405667]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2701650971924221 : Nat.Prime 2701650971924221 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 1261321, 35698697]
  · decide
  · simp [certP2, certP3, certP5, certP1261321, certP35698697]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1924 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1924*q^2) := by
  apply repeatCertificate 1924 2 962 241127 864 246272 9 [(5,1), (3275081,1), (834056089,1), (2701650971924221,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP3275081, certP834056089, certP2701650971924221]
  · decide +kernel
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP14753 : Nat.Prime 14753 := by norm_num
private theorem certP139 : Nat.Prime 139 := by norm_num
private theorem certP1013 : Nat.Prime 1013 := by norm_num
private theorem certP515153 : Nat.Prime 515153 := by norm_num
private theorem certP1030307 : Nat.Prime 1030307 := by
  apply prime_of_lucas_residues _ 2 [2, 515153]
  · decide
  · simp [certP2, certP515153]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP155047 : Nat.Prime 155047 := by norm_num
private theorem certP2558093360975329217 : Nat.Prime 2558093360975329217 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 13, 19, 1013, 1030307, 155047]
  · decide
  · simp [certP2, certP13, certP19, certP1013, certP1030307, certP155047]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11378399269618264357217 : Nat.Prime 11378399269618264357217 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 139, 2558093360975329217]
  · decide
  · simp [certP2, certP139, certP2558093360975329217]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1925 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1925*q^2) := by
  apply repeatCertificate 1925 1 1925 482254 1200 751953125 5 [(2,4), (17,2), (14753,1), (11378399269618264357217,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP14753, certP11378399269618264357217]
  · decide +kernel
private theorem certP136501 : Nat.Prime 136501 := by norm_num
private theorem certP287681 : Nat.Prime 287681 := by norm_num
private theorem certP307243309 : Nat.Prime 307243309 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 3, 89, 287681]
  · decide
  · simp [certP2, certP3, certP89, certP287681]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP311 : Nat.Prime 311 := by norm_num
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP191 : Nat.Prime 191 := by norm_num
private theorem certP6473 : Nat.Prime 6473 := by norm_num
private theorem certP7408167257 : Nat.Prime 7408167257 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 107, 191, 6473]
  · decide
  · simp [certP2, certP7, certP107, certP191, certP6473]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1695699852458273 : Nat.Prime 1695699852458273 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 23, 311, 7408167257]
  · decide
  · simp [certP2, certP23, certP311, certP7408167257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1926 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1926*q^2) := by
  apply repeatCertificate 1926 2 963 241127 636 78003 3 [(2,4), (5,1), (13,1), (136501,1), (307243309,1), (1695699852458273,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP136501, certP307243309, certP1695699852458273]
  · decide +kernel
private theorem certP401 : Nat.Prime 401 := by norm_num
private theorem certP41903 : Nat.Prime 41903 := by norm_num
private theorem certP1093 : Nat.Prime 1093 := by norm_num
private theorem certP10171459 : Nat.Prime 10171459 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 11, 47, 1093]
  · decide
  · simp [certP2, certP3, certP11, certP47, certP1093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP156846989903537 : Nat.Prime 156846989903537 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 23, 41903, 10171459]
  · decide
  · simp [certP2, certP23, certP41903, certP10171459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP184949 : Nat.Prime 184949 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP8999 : Nat.Prime 8999 := by norm_num
private theorem certP19347851 : Nat.Prime 19347851 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 5, 43, 8999]
  · decide
  · simp [certP2, certP5, certP43, certP8999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1003831771574468273 : Nat.Prime 1003831771574468273 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 89, 197, 184949, 19347851]
  · decide
  · simp [certP2, certP89, certP197, certP184949, certP19347851]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1927 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1927*q^2) := by
  apply repeatCertificate 1927 1 1927 482254 1840 1927 1 [(2,4), (401,1), (156846989903537,1), (1003831771574468273,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP401, certP156846989903537, certP1003831771574468273]
  · decide +kernel
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP6361 : Nat.Prime 6361 := by norm_num
private theorem certP6653 : Nat.Prime 6653 := by norm_num
private theorem certP1490273 : Nat.Prime 1490273 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 7, 6653]
  · decide
  · simp [certP2, certP7, certP6653]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP601 : Nat.Prime 601 := by norm_num
private theorem certP21803 : Nat.Prime 21803 := by norm_num
private theorem certP262072061 : Nat.Prime 262072061 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 601, 21803]
  · decide
  · simp [certP2, certP5, certP601, certP21803]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP4019 : Nat.Prime 4019 := by norm_num
private theorem certP419639867 : Nat.Prime 419639867 := by
  apply prime_of_lucas_residues _ 2 [2, 17, 37, 83, 4019]
  · decide
  · simp [certP2, certP17, certP37, certP83, certP4019]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2639421235738941289 : Nat.Prime 2639421235738941289 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 262072061, 419639867]
  · decide
  · simp [certP2, certP3, certP262072061, certP419639867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1928 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1928*q^2) := by
  apply repeatCertificate 1928 2 964 241127 960 3948544 7 [(113,1), (6361,1), (1490273,1), (2639421235738941289,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP113, certP6361, certP1490273, certP2639421235738941289]
  · decide +kernel
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP499 : Nat.Prime 499 := by norm_num
private theorem certP349 : Nat.Prime 349 := by norm_num
private theorem certP21121 : Nat.Prime 21121 := by norm_num
private theorem certP309591619 : Nat.Prime 309591619 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 349, 21121]
  · decide
  · simp [certP2, certP3, certP7, certP349, certP21121]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP331 : Nat.Prime 331 := by norm_num
private theorem certP158357 : Nat.Prime 158357 := by norm_num
private theorem certP1867 : Nat.Prime 1867 := by norm_num
private theorem certP2128381 : Nat.Prime 2128381 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 19, 1867]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP1867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP89695505444244109 : Nat.Prime 89695505444244109 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 67, 331, 158357, 2128381]
  · decide
  · simp [certP2, certP3, certP67, certP331, certP158357, certP2128381]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP55593158220787739486742748672349 : Nat.Prime 55593158220787739486742748672349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 59, 499, 309591619, 89695505444244109]
  · decide
  · simp [certP2, certP17, certP59, certP499, certP309591619, certP89695505444244109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1929 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1929*q^2) := by
  apply repeatCertificate 1929 1 1929 482254 1284 156249 5 [(2,4), (5,1), (55593158220787739486742748672349,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP55593158220787739486742748672349]
  · decide +kernel
private theorem certP223 : Nat.Prime 223 := by norm_num
private theorem certP1693 : Nat.Prime 1693 := by norm_num
private theorem certP26513 : Nat.Prime 26513 := by norm_num
private theorem certP258809 : Nat.Prime 258809 := by norm_num
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP787 : Nat.Prime 787 := by norm_num
private theorem certP887 : Nat.Prime 887 := by norm_num
private theorem certP76787591 : Nat.Prime 76787591 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 11, 787, 887]
  · decide
  · simp [certP2, certP5, certP11, certP787, certP887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4598962400173 : Nat.Prime 4598962400173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 23, 31, 76787591]
  · decide
  · simp [certP2, certP3, certP7, certP23, certP31, certP76787591]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11914063942186516891988883199001 : Nat.Prime 11914063942186516891988883199001 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 5, 223, 1693, 26513, 258809, 4598962400173]
  · decide
  · simp [certP2, certP5, certP223, certP1693, certP26513, certP258809, certP4598962400173]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1930 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1930*q^2) := by
  apply repeatCertificate 1930 2 965 241127 768 965 1 [(2,4), (41,1), (11914063942186516891988883199001,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP11914063942186516891988883199001]
  · decide +kernel
private theorem certP14281 : Nat.Prime 14281 := by norm_num
private theorem certP221677 : Nat.Prime 221677 := by norm_num
private theorem certP1493 : Nat.Prime 1493 := by norm_num
private theorem certP11743 : Nat.Prime 11743 := by norm_num
private theorem certP10238862617 : Nat.Prime 10238862617 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 73, 1493, 11743]
  · decide
  · simp [certP2, certP73, certP1493, certP11743]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP937 : Nat.Prime 937 := by norm_num
private theorem certP829 : Nat.Prime 829 := by norm_num
private theorem certP16111 : Nat.Prime 16111 := by norm_num
private theorem certP534240761 : Nat.Prime 534240761 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 829, 16111]
  · decide
  · simp [certP2, certP5, certP829, certP16111]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP63073532725183 : Nat.Prime 63073532725183 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 7, 937, 534240761]
  · decide
  · simp [certP2, certP3, certP7, certP937, certP534240761]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2270647178106589 : Nat.Prime 2270647178106589 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 63073532725183]
  · decide
  · simp [certP2, certP3, certP63073532725183]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1931 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1931*q^2) := by
  apply repeatCertificate 1931 1 1931 482254 1930 1931 1 [(2,4), (14281,1), (221677,1), (10238862617,1), (2270647178106589,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP14281, certP221677, certP10238862617, certP2270647178106589]
  · decide +kernel
private theorem certP283 : Nat.Prime 283 := by norm_num
private theorem certP20926153 : Nat.Prime 20926153 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 13, 79, 283]
  · decide
  · simp [certP2, certP3, certP13, certP79, certP283]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4673 : Nat.Prime 4673 := by norm_num
private theorem certP8287 : Nat.Prime 8287 := by norm_num
private theorem certP774503021 : Nat.Prime 774503021 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 4673, 8287]
  · decide
  · simp [certP2, certP5, certP4673, certP8287]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7643 : Nat.Prime 7643 := by norm_num
private theorem certP812924767 : Nat.Prime 812924767 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 19, 311, 7643]
  · decide
  · simp [certP2, certP3, certP19, certP311, certP7643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP165836652469 : Nat.Prime 165836652469 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 17, 812924767]
  · decide
  · simp [certP2, certP3, certP17, certP812924767]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1932 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1932*q^2) := by
  apply repeatCertificate 1932 2 966 241127 528 20030976 9 [(89,1), (20926153,1), (774503021,1), (165836652469,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP89, certP20926153, certP774503021, certP165836652469]
  · decide +kernel
private theorem certP678901 : Nat.Prime 678901 := by norm_num
private theorem certP659497 : Nat.Prime 659497 := by norm_num
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP2819 : Nat.Prime 2819 := by norm_num
private theorem certP1561727 : Nat.Prime 1561727 := by
  apply prime_of_lucas_residues _ 5 [2, 277, 2819]
  · decide
  · simp [certP2, certP277, certP2819]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP418889 : Nat.Prime 418889 := by norm_num
private theorem certP147412065769 : Nat.Prime 147412065769 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 11, 31, 43, 418889]
  · decide
  · simp [certP2, certP3, certP11, certP31, certP43, certP418889]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP589648263077 : Nat.Prime 589648263077 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 147412065769]
  · decide
  · simp [certP2, certP147412065769]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4026041947819384796189 : Nat.Prime 4026041947819384796189 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1093, 1561727, 589648263077]
  · decide
  · simp [certP2, certP1093, certP1561727, certP589648263077]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1933 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1933*q^2) := by
  apply repeatCertificate 1933 1 1933 482254 1932 1933 1 [(2,4), (41,1), (678901,1), (659497,1), (4026041947819384796189,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP678901, certP659497, certP4026041947819384796189]
  · decide +kernel
private theorem certP3109 : Nat.Prime 3109 := by norm_num
private theorem certP31517 : Nat.Prime 31517 := by norm_num
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP496343 : Nat.Prime 496343 := by norm_num
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP3002393 : Nat.Prime 3002393 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 59, 6361]
  · decide
  · simp [certP2, certP59, certP6361]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6004787 : Nat.Prime 6004787 := by
  apply prime_of_lucas_residues _ 2 [2, 3002393]
  · decide
  · simp [certP2, certP3002393]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP76921321471 : Nat.Prime 76921321471 := by
  apply prime_of_lucas_residues _ 13 [2, 3, 5, 7, 61, 6004787]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP61, certP6004787]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5208275500488313518049 : Nat.Prime 5208275500488313518049 := by
  apply prime_of_lucas_residues _ 26 [2, 2, 2, 2, 2, 3, 7, 7, 29, 496343, 76921321471]
  · decide
  · simp [certP2, certP3, certP7, certP29, certP496343, certP76921321471]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1934 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1934*q^2) := by
  apply repeatCertificate 1934 2 967 241127 966 967 1 [(2,4), (5,1), (17,2), (3109,1), (31517,1), (5208275500488313518049,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP17, certP3109, certP31517, certP5208275500488313518049]
  · decide +kernel
private theorem certP397 : Nat.Prime 397 := by norm_num
private theorem certP92317 : Nat.Prime 92317 := by norm_num
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP1447 : Nat.Prime 1447 := by norm_num
private theorem certP1999 : Nat.Prime 1999 := by norm_num
private theorem certP11500790729 : Nat.Prime 11500790729 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 71, 1447, 1999]
  · decide
  · simp [certP2, certP7, certP71, certP1447, certP1999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP821 : Nat.Prime 821 := by norm_num
private theorem certP826759 : Nat.Prime 826759 := by norm_num
private theorem certP89597526349 : Nat.Prime 89597526349 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 11, 821, 826759]
  · decide
  · simp [certP2, certP3, certP11, certP821, certP826759]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP358390105397 : Nat.Prime 358390105397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 89597526349]
  · decide
  · simp [certP2, certP89597526349]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1935 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1935*q^2) := by
  apply repeatCertificate 1935 1 1935 482254 1008 12695535 5 [(2,4), (13,1), (397,1), (92317,1), (11500790729,1), (358390105397,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP397, certP92317, certP11500790729, certP358390105397]
  · decide +kernel
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP17747 : Nat.Prime 17747 := by norm_num
private theorem certP24007 : Nat.Prime 24007 := by norm_num
private theorem certP22973588292139 : Nat.Prime 22973588292139 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 11, 19, 43, 17747, 24007]
  · decide
  · simp [certP2, certP3, certP11, certP19, certP43, certP17747, certP24007]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15162568272811741 : Nat.Prime 15162568272811741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 11, 22973588292139]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP22973588292139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1936 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1936*q^2) := by
  apply repeatCertificate 1936 2 968 241127 880 3715232694272 7 [(37,1), (109,1), (181,1), (233,1), (15162568272811741,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP37, certP109, certP181, certP233, certP15162568272811741]
  · decide +kernel
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP1621 : Nat.Prime 1621 := by norm_num
private theorem certP9397 : Nat.Prime 9397 := by norm_num
private theorem certP729203 : Nat.Prime 729203 := by norm_num
private theorem certP13704641183 : Nat.Prime 13704641183 := by
  apply prime_of_lucas_residues _ 5 [2, 9397, 729203]
  · decide
  · simp [certP2, certP9397, certP729203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP41387 : Nat.Prime 41387 := by norm_num
private theorem certP491 : Nat.Prime 491 := by norm_num
private theorem certP12152251 : Nat.Prime 12152251 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 5, 5, 5, 11, 491]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP491]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2085588223974597627647523181 : Nat.Prime 2085588223974597627647523181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 41, 41, 13704641183, 41387, 12152251]
  · decide
  · simp [certP2, certP3, certP5, certP41, certP13704641183, certP41387, certP12152251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1937 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1937*q^2) := by
  apply repeatCertificate 1937 1 1937 482254 1776 1937 1 [(2,4), (53,1), (317,1), (1621,1), (2085588223974597627647523181,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP317, certP1621, certP2085588223974597627647523181]
  · decide +kernel
private theorem certP279761 : Nat.Prime 279761 := by norm_num
private theorem certP15817 : Nat.Prime 15817 := by norm_num
private theorem certP3606277 : Nat.Prime 3606277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 19, 15817]
  · decide
  · simp [certP2, certP3, certP19, certP15817]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14425109 : Nat.Prime 14425109 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3606277]
  · decide
  · simp [certP2, certP3606277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23916830723 : Nat.Prime 23916830723 := by
  apply prime_of_lucas_residues _ 2 [2, 829, 14425109]
  · decide
  · simp [certP2, certP829, certP14425109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11243 : Nat.Prime 11243 := by norm_num
private theorem certP2023741 : Nat.Prime 2023741 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 11243]
  · decide
  · simp [certP2, certP3, certP5, certP11243]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP25098435883 : Nat.Prime 25098435883 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 13, 53, 2023741]
  · decide
  · simp [certP2, certP3, certP13, certP53, certP2023741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14406601018218720801817 : Nat.Prime 14406601018218720801817 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 23916830723, 25098435883]
  · decide
  · simp [certP2, certP3, certP23916830723, certP25098435883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP518637636655873948865413 : Nat.Prime 518637636655873948865413 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 14406601018218720801817]
  · decide
  · simp [certP2, certP3, certP14406601018218720801817]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1938 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1938*q^2) := by
  apply repeatCertificate 1938 2 969 241127 576 78489 5 [(2,4), (29,1), (279761,1), (518637636655873948865413,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP279761, certP518637636655873948865413]
  · decide +kernel
private theorem certP8753 : Nat.Prime 8753 := by norm_num
private theorem certP16187 : Nat.Prime 16187 := by norm_num
private theorem certP176762041 : Nat.Prime 176762041 := by
  apply prime_of_lucas_residues _ 47 [2, 2, 2, 3, 5, 7, 13, 16187]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP13, certP16187]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP196043 : Nat.Prime 196043 := by norm_num
private theorem certP81161803 : Nat.Prime 81161803 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 23, 196043]
  · decide
  · simp [certP2, certP3, certP23, certP196043]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP973941637 : Nat.Prime 973941637 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 81161803]
  · decide
  · simp [certP2, certP3, certP81161803]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP277231 : Nat.Prime 277231 := by norm_num
private theorem certP5952704033 : Nat.Prime 5952704033 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 11, 61, 277231]
  · decide
  · simp [certP2, certP11, certP61, certP277231]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1939 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1939*q^2) := by
  apply repeatCertificate 1939 1 1939 482254 1656 1939 1 [(2,4), (5,3), (41,1), (8753,1), (176762041,1), (973941637,1), (5952704033,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP41, certP8753, certP176762041, certP973941637, certP5952704033]
  · decide +kernel
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP147995417 : Nat.Prime 147995417 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 131, 283, 499]
  · decide
  · simp [certP2, certP131, certP283, certP499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP119284306103 : Nat.Prime 119284306103 := by
  apply prime_of_lucas_residues _ 5 [2, 13, 31, 147995417]
  · decide
  · simp [certP2, certP13, certP31, certP147995417]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8588470039417 : Nat.Prime 8588470039417 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 119284306103]
  · decide
  · simp [certP2, certP3, certP119284306103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8641 : Nat.Prime 8641 := by norm_num
private theorem certP53411 : Nat.Prime 53411 := by norm_num
private theorem certP64951 : Nat.Prime 64951 := by norm_num
private theorem certP6938195723 : Nat.Prime 6938195723 := by
  apply prime_of_lucas_residues _ 2 [2, 53411, 64951]
  · decide
  · simp [certP2, certP53411, certP64951]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP41629174339 : Nat.Prime 41629174339 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 6938195723]
  · decide
  · simp [certP2, certP3, certP6938195723]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3600054696196696393 : Nat.Prime 3600054696196696393 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 3, 139, 8641, 41629174339]
  · decide
  · simp [certP2, certP3, certP139, certP8641, certP41629174339]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1940 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1940*q^2) := by
  apply repeatCertificate 1940 2 970 241127 768 248320 9 [(8588470039417,1), (3600054696196696393,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP8588470039417, certP3600054696196696393]
  · decide +kernel
private theorem certP557 : Nat.Prime 557 := by norm_num
private theorem certP3424177 : Nat.Prime 3424177 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 7, 43, 79]
  · decide
  · simp [certP2, certP3, certP7, certP43, certP79]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP40637 : Nat.Prime 40637 := by norm_num
private theorem certP27367 : Nat.Prime 27367 := by norm_num
private theorem certP5035529 : Nat.Prime 5035529 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 23, 27367]
  · decide
  · simp [certP2, certP23, certP27367]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP69309021157 : Nat.Prime 69309021157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 31, 37, 5035529]
  · decide
  · simp [certP2, certP3, certP31, certP37, certP5035529]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12878586457266799 : Nat.Prime 12878586457266799 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 3, 3, 31, 37, 69309021157]
  · decide
  · simp [certP2, certP3, certP31, certP37, certP69309021157]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP295167774475268313783133 : Nat.Prime 295167774475268313783133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 47, 40637, 12878586457266799]
  · decide
  · simp [certP2, certP3, certP47, certP40637, certP12878586457266799]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1941 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1941*q^2) := by
  apply repeatCertificate 1941 1 1941 482254 1292 1941 1 [(2,4), (41,1), (557,1), (3424177,1), (295167774475268313783133,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP557, certP3424177, certP295167774475268313783133]
  · decide +kernel
private theorem certP673 : Nat.Prime 673 := by norm_num
private theorem certP6983 : Nat.Prime 6983 := by norm_num
private theorem certP13829 : Nat.Prime 13829 := by norm_num
private theorem certP70872661 : Nat.Prime 70872661 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 17, 19, 23, 53]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP19, certP23, certP53]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP512849 : Nat.Prime 512849 := by norm_num
private theorem certP4299726017 : Nat.Prime 4299726017 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 131, 512849]
  · decide
  · simp [certP2, certP131, certP512849]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP85692677207372841751719272609 : Nat.Prime 85692677207372841751719272609 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 7, 13, 6983, 13829, 70872661, 4299726017]
  · decide
  · simp [certP2, certP7, certP13, certP6983, certP13829, certP70872661, certP4299726017]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1942 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1942*q^2) := by
  apply repeatCertificate 1942 2 971 241127 970 971 1 [(2,4), (13,1), (673,1), (85692677207372841751719272609,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP673, certP85692677207372841751719272609]
  · decide +kernel
private theorem certP12197 : Nat.Prime 12197 := by norm_num
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP8761 : Nat.Prime 8761 := by norm_num
private theorem certP7078889 : Nat.Prime 7078889 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 101, 8761]
  · decide
  · simp [certP2, certP101, certP8761]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP54437 : Nat.Prime 54437 := by norm_num
private theorem certP523667 : Nat.Prime 523667 := by norm_num
private theorem certP114027441917 : Nat.Prime 114027441917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 54437, 523667]
  · decide
  · simp [certP2, certP54437, certP523667]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7723 : Nat.Prime 7723 := by norm_num
private theorem certP43201 : Nat.Prime 43201 := by norm_num
private theorem certP6547377322553 : Nat.Prime 6547377322553 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 11, 223, 7723, 43201]
  · decide
  · simp [certP2, certP11, certP223, certP7723, certP43201]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1943 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1943*q^2) := by
  apply repeatCertificate 1943 1 1943 482254 1848 1943 1 [(2,4), (12197,1), (7078889,1), (114027441917,1), (6547377322553,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP12197, certP7078889, certP114027441917, certP6547377322553]
  · decide +kernel
private theorem certP2593 : Nat.Prime 2593 := by norm_num
private theorem certP1889 : Nat.Prime 1889 := by norm_num
private theorem certP36269 : Nat.Prime 36269 := by norm_num
private theorem certP1507267103 : Nat.Prime 1507267103 := by
  apply prime_of_lucas_residues _ 5 [2, 11, 1889, 36269]
  · decide
  · simp [certP2, certP11, certP1889, certP36269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2893952837761 : Nat.Prime 2893952837761 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 2, 3, 5, 1507267103]
  · decide
  · simp [certP2, certP3, certP5, certP1507267103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24433088170271272889 : Nat.Prime 24433088170271272889 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 37, 2593, 2893952837761]
  · decide
  · simp [certP2, certP11, certP37, certP2593, certP2893952837761]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1944 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1944*q^2) := by
  apply repeatCertificate 1944 2 972 241127 648 685529707511808 8 [(5,1), (73,1), (24433088170271272889,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP73, certP24433088170271272889]
  · decide +kernel
private theorem certP66797 : Nat.Prime 66797 := by norm_num
private theorem certP55511 : Nat.Prime 55511 := by norm_num
private theorem certP4440881 : Nat.Prime 4440881 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 55511]
  · decide
  · simp [certP2, certP5, certP55511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP48017 : Nat.Prime 48017 := by norm_num
private theorem certP1440511 : Nat.Prime 1440511 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 48017]
  · decide
  · simp [certP2, certP3, certP5, certP48017]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP893317 : Nat.Prime 893317 := by norm_num
private theorem certP5359903 : Nat.Prime 5359903 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 893317]
  · decide
  · simp [certP2, certP3, certP893317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP394187 : Nat.Prime 394187 := by norm_num
private theorem certP3153497 : Nat.Prime 3153497 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 394187]
  · decide
  · simp [certP2, certP394187]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4162616041 : Nat.Prime 4162616041 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 5, 11, 3153497]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP3153497]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP128558220996596244703013 : Nat.Prime 128558220996596244703013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1440511, 5359903, 4162616041]
  · decide
  · simp [certP2, certP1440511, certP5359903, certP4162616041]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1945 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1945*q^2) := by
  apply repeatCertificate 1945 1 1945 482254 1552 1945 1 [(2,4), (66797,1), (4440881,1), (128558220996596244703013,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP66797, certP4440881, certP128558220996596244703013]
  · decide +kernel
private theorem certP1721 : Nat.Prime 1721 := by norm_num
private theorem certP1723 : Nat.Prime 1723 := by norm_num
private theorem certP2671 : Nat.Prime 2671 := by norm_num
private theorem certP303740779 : Nat.Prime 303740779 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 11, 1723, 2671]
  · decide
  · simp [certP2, certP3, certP11, certP1723, certP2671]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP74112750077 : Nat.Prime 74112750077 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 61, 303740779]
  · decide
  · simp [certP2, certP61, certP303740779]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP347 : Nat.Prime 347 := by norm_num
private theorem certP313 : Nat.Prime 313 := by norm_num
private theorem certP379 : Nat.Prime 379 := by norm_num
private theorem certP166237 : Nat.Prime 166237 := by norm_num
private theorem certP236642359189 : Nat.Prime 236642359189 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 313, 379, 166237]
  · decide
  · simp [certP2, certP3, certP313, certP379, certP166237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2366423591891 : Nat.Prime 2366423591891 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 236642359189]
  · decide
  · simp [certP2, certP5, certP236642359189]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP259483079698031933 : Nat.Prime 259483079698031933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 79, 347, 2366423591891]
  · decide
  · simp [certP2, certP79, certP347, certP2366423591891]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1946 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1946*q^2) := by
  apply repeatCertificate 1946 2 973 241127 828 973 1 [(2,4), (17,1), (1721,1), (74112750077,1), (259483079698031933,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP1721, certP74112750077, certP259483079698031933]
  · decide +kernel
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP3923 : Nat.Prime 3923 := by norm_num
private theorem certP38261 : Nat.Prime 38261 := by norm_num
private theorem certP51033287021 : Nat.Prime 51033287021 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 17, 3923, 38261]
  · decide
  · simp [certP2, certP5, certP17, certP3923, certP38261]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP657113 : Nat.Prime 657113 := by norm_num
private theorem certP539323 : Nat.Prime 539323 := by norm_num
private theorem certP2027854481 : Nat.Prime 2027854481 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 5, 47, 539323]
  · decide
  · simp [certP2, certP5, certP47, certP539323]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP211440457538693360629 : Nat.Prime 211440457538693360629 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 7, 1889, 657113, 2027854481]
  · decide
  · simp [certP2, certP3, certP7, certP1889, certP657113, certP2027854481]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1947 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1947*q^2) := by
  apply repeatCertificate 1947 1 1947 482254 1160 1947 1 [(2,4), (17,1), (97,1), (51033287021,1), (211440457538693360629,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP97, certP51033287021, certP211440457538693360629]
  · decide +kernel
private theorem certP1697 : Nat.Prime 1697 := by norm_num
private theorem certP2647 : Nat.Prime 2647 := by norm_num
private theorem certP1079977 : Nat.Prime 1079977 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 17, 2647]
  · decide
  · simp [certP2, certP3, certP17, certP2647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2801251 : Nat.Prime 2801251 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 5, 5, 5, 5, 83]
  · decide
  · simp [certP2, certP3, certP5, certP83]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP84037531 : Nat.Prime 84037531 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 2801251]
  · decide
  · simp [certP2, certP3, certP5, certP2801251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP504225187 : Nat.Prime 504225187 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 84037531]
  · decide
  · simp [certP2, certP3, certP84037531]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4824727218356993141 : Nat.Prime 4824727218356993141 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 443, 1079977, 504225187]
  · decide
  · simp [certP2, certP5, certP443, certP1079977, certP504225187]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP406435020874393102197841 : Nat.Prime 406435020874393102197841 := by
  apply prime_of_lucas_residues _ 57 [2, 2, 2, 2, 3, 3, 3, 3, 5, 13, 4824727218356993141]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP4824727218356993141]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP268247113777099447450575061 : Nat.Prime 268247113777099447450575061 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 11, 406435020874393102197841]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP406435020874393102197841]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1948 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1948*q^2) := by
  apply repeatCertificate 1948 2 974 241127 972 1994752 12 [(13,1), (1697,1), (268247113777099447450575061,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP1697, certP268247113777099447450575061]
  · decide +kernel
private theorem certP251 : Nat.Prime 251 := by norm_num
private theorem certP1524073 : Nat.Prime 1524073 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 11, 23, 251]
  · decide
  · simp [certP2, certP3, certP11, certP23, certP251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13503286781 : Nat.Prime 13503286781 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 443, 1524073]
  · decide
  · simp [certP2, certP5, certP443, certP1524073]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1993 : Nat.Prime 1993 := by norm_num
private theorem certP3181 : Nat.Prime 3181 := by norm_num
private theorem certP152153593 : Nat.Prime 152153593 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 1993, 3181]
  · decide
  · simp [certP2, certP3, certP1993, certP3181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP49787 : Nat.Prime 49787 := by norm_num
private theorem certP27581999 : Nat.Prime 27581999 := by
  apply prime_of_lucas_residues _ 7 [2, 277, 49787]
  · decide
  · simp [certP2, certP277, certP49787]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1048115963 : Nat.Prime 1048115963 := by
  apply prime_of_lucas_residues _ 2 [2, 19, 27581999]
  · decide
  · simp [certP2, certP19, certP27581999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6288695779 : Nat.Prime 6288695779 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 1048115963]
  · decide
  · simp [certP2, certP3, certP1048115963]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3241799865503160012437 : Nat.Prime 3241799865503160012437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 11, 11, 152153593, 6288695779]
  · decide
  · simp [certP2, certP7, certP11, certP152153593, certP6288695779]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1949 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1949*q^2) := by
  apply repeatCertificate 1949 1 1949 482254 1948 1949 1 [(2,4), (5,1), (349,1), (13503286781,1), (3241799865503160012437,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP349, certP13503286781, certP3241799865503160012437]
  · decide +kernel
private theorem certP1321 : Nat.Prime 1321 := by norm_num
private theorem certP4248337 : Nat.Prime 4248337 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 3, 67, 1321]
  · decide
  · simp [certP2, certP3, certP67, certP1321]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP293 : Nat.Prime 293 := by norm_num
private theorem certP11503181 : Nat.Prime 11503181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 13, 151, 293]
  · decide
  · simp [certP2, certP5, certP13, certP151, certP293]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2254927 : Nat.Prime 2254927 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 61, 61, 101]
  · decide
  · simp [certP2, certP3, certP61, certP101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2092572257 : Nat.Prime 2092572257 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 29, 2254927]
  · decide
  · simp [certP2, certP29, certP2254927]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1950 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1950*q^2) := by
  apply repeatCertificate 1950 2 975 241127 480 49359375 5 [(2,4), (29,1), (37,1), (53,1), (4248337,1), (11503181,1), (2092572257,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP37, certP53, certP4248337, certP11503181, certP2092572257]
  · decide +kernel
private theorem certP62137 : Nat.Prime 62137 := by norm_num
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP28057 : Nat.Prime 28057 := by norm_num
private theorem certP1795649 : Nat.Prime 1795649 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 28057]
  · decide
  · simp [certP2, certP28057]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20333929277 : Nat.Prime 20333929277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 19, 149, 1795649]
  · decide
  · simp [certP2, certP19, certP149, certP1795649]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2239 : Nat.Prime 2239 := by norm_num
private theorem certP153071 : Nat.Prime 153071 := by norm_num
private theorem certP1753 : Nat.Prime 1753 := by norm_num
private theorem certP12944153 : Nat.Prime 12944153 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 71, 1753]
  · decide
  · simp [certP2, certP13, certP71, certP1753]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP60706293345309872789 : Nat.Prime 60706293345309872789 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 311, 2239, 153071, 12944153]
  · decide
  · simp [certP2, certP11, certP311, certP2239, certP153071, certP12944153]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1951 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1951*q^2) := by
  apply repeatCertificate 1951 1 1951 482254 1950 1951 1 [(2,4), (62137,1), (20333929277,1), (60706293345309872789,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP62137, certP20333929277, certP60706293345309872789]
  · decide +kernel
private theorem certP179033 : Nat.Prime 179033 := by norm_num
private theorem certP223681 : Nat.Prime 223681 := by norm_num
private theorem certP2089 : Nat.Prime 2089 := by norm_num
private theorem certP22343 : Nat.Prime 22343 := by norm_num
private theorem certP1237248361717 : Nat.Prime 1237248361717 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 47, 47, 2089, 22343]
  · decide
  · simp [certP2, certP3, certP47, certP2089, certP22343]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP42619338422771922659 : Nat.Prime 42619338422771922659 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 11, 223681, 1237248361717]
  · decide
  · simp [certP2, certP7, certP11, certP223681, certP1237248361717]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP213647504443635517623444917 : Nat.Prime 213647504443635517623444917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 179033, 42619338422771922659]
  · decide
  · simp [certP2, certP7, certP179033, certP42619338422771922659]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1952 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1952*q^2) := by
  apply repeatCertificate 1952 2 976 241127 960 1023410176 6 [(53,1), (213647504443635517623444917,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP53, certP213647504443635517623444917]
  · decide +kernel
private theorem certP2417 : Nat.Prime 2417 := by norm_num
private theorem certP4441 : Nat.Prime 4441 := by norm_num
private theorem certP32069 : Nat.Prime 32069 := by norm_num
private theorem certP41813 : Nat.Prime 41813 := by norm_num
private theorem certP127691 : Nat.Prime 127691 := by norm_num
private theorem certP21356575133 : Nat.Prime 21356575133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 41813, 127691]
  · decide
  · simp [certP2, certP41813, certP127691]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2737412891336093451301 : Nat.Prime 2737412891336093451301 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 5, 4441, 32069, 21356575133]
  · decide
  · simp [certP2, certP3, certP5, certP4441, certP32069, certP21356575133]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP926285774170307302051232381 : Nat.Prime 926285774170307302051232381 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 2417, 2737412891336093451301]
  · decide
  · simp [certP2, certP5, certP7, certP2417, certP2737412891336093451301]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1953 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1953*q^2) := by
  apply repeatCertificate 1953 1 1953 482254 1080 12813633 5 [(2,4), (41,1), (61,1), (926285774170307302051232381,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP61, certP926285774170307302051232381]
  · decide +kernel
private theorem certP163 : Nat.Prime 163 := by norm_num
private theorem certP271 : Nat.Prime 271 := by norm_num
private theorem certP1607 : Nat.Prime 1607 := by norm_num
private theorem certP2612983 : Nat.Prime 2612983 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 271, 1607]
  · decide
  · simp [certP2, certP3, certP271, certP1607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5048283157 : Nat.Prime 5048283157 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 7, 23, 2612983]
  · decide
  · simp [certP2, certP3, certP7, certP23, certP2612983]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20193132629 : Nat.Prime 20193132629 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5048283157]
  · decide
  · simp [certP2, certP5048283157]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26331844948217 : Nat.Prime 26331844948217 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 163, 20193132629]
  · decide
  · simp [certP2, certP163, certP20193132629]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1733 : Nat.Prime 1733 := by norm_num
private theorem certP12945511 : Nat.Prime 12945511 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 5, 83, 1733]
  · decide
  · simp [certP2, certP3, certP5, certP83, certP1733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12791 : Nat.Prime 12791 := by norm_num
private theorem certP445510531 : Nat.Prime 445510531 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 3, 3, 3, 5, 43, 12791]
  · decide
  · simp [certP2, certP3, certP5, certP43, certP12791]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5836569817432457093 : Nat.Prime 5836569817432457093 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 23, 12945511, 445510531]
  · decide
  · simp [certP2, certP11, certP23, certP12945511, certP445510531]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1954 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1954*q^2) := by
  apply repeatCertificate 1954 2 977 241127 976 977 1 [(2,4), (5,1), (26331844948217,1), (5836569817432457093,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP26331844948217, certP5836569817432457093]
  · decide +kernel
private theorem certP416401 : Nat.Prime 416401 := by norm_num
private theorem certP15287 : Nat.Prime 15287 := by norm_num
private theorem certP16632257 : Nat.Prime 16632257 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 17, 15287]
  · decide
  · simp [certP2, certP17, certP15287]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1144573 : Nat.Prime 1144573 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 11, 13, 23, 29]
  · decide
  · simp [certP2, certP3, certP11, certP13, certP23, certP29]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7668639101 : Nat.Prime 7668639101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 67, 1144573]
  · decide
  · simp [certP2, certP5, certP67, certP1144573]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP587 : Nat.Prime 587 := by norm_num
private theorem certP43649 : Nat.Prime 43649 := by norm_num
private theorem certP550462253093 : Nat.Prime 550462253093 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 41, 131, 587, 43649]
  · decide
  · simp [certP2, certP41, certP131, certP587, certP43649]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1955 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1955*q^2) := by
  apply repeatCertificate 1955 1 1955 482254 1408 1955 1 [(2,4), (416401,1), (16632257,1), (7668639101,1), (550462253093,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP416401, certP16632257, certP7668639101, certP550462253093]
  · decide +kernel
private theorem certP4889 : Nat.Prime 4889 := by norm_num
private theorem certP47837 : Nat.Prime 47837 := by norm_num
private theorem certP3917850301 : Nat.Prime 3917850301 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 5, 7, 13, 47837]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP13, certP47837]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP532827640937 : Nat.Prime 532827640937 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 3917850301]
  · decide
  · simp [certP2, certP17, certP3917850301]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9829 : Nat.Prime 9829 := by norm_num
private theorem certP11927 : Nat.Prime 11927 := by norm_num
private theorem certP6967242065657 : Nat.Prime 6967242065657 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 19, 23, 9829, 11927]
  · decide
  · simp [certP2, certP17, certP19, certP23, certP9829, certP11927]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1956 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1956*q^2) := by
  apply repeatCertificate 1956 2 978 241127 648 20279808 9 [(17,1), (4889,1), (532827640937,1), (6967242065657,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP4889, certP532827640937, certP6967242065657]
  · decide +kernel
private theorem certP563 : Nat.Prime 563 := by norm_num
private theorem certP37766041 : Nat.Prime 37766041 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 3, 5, 13, 43, 563]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP43, certP563]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4999 : Nat.Prime 4999 := by norm_num
private theorem certP240336463093 : Nat.Prime 240336463093 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 31, 31, 379, 4999]
  · decide
  · simp [certP2, certP3, certP11, certP31, certP379, certP4999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP46663 : Nat.Prime 46663 := by norm_num
private theorem certP238447931 : Nat.Prime 238447931 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 7, 73, 46663]
  · decide
  · simp [certP2, certP5, certP7, certP73, certP46663]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2861375173 : Nat.Prime 2861375173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 238447931]
  · decide
  · simp [certP2, certP3, certP238447931]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7002277204860757 : Nat.Prime 7002277204860757 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 3, 3, 3, 7, 13, 83, 2861375173]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP83, certP2861375173]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1957 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1957*q^2) := by
  apply repeatCertificate 1957 1 1957 482254 1836 1957 1 [(2,4), (37766041,1), (240336463093,1), (7002277204860757,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37766041, certP240336463093, certP7002277204860757]
  · decide +kernel
private theorem certP5381 : Nat.Prime 5381 := by norm_num
private theorem certP60427 : Nat.Prime 60427 := by norm_num
private theorem certP1809184381 : Nat.Prime 1809184381 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 499, 60427]
  · decide
  · simp [certP2, certP3, certP5, certP499, certP60427]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1146852834222187 : Nat.Prime 1146852834222187 := by
  apply prime_of_lucas_residues _ 29 [2, 3, 3, 3, 3, 7, 13, 43, 1809184381]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP43, certP1809184381]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP100923049411552457 : Nat.Prime 100923049411552457 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 1146852834222187]
  · decide
  · simp [certP2, certP11, certP1146852834222187]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP54024512042201676441929 : Nat.Prime 54024512042201676441929 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 7, 11, 11, 79, 100923049411552457]
  · decide
  · simp [certP2, certP7, certP11, certP79, certP100923049411552457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1958 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1958*q^2) := by
  apply repeatCertificate 1958 2 979 241127 880 14333539 5 [(2,4), (149,1), (5381,1), (54024512042201676441929,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP149, certP5381, certP54024512042201676441929]
  · decide +kernel
private theorem certP6833 : Nat.Prime 6833 := by norm_num
private theorem certP14423 : Nat.Prime 14423 := by norm_num
private theorem certP109379 : Nat.Prime 109379 := by norm_num
private theorem certP9465439903 : Nat.Prime 9465439903 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 14423, 109379]
  · decide
  · simp [certP2, certP3, certP14423, certP109379]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP795096951853 : Nat.Prime 795096951853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 9465439903]
  · decide
  · simp [certP2, certP3, certP7, certP9465439903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5591 : Nat.Prime 5591 := by norm_num
private theorem certP21139 : Nat.Prime 21139 := by norm_num
private theorem certP6382160047 : Nat.Prime 6382160047 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 5591, 21139]
  · decide
  · simp [certP2, certP3, certP5591, certP21139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP205811897195657 : Nat.Prime 205811897195657 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 29, 139, 6382160047]
  · decide
  · simp [certP2, certP29, certP139, certP6382160047]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP281775043868014803022513793958637 : Nat.Prime 281775043868014803022513793958637 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 7, 6833, 795096951853, 205811897195657]
  · decide
  · simp [certP2, certP3, certP7, certP6833, certP795096951853, certP205811897195657]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1959 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1959*q^2) := by
  apply repeatCertificate 1959 1 1959 482254 1304 1959 1 [(2,4), (5,1), (17,1), (281775043868014803022513793958637,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP17, certP281775043868014803022513793958637]
  · decide +kernel
private theorem certP167521 : Nat.Prime 167521 := by norm_num
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP4363493 : Nat.Prime 4363493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 17, 89, 103]
  · decide
  · simp [certP2, certP7, certP17, certP89, certP103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP62011 : Nat.Prime 62011 := by norm_num
private theorem certP600053 : Nat.Prime 600053 := by norm_num
private theorem certP936647265067277 : Nat.Prime 936647265067277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 29, 31, 62011, 600053]
  · decide
  · simp [certP2, certP7, certP29, certP31, certP62011, certP600053]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1960 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1960*q^2) := by
  apply repeatCertificate 1960 2 980 241127 672 9637806080 7 [(167521,1), (4363493,1), (936647265067277,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP167521, certP4363493, certP936647265067277]
  · decide +kernel
private theorem certP389 : Nat.Prime 389 := by norm_num
private theorem certP10351153 : Nat.Prime 10351153 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 3, 3, 3, 3, 7, 7, 163]
  · decide
  · simp [certP2, certP3, certP7, certP163]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP102397 : Nat.Prime 102397 := by norm_num
private theorem certP263 : Nat.Prime 263 := by norm_num
private theorem certP2399 : Nat.Prime 2399 := by norm_num
private theorem certP2957 : Nat.Prime 2957 := by norm_num
private theorem certP3119 : Nat.Prime 3119 := by norm_num
private theorem certP356754815918093269 : Nat.Prime 356754815918093269 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 13, 131, 263, 2399, 2957, 3119]
  · decide
  · simp [certP2, certP3, certP13, certP131, certP263, certP2399, certP2957, certP3119]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16804086527359898374264781 : Nat.Prime 16804086527359898374264781 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 23, 102397, 356754815918093269]
  · decide
  · simp [certP2, certP5, certP23, certP102397, certP356754815918093269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1961 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1961*q^2) := by
  apply repeatCertificate 1961 1 1961 482254 1872 1961 1 [(2,4), (389,1), (10351153,1), (16804086527359898374264781,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP389, certP10351153, certP16804086527359898374264781]
  · decide +kernel
private theorem certP40961 : Nat.Prime 40961 := by norm_num
private theorem certP91997 : Nat.Prime 91997 := by norm_num
private theorem certP487 : Nat.Prime 487 := by norm_num
private theorem certP49171 : Nat.Prime 49171 := by norm_num
private theorem certP1966841 : Nat.Prime 1966841 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 49171]
  · decide
  · simp [certP2, certP5, certP49171]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP95219 : Nat.Prime 95219 := by norm_num
private theorem certP78841333 : Nat.Prime 78841333 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 23, 95219]
  · decide
  · simp [certP2, certP3, certP23, certP95219]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1359329298451538599 : Nat.Prime 1359329298451538599 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 487, 1966841, 78841333]
  · decide
  · simp [certP2, certP3, certP487, certP1966841, certP78841333]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16311951581418463189 : Nat.Prime 16311951581418463189 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1359329298451538599]
  · decide
  · simp [certP2, certP3, certP1359329298451538599]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1962 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1962*q^2) := by
  apply repeatCertificate 1962 2 981 241127 648 6436341 5 [(2,4), (40961,1), (91997,1), (16311951581418463189,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP40961, certP91997, certP16311951581418463189]
  · decide +kernel
private theorem certP199 : Nat.Prime 199 := by norm_num
private theorem certP1303 : Nat.Prime 1303 := by norm_num
private theorem certP19069 : Nat.Prime 19069 := by norm_num
private theorem certP8837 : Nat.Prime 8837 := by norm_num
private theorem certP260671 : Nat.Prime 260671 := by norm_num
private theorem certP3128053 : Nat.Prime 3128053 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 260671]
  · decide
  · simp [certP2, certP3, certP260671]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP93841591 : Nat.Prime 93841591 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 3128053]
  · decide
  · simp [certP2, certP3, certP5, certP3128053]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16585562793341 : Nat.Prime 16585562793341 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 5, 8837, 93841591]
  · decide
  · simp [certP2, certP5, certP8837, certP93841591]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP132684502346729 : Nat.Prime 132684502346729 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 16585562793341]
  · decide
  · simp [certP2, certP16585562793341]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP158970649407213100371791327071 : Nat.Prime 158970649407213100371791327071 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 41, 197, 199, 1303, 19069, 132684502346729]
  · decide
  · simp [certP2, certP3, certP5, certP41, certP197, certP199, certP1303, certP19069, certP132684502346729]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP220333320078397357115302779320407 : Nat.Prime 220333320078397357115302779320407 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 7, 11, 158970649407213100371791327071]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP158970649407213100371791327071]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3525333121254357713844844469126513 : Nat.Prime 3525333121254357713844844469126513 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 220333320078397357115302779320407]
  · decide
  · simp [certP2, certP220333320078397357115302779320407]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1963 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1963*q^2) := by
  apply repeatCertificate 1963 1 1963 482254 1800 1963 1 [(2,4), (17,1), (3525333121254357713844844469126513,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP3525333121254357713844844469126513]
  · decide +kernel
private theorem certP652577 : Nat.Prime 652577 := by norm_num
private theorem certP56121623 : Nat.Prime 56121623 := by
  apply prime_of_lucas_residues _ 5 [2, 43, 652577]
  · decide
  · simp [certP2, certP43, certP652577]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP82162056073 : Nat.Prime 82162056073 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 61, 56121623]
  · decide
  · simp [certP2, certP3, certP61, certP56121623]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP647477 : Nat.Prime 647477 := by norm_num
private theorem certP1279 : Nat.Prime 1279 := by norm_num
private theorem certP1637 : Nat.Prime 1637 := by norm_num
private theorem certP703490929 : Nat.Prime 703490929 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 3, 7, 1279, 1637]
  · decide
  · simp [certP2, certP3, certP7, certP1279, certP1637]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP910988392472267 : Nat.Prime 910988392472267 := by
  apply prime_of_lucas_residues _ 2 [2, 647477, 703490929]
  · decide
  · simp [certP2, certP647477, certP703490929]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2011462370578765537 : Nat.Prime 2011462370578765537 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 23, 910988392472267]
  · decide
  · simp [certP2, certP3, certP23, certP910988392472267]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1964 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1964*q^2) := by
  apply repeatCertificate 1964 2 982 241127 980 2011136 12 [(37,1), (82162056073,1), (2011462370578765537,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP37, certP82162056073, certP2011462370578765537]
  · decide +kernel
private theorem certP2521 : Nat.Prime 2521 := by norm_num
private theorem certP182389 : Nat.Prime 182389 := by norm_num
private theorem certP25899239 : Nat.Prime 25899239 := by
  apply prime_of_lucas_residues _ 7 [2, 71, 182389]
  · decide
  · simp [certP2, certP71, certP182389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP51798479 : Nat.Prime 51798479 := by
  apply prime_of_lucas_residues _ 13 [2, 25899239]
  · decide
  · simp [certP2, certP25899239]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP103596959 : Nat.Prime 103596959 := by
  apply prime_of_lucas_residues _ 7 [2, 51798479]
  · decide
  · simp [certP2, certP51798479]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP207193919 : Nat.Prime 207193919 := by
  apply prime_of_lucas_residues _ 7 [2, 103596959]
  · decide
  · simp [certP2, certP103596959]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6268030437589 : Nat.Prime 6268030437589 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 2521, 207193919]
  · decide
  · simp [certP2, certP3, certP2521, certP207193919]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3121 : Nat.Prime 3121 := by norm_num
private theorem certP40163 : Nat.Prime 40163 := by norm_num
private theorem certP11888249 : Nat.Prime 11888249 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 37, 40163]
  · decide
  · simp [certP2, certP37, certP40163]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23776499 : Nat.Prime 23776499 := by
  apply prime_of_lucas_residues _ 2 [2, 11888249]
  · decide
  · simp [certP2, certP11888249]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1711907929 : Nat.Prime 1711907929 := by
  apply prime_of_lucas_residues _ 22 [2, 2, 2, 3, 3, 23776499]
  · decide
  · simp [certP2, certP3, certP23776499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP320571878784541 : Nat.Prime 320571878784541 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 3121, 1711907929]
  · decide
  · simp [certP2, certP3, certP5, certP3121, certP1711907929]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1965 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1965*q^2) := by
  apply repeatCertificate 1965 1 1965 482254 1040 1228125 5 [(2,4), (29,1), (389,1), (6268030437589,1), (320571878784541,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP389, certP6268030437589, certP320571878784541]
  · decide +kernel
private theorem certP3989 : Nat.Prime 3989 := by norm_num
private theorem certP881 : Nat.Prime 881 := by norm_num
private theorem certP1226353 : Nat.Prime 1226353 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 29, 881]
  · decide
  · simp [certP2, certP3, certP29, certP881]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1151 : Nat.Prime 1151 := by norm_num
private theorem certP11287 : Nat.Prime 11287 := by norm_num
private theorem certP254857 : Nat.Prime 254857 := by norm_num
private theorem certP13572664393 : Nat.Prime 13572664393 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 7, 317, 254857]
  · decide
  · simp [certP2, certP3, certP7, certP317, certP254857]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP223582708424816843189 : Nat.Prime 223582708424816843189 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 317, 1151, 11287, 13572664393]
  · decide
  · simp [certP2, certP317, certP1151, certP11287, certP13572664393]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP160979550065868127096081 : Nat.Prime 160979550065868127096081 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 3, 5, 223582708424816843189]
  · decide
  · simp [certP2, certP3, certP5, certP223582708424816843189]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1966 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1966*q^2) := by
  apply repeatCertificate 1966 2 983 241127 982 983 1 [(2,4), (3989,1), (1226353,1), (160979550065868127096081,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP3989, certP1226353, certP160979550065868127096081]
  · decide +kernel
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP66931 : Nat.Prime 66931 := by norm_num
private theorem certP109632979 : Nat.Prime 109632979 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 7, 13, 66931]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP66931]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3069723413 : Nat.Prime 3069723413 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 109632979]
  · decide
  · simp [certP2, certP7, certP109632979]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33211 : Nat.Prime 33211 := by norm_num
private theorem certP96661 : Nat.Prime 96661 := by norm_num
private theorem certP51363335537 : Nat.Prime 51363335537 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 33211, 96661]
  · decide
  · simp [certP2, certP33211, certP96661]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2196809860917491 : Nat.Prime 2196809860917491 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 7, 13, 47, 51363335537]
  · decide
  · simp [certP2, certP5, certP7, certP13, certP47, certP51363335537]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4393619721834983 : Nat.Prime 4393619721834983 := by
  apply prime_of_lucas_residues _ 5 [2, 2196809860917491]
  · decide
  · simp [certP2, certP2196809860917491]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18504434733927361442728175189 : Nat.Prime 18504434733927361442728175189 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 7, 7, 3069723413, 4393619721834983]
  · decide
  · simp [certP2, certP7, certP3069723413, certP4393619721834983]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP148035477871418891541825401513 : Nat.Prime 148035477871418891541825401513 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 18504434733927361442728175189]
  · decide
  · simp [certP2, certP18504434733927361442728175189]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1967 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1967*q^2) := by
  apply repeatCertificate 1967 1 1967 482254 1680 4722767 5 [(2,4), (137,1), (148035477871418891541825401513,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP137, certP148035477871418891541825401513]
  · decide +kernel
private theorem certP87281 : Nat.Prime 87281 := by norm_num
private theorem certP42593129 : Nat.Prime 42593129 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 61, 87281]
  · decide
  · simp [certP2, certP61, certP87281]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4649 : Nat.Prime 4649 := by norm_num
private theorem certP4657 : Nat.Prime 4657 := by norm_num
private theorem certP18348581 : Nat.Prime 18348581 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 197, 4657]
  · decide
  · simp [certP2, certP5, certP197, certP4657]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP211499 : Nat.Prime 211499 := by norm_num
private theorem certP46106783 : Nat.Prime 46106783 := by
  apply prime_of_lucas_residues _ 5 [2, 109, 211499]
  · decide
  · simp [certP2, certP109, certP211499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2296887361359846343769 : Nat.Prime 2296887361359846343769 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 73, 4649, 18348581, 46106783]
  · decide
  · simp [certP2, certP73, certP4649, certP18348581, certP46106783]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1968 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1968*q^2) := by
  apply repeatCertificate 1968 2 984 241127 640 64487424 7 [(42593129,1), (2296887361359846343769,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP42593129, certP2296887361359846343769]
  · decide +kernel
private theorem certP131297 : Nat.Prime 131297 := by norm_num
private theorem certP548263 : Nat.Prime 548263 := by norm_num
private theorem certP75206332237 : Nat.Prime 75206332237 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 23, 71, 548263]
  · decide
  · simp [certP2, certP3, certP7, certP23, certP71, certP548263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11677 : Nat.Prime 11677 := by norm_num
private theorem certP1167701 : Nat.Prime 1167701 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 11677]
  · decide
  · simp [certP2, certP5, certP11677]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3662559577757 : Nat.Prime 3662559577757 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 103, 331, 1167701]
  · decide
  · simp [certP2, certP23, certP103, certP331, certP1167701]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14664888549339029 : Nat.Prime 14664888549339029 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 11, 13, 3662559577757]
  · decide
  · simp [certP2, certP7, certP11, certP13, certP3662559577757]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1969 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1969*q^2) := by
  apply repeatCertificate 1969 1 1969 482254 1780 1969 1 [(2,4), (401,1), (131297,1), (75206332237,1), (14664888549339029,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP401, certP131297, certP75206332237, certP14664888549339029]
  · decide +kernel
private theorem certP11083 : Nat.Prime 11083 := by norm_num
private theorem certP87045883 : Nat.Prime 87045883 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 11, 17, 11083]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP17, certP11083]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP348183533 : Nat.Prime 348183533 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 87045883]
  · decide
  · simp [certP2, certP87045883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1314741020609 : Nat.Prime 1314741020609 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 59, 348183533]
  · decide
  · simp [certP2, certP59, certP348183533]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7573 : Nat.Prime 7573 := by norm_num
private theorem certP599 : Nat.Prime 599 := by norm_num
private theorem certP9463 : Nat.Prime 9463 := by norm_num
private theorem certP113366741 : Nat.Prime 113366741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 599, 9463]
  · decide
  · simp [certP2, certP5, certP599, certP9463]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37775158502093 : Nat.Prime 37775158502093 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 7573, 113366741]
  · decide
  · simp [certP2, certP11, certP7573, certP113366741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP294646236316325401 : Nat.Prime 294646236316325401 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 5, 5, 13, 37775158502093]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP37775158502093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1970 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1970*q^2) := by
  apply repeatCertificate 1970 2 985 241127 784 985 1 [(2,4), (37,2), (1314741020609,1), (294646236316325401,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP1314741020609, certP294646236316325401]
  · decide +kernel
private theorem certP2801 : Nat.Prime 2801 := by norm_num
private theorem certP1366889 : Nat.Prime 1366889 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 61, 2801]
  · decide
  · simp [certP2, certP61, certP2801]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1601 : Nat.Prime 1601 := by norm_num
private theorem certP20300681 : Nat.Prime 20300681 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 317, 1601]
  · decide
  · simp [certP2, certP5, certP317, certP1601]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP162405449 : Nat.Prime 162405449 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 20300681]
  · decide
  · simp [certP2, certP20300681]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2797 : Nat.Prime 2797 := by norm_num
private theorem certP9323 : Nat.Prime 9323 := by norm_num
private theorem certP2503337377 : Nat.Prime 2503337377 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 2797, 9323]
  · decide
  · simp [certP2, certP3, certP2797, certP9323]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1971 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1971*q^2) := by
  apply repeatCertificate 1971 1 1971 482254 1296 1047470211 5 [(2,4), (5,1), (89,1), (181,1), (1366889,1), (162405449,1), (2503337377,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP89, certP181, certP1366889, certP162405449, certP2503337377]
  · decide +kernel
private theorem certP23873 : Nat.Prime 23873 := by norm_num
private theorem certP489941 : Nat.Prime 489941 := by norm_num
private theorem certP653 : Nat.Prime 653 := by norm_num
private theorem certP56633 : Nat.Prime 56633 := by norm_num
private theorem certP1103 : Nat.Prime 1103 := by norm_num
private theorem certP82268359 : Nat.Prime 82268359 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 31, 401, 1103]
  · decide
  · simp [certP2, certP3, certP31, certP401, certP1103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3555817288878040123997 : Nat.Prime 3555817288878040123997 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 37, 53, 149, 653, 56633, 82268359]
  · decide
  · simp [certP2, certP37, certP53, certP149, certP653, certP56633, certP82268359]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1972 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1972*q^2) := by
  apply repeatCertificate 1972 2 986 241127 896 252416 9 [(23873,1), (489941,1), (3555817288878040123997,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP23873, certP489941, certP3555817288878040123997]
  · decide +kernel
private theorem certP3613 : Nat.Prime 3613 := by norm_num
private theorem certP383 : Nat.Prime 383 := by norm_num
private theorem certP2909 : Nat.Prime 2909 := by norm_num
private theorem certP4456589 : Nat.Prime 4456589 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 383, 2909]
  · decide
  · simp [certP2, certP383, certP2909]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP409 : Nat.Prime 409 := by norm_num
private theorem certP654001 : Nat.Prime 654001 := by norm_num
private theorem certP1069945637 : Nat.Prime 1069945637 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 409, 654001]
  · decide
  · simp [certP2, certP409, certP654001]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP947 : Nat.Prime 947 := by norm_num
private theorem certP6101 : Nat.Prime 6101 := by norm_num
private theorem certP243625133 : Nat.Prime 243625133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 67, 149, 6101]
  · decide
  · simp [certP2, certP67, certP149, certP6101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP42390773143 : Nat.Prime 42390773143 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 29, 243625133]
  · decide
  · simp [certP2, certP3, certP29, certP243625133]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4656711211304837 : Nat.Prime 4656711211304837 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 29, 947, 42390773143]
  · decide
  · simp [certP2, certP29, certP947, certP42390773143]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1973 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1973*q^2) := by
  apply repeatCertificate 1973 1 1973 482254 1972 1973 1 [(2,4), (3613,1), (4456589,1), (1069945637,1), (4656711211304837,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP3613, certP4456589, certP1069945637, certP4656711211304837]
  · decide +kernel
private theorem certP266677 : Nat.Prime 266677 := by norm_num
private theorem certP1142473 : Nat.Prime 1142473 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 181, 263]
  · decide
  · simp [certP2, certP3, certP181, certP263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP567991 : Nat.Prime 567991 := by norm_num
private theorem certP380263827701399 : Nat.Prime 380263827701399 := by
  apply prime_of_lucas_residues _ 11 [2, 293, 1142473, 567991]
  · decide
  · simp [certP2, certP293, certP1142473, certP567991]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP141868828838837938921 : Nat.Prime 141868828838837938921 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 3109, 380263827701399]
  · decide
  · simp [certP2, certP3, certP5, certP3109, certP380263827701399]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1974 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1974*q^2) := by
  apply repeatCertificate 1974 2 987 241127 552 79947 5 [(2,4), (5,1), (13,1), (1733,1), (266677,1), (141868828838837938921,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP1733, certP266677, certP141868828838837938921]
  · decide +kernel
private theorem certP1901 : Nat.Prime 1901 := by norm_num
private theorem certP6857 : Nat.Prime 6857 := by norm_num
private theorem certP14153 : Nat.Prime 14153 := by norm_num
private theorem certP10333 : Nat.Prime 10333 := by norm_num
private theorem certP1405289 : Nat.Prime 1405289 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 10333]
  · decide
  · simp [certP2, certP17, certP10333]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2255263 : Nat.Prime 2255263 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 19, 73, 271]
  · decide
  · simp [certP2, certP3, certP19, certP73, certP271]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20252117403169 : Nat.Prime 20252117403169 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 2, 3, 7, 7, 23, 83, 2255263]
  · decide
  · simp [certP2, certP3, certP7, certP23, certP83, certP2255263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP243025408838029 : Nat.Prime 243025408838029 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 20252117403169]
  · decide
  · simp [certP2, certP3, certP20252117403169]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1975 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1975*q^2) := by
  apply repeatCertificate 1975 1 1975 482254 1560 1234375 3 [(2,4), (1901,1), (6857,1), (14153,1), (1405289,1), (243025408838029,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1901, certP6857, certP14153, certP1405289, certP243025408838029]
  · decide +kernel
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP2503 : Nat.Prime 2503 := by norm_num
private theorem certP24038813 : Nat.Prime 24038813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 7, 7, 7, 2503]
  · decide
  · simp [certP2, certP7, certP2503]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP70634801 : Nat.Prime 70634801 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 5, 41, 59, 73]
  · decide
  · simp [certP2, certP5, certP41, certP59, certP73]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1811 : Nat.Prime 1811 := by norm_num
private theorem certP461 : Nat.Prime 461 := by norm_num
private theorem certP647 : Nat.Prime 647 := by norm_num
private theorem certP2982671 : Nat.Prime 2982671 := by
  apply prime_of_lucas_residues _ 23 [2, 5, 461, 647]
  · decide
  · simp [certP2, certP5, certP461, certP647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1836549841541 : Nat.Prime 1836549841541 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 17, 1811, 2982671]
  · decide
  · simp [certP2, certP5, certP17, certP1811, certP2982671]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1976 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1976*q^2) := by
  apply repeatCertificate 1976 2 988 241127 864 4046848 7 [(5,1), (157,1), (24038813,1), (70634801,1), (1836549841541,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP157, certP24038813, certP70634801, certP1836549841541]
  · decide +kernel
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP402359 : Nat.Prime 402359 := by norm_num
private theorem certP4421 : Nat.Prime 4421 := by norm_num
private theorem certP38869433 : Nat.Prime 38869433 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 157, 4421]
  · decide
  · simp [certP2, certP7, certP157, certP4421]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP77738867 : Nat.Prime 77738867 := by
  apply prime_of_lucas_residues _ 2 [2, 38869433]
  · decide
  · simp [certP2, certP38869433]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP750694386894073 : Nat.Prime 750694386894073 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 402359, 77738867]
  · decide
  · simp [certP2, certP3, certP402359, certP77738867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7351 : Nat.Prime 7351 := by norm_num
private theorem certP423991 : Nat.Prime 423991 := by norm_num
private theorem certP317909299783 : Nat.Prime 317909299783 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 17, 7351, 423991]
  · decide
  · simp [certP2, certP3, certP17, certP7351, certP423991]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3814911597397 : Nat.Prime 3814911597397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 317909299783]
  · decide
  · simp [certP2, certP3, certP317909299783]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4440557099370109 : Nat.Prime 4440557099370109 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 97, 3814911597397]
  · decide
  · simp [certP2, certP3, certP97, certP3814911597397]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1977 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1977*q^2) := by
  apply repeatCertificate 1977 1 1977 482254 1316 1977 1 [(2,4), (29,1), (257,1), (750694386894073,1), (4440557099370109,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP257, certP750694386894073, certP4440557099370109]
  · decide +kernel
private theorem certP3053881 : Nat.Prime 3053881 := by
  apply prime_of_lucas_residues _ 23 [2, 2, 2, 3, 3, 5, 17, 499]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7589 : Nat.Prime 7589 := by norm_num
private theorem certP16528843 : Nat.Prime 16528843 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 11, 11, 7589]
  · decide
  · simp [certP2, certP3, certP11, certP7589]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP661153721 : Nat.Prime 661153721 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 16528843]
  · decide
  · simp [certP2, certP5, certP16528843]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7607 : Nat.Prime 7607 := by norm_num
private theorem certP16253 : Nat.Prime 16253 := by norm_num
private theorem certP227 : Nat.Prime 227 := by norm_num
private theorem certP40093 : Nat.Prime 40093 := by norm_num
private theorem certP54606667 : Nat.Prime 54606667 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 227, 40093]
  · decide
  · simp [certP2, certP3, certP227, certP40093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27005524246475429 : Nat.Prime 27005524246475429 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7607, 16253, 54606667]
  · decide
  · simp [certP2, certP7607, certP16253, certP54606667]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1978 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1978*q^2) := by
  apply repeatCertificate 1978 2 989 241127 924 989 1 [(2,4), (13,1), (3053881,1), (661153721,1), (27005524246475429,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP3053881, certP661153721, certP27005524246475429]
  · decide +kernel
private theorem certP385657 : Nat.Prime 385657 := by norm_num
private theorem certP409817 : Nat.Prime 409817 := by norm_num
private theorem certP99713 : Nat.Prime 99713 := by norm_num
private theorem certP243698573 : Nat.Prime 243698573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 47, 99713]
  · decide
  · simp [certP2, certP13, certP47, certP99713]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29207 : Nat.Prime 29207 := by norm_num
private theorem certP14253017 : Nat.Prime 14253017 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 61, 29207]
  · decide
  · simp [certP2, certP61, certP29207]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP798168953 : Nat.Prime 798168953 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 14253017]
  · decide
  · simp [certP2, certP7, certP14253017]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1979 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1979*q^2) := by
  apply repeatCertificate 1979 1 1979 482254 1978 1979 1 [(2,4), (5,2), (157,1), (673,1), (385657,1), (409817,1), (243698573,1), (798168953,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP157, certP673, certP385657, certP409817, certP243698573, certP798168953]
  · decide +kernel
private theorem certP15937 : Nat.Prime 15937 := by norm_num
private theorem certP1721197 : Nat.Prime 1721197 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 3, 15937]
  · decide
  · simp [certP2, certP3, certP15937]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21149 : Nat.Prime 21149 := by norm_num
private theorem certP26647741 : Nat.Prime 26647741 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 7, 21149]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP21149]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22397 : Nat.Prime 22397 := by norm_num
private theorem certP696546701 : Nat.Prime 696546701 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 5, 311, 22397]
  · decide
  · simp [certP2, certP5, certP311, certP22397]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37122792165304883 : Nat.Prime 37122792165304883 := by
  apply prime_of_lucas_residues _ 2 [2, 26647741, 696546701]
  · decide
  · simp [certP2, certP26647741, certP696546701]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP74245584330609767 : Nat.Prime 74245584330609767 := by
  apply prime_of_lucas_residues _ 5 [2, 37122792165304883]
  · decide
  · simp [certP2, certP37122792165304883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP221845805979861983797 : Nat.Prime 221845805979861983797 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 83, 74245584330609767]
  · decide
  · simp [certP2, certP3, certP83, certP74245584330609767]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1980 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1980*q^2) := by
  apply repeatCertificate 1980 2 990 241127 480 12830400000 9 [(1721197,1), (221845805979861983797,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP1721197, certP221845805979861983797]
  · decide +kernel
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP8849 : Nat.Prime 8849 := by norm_num
private theorem certP192323 : Nat.Prime 192323 := by norm_num
private theorem certP15385841 : Nat.Prime 15385841 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 192323]
  · decide
  · simp [certP2, certP5, certP192323]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP110807 : Nat.Prime 110807 := by norm_num
private theorem certP33242101 : Nat.Prime 33242101 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 5, 110807]
  · decide
  · simp [certP2, certP3, certP5, certP110807]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3607 : Nat.Prime 3607 := by norm_num
private theorem certP3433 : Nat.Prime 3433 := by norm_num
private theorem certP1517387 : Nat.Prime 1517387 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 17, 3433]
  · decide
  · simp [certP2, certP13, certP17, certP3433]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP558398417 : Nat.Prime 558398417 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 23, 1517387]
  · decide
  · simp [certP2, certP23, certP1517387]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP48339434162857 : Nat.Prime 48339434162857 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3607, 558398417]
  · decide
  · simp [certP2, certP3, certP3607, certP558398417]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1981 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1981*q^2) := by
  apply repeatCertificate 1981 1 1981 482254 1692 1981 1 [(2,4), (229,1), (8849,1), (15385841,1), (33242101,1), (48339434162857,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP229, certP8849, certP15385841, certP33242101, certP48339434162857]
  · decide +kernel
private theorem certP720023 : Nat.Prime 720023 := by norm_num
private theorem certP852079 : Nat.Prime 852079 := by norm_num
private theorem certP1117927649 : Nat.Prime 1117927649 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 41, 852079]
  · decide
  · simp [certP2, certP41, certP852079]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP96331 : Nat.Prime 96331 := by norm_num
private theorem certP140617 : Nat.Prime 140617 := by norm_num
private theorem certP207239 : Nat.Prime 207239 := by norm_num
private theorem certP5614426239014507 : Nat.Prime 5614426239014507 := by
  apply prime_of_lucas_residues _ 2 [2, 96331, 140617, 207239]
  · decide
  · simp [certP2, certP96331, certP140617, certP207239]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP813463278234584908163097825538021 : Nat.Prime 813463278234584908163097825538021 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 720023, 1117927649, 5614426239014507]
  · decide
  · simp [certP2, certP3, certP5, certP720023, certP1117927649, certP5614426239014507]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1982 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1982*q^2) := by
  apply repeatCertificate 1982 2 991 241127 990 991 1 [(2,4), (813463278234584908163097825538021,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP813463278234584908163097825538021]
  · decide +kernel
private theorem certP516821 : Nat.Prime 516821 := by norm_num
private theorem certP3307 : Nat.Prime 3307 := by norm_num
private theorem certP2437 : Nat.Prime 2437 := by norm_num
private theorem certP48779 : Nat.Prime 48779 := by norm_num
private theorem certP2971519123 : Nat.Prime 2971519123 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 11, 13, 71, 48779]
  · decide
  · simp [certP2, certP3, certP11, certP13, certP71, certP48779]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP72415921027511 : Nat.Prime 72415921027511 := by
  apply prime_of_lucas_residues _ 17 [2, 5, 2437, 2971519123]
  · decide
  · simp [certP2, certP5, certP2437, certP2971519123]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP971328652598842325113 : Nat.Prime 971328652598842325113 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 13, 13, 3307, 72415921027511]
  · decide
  · simp [certP2, certP3, certP13, certP3307, certP72415921027511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP600727918486280024389385981 : Nat.Prime 600727918486280024389385981 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 17, 17, 107, 971328652598842325113]
  · decide
  · simp [certP2, certP5, certP17, certP107, certP971328652598842325113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1983 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1983*q^2) := by
  apply repeatCertificate 1983 1 1983 482254 1320 160623 5 [(2,4), (516821,1), (600727918486280024389385981,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP516821, certP600727918486280024389385981]
  · decide +kernel
private theorem certP197297 : Nat.Prime 197297 := by norm_num
private theorem certP337091 : Nat.Prime 337091 := by norm_num
private theorem certP10786913 : Nat.Prime 10786913 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 337091]
  · decide
  · simp [certP2, certP337091]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP692790733 : Nat.Prime 692790733 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 17, 73, 1723]
  · decide
  · simp [certP2, certP3, certP17, certP73, certP1723]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP85944847173049 : Nat.Prime 85944847173049 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 3, 1723, 692790733]
  · decide
  · simp [certP2, certP3, certP1723, certP692790733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1984 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1984*q^2) := by
  apply repeatCertificate 1984 2 992 241127 960 66571993088 7 [(197297,1), (10786913,1), (85944847173049,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP197297, certP10786913, certP85944847173049]
  · decide +kernel
theorem range1921_1984 (s : ℕ) (lo : 1921 ≤ s) (hi : s ≤ 1984) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row1921
  · exact row1922
  · exact row1923
  · exact row1924
  · exact row1925
  · exact row1926
  · exact row1927
  · exact row1928
  · exact row1929
  · exact row1930
  · exact row1931
  · exact row1932
  · exact row1933
  · exact row1934
  · exact row1935
  · exact row1936
  · exact row1937
  · exact row1938
  · exact row1939
  · exact row1940
  · exact row1941
  · exact row1942
  · exact row1943
  · exact row1944
  · exact row1945
  · exact row1946
  · exact row1947
  · exact row1948
  · exact row1949
  · exact row1950
  · exact row1951
  · exact row1952
  · exact row1953
  · exact row1954
  · exact row1955
  · exact row1956
  · exact row1957
  · exact row1958
  · exact row1959
  · exact row1960
  · exact row1961
  · exact row1962
  · exact row1963
  · exact row1964
  · exact row1965
  · exact row1966
  · exact row1967
  · exact row1968
  · exact row1969
  · exact row1970
  · exact row1971
  · exact row1972
  · exact row1973
  · exact row1974
  · exact row1975
  · exact row1976
  · exact row1977
  · exact row1978
  · exact row1979
  · exact row1980
  · exact row1981
  · exact row1982
  · exact row1983
  · exact row1984
end TotientCounterexample.RepeatedRange_1921_1984
#print axioms TotientCounterexample.RepeatedRange_1921_1984.range1921_1984
