import Repeated
namespace TotientCounterexample.RepeatedRange_1409_1472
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
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP401 : Nat.Prime 401 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP179 : Nat.Prime 179 := by norm_num
private theorem certP756443 : Nat.Prime 756443 := by norm_num
private theorem certP783172669849 : Nat.Prime 783172669849 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 179, 241, 756443]
  · decide
  · simp [certP2, certP3, certP179, certP241, certP756443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP7159 : Nat.Prime 7159 := by norm_num
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP157483 : Nat.Prime 157483 := by norm_num
private theorem certP20787757 : Nat.Prime 20787757 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 157483]
  · decide
  · simp [certP2, certP3, certP11, certP157483]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3237718181209429 : Nat.Prime 3237718181209429 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 7, 7, 37, 7159, 20787757]
  · decide
  · simp [certP2, certP3, certP7, certP37, certP7159, certP20787757]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1409 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1409*q^2) := by
  apply repeatCertificate 1409 1 1409 482254 1408 1409 1 [(2,4), (5,1), (17,1), (241,1), (401,1), (783172669849,1), (3237718181209429,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP17, certP241, certP401, certP783172669849, certP3237718181209429]
  · decide +kernel
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP11369 : Nat.Prime 11369 := by norm_num
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP4397 : Nat.Prime 4397 := by norm_num
private theorem certP21088013 : Nat.Prime 21088013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 109, 4397]
  · decide
  · simp [certP2, certP11, certP109, certP4397]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3307 : Nat.Prime 3307 := by norm_num
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP30689 : Nat.Prime 30689 := by norm_num
private theorem certP39150264191 : Nat.Prime 39150264191 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 29, 53, 83, 30689]
  · decide
  · simp [certP2, certP5, certP29, certP53, certP83, certP30689]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28224443362160867 : Nat.Prime 28224443362160867 := by
  apply prime_of_lucas_residues _ 2 [2, 109, 3307, 39150264191]
  · decide
  · simp [certP2, certP109, certP3307, certP39150264191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27095465627674432321 : Nat.Prime 27095465627674432321 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 2, 3, 5, 28224443362160867]
  · decide
  · simp [certP2, certP3, certP5, certP28224443362160867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1410 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1410*q^2) := by
  apply repeatCertificate 1410 2 705 241127 368 705 1 [(2,4), (13,1), (11369,1), (21088013,1), (27095465627674432321,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP11369, certP21088013, certP27095465627674432321]
  · decide +kernel
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP362393 : Nat.Prime 362393 := by norm_num
private theorem certP751481 : Nat.Prime 751481 := by norm_num
private theorem certP372269 : Nat.Prime 372269 := by norm_num
private theorem certP3011 : Nat.Prime 3011 := by norm_num
private theorem certP10133 : Nat.Prime 10133 := by norm_num
private theorem certP122041853 : Nat.Prime 122041853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3011, 10133]
  · decide
  · simp [certP2, certP3011, certP10133]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2180755131573937 : Nat.Prime 2180755131573937 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 372269, 122041853]
  · decide
  · simp [certP2, certP3, certP372269, certP122041853]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1632240862842192495694213 : Nat.Prime 1632240862842192495694213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 83, 751481, 2180755131573937]
  · decide
  · simp [certP2, certP3, certP83, certP751481, certP2180755131573937]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1411 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1411*q^2) := by
  apply repeatCertificate 1411 1 1411 482254 1312 1411 1 [(2,4), (89,1), (317,1), (362393,1), (1632240862842192495694213,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP89, certP317, certP362393, certP1632240862842192495694213]
  · decide +kernel
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP105319 : Nat.Prime 105319 := by norm_num
private theorem certP19267 : Nat.Prime 19267 := by norm_num
private theorem certP4161673 : Nat.Prime 4161673 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 3, 19267]
  · decide
  · simp [certP2, certP3, certP19267]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP54349601597189 : Nat.Prime 54349601597189 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 31, 105319, 4161673]
  · decide
  · simp [certP2, certP31, certP105319, certP4161673]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP331 : Nat.Prime 331 := by norm_num
private theorem certP10039 : Nat.Prime 10039 := by norm_num
private theorem certP1505851 : Nat.Prime 1505851 := by
  apply prime_of_lucas_residues _ 12 [2, 3, 5, 5, 10039]
  · decide
  · simp [certP2, certP3, certP5, certP10039]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP433 : Nat.Prime 433 := by norm_num
private theorem certP4459901 : Nat.Prime 4459901 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 103, 433]
  · decide
  · simp [certP2, certP5, certP103, certP433]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP240081651219086749 : Nat.Prime 240081651219086749 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 331, 1505851, 4459901]
  · decide
  · simp [certP2, certP3, certP331, certP1505851, certP4459901]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1412 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1412*q^2) := by
  apply repeatCertificate 1412 2 706 241127 704 180736 9 [(54349601597189,1), (240081651219086749,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP54349601597189, certP240081651219086749]
  · decide +kernel
private theorem certP52501 : Nat.Prime 52501 := by norm_num
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP172619 : Nat.Prime 172619 := by norm_num
private theorem certP345928477 : Nat.Prime 345928477 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 167, 172619]
  · decide
  · simp [certP2, certP3, certP167, certP172619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP139 : Nat.Prime 139 := by norm_num
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP761 : Nat.Prime 761 := by norm_num
private theorem certP134168668141 : Nat.Prime 134168668141 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 13, 37, 41, 149, 761]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP37, certP41, certP149, certP761]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53710401230205121 : Nat.Prime 53710401230205121 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 2, 3, 3, 5, 139, 134168668141]
  · decide
  · simp [certP2, certP3, certP5, certP139, certP134168668141]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1413 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1413*q^2) := by
  apply repeatCertificate 1413 1 1413 482254 936 9270693 5 [(2,4), (52501,1), (345928477,1), (53710401230205121,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP52501, certP345928477, certP53710401230205121]
  · decide +kernel
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP63541 : Nat.Prime 63541 := by norm_num
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP397 : Nat.Prime 397 := by norm_num
private theorem certP7846309 : Nat.Prime 7846309 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 61, 397]
  · decide
  · simp [certP2, certP3, certP61, certP397]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP345923 : Nat.Prime 345923 := by norm_num
private theorem certP48429221 : Nat.Prime 48429221 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 345923]
  · decide
  · simp [certP2, certP5, certP7, certP345923]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1093 : Nat.Prime 1093 := by norm_num
private theorem certP23977 : Nat.Prime 23977 := by norm_num
private theorem certP1257929329 : Nat.Prime 1257929329 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 1093, 23977]
  · decide
  · simp [certP2, certP3, certP1093, certP23977]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1414 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1414*q^2) := by
  apply repeatCertificate 1414 2 707 241127 600 707 1 [(2,4), (53,1), (97,1), (63541,1), (7846309,1), (48429221,1), (1257929329,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP97, certP63541, certP7846309, certP48429221, certP1257929329]
  · decide +kernel
private theorem certP26729 : Nat.Prime 26729 := by norm_num
private theorem certP1282993 : Nat.Prime 1282993 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 26729]
  · decide
  · simp [certP2, certP3, certP26729]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP163 : Nat.Prime 163 := by norm_num
private theorem certP8269 : Nat.Prime 8269 := by norm_num
private theorem certP5391389 : Nat.Prime 5391389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 163, 8269]
  · decide
  · simp [certP2, certP163, certP8269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP75479447 : Nat.Prime 75479447 := by
  apply prime_of_lucas_residues _ 7 [2, 7, 5391389]
  · decide
  · simp [certP2, certP7, certP5391389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP774716817158969 : Nat.Prime 774716817158969 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 1282993, 75479447]
  · decide
  · simp [certP2, certP1282993, certP75479447]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP953 : Nat.Prime 953 := by norm_num
private theorem certP1511 : Nat.Prime 1511 := by norm_num
private theorem certP8639899 : Nat.Prime 8639899 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 953, 1511]
  · decide
  · simp [certP2, certP3, certP953, certP1511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP861799 : Nat.Prime 861799 := by norm_num
private theorem certP180977791 : Nat.Prime 180977791 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 5, 7, 861799]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP861799]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6254519341932437 : Nat.Prime 6254519341932437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 8639899, 180977791]
  · decide
  · simp [certP2, certP8639899, certP180977791]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1415 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1415*q^2) := by
  apply repeatCertificate 1415 1 1415 482254 1128 1415 1 [(2,4), (13,3), (774716817158969,1), (6254519341932437,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP774716817158969, certP6254519341932437]
  · decide +kernel
private theorem certP3797 : Nat.Prime 3797 := by norm_num
private theorem certP775193 : Nat.Prime 775193 := by norm_num
private theorem certP1550387 : Nat.Prime 1550387 := by
  apply prime_of_lucas_residues _ 2 [2, 775193]
  · decide
  · simp [certP2, certP775193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP595348609 : Nat.Prime 595348609 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 2, 2, 2, 3, 1550387]
  · decide
  · simp [certP2, certP3, certP1550387]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP199 : Nat.Prime 199 := by norm_num
private theorem certP1823 : Nat.Prime 1823 := by norm_num
private theorem certP74006509 : Nat.Prime 74006509 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 17, 199, 1823]
  · decide
  · simp [certP2, certP3, certP17, certP199, certP1823]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP292473723569 : Nat.Prime 292473723569 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 13, 19, 74006509]
  · decide
  · simp [certP2, certP13, certP19, certP74006509]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP614194819494901 : Nat.Prime 614194819494901 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 5, 7, 292473723569]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP292473723569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1416 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1416*q^2) := by
  apply repeatCertificate 1416 2 708 241127 464 2899968 7 [(5,1), (61,1), (3797,1), (595348609,1), (614194819494901,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP61, certP3797, certP595348609, certP614194819494901]
  · decide +kernel
private theorem certP434717 : Nat.Prime 434717 := by norm_num
private theorem certP479 : Nat.Prime 479 := by norm_num
private theorem certP683 : Nat.Prime 683 := by norm_num
private theorem certP15703537 : Nat.Prime 15703537 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 479, 683]
  · decide
  · simp [certP2, certP3, certP479, certP683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13963 : Nat.Prime 13963 := by norm_num
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP283799 : Nat.Prime 283799 := by norm_num
private theorem certP175387783 : Nat.Prime 175387783 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 103, 283799]
  · decide
  · simp [certP2, certP3, certP103, certP283799]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22800411791 : Nat.Prime 22800411791 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 13, 175387783]
  · decide
  · simp [certP2, certP5, certP13, certP175387783]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18741938492203 : Nat.Prime 18741938492203 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 137, 22800411791]
  · decide
  · simp [certP2, certP3, certP137, certP22800411791]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1046774748666521957 : Nat.Prime 1046774748666521957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13963, 18741938492203]
  · decide
  · simp [certP2, certP13963, certP18741938492203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1417 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1417*q^2) := by
  apply repeatCertificate 1417 1 1417 482254 1296 1417 1 [(2,4), (37,1), (61,1), (434717,1), (15703537,1), (1046774748666521957,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP61, certP434717, certP15703537, certP1046774748666521957]
  · decide +kernel
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP757 : Nat.Prime 757 := by norm_num
private theorem certP1321 : Nat.Prime 1321 := by norm_num
private theorem certP4493 : Nat.Prime 4493 := by norm_num
private theorem certP213669109 : Nat.Prime 213669109 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 3, 1321, 4493]
  · decide
  · simp [certP2, certP3, certP1321, certP4493]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP3607 : Nat.Prime 3607 := by norm_num
private theorem certP1579867 : Nat.Prime 1579867 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 73, 3607]
  · decide
  · simp [certP2, certP3, certP73, certP3607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP220123 : Nat.Prime 220123 := by norm_num
private theorem certP130312817 : Nat.Prime 130312817 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 37, 220123]
  · decide
  · simp [certP2, certP37, certP220123]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11117353639788307 : Nat.Prime 11117353639788307 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 3, 1579867, 130312817]
  · decide
  · simp [certP2, certP3, certP1579867, certP130312817]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11650986614498145737 : Nat.Prime 11650986614498145737 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 131, 11117353639788307]
  · decide
  · simp [certP2, certP131, certP11117353639788307]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1418 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1418*q^2) := by
  apply repeatCertificate 1418 2 709 241127 708 709 1 [(2,4), (113,1), (757,1), (213669109,1), (11650986614498145737,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP757, certP213669109, certP11650986614498145737]
  · decide +kernel
private theorem certP809 : Nat.Prime 809 := by norm_num
private theorem certP2377 : Nat.Prime 2377 := by norm_num
private theorem certP3593 : Nat.Prime 3593 := by norm_num
private theorem certP68324489 : Nat.Prime 68324489 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2377, 3593]
  · decide
  · simp [certP2, certP2377, certP3593]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP421 : Nat.Prime 421 := by norm_num
private theorem certP5556727639 : Nat.Prime 5556727639 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 3, 7, 11, 89, 107, 421]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP89, certP107, certP421]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53700215903297 : Nat.Prime 53700215903297 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 151, 5556727639]
  · decide
  · simp [certP2, certP151, certP5556727639]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10954844044272589 : Nat.Prime 10954844044272589 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 17, 53700215903297]
  · decide
  · simp [certP2, certP3, certP17, certP53700215903297]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1104248279662676971201 : Nat.Prime 1104248279662676971201 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 7, 10954844044272589]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP10954844044272589]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1419 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1419*q^2) := by
  apply repeatCertificate 1419 1 1419 482254 840 114939 5 [(2,4), (809,1), (68324489,1), (1104248279662676971201,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP809, certP68324489, certP1104248279662676971201]
  · decide +kernel
private theorem certP27281 : Nat.Prime 27281 := by norm_num
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP859 : Nat.Prime 859 := by norm_num
private theorem certP971 : Nat.Prime 971 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP1790951 : Nat.Prime 1790951 := by
  apply prime_of_lucas_residues _ 13 [2, 5, 5, 7, 7, 17, 43]
  · decide
  · simp [certP2, certP5, certP7, certP17, certP43]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP218496023 : Nat.Prime 218496023 := by
  apply prime_of_lucas_residues _ 5 [2, 61, 1790951]
  · decide
  · simp [certP2, certP61, certP1790951]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6554880691 : Nat.Prime 6554880691 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 218496023]
  · decide
  · simp [certP2, certP3, certP5, certP218496023]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2524670936187286524229 : Nat.Prime 2524670936187286524229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 101, 127, 859, 971, 6554880691]
  · decide
  · simp [certP2, certP3, certP101, certP127, certP859, certP971, certP6554880691]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1420 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1420*q^2) := by
  apply repeatCertificate 1420 2 710 241127 560 568000000 9 [(41,1), (27281,1), (2524670936187286524229,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP41, certP27281, certP2524670936187286524229]
  · decide +kernel
private theorem certP313 : Nat.Prime 313 := by norm_num
private theorem certP733 : Nat.Prime 733 := by norm_num
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP3253949 : Nat.Prime 3253949 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 113, 313]
  · decide
  · simp [certP2, certP23, certP113, certP313]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP585710821 : Nat.Prime 585710821 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 3253949]
  · decide
  · simp [certP2, certP3, certP5, certP3253949]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19219 : Nat.Prime 19219 := by norm_num
private theorem certP827347 : Nat.Prime 827347 := by norm_num
private theorem certP3116553270629 : Nat.Prime 3116553270629 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 7, 19219, 827347]
  · decide
  · simp [certP2, certP7, certP19219, certP827347]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1421 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1421*q^2) := by
  apply repeatCertificate 1421 1 1421 482254 1176 8191782221 5 [(2,4), (5,1), (313,1), (733,1), (585710821,1), (3116553270629,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP313, certP733, certP585710821, certP3116553270629]
  · decide +kernel
private theorem certP337 : Nat.Prime 337 := by norm_num
private theorem certP977 : Nat.Prime 977 := by norm_num
private theorem certP228989 : Nat.Prime 228989 := by norm_num
private theorem certP166679 : Nat.Prime 166679 := by norm_num
private theorem certP727 : Nat.Prime 727 := by norm_num
private theorem certP28921 : Nat.Prime 28921 := by norm_num
private theorem certP378460207 : Nat.Prime 378460207 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 727, 28921]
  · decide
  · simp [certP2, certP3, certP727, certP28921]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6055811408885089 : Nat.Prime 6055811408885089 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 3, 166679, 378460207]
  · decide
  · simp [certP2, certP3, certP166679, certP378460207]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1422 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1422*q^2) := by
  apply repeatCertificate 1422 2 711 241127 468 4664871 5 [(2,4), (37,1), (337,1), (977,1), (228989,1), (6055811408885089,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP337, certP977, certP228989, certP6055811408885089]
  · decide +kernel
private theorem certP1181 : Nat.Prime 1181 := by norm_num
private theorem certP25229 : Nat.Prime 25229 := by norm_num
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP1699 : Nat.Prime 1699 := by norm_num
private theorem certP2008219 : Nat.Prime 2008219 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 197, 1699]
  · decide
  · simp [certP2, certP3, certP197, certP1699]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6689 : Nat.Prime 6689 := by norm_num
private theorem certP560113 : Nat.Prime 560113 := by norm_num
private theorem certP1038631303477541 : Nat.Prime 1038631303477541 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 83, 167, 6689, 560113]
  · decide
  · simp [certP2, certP5, certP83, certP167, certP6689, certP560113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2294379029402200300426901 : Nat.Prime 2294379029402200300426901 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 5, 5, 11, 2008219, 1038631303477541]
  · decide
  · simp [certP2, certP5, certP11, certP2008219, certP1038631303477541]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1423 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1423*q^2) := by
  apply repeatCertificate 1423 1 1423 482254 1422 1423 1 [(2,4), (317,1), (1181,1), (25229,1), (2294379029402200300426901,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP317, certP1181, certP25229, certP2294379029402200300426901]
  · decide +kernel
private theorem certP28789 : Nat.Prime 28789 := by norm_num
private theorem certP65099 : Nat.Prime 65099 := by norm_num
private theorem certP22489621333 : Nat.Prime 22489621333 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 28789, 65099]
  · decide
  · simp [certP2, certP3, certP28789, certP65099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP451933 : Nat.Prime 451933 := by norm_num
private theorem certP264139 : Nat.Prime 264139 := by norm_num
private theorem certP2641391 : Nat.Prime 2641391 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 264139]
  · decide
  · simp [certP2, certP5, certP264139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP461057404666000297 : Nat.Prime 461057404666000297 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 7, 11, 11, 19, 451933, 2641391]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP19, certP451933, certP2641391]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1424 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1424*q^2) := by
  apply repeatCertificate 1424 2 712 241127 704 46661632 7 [(5,1), (22489621333,1), (461057404666000297,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP22489621333, certP461057404666000297]
  · decide +kernel
private theorem certP673 : Nat.Prime 673 := by norm_num
private theorem certP3659 : Nat.Prime 3659 := by norm_num
private theorem certP4547 : Nat.Prime 4547 := by norm_num
private theorem certP265534069081 : Nat.Prime 265534069081 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 5, 7, 19, 3659, 4547]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP19, certP3659, certP4547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP271 : Nat.Prime 271 := by norm_num
private theorem certP283 : Nat.Prime 283 := by norm_num
private theorem certP877 : Nat.Prime 877 := by norm_num
private theorem certP883 : Nat.Prime 883 := by norm_num
private theorem certP356342213779 : Nat.Prime 356342213779 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 271, 283, 877, 883]
  · decide
  · simp [certP2, certP3, certP271, certP283, certP877, certP883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP104461581803116679498077297 : Nat.Prime 104461581803116679498077297 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 23, 265534069081, 356342213779]
  · decide
  · simp [certP2, certP3, certP23, certP265534069081, certP356342213779]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1425 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1425*q^2) := by
  apply repeatCertificate 1425 1 1425 482254 720 72140625 5 [(2,4), (673,1), (104461581803116679498077297,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP673, certP104461581803116679498077297]
  · decide +kernel
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP3571 : Nat.Prime 3571 := by norm_num
private theorem certP241356749 : Nat.Prime 241356749 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 61, 277, 3571]
  · decide
  · simp [certP2, certP61, certP277, certP3571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3643 : Nat.Prime 3643 := by norm_num
private theorem certP78167 : Nat.Prime 78167 := by norm_num
private theorem certP2814013 : Nat.Prime 2814013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 78167]
  · decide
  · simp [certP2, certP3, certP78167]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP39857635107793 : Nat.Prime 39857635107793 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 3, 3, 3, 3643, 2814013]
  · decide
  · simp [certP2, certP3, certP3643, certP2814013]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2613066557666909081 : Nat.Prime 2613066557666909081 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 11, 149, 39857635107793]
  · decide
  · simp [certP2, certP5, certP11, certP149, certP39857635107793]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP45874996486400255826037 : Nat.Prime 45874996486400255826037 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 11, 19, 2613066557666909081]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP19, certP2613066557666909081]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1426 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1426*q^2) := by
  apply repeatCertificate 1426 2 713 241127 660 713 1 [(2,4), (17,1), (241356749,1), (45874996486400255826037,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP241356749, certP45874996486400255826037]
  · decide +kernel
private theorem certP2543 : Nat.Prime 2543 := by norm_num
private theorem certP233069 : Nat.Prime 233069 := by norm_num
private theorem certP263156343349 : Nat.Prime 263156343349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 37, 2543, 233069]
  · decide
  · simp [certP2, certP3, certP37, certP2543, certP233069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP162691 : Nat.Prime 162691 := by norm_num
private theorem certP1801 : Nat.Prime 1801 := by norm_num
private theorem certP274277 : Nat.Prime 274277 := by norm_num
private theorem certP112625815957 : Nat.Prime 112625815957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 19, 1801, 274277]
  · decide
  · simp [certP2, certP3, certP19, certP1801, certP274277]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3041652299560807643 : Nat.Prime 3041652299560807643 := by
  apply prime_of_lucas_residues _ 2 [2, 83, 162691, 112625815957]
  · decide
  · simp [certP2, certP83, certP162691, certP112625815957]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP60833045991216152861 : Nat.Prime 60833045991216152861 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 3041652299560807643]
  · decide
  · simp [certP2, certP5, certP3041652299560807643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1427 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1427*q^2) := by
  apply repeatCertificate 1427 1 1427 482254 1426 1427 1 [(2,4), (37,2), (263156343349,1), (60833045991216152861,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP263156343349, certP60833045991216152861]
  · decide +kernel
private theorem certP449 : Nat.Prime 449 := by norm_num
private theorem certP887 : Nat.Prime 887 := by norm_num
private theorem certP492769 : Nat.Prime 492769 := by norm_num
private theorem certP677032661 : Nat.Prime 677032661 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 5, 37, 73, 83, 151]
  · decide
  · simp [certP2, certP5, certP37, certP73, certP83, certP151]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12186587899 : Nat.Prime 12186587899 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 677032661]
  · decide
  · simp [certP2, certP3, certP677032661]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP146239054789 : Nat.Prime 146239054789 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 12186587899]
  · decide
  · simp [certP2, certP3, certP12186587899]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP415729556901085242224569 : Nat.Prime 415729556901085242224569 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 271, 887, 492769, 146239054789]
  · decide
  · simp [certP2, certP3, certP271, certP887, certP492769, certP146239054789]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1428 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1428*q^2) := by
  apply repeatCertificate 1428 2 714 241127 384 14805504 9 [(13,1), (29,1), (449,1), (415729556901085242224569,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP29, certP449, certP415729556901085242224569]
  · decide +kernel
private theorem certP167261 : Nat.Prime 167261 := by norm_num
private theorem certP2007133 : Nat.Prime 2007133 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 167261]
  · decide
  · simp [certP2, certP3, certP167261]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP191 : Nat.Prime 191 := by norm_num
private theorem certP332623 : Nat.Prime 332623 := by norm_num
private theorem certP11435578741 : Nat.Prime 11435578741 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 191, 332623]
  · decide
  · simp [certP2, certP3, certP5, certP191, certP332623]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP554563943834446888807141 : Nat.Prime 554563943834446888807141 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 13, 109, 163, 883, 1321, 11435578741]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP109, certP163, certP883, certP1321, certP11435578741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP881562205085969790719537522708377 : Nat.Prime 881562205085969790719537522708377 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 3, 11, 2007133, 554563943834446888807141]
  · decide
  · simp [certP2, certP3, certP11, certP2007133, certP554563943834446888807141]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1429 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1429*q^2) := by
  apply repeatCertificate 1429 1 1429 482254 1428 1429 1 [(2,4), (5,2), (881562205085969790719537522708377,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP881562205085969790719537522708377]
  · decide +kernel
private theorem certP6073 : Nat.Prime 6073 := by norm_num
private theorem certP13399 : Nat.Prime 13399 := by norm_num
private theorem certP303889 : Nat.Prime 303889 := by norm_num
private theorem certP10050197 : Nat.Prime 10050197 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 17, 11369]
  · decide
  · simp [certP2, certP13, certP17, certP11369]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1800589106442106949 : Nat.Prime 1800589106442106949 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 13399, 303889, 10050197]
  · decide
  · simp [certP2, certP11, certP13399, certP303889, certP10050197]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10929378934869482968540346177 : Nat.Prime 10929378934869482968540346177 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 7, 23, 97, 6073, 1800589106442106949]
  · decide
  · simp [certP2, certP7, certP23, certP97, certP6073, certP1800589106442106949]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1430 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1430*q^2) := by
  apply repeatCertificate 1430 2 715 241127 480 446875 5 [(2,4), (17,1), (10929378934869482968540346177,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP10929378934869482968540346177]
  · decide +kernel
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP2741 : Nat.Prime 2741 := by norm_num
private theorem certP8521 : Nat.Prime 8521 := by norm_num
private theorem certP3165960780673 : Nat.Prime 3165960780673 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 353, 2741, 8521]
  · decide
  · simp [certP2, certP3, certP353, certP2741, certP8521]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1459 : Nat.Prime 1459 := by norm_num
private theorem certP18757 : Nat.Prime 18757 := by norm_num
private theorem certP49201 : Nat.Prime 49201 := by norm_num
private theorem certP339307251207877 : Nat.Prime 339307251207877 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 7, 1459, 18757, 49201]
  · decide
  · simp [certP2, certP3, certP7, certP1459, certP18757, certP49201]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1431 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1431*q^2) := by
  apply repeatCertificate 1431 1 1431 482254 936 9388791 4 [(2,4), (5,2), (37,1), (3165960780673,1), (339307251207877,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP37, certP3165960780673, certP339307251207877]
  · decide +kernel
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP42437 : Nat.Prime 42437 := by norm_num
private theorem certP9505889 : Nat.Prime 9505889 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 2, 7, 42437]
  · decide
  · simp [certP2, certP7, certP42437]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP461 : Nat.Prime 461 := by norm_num
private theorem certP1697 : Nat.Prime 1697 := by norm_num
private theorem certP30203 : Nat.Prime 30203 := by norm_num
private theorem certP43566317351 : Nat.Prime 43566317351 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 5, 17, 1697, 30203]
  · decide
  · simp [certP2, certP5, certP17, certP1697, certP30203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3615133013785981 : Nat.Prime 3615133013785981 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 3, 3, 5, 461, 43566317351]
  · decide
  · simp [certP2, certP3, certP5, certP461, certP43566317351]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP214493053196789885235008102837 : Nat.Prime 214493053196789885235008102837 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 37, 181, 233, 9505889, 3615133013785981]
  · decide
  · simp [certP2, certP37, certP181, certP233, certP9505889, certP3615133013785981]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1432 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1432*q^2) := by
  apply repeatCertificate 1432 2 716 241127 712 11730944 8 [(214493053196789885235008102837,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP214493053196789885235008102837]
  · decide +kernel
private theorem certP20446441 : Nat.Prime 20446441 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 5, 7, 101, 241]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP101, certP241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP25476265487 : Nat.Prime 25476265487 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 89, 20446441]
  · decide
  · simp [certP2, certP7, certP89, certP20446441]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3881 : Nat.Prime 3881 := by norm_num
private theorem certP32530543 : Nat.Prime 32530543 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 11, 127, 3881]
  · decide
  · simp [certP2, certP3, certP11, certP127, certP3881]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP541 : Nat.Prime 541 := by norm_num
private theorem certP10639 : Nat.Prime 10639 := by norm_num
private theorem certP279197447093 : Nat.Prime 279197447093 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 67, 181, 541, 10639]
  · decide
  · simp [certP2, certP67, certP181, certP541, certP10639]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP54676316240057350223981 : Nat.Prime 54676316240057350223981 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 7, 43, 32530543, 279197447093]
  · decide
  · simp [certP2, certP5, certP7, certP43, certP32530543, certP279197447093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22287173574125930854590061920699953 : Nat.Prime 22287173574125930854590061920699953 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 25476265487, 54676316240057350223981]
  · decide
  · simp [certP2, certP25476265487, certP54676316240057350223981]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1433 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1433*q^2) := by
  apply repeatCertificate 1433 1 1433 482254 1432 1433 1 [(2,4), (22287173574125930854590061920699953,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP22287173574125930854590061920699953]
  · decide +kernel
private theorem certP56629 : Nat.Prime 56629 := by norm_num
private theorem certP4591 : Nat.Prime 4591 := by norm_num
private theorem certP2837239 : Nat.Prime 2837239 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 103, 4591]
  · decide
  · simp [certP2, certP3, certP103, certP4591]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP306421813 : Nat.Prime 306421813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 2837239]
  · decide
  · simp [certP2, certP3, certP2837239]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1838530879 : Nat.Prime 1838530879 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 306421813]
  · decide
  · simp [certP2, certP3, certP306421813]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP71821 : Nat.Prime 71821 := by norm_num
private theorem certP1439149199 : Nat.Prime 1439149199 := by
  apply prime_of_lucas_residues _ 11 [2, 43, 233, 71821]
  · decide
  · simp [certP2, certP43, certP233, certP71821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP823193341829 : Nat.Prime 823193341829 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 13, 1439149199]
  · decide
  · simp [certP2, certP11, certP13, certP1439149199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3026932756679637675383 : Nat.Prime 3026932756679637675383 := by
  apply prime_of_lucas_residues _ 5 [2, 1838530879, 823193341829]
  · decide
  · simp [certP2, certP1838530879, certP823193341829]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP351124199774837970344429 : Nat.Prime 351124199774837970344429 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 29, 3026932756679637675383]
  · decide
  · simp [certP2, certP29, certP3026932756679637675383]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1434 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1434*q^2) := by
  apply repeatCertificate 1434 2 717 241127 476 717 1 [(2,4), (5,2), (233,1), (56629,1), (351124199774837970344429,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP233, certP56629, certP351124199774837970344429]
  · decide +kernel
private theorem certP661 : Nat.Prime 661 := by norm_num
private theorem certP8597 : Nat.Prime 8597 := by norm_num
private theorem certP392759 : Nat.Prime 392759 := by norm_num
private theorem certP7451 : Nat.Prime 7451 := by norm_num
private theorem certP55882501 : Nat.Prime 55882501 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 5, 5, 7451]
  · decide
  · simp [certP2, certP3, certP5, certP7451]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP307276972943627 : Nat.Prime 307276972943627 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 392759, 55882501]
  · decide
  · simp [certP2, certP7, certP392759, certP55882501]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1099538410593368802911 : Nat.Prime 1099538410593368802911 := by
  apply prime_of_lucas_residues _ 14 [2, 5, 7, 17, 31, 97, 307276972943627]
  · decide
  · simp [certP2, certP5, certP7, certP17, certP31, certP97, certP307276972943627]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13194460927120425634933 : Nat.Prime 13194460927120425634933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1099538410593368802911]
  · decide
  · simp [certP2, certP3, certP1099538410593368802911]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1435 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1435*q^2) := by
  apply repeatCertificate 1435 1 1435 482254 960 896875 5 [(2,4), (149,1), (661,1), (8597,1), (13194460927120425634933,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP149, certP661, certP8597, certP13194460927120425634933]
  · decide +kernel
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP343531 : Nat.Prime 343531 := by norm_num
private theorem certP2061187 : Nat.Prime 2061187 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 343531]
  · decide
  · simp [certP2, certP3, certP343531]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP305055677 : Nat.Prime 305055677 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 37, 2061187]
  · decide
  · simp [certP2, certP37, certP2061187]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33037 : Nat.Prime 33037 := by norm_num
private theorem certP1013 : Nat.Prime 1013 := by norm_num
private theorem certP71671 : Nat.Prime 71671 := by norm_num
private theorem certP3243599252749 : Nat.Prime 3243599252749 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 3, 3, 17, 73, 1013, 71671]
  · decide
  · simp [certP2, certP3, certP17, certP73, certP1013, certP71671]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP428635154052274853 : Nat.Prime 428635154052274853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 33037, 3243599252749]
  · decide
  · simp [certP2, certP33037, certP3243599252749]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1436 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1436*q^2) := by
  apply repeatCertificate 1436 2 718 241127 716 1470464 12 [(5,1), (17,1), (157,1), (305055677,1), (428635154052274853,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP17, certP157, certP305055677, certP428635154052274853]
  · decide +kernel
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP10781 : Nat.Prime 10781 := by norm_num
private theorem certP39733 : Nat.Prime 39733 := by norm_num
private theorem certP429218195947 : Nat.Prime 429218195947 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 167, 10781, 39733]
  · decide
  · simp [certP2, certP3, certP167, certP10781, certP39733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6229 : Nat.Prime 6229 := by norm_num
private theorem certP11100079 : Nat.Prime 11100079 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 3, 3, 3, 11, 6229]
  · decide
  · simp [certP2, certP3, certP11, certP6229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1110007901 : Nat.Prime 1110007901 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 5, 5, 11100079]
  · decide
  · simp [certP2, certP5, certP11100079]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP99900711091 : Nat.Prime 99900711091 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 5, 1110007901]
  · decide
  · simp [certP2, certP3, certP5, certP1110007901]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1798212799639 : Nat.Prime 1798212799639 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 99900711091]
  · decide
  · simp [certP2, certP3, certP99900711091]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP32240701210109854508598791677 : Nat.Prime 32240701210109854508598791677 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 59, 59, 429218195947, 1798212799639]
  · decide
  · simp [certP2, certP3, certP59, certP429218195947, certP1798212799639]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1437 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1437*q^2) := by
  apply repeatCertificate 1437 1 1437 482254 956 1437 1 [(2,4), (17,1), (73,1), (173,1), (32240701210109854508598791677,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP73, certP173, certP32240701210109854508598791677]
  · decide +kernel
private theorem certP130787 : Nat.Prime 130787 := by norm_num
private theorem certP14124997 : Nat.Prime 14124997 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 130787]
  · decide
  · simp [certP2, certP3, certP130787]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2118749551 : Nat.Prime 2118749551 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 5, 14124997]
  · decide
  · simp [certP2, certP3, certP5, certP14124997]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP38137491919 : Nat.Prime 38137491919 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 2118749551]
  · decide
  · simp [certP2, certP3, certP2118749551]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP626741 : Nat.Prime 626741 := by norm_num
private theorem certP294467 : Nat.Prime 294467 := by norm_num
private theorem certP10600813 : Nat.Prime 10600813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 294467]
  · decide
  · simp [certP2, certP3, certP294467]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29499200783522521 : Nat.Prime 29499200783522521 := by
  apply prime_of_lucas_residues _ 23 [2, 2, 2, 3, 5, 37, 626741, 10600813]
  · decide
  · simp [certP2, certP3, certP5, certP37, certP626741, certP10600813]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17325393185077648640076920104601 : Nat.Prime 17325393185077648640076920104601 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 7, 11, 38137491919, 29499200783522521]
  · decide
  · simp [certP2, certP5, certP7, certP11, certP38137491919, certP29499200783522521]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1438 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1438*q^2) := by
  apply repeatCertificate 1438 2 719 241127 718 719 1 [(2,4), (13,1), (17325393185077648640076920104601,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP17325393185077648640076920104601]
  · decide +kernel
private theorem certP259537 : Nat.Prime 259537 := by norm_num
private theorem certP238547 : Nat.Prime 238547 := by norm_num
private theorem certP80151793 : Nat.Prime 80151793 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 7, 238547]
  · decide
  · simp [certP2, certP3, certP7, certP238547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7577 : Nat.Prime 7577 := by norm_num
private theorem certP2273101 : Nat.Prime 2273101 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 5, 7577]
  · decide
  · simp [certP2, certP3, certP5, certP7577]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP63646829 : Nat.Prime 63646829 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 2273101]
  · decide
  · simp [certP2, certP7, certP2273101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP127293659 : Nat.Prime 127293659 := by
  apply prime_of_lucas_residues _ 2 [2, 63646829]
  · decide
  · simp [certP2, certP63646829]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4801 : Nat.Prime 4801 := by norm_num
private theorem certP9767 : Nat.Prime 9767 := by norm_num
private theorem certP281348203 : Nat.Prime 281348203 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 4801, 9767]
  · decide
  · simp [certP2, certP3, certP4801, certP9767]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP217891416023556023269 : Nat.Prime 217891416023556023269 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 13, 13, 127293659, 281348203]
  · decide
  · simp [certP2, certP3, certP13, certP127293659, certP281348203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1439 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1439*q^2) := by
  apply repeatCertificate 1439 1 1439 482254 1438 1439 1 [(2,4), (5,1), (259537,1), (80151793,1), (217891416023556023269,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP259537, certP80151793, certP217891416023556023269]
  · decide +kernel
private theorem certP306883 : Nat.Prime 306883 := by norm_num
private theorem certP63400800269 : Nat.Prime 63400800269 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 29, 137, 306883]
  · decide
  · simp [certP2, certP13, certP29, certP137, certP306883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP645739 : Nat.Prime 645739 := by norm_num
private theorem certP149551 : Nat.Prime 149551 := by norm_num
private theorem certP1158850958269 : Nat.Prime 1158850958269 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 645739, 149551]
  · decide
  · simp [certP2, certP3, certP645739, certP149551]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17633298755220509513846641 : Nat.Prime 17633298755220509513846641 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 5, 63400800269, 1158850958269]
  · decide
  · simp [certP2, certP3, certP5, certP63400800269, certP1158850958269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1440 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1440*q^2) := by
  apply repeatCertificate 1440 2 720 241127 384 61152952320 6 [(17633298755220509513846641,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17633298755220509513846641]
  · decide +kernel
private theorem certP725273 : Nat.Prime 725273 := by norm_num
private theorem certP455737 : Nat.Prime 455737 := by norm_num
private theorem certP3655010741 : Nat.Prime 3655010741 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 5, 401, 455737]
  · decide
  · simp [certP2, certP5, certP401, certP455737]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP88589 : Nat.Prime 88589 := by norm_num
private theorem certP12402461 : Nat.Prime 12402461 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 88589]
  · decide
  · simp [certP2, certP5, certP7, certP88589]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2423 : Nat.Prime 2423 := by norm_num
private theorem certP50683 : Nat.Prime 50683 := by norm_num
private theorem certP12974849 : Nat.Prime 12974849 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 50683]
  · decide
  · simp [certP2, certP50683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP125752236509 : Nat.Prime 125752236509 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2423, 12974849]
  · decide
  · simp [certP2, certP2423, certP12974849]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6238548835862594597 : Nat.Prime 6238548835862594597 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 12402461, 125752236509]
  · decide
  · simp [certP2, certP12402461, certP125752236509]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1441 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1441*q^2) := by
  apply repeatCertificate 1441 1 1441 482254 1300 1441 1 [(2,4), (725273,1), (3655010741,1), (6238548835862594597,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP725273, certP3655010741, certP6238548835862594597]
  · decide +kernel
private theorem certP2503 : Nat.Prime 2503 := by norm_num
private theorem certP229423 : Nat.Prime 229423 := by norm_num
private theorem certP1376539 : Nat.Prime 1376539 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 229423]
  · decide
  · simp [certP2, certP3, certP229423]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP66073873 : Nat.Prime 66073873 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 1376539]
  · decide
  · simp [certP2, certP3, certP1376539]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1049 : Nat.Prime 1049 := by norm_num
private theorem certP17321 : Nat.Prime 17321 := by norm_num
private theorem certP300553993 : Nat.Prime 300553993 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 241, 17321]
  · decide
  · simp [certP2, certP3, certP241, certP17321]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP74406348723053 : Nat.Prime 74406348723053 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 59, 1049, 300553993]
  · decide
  · simp [certP2, certP59, certP1049, certP300553993]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP446438092338319 : Nat.Prime 446438092338319 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 74406348723053]
  · decide
  · simp [certP2, certP3, certP74406348723053]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP205777307257097953773061313 : Nat.Prime 205777307257097953773061313 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 109, 66073873, 446438092338319]
  · decide
  · simp [certP2, certP109, certP66073873, certP446438092338319]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4120484800516129426351779731513 : Nat.Prime 4120484800516129426351779731513 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2503, 205777307257097953773061313]
  · decide
  · simp [certP2, certP2503, certP205777307257097953773061313]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1442 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1442*q^2) := by
  apply repeatCertificate 1442 2 721 241127 612 721 1 [(2,4), (41,1), (4120484800516129426351779731513,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP4120484800516129426351779731513]
  · decide +kernel
private theorem certP251 : Nat.Prime 251 := by norm_num
private theorem certP182027 : Nat.Prime 182027 := by norm_num
private theorem certP362037868949 : Nat.Prime 362037868949 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 251, 283, 182027]
  · decide
  · simp [certP2, certP7, certP251, certP283, certP182027]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP573481 : Nat.Prime 573481 := by norm_num
private theorem certP3671 : Nat.Prime 3671 := by norm_num
private theorem certP4686919 : Nat.Prime 4686919 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 67, 89, 131]
  · decide
  · simp [certP2, certP3, certP67, certP89, certP131]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1582922527709 : Nat.Prime 1582922527709 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 3671, 4686919]
  · decide
  · simp [certP2, certP23, certP3671, certP4686919]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10893311929357020349 : Nat.Prime 10893311929357020349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 573481, 1582922527709]
  · decide
  · simp [certP2, certP3, certP573481, certP1582922527709]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1443 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1443*q^2) := by
  apply repeatCertificate 1443 1 1443 482254 864 116883 5 [(2,4), (17,1), (362037868949,1), (10893311929357020349,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP362037868949, certP10893311929357020349]
  · decide +kernel
private theorem certP5801 : Nat.Prime 5801 := by norm_num
private theorem certP5568961 : Nat.Prime 5568961 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 3, 5, 5801]
  · decide
  · simp [certP2, certP3, certP5, certP5801]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP389 : Nat.Prime 389 := by norm_num
private theorem certP613 : Nat.Prime 613 := by norm_num
private theorem certP41491519 : Nat.Prime 41491519 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 29, 389, 613]
  · decide
  · simp [certP2, certP3, certP29, certP389, certP613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP349 : Nat.Prime 349 := by norm_num
private theorem certP91457 : Nat.Prime 91457 := by norm_num
private theorem certP446858903 : Nat.Prime 446858903 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 349, 91457]
  · decide
  · simp [certP2, certP7, certP349, certP91457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP893717807 : Nat.Prime 893717807 := by
  apply prime_of_lucas_residues _ 5 [2, 446858903]
  · decide
  · simp [certP2, certP446858903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2478079119523594795230157 : Nat.Prime 2478079119523594795230157 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 5568961, 41491519, 893717807]
  · decide
  · simp [certP2, certP3, certP5568961, certP41491519, certP893717807]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1444 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1444*q^2) := by
  apply repeatCertificate 1444 2 722 241127 684 192699928576 12 [(5,1), (2478079119523594795230157,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP2478079119523594795230157]
  · decide +kernel
private theorem certP2887151 : Nat.Prime 2887151 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 5, 7, 73, 113]
  · decide
  · simp [certP2, certP5, certP7, certP73, certP113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP123127 : Nat.Prime 123127 := by norm_num
private theorem certP3187 : Nat.Prime 3187 := by norm_num
private theorem certP10854923 : Nat.Prime 10854923 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 131, 3187]
  · decide
  · simp [certP2, certP13, certP131, certP3187]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21709847 : Nat.Prime 21709847 := by
  apply prime_of_lucas_residues _ 5 [2, 10854923]
  · decide
  · simp [certP2, certP10854923]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5346136663139 : Nat.Prime 5346136663139 := by
  apply prime_of_lucas_residues _ 2 [2, 123127, 21709847]
  · decide
  · simp [certP2, certP123127, certP21709847]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP61740415252473707957 : Nat.Prime 61740415252473707957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2887151, 5346136663139]
  · decide
  · simp [certP2, certP2887151, certP5346136663139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24067648673719300835797741 : Nat.Prime 24067648673719300835797741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 73, 89, 61740415252473707957]
  · decide
  · simp [certP2, certP3, certP5, certP73, certP89, certP61740415252473707957]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1445 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1445*q^2) := by
  apply repeatCertificate 1445 1 1445 482254 1088 120687845 3 [(2,4), (13,2), (29,1), (24067648673719300835797741,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP29, certP24067648673719300835797741]
  · decide +kernel
private theorem certP929 : Nat.Prime 929 := by norm_num
private theorem certP4657 : Nat.Prime 4657 := by norm_num
private theorem certP8677 : Nat.Prime 8677 := by norm_num
private theorem certP353813353 : Nat.Prime 353813353 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 1699, 8677]
  · decide
  · simp [certP2, certP3, certP1699, certP8677]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP160073 : Nat.Prime 160073 := by norm_num
private theorem certP379387 : Nat.Prime 379387 := by norm_num
private theorem certP10622837 : Nat.Prime 10622837 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 379387]
  · decide
  · simp [certP2, certP7, certP379387]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP965843891873369 : Nat.Prime 965843891873369 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 71, 160073, 10622837]
  · decide
  · simp [certP2, certP71, certP160073, certP10622837]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1446 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1446*q^2) := by
  apply repeatCertificate 1446 2 723 241127 480 58563 5 [(2,4), (929,1), (4657,1), (353813353,1), (965843891873369,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP929, certP4657, certP353813353, certP965843891873369]
  · decide +kernel
private theorem certP67709 : Nat.Prime 67709 := by norm_num
private theorem certP319201 : Nat.Prime 319201 := by norm_num
private theorem certP106861 : Nat.Prime 106861 := by norm_num
private theorem certP1068611 : Nat.Prime 1068611 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 106861]
  · decide
  · simp [certP2, certP5, certP106861]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1226765429 : Nat.Prime 1226765429 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 41, 1068611]
  · decide
  · simp [certP2, certP7, certP41, certP1068611]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1759 : Nat.Prime 1759 := by norm_num
private theorem certP43607 : Nat.Prime 43607 := by norm_num
private theorem certP94949 : Nat.Prime 94949 := by norm_num
private theorem certP873964295356441 : Nat.Prime 873964295356441 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 3, 5, 1759, 43607, 94949]
  · decide
  · simp [certP2, certP3, certP5, certP1759, certP43607, certP94949]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1447 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1447*q^2) := by
  apply repeatCertificate 1447 1 1447 482254 1446 1447 1 [(2,4), (67709,1), (319201,1), (1226765429,1), (873964295356441,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP67709, certP319201, certP1226765429, certP873964295356441]
  · decide +kernel
private theorem certP577637 : Nat.Prime 577637 := by norm_num
private theorem certP117837949 : Nat.Prime 117837949 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 17, 577637]
  · decide
  · simp [certP2, certP3, certP17, certP577637]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP57751 : Nat.Prime 57751 := by norm_num
private theorem certP1617029 : Nat.Prime 1617029 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 57751]
  · decide
  · simp [certP2, certP7, certP57751]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1297 : Nat.Prime 1297 := by norm_num
private theorem certP15073 : Nat.Prime 15073 := by norm_num
private theorem certP430092983 : Nat.Prime 430092983 := by
  apply prime_of_lucas_residues _ 5 [2, 11, 1297, 15073]
  · decide
  · simp [certP2, certP11, certP1297, certP15073]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP585599247231940214113 : Nat.Prime 585599247231940214113 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 7, 7, 179, 1617029, 430092983]
  · decide
  · simp [certP2, certP3, certP7, certP179, certP1617029, certP430092983]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1448 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1448*q^2) := by
  apply repeatCertificate 1448 2 724 241127 720 2965504 7 [(13,1), (117837949,1), (585599247231940214113,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP117837949, certP585599247231940214113]
  · decide +kernel
private theorem certP14347 : Nat.Prime 14347 := by norm_num
private theorem certP62323369 : Nat.Prime 62323369 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 181, 14347]
  · decide
  · simp [certP2, certP3, certP181, certP14347]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2991521713 : Nat.Prime 2991521713 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 62323369]
  · decide
  · simp [certP2, certP3, certP62323369]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7927 : Nat.Prime 7927 := by norm_num
private theorem certP107569391 : Nat.Prime 107569391 := by
  apply prime_of_lucas_residues _ 19 [2, 5, 23, 59, 7927]
  · decide
  · simp [certP2, certP5, certP23, certP59, certP7927]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP43888311529 : Nat.Prime 43888311529 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 17, 107569391]
  · decide
  · simp [certP2, certP3, certP17, certP107569391]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP44108806406121697 : Nat.Prime 44108806406121697 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 3, 19, 19, 29, 43888311529]
  · decide
  · simp [certP2, certP3, certP19, certP29, certP43888311529]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1449 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1449*q^2) := by
  apply repeatCertificate 1449 1 1449 482254 792 9506889 5 [(2,4), (5,1), (17,1), (61,1), (2991521713,1), (44108806406121697,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP17, certP61, certP2991521713, certP44108806406121697]
  · decide +kernel
private theorem certP373 : Nat.Prime 373 := by norm_num
private theorem certP2699 : Nat.Prime 2699 := by norm_num
private theorem certP1231 : Nat.Prime 1231 := by norm_num
private theorem certP6194393 : Nat.Prime 6194393 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 37, 1231]
  · decide
  · simp [certP2, certP17, certP37, certP1231]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1003120002421 : Nat.Prime 1003120002421 := by
  apply prime_of_lucas_residues _ 21 [2, 2, 3, 5, 2699, 6194393]
  · decide
  · simp [certP2, certP3, certP5, certP2699, certP6194393]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP559259 : Nat.Prime 559259 := by norm_num
private theorem certP1118519 : Nat.Prime 1118519 := by
  apply prime_of_lucas_residues _ 23 [2, 559259]
  · decide
  · simp [certP2, certP559259]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53688913 : Nat.Prime 53688913 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 1118519]
  · decide
  · simp [certP2, certP3, certP1118519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2606381970499 : Nat.Prime 2606381970499 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 29, 31, 53688913]
  · decide
  · simp [certP2, certP3, certP29, certP31, certP53688913]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10425527881997 : Nat.Prime 10425527881997 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2606381970499]
  · decide
  · simp [certP2, certP2606381970499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1450 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1450*q^2) := by
  apply repeatCertificate 1450 2 725 241127 560 453125 3 [(2,4), (61,1), (373,1), (1003120002421,1), (10425527881997,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP373, certP1003120002421, certP10425527881997]
  · decide +kernel
private theorem certP425609 : Nat.Prime 425609 := by norm_num
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP262519 : Nat.Prime 262519 := by norm_num
private theorem certP141235223 : Nat.Prime 141235223 := by
  apply prime_of_lucas_residues _ 5 [2, 269, 262519]
  · decide
  · simp [certP2, certP269, certP262519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1516301354129 : Nat.Prime 1516301354129 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 11, 61, 141235223]
  · decide
  · simp [certP2, certP11, certP61, certP141235223]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2447 : Nat.Prime 2447 := by norm_num
private theorem certP107881 : Nat.Prime 107881 := by norm_num
private theorem certP654406147 : Nat.Prime 654406147 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 337, 107881]
  · decide
  · simp [certP2, certP3, certP337, certP107881]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3202663683419 : Nat.Prime 3202663683419 := by
  apply prime_of_lucas_residues _ 2 [2, 2447, 654406147]
  · decide
  · simp [certP2, certP2447, certP654406147]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP25621309467353 : Nat.Prime 25621309467353 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 3202663683419]
  · decide
  · simp [certP2, certP3202663683419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1451 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1451*q^2) := by
  apply repeatCertificate 1451 1 1451 482254 1450 1451 1 [(2,4), (13,1), (109,1), (425609,1), (1516301354129,1), (25621309467353,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP109, certP425609, certP1516301354129, certP25621309467353]
  · decide +kernel
private theorem certP139201 : Nat.Prime 139201 := by norm_num
private theorem certP4651 : Nat.Prime 4651 := by norm_num
private theorem certP24077 : Nat.Prime 24077 := by norm_num
private theorem certP4243715713 : Nat.Prime 4243715713 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 17, 24077]
  · decide
  · simp [certP2, certP3, certP17, certP24077]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2008312998882973 : Nat.Prime 2008312998882973 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 113, 349, 4243715713]
  · decide
  · simp [certP2, certP3, certP113, certP349, certP4243715713]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3362638952809694672281 : Nat.Prime 3362638952809694672281 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 5, 4651, 2008312998882973]
  · decide
  · simp [certP2, certP3, certP5, certP4651, certP2008312998882973]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1452 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1452*q^2) := by
  apply repeatCertificate 1452 2 726 241127 440 2721117696 9 [(139201,1), (3362638952809694672281,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP139201, certP3362638952809694672281]
  · decide +kernel
private theorem certP176977 : Nat.Prime 176977 := by norm_num
private theorem certP34231 : Nat.Prime 34231 := by norm_num
private theorem certP5501 : Nat.Prime 5501 := by norm_num
private theorem certP4191763 : Nat.Prime 4191763 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 127, 5501]
  · decide
  · simp [certP2, certP3, certP127, certP5501]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5130717913 : Nat.Prime 5130717913 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 17, 4191763]
  · decide
  · simp [certP2, certP3, certP17, certP4191763]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2953 : Nat.Prime 2953 := by norm_num
private theorem certP11923 : Nat.Prime 11923 := by norm_num
private theorem certP28031 : Nat.Prime 28031 := by norm_num
private theorem certP1973865598379 : Nat.Prime 1973865598379 := by
  apply prime_of_lucas_residues _ 2 [2, 2953, 11923, 28031]
  · decide
  · simp [certP2, certP2953, certP11923, certP28031]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP133120986289665436234167259009 : Nat.Prime 133120986289665436234167259009 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 2, 2, 3, 34231, 5130717913, 1973865598379]
  · decide
  · simp [certP2, certP3, certP34231, certP5130717913, certP1973865598379]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1453 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1453*q^2) := by
  apply repeatCertificate 1453 1 1453 482254 1452 1453 1 [(2,4), (176977,1), (133120986289665436234167259009,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP176977, certP133120986289665436234167259009]
  · decide +kernel
private theorem certP178877 : Nat.Prime 178877 := by norm_num
private theorem certP1049599 : Nat.Prime 1049599 := by
  apply prime_of_lucas_residues _ 12 [2, 3, 3, 3, 3, 11, 19, 31]
  · decide
  · simp [certP2, certP3, certP11, certP19, certP31]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29388773 : Nat.Prime 29388773 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 1049599]
  · decide
  · simp [certP2, certP7, certP1049599]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP347 : Nat.Prime 347 := by norm_num
private theorem certP6719 : Nat.Prime 6719 := by norm_num
private theorem certP3161504509 : Nat.Prime 3161504509 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 113, 347, 6719]
  · decide
  · simp [certP2, certP3, certP113, certP347, certP6719]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP309700981701641 : Nat.Prime 309700981701641 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 31, 79, 3161504509]
  · decide
  · simp [certP2, certP5, certP31, certP79, certP3161504509]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1454 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1454*q^2) := by
  apply repeatCertificate 1454 2 727 241127 726 727 1 [(2,4), (5,1), (28921,1), (178877,1), (29388773,1), (309700981701641,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP28921, certP178877, certP29388773, certP309700981701641]
  · decide +kernel
private theorem certP20341 : Nat.Prime 20341 := by norm_num
private theorem certP51015229 : Nat.Prime 51015229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 19, 20341]
  · decide
  · simp [certP2, certP3, certP11, certP19, certP20341]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP211 : Nat.Prime 211 := by norm_num
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP5639 : Nat.Prime 5639 := by norm_num
private theorem certP1060133 : Nat.Prime 1060133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 47, 5639]
  · decide
  · simp [certP2, certP47, certP5639]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26842567561 : Nat.Prime 26842567561 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 211, 1060133]
  · decide
  · simp [certP2, certP3, certP5, certP211, certP1060133]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10575869 : Nat.Prime 10575869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 41, 59, 1093]
  · decide
  · simp [certP2, certP41, certP59, certP1093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP70562197969 : Nat.Prime 70562197969 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 139, 10575869]
  · decide
  · simp [certP2, certP3, certP139, certP10575869]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1455 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1455*q^2) := by
  apply repeatCertificate 1455 1 1455 482254 768 117855 5 [(2,4), (541,1), (51015229,1), (26842567561,1), (70562197969,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP541, certP51015229, certP26842567561, certP70562197969]
  · decide +kernel
private theorem certP1993 : Nat.Prime 1993 := by norm_num
private theorem certP16741 : Nat.Prime 16741 := by norm_num
private theorem certP32869 : Nat.Prime 32869 := by norm_num
private theorem certP1412633 : Nat.Prime 1412633 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 17, 17, 47]
  · decide
  · simp [certP2, certP13, certP17, certP47]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11860594515147271193257 : Nat.Prime 11860594515147271193257 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 11, 29, 1993, 16741, 32869, 1412633]
  · decide
  · simp [certP2, certP3, certP11, certP29, certP1993, certP16741, certP32869, certP1412633]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28465426836353450863816801 : Nat.Prime 28465426836353450863816801 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 3, 5, 5, 11860594515147271193257]
  · decide
  · simp [certP2, certP3, certP5, certP11860594515147271193257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1456 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1456*q^2) := by
  apply repeatCertificate 1456 2 728 241127 576 47710208 7 [(5,1), (269,1), (28465426836353450863816801,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP269, certP28465426836353450863816801]
  · decide +kernel
private theorem certP625343 : Nat.Prime 625343 := by norm_num
private theorem certP146330263 : Nat.Prime 146330263 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 13, 625343]
  · decide
  · simp [certP2, certP3, certP13, certP625343]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10535778937 : Nat.Prime 10535778937 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 146330263]
  · decide
  · simp [certP2, certP3, certP146330263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP239 : Nat.Prime 239 := by norm_num
private theorem certP599 : Nat.Prime 599 := by norm_num
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP751 : Nat.Prime 751 := by norm_num
private theorem certP69135559 : Nat.Prime 69135559 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 67, 229, 751]
  · decide
  · simp [certP2, certP3, certP67, certP229, certP751]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP730511205195241 : Nat.Prime 730511205195241 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 3, 5, 7, 7, 599, 69135559]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP599, certP69135559]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1907707273014576554038153 : Nat.Prime 1907707273014576554038153 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 17, 79, 113, 239, 730511205195241]
  · decide
  · simp [certP2, certP3, certP17, certP79, certP113, certP239, certP730511205195241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1457 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1457*q^2) := by
  apply repeatCertificate 1457 1 1457 482254 1380 1457 1 [(2,4), (10535778937,1), (1907707273014576554038153,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP10535778937, certP1907707273014576554038153]
  · decide +kernel
private theorem certP44017 : Nat.Prime 44017 := by norm_num
private theorem certP38629 : Nat.Prime 38629 := by norm_num
private theorem certP139901 : Nat.Prime 139901 := by norm_num
private theorem certP3779 : Nat.Prime 3779 := by norm_num
private theorem certP9923 : Nat.Prime 9923 := by norm_num
private theorem certP149996069 : Nat.Prime 149996069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3779, 9923]
  · decide
  · simp [certP2, certP3779, certP9923]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1458 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1458*q^2) := by
  apply repeatCertificate 1458 2 729 241127 486 2541865828329 5 [(2,4), (44017,1), (38629,1), (139901,1), (149996069,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP44017, certP38629, certP139901, certP149996069]
  · decide +kernel
private theorem certP509 : Nat.Prime 509 := by norm_num
private theorem certP34888490837 : Nat.Prime 34888490837 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 43, 53, 73, 103, 509]
  · decide
  · simp [certP2, certP43, certP53, certP73, certP103, certP509]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1217 : Nat.Prime 1217 := by norm_num
private theorem certP601 : Nat.Prime 601 := by norm_num
private theorem certP4820021 : Nat.Prime 4820021 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 401, 601]
  · decide
  · simp [certP2, certP5, certP401, certP601]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP57840253 : Nat.Prime 57840253 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 4820021]
  · decide
  · simp [certP2, certP3, certP4820021]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP70003 : Nat.Prime 70003 := by norm_num
private theorem certP965621383 : Nat.Prime 965621383 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 11, 11, 19, 70003]
  · decide
  · simp [certP2, certP3, certP11, certP19, certP70003]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1359432449210593741661 : Nat.Prime 1359432449210593741661 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 1217, 57840253, 965621383]
  · decide
  · simp [certP2, certP5, certP1217, certP57840253, certP965621383]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1459 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1459*q^2) := by
  apply repeatCertificate 1459 1 1459 482254 1458 1459 1 [(2,4), (5,1), (101,1), (34888490837,1), (1359432449210593741661,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP101, certP34888490837, certP1359432449210593741661]
  · decide +kernel
private theorem certP569 : Nat.Prime 569 := by norm_num
private theorem certP52330931 : Nat.Prime 52330931 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 17, 541, 569]
  · decide
  · simp [certP2, certP5, certP17, certP541, certP569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP627971173 : Nat.Prime 627971173 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 52330931]
  · decide
  · simp [certP2, certP3, certP52330931]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP120570465217 : Nat.Prime 120570465217 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 3, 627971173]
  · decide
  · simp [certP2, certP3, certP627971173]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP967 : Nat.Prime 967 := by norm_num
private theorem certP158657 : Nat.Prime 158657 := by norm_num
private theorem certP50629035271 : Nat.Prime 50629035271 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 5, 11, 967, 158657]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP967, certP158657]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP54578100022139 : Nat.Prime 54578100022139 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 7, 11, 50629035271]
  · decide
  · simp [certP2, certP7, certP11, certP50629035271]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP289542304054487318095323173 : Nat.Prime 289542304054487318095323173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 120570465217, 54578100022139]
  · decide
  · simp [certP2, certP11, certP120570465217, certP54578100022139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9867601722176927800688613735841 : Nat.Prime 9867601722176927800688613735841 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 2, 2, 3, 5, 71, 289542304054487318095323173]
  · decide
  · simp [certP2, certP3, certP5, certP71, certP289542304054487318095323173]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1460 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1460*q^2) := by
  apply repeatCertificate 1460 2 730 241127 576 186880 9 [(9867601722176927800688613735841,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP9867601722176927800688613735841]
  · decide +kernel
private theorem certP2939 : Nat.Prime 2939 := by norm_num
private theorem certP27997 : Nat.Prime 27997 := by norm_num
private theorem certP987398197 : Nat.Prime 987398197 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 2939, 27997]
  · decide
  · simp [certP2, certP3, certP2939, certP27997]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP773 : Nat.Prime 773 := by norm_num
private theorem certP102481 : Nat.Prime 102481 := by norm_num
private theorem certP593 : Nat.Prime 593 := by norm_num
private theorem certP2399 : Nat.Prime 2399 := by norm_num
private theorem certP5690429 : Nat.Prime 5690429 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 593, 2399]
  · decide
  · simp [certP2, certP593, certP2399]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP39654938095733 : Nat.Prime 39654938095733 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 102481, 5690429]
  · decide
  · simp [certP2, certP17, certP102481, certP5690429]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3310552851984173773 : Nat.Prime 3310552851984173773 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 773, 39654938095733]
  · decide
  · simp [certP2, certP3, certP773, certP39654938095733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP91318144308730837180273171082017 : Nat.Prime 91318144308730837180273171082017 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 3, 97, 987398197, 3310552851984173773]
  · decide
  · simp [certP2, certP3, certP97, certP987398197, certP3310552851984173773]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1461 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1461*q^2) := by
  apply repeatCertificate 1461 1 1461 482254 972 118341 5 [(2,4), (91318144308730837180273171082017,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP91318144308730837180273171082017]
  · decide +kernel
private theorem certP129629 : Nat.Prime 129629 := by norm_num
private theorem certP83717 : Nat.Prime 83717 := by norm_num
private theorem certP151813 : Nat.Prime 151813 := by norm_num
private theorem certP3169 : Nat.Prime 3169 := by norm_num
private theorem certP575261 : Nat.Prime 575261 := by norm_num
private theorem certP104697503 : Nat.Prime 104697503 := by
  apply prime_of_lucas_residues _ 7 [2, 7, 13, 575261]
  · decide
  · simp [certP2, certP7, certP13, certP575261]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28533629282603 : Nat.Prime 28533629282603 := by
  apply prime_of_lucas_residues _ 2 [2, 43, 3169, 104697503]
  · decide
  · simp [certP2, certP43, certP3169, certP104697503]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9587299438954609 : Nat.Prime 9587299438954609 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 7, 28533629282603]
  · decide
  · simp [certP2, certP3, certP7, certP28533629282603]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1462 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1462*q^2) := by
  apply repeatCertificate 1462 2 731 241127 672 731 1 [(2,4), (13,1), (129629,1), (83717,1), (151813,1), (9587299438954609,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP129629, certP83717, certP151813, certP9587299438954609]
  · decide +kernel
private theorem certP493301 : Nat.Prime 493301 := by norm_num
private theorem certP1493 : Nat.Prime 1493 := by norm_num
private theorem certP348433 : Nat.Prime 348433 := by norm_num
private theorem certP199760820097 : Nat.Prime 199760820097 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 1493, 348433]
  · decide
  · simp [certP2, certP3, certP1493, certP348433]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP691 : Nat.Prime 691 := by norm_num
private theorem certP24007 : Nat.Prime 24007 := by norm_num
private theorem certP340649279469451 : Nat.Prime 340649279469451 := by
  apply prime_of_lucas_residues _ 15 [2, 3, 3, 3, 5, 5, 7, 41, 53, 691, 24007]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP41, certP53, certP691, certP24007]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP99469589605079693 : Nat.Prime 99469589605079693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 73, 340649279469451]
  · decide
  · simp [certP2, certP73, certP340649279469451]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1463 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1463*q^2) := by
  apply repeatCertificate 1463 1 1463 482254 1080 1463 1 [(2,4), (493301,1), (199760820097,1), (99469589605079693,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP493301, certP199760820097, certP99469589605079693]
  · decide +kernel
private theorem certP87281 : Nat.Prime 87281 := by norm_num
private theorem certP227 : Nat.Prime 227 := by norm_num
private theorem certP1479133 : Nat.Prime 1479133 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 181, 227]
  · decide
  · simp [certP2, certP3, certP181, certP227]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23666129 : Nat.Prime 23666129 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 1479133]
  · decide
  · simp [certP2, certP1479133]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18789486458261 : Nat.Prime 18789486458261 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 53, 107, 23666129]
  · decide
  · simp [certP2, certP5, certP7, certP53, certP107, certP23666129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP317918110873776121 : Nat.Prime 317918110873776121 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 3, 5, 47, 18789486458261]
  · decide
  · simp [certP2, certP3, certP5, certP47, certP18789486458261]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4028658300992491005313 : Nat.Prime 4028658300992491005313 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 11, 317918110873776121]
  · decide
  · simp [certP2, certP3, certP11, certP317918110873776121]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1464 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1464*q^2) := by
  apply repeatCertificate 1464 2 732 241127 480 242860032 7 [(17,1), (87281,1), (4028658300992491005313,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP87281, certP4028658300992491005313]
  · decide +kernel
private theorem certP1693 : Nat.Prime 1693 := by norm_num
private theorem certP124860173 : Nat.Prime 124860173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 19, 241, 401]
  · decide
  · simp [certP2, certP17, certP19, certP241, certP401]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10607 : Nat.Prime 10607 := by norm_num
private theorem certP211927861 : Nat.Prime 211927861 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 3, 3, 3, 5, 37, 10607]
  · decide
  · simp [certP2, certP3, certP5, certP37, certP10607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13259 : Nat.Prime 13259 := by norm_num
private theorem certP2227513 : Nat.Prime 2227513 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 7, 13259]
  · decide
  · simp [certP2, certP3, certP7, certP13259]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8910053 : Nat.Prime 8910053 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2227513]
  · decide
  · simp [certP2, certP2227513]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP604315434673 : Nat.Prime 604315434673 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 3, 157, 8910053]
  · decide
  · simp [certP2, certP3, certP157, certP8910053]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2417261738693 : Nat.Prime 2417261738693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 604315434673]
  · decide
  · simp [certP2, certP604315434673]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1465 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1465*q^2) := by
  apply repeatCertificate 1465 1 1465 482254 1168 1465 1 [(2,4), (113,1), (1693,1), (124860173,1), (211927861,1), (2417261738693,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP1693, certP124860173, certP211927861, certP2417261738693]
  · decide +kernel
private theorem certP1637 : Nat.Prime 1637 := by norm_num
private theorem certP818413 : Nat.Prime 818413 := by norm_num
private theorem certP386290937 : Nat.Prime 386290937 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 59, 818413]
  · decide
  · simp [certP2, certP59, certP818413]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP44887 : Nat.Prime 44887 := by norm_num
private theorem certP1949 : Nat.Prime 1949 := by norm_num
private theorem certP22973 : Nat.Prime 22973 := by norm_num
private theorem certP51797 : Nat.Prime 51797 := by norm_num
private theorem certP714306948884453 : Nat.Prime 714306948884453 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 11, 1949, 22973, 51797]
  · decide
  · simp [certP2, certP7, certP11, certP1949, certP22973, certP51797]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP384757152174917301733 : Nat.Prime 384757152174917301733 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 44887, 714306948884453]
  · decide
  · simp [certP2, certP3, certP44887, certP714306948884453]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1466 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1466*q^2) := by
  apply repeatCertificate 1466 2 733 241127 732 733 1 [(2,4), (1637,1), (386290937,1), (384757152174917301733,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1637, certP386290937, certP384757152174917301733]
  · decide +kernel
private theorem certP11593 : Nat.Prime 11593 := by norm_num
private theorem certP463 : Nat.Prime 463 := by norm_num
private theorem certP7487 : Nat.Prime 7487 := by norm_num
private theorem certP306055607491 : Nat.Prime 306055607491 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 3, 5, 109, 463, 7487]
  · decide
  · simp [certP2, certP3, certP5, certP109, certP463, certP7487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6257 : Nat.Prime 6257 := by norm_num
private theorem certP10143097561 : Nat.Prime 10143097561 := by
  apply prime_of_lucas_residues _ 34 [2, 2, 2, 3, 3, 3, 5, 19, 79, 6257]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP79, certP6257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2048905707323 : Nat.Prime 2048905707323 := by
  apply prime_of_lucas_residues _ 2 [2, 101, 10143097561]
  · decide
  · simp [certP2, certP101, certP10143097561]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7524948971358213748279117 : Nat.Prime 7524948971358213748279117 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 306055607491, 2048905707323]
  · decide
  · simp [certP2, certP3, certP306055607491, certP2048905707323]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1467 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1467*q^2) := by
  apply repeatCertificate 1467 1 1467 482254 972 9624987 5 [(2,4), (13,1), (11593,1), (7524948971358213748279117,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP11593, certP7524948971358213748279117]
  · decide +kernel
private theorem certP5827 : Nat.Prime 5827 := by norm_num
private theorem certP226907 : Nat.Prime 226907 := by norm_num
private theorem certP1423 : Nat.Prime 1423 := by norm_num
private theorem certP18413 : Nat.Prime 18413 := by norm_num
private theorem certP293 : Nat.Prime 293 := by norm_num
private theorem certP617 : Nat.Prime 617 := by norm_num
private theorem certP1807811 : Nat.Prime 1807811 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 293, 617]
  · decide
  · simp [certP2, certP5, certP293, certP617]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP852618954076003 : Nat.Prime 852618954076003 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 1423, 18413, 1807811]
  · decide
  · simp [certP2, certP3, certP1423, certP18413, certP1807811]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18871366478613423028784969581 : Nat.Prime 18871366478613423028784969581 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 5, 31, 5827, 226907, 852618954076003]
  · decide
  · simp [certP2, certP3, certP5, certP31, certP5827, certP226907, certP852618954076003]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1468 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1468*q^2) := by
  apply repeatCertificate 1468 2 734 241127 732 1503232 12 [(101,1), (18871366478613423028784969581,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP101, certP18871366478613423028784969581]
  · decide +kernel
private theorem certP28297 : Nat.Prime 28297 := by norm_num
private theorem certP16411 : Nat.Prime 16411 := by norm_num
private theorem certP21925097 : Nat.Prime 21925097 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 167, 16411]
  · decide
  · simp [certP2, certP167, certP16411]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2833 : Nat.Prime 2833 := by norm_num
private theorem certP6037 : Nat.Prime 6037 := by norm_num
private theorem certP24709 : Nat.Prime 24709 := by norm_num
private theorem certP2915663 : Nat.Prime 2915663 := by
  apply prime_of_lucas_residues _ 5 [2, 59, 24709]
  · decide
  · simp [certP2, certP59, certP24709]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP99732124770647 : Nat.Prime 99732124770647 := by
  apply prime_of_lucas_residues _ 5 [2, 2833, 6037, 2915663]
  · decide
  · simp [certP2, certP2833, certP6037, certP2915663]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20345353453211989 : Nat.Prime 20345353453211989 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 17, 99732124770647]
  · decide
  · simp [certP2, certP3, certP17, certP99732124770647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6012051945424142749501 : Nat.Prime 6012051945424142749501 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 5, 197, 20345353453211989]
  · decide
  · simp [certP2, certP3, certP5, certP197, certP20345353453211989]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1469 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1469*q^2) := by
  apply repeatCertificate 1469 1 1469 482254 1344 1469 1 [(2,4), (5,1), (28297,1), (21925097,1), (6012051945424142749501,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP28297, certP21925097, certP6012051945424142749501]
  · decide +kernel
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP245527 : Nat.Prime 245527 := by norm_num
private theorem certP14249 : Nat.Prime 14249 := by norm_num
private theorem certP56643661 : Nat.Prime 56643661 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 17, 107, 173]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP107, certP173]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1028265179600387 : Nat.Prime 1028265179600387 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 7, 13, 14249, 56643661]
  · decide
  · simp [certP2, certP7, certP13, certP14249, certP56643661]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2399445082600577056891297 : Nat.Prime 2399445082600577056891297 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 3, 3, 11, 245527, 1028265179600387]
  · decide
  · simp [certP2, certP3, certP11, certP245527, certP1028265179600387]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1470 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1470*q^2) := by
  apply repeatCertificate 1470 2 735 241127 336 142943535 5 [(2,4), (193,1), (2399445082600577056891297,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP193, certP2399445082600577056891297]
  · decide +kernel
private theorem certP15991 : Nat.Prime 15991 := by norm_num
private theorem certP178331633 : Nat.Prime 178331633 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 17, 41, 15991]
  · decide
  · simp [certP2, certP17, certP41, certP15991]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP647 : Nat.Prime 647 := by norm_num
private theorem certP9283 : Nat.Prime 9283 := by norm_num
private theorem certP1392451 : Nat.Prime 1392451 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 5, 9283]
  · decide
  · simp [certP2, certP3, certP5, certP9283]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP285757 : Nat.Prime 285757 := by norm_num
private theorem certP2383 : Nat.Prime 2383 := by norm_num
private theorem certP8307139 : Nat.Prime 8307139 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 83, 2383]
  · decide
  · simp [certP2, certP3, certP7, certP83, certP2383]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP99685669 : Nat.Prime 99685669 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 8307139]
  · decide
  · simp [certP2, certP3, certP8307139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP821228071236632838147233 : Nat.Prime 821228071236632838147233 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 647, 1392451, 285757, 99685669]
  · decide
  · simp [certP2, certP647, certP1392451, certP285757, certP99685669]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1471 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1471*q^2) := by
  apply repeatCertificate 1471 1 1471 482254 1470 1471 1 [(2,4), (13,2), (178331633,1), (821228071236632838147233,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP178331633, certP821228071236632838147233]
  · decide +kernel
private theorem certP112297 : Nat.Prime 112297 := by norm_num
private theorem certP111191 : Nat.Prime 111191 := by norm_num
private theorem certP90373 : Nat.Prime 90373 := by norm_num
private theorem certP3072683 : Nat.Prime 3072683 := by
  apply prime_of_lucas_residues _ 2 [2, 17, 90373]
  · decide
  · simp [certP2, certP17, certP90373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP147070899113 : Nat.Prime 147070899113 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 31, 193, 3072683]
  · decide
  · simp [certP2, certP31, certP193, certP3072683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP482608565650689981497 : Nat.Prime 482608565650689981497 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 17, 31, 111191, 147070899113]
  · decide
  · simp [certP2, certP7, certP17, certP31, certP111191, certP147070899113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1472 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1472*q^2) := by
  apply repeatCertificate 1472 2 736 241127 704 49392123904 7 [(112297,1), (482608565650689981497,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP112297, certP482608565650689981497]
  · decide +kernel
theorem range1409_1472 (s : ℕ) (lo : 1409 ≤ s) (hi : s ≤ 1472) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row1409
  · exact row1410
  · exact row1411
  · exact row1412
  · exact row1413
  · exact row1414
  · exact row1415
  · exact row1416
  · exact row1417
  · exact row1418
  · exact row1419
  · exact row1420
  · exact row1421
  · exact row1422
  · exact row1423
  · exact row1424
  · exact row1425
  · exact row1426
  · exact row1427
  · exact row1428
  · exact row1429
  · exact row1430
  · exact row1431
  · exact row1432
  · exact row1433
  · exact row1434
  · exact row1435
  · exact row1436
  · exact row1437
  · exact row1438
  · exact row1439
  · exact row1440
  · exact row1441
  · exact row1442
  · exact row1443
  · exact row1444
  · exact row1445
  · exact row1446
  · exact row1447
  · exact row1448
  · exact row1449
  · exact row1450
  · exact row1451
  · exact row1452
  · exact row1453
  · exact row1454
  · exact row1455
  · exact row1456
  · exact row1457
  · exact row1458
  · exact row1459
  · exact row1460
  · exact row1461
  · exact row1462
  · exact row1463
  · exact row1464
  · exact row1465
  · exact row1466
  · exact row1467
  · exact row1468
  · exact row1469
  · exact row1470
  · exact row1471
  · exact row1472
end TotientCounterexample.RepeatedRange_1409_1472
#print axioms TotientCounterexample.RepeatedRange_1409_1472.range1409_1472
