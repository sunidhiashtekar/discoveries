import Repeated
namespace TotientCounterexample.RepeatedRange_1153_1216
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
private theorem certP617 : Nat.Prime 617 := by norm_num
private theorem certP3709 : Nat.Prime 3709 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP307 : Nat.Prime 307 := by norm_num
private theorem certP8623 : Nat.Prime 8623 := by norm_num
private theorem certP285904189 : Nat.Prime 285904189 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 307, 8623]
  · decide
  · simp [certP2, certP3, certP307, certP8623]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP94889 : Nat.Prime 94889 := by norm_num
private theorem certP73643 : Nat.Prime 73643 := by norm_num
private theorem certP157081 : Nat.Prime 157081 := by norm_num
private theorem certP63664743373587647 : Nat.Prime 63664743373587647 := by
  apply prime_of_lucas_residues _ 5 [2, 29, 94889, 73643, 157081]
  · decide
  · simp [certP2, certP29, certP94889, certP73643, certP157081]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14260902515683632929 : Nat.Prime 14260902515683632929 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 7, 63664743373587647]
  · decide
  · simp [certP2, certP7, certP63664743373587647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1153 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1153*q^2) := by
  apply repeatCertificate 1153 1 1153 482254 1152 1153 1 [(2,4), (617,1), (3709,1), (285904189,1), (14260902515683632929,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP617, certP3709, certP285904189, certP14260902515683632929]
  · decide +kernel
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP2309 : Nat.Prime 2309 := by norm_num
private theorem certP12401 : Nat.Prime 12401 := by norm_num
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP1163 : Nat.Prime 1163 := by norm_num
private theorem certP1018789 : Nat.Prime 1018789 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 73, 1163]
  · decide
  · simp [certP2, certP3, certP73, certP1163]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP24281 : Nat.Prime 24281 := by norm_num
private theorem certP5730317 : Nat.Prime 5730317 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 59, 24281]
  · decide
  · simp [certP2, certP59, certP24281]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP431 : Nat.Prime 431 := by norm_num
private theorem certP4653628543 : Nat.Prime 4653628543 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 19, 131, 241, 431]
  · decide
  · simp [certP2, certP3, certP19, certP131, certP241, certP431]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP111687085033 : Nat.Prime 111687085033 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 4653628543]
  · decide
  · simp [certP2, certP3, certP4653628543]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1154 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1154*q^2) := by
  apply repeatCertificate 1154 2 577 241127 576 577 1 [(2,4), (5,1), (2309,1), (12401,1), (1018789,1), (5730317,1), (111687085033,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP2309, certP12401, certP1018789, certP5730317, certP111687085033]
  · decide +kernel
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP3461 : Nat.Prime 3461 := by norm_num
private theorem certP86201 : Nat.Prime 86201 := by norm_num
private theorem certP9067 : Nat.Prime 9067 := by norm_num
private theorem certP17891 : Nat.Prime 17891 := by norm_num
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP10211 : Nat.Prime 10211 := by norm_num
private theorem certP36943399 : Nat.Prime 36943399 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 67, 10211]
  · decide
  · simp [certP2, certP3, certP67, certP10211]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1342403575549591073 : Nat.Prime 1342403575549591073 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 7, 9067, 17891, 36943399]
  · decide
  · simp [certP2, certP7, certP9067, certP17891, certP36943399]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1155 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1155*q^2) := by
  apply repeatCertificate 1155 1 1155 482254 480 58471875 5 [(2,4), (53,1), (3461,1), (86201,1), (1342403575549591073,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP3461, certP86201, certP1342403575549591073]
  · decide +kernel
private theorem certP148781 : Nat.Prime 148781 := by norm_num
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP239 : Nat.Prime 239 := by norm_num
private theorem certP4729 : Nat.Prime 4729 := by norm_num
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP271 : Nat.Prime 271 := by norm_num
private theorem certP907 : Nat.Prime 907 := by norm_num
private theorem certP2185871 : Nat.Prime 2185871 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 241, 907]
  · decide
  · simp [certP2, certP5, certP241, certP907]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP36727004543 : Nat.Prime 36727004543 := by
  apply prime_of_lucas_residues _ 5 [2, 31, 271, 2185871]
  · decide
  · simp [certP2, certP31, certP271, certP2185871]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP84348318113571327857 : Nat.Prime 84348318113571327857 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 127, 239, 4729, 36727004543]
  · decide
  · simp [certP2, certP127, certP239, certP4729, certP36727004543]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1156 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1156*q^2) := by
  apply repeatCertificate 1156 2 578 241127 544 12358435328 9 [(5,1), (148781,1), (84348318113571327857,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP148781, certP84348318113571327857]
  · decide +kernel
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP613 : Nat.Prime 613 := by norm_num
private theorem certP1423 : Nat.Prime 1423 := by norm_num
private theorem certP7129 : Nat.Prime 7129 := by norm_num
private theorem certP323368217693 : Nat.Prime 323368217693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 613, 1423, 7129]
  · decide
  · simp [certP2, certP13, certP613, certP1423, certP7129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14767 : Nat.Prime 14767 := by norm_num
private theorem certP98614027 : Nat.Prime 98614027 := by
  apply prime_of_lucas_residues _ 12 [2, 3, 3, 7, 53, 14767]
  · decide
  · simp [certP2, certP3, certP7, certP53, certP14767]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP191 : Nat.Prime 191 := by norm_num
private theorem certP22565887 : Nat.Prime 22565887 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 29, 97, 191]
  · decide
  · simp [certP2, certP3, certP7, certP29, certP97, certP191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8755564157 : Nat.Prime 8755564157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 97, 22565887]
  · decide
  · simp [certP2, certP97, certP22565887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1295132160267945358501 : Nat.Prime 1295132160267945358501 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 5, 98614027, 8755564157]
  · decide
  · simp [certP2, certP3, certP5, certP98614027, certP8755564157]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1157 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1157*q^2) := by
  apply repeatCertificate 1157 1 1157 482254 1056 1157 1 [(2,4), (17,1), (323368217693,1), (1295132160267945358501,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP323368217693, certP1295132160267945358501]
  · decide +kernel
private theorem certP180001 : Nat.Prime 180001 := by norm_num
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP4969 : Nat.Prime 4969 := by norm_num
private theorem certP136511 : Nat.Prime 136511 := by norm_num
private theorem certP4339 : Nat.Prime 4339 := by norm_num
private theorem certP2655469 : Nat.Prime 2655469 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 3, 17, 4339]
  · decide
  · simp [certP2, certP3, certP17, certP4339]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP971 : Nat.Prime 971 := by norm_num
private theorem certP1182679 : Nat.Prime 1182679 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 29, 971]
  · decide
  · simp [certP2, certP3, certP7, certP29, certP971]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3374426269163864666995057 : Nat.Prime 3374426269163864666995057 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 11, 4969, 136511, 2655469, 1182679]
  · decide
  · simp [certP2, certP3, certP11, certP4969, certP136511, certP2655469, certP1182679]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1158 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1158*q^2) := by
  apply repeatCertificate 1158 2 579 241127 384 46899 5 [(2,4), (180001,1), (3374426269163864666995057,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP180001, certP3374426269163864666995057]
  · decide +kernel
private theorem certP12113 : Nat.Prime 12113 := by norm_num
private theorem certP126041 : Nat.Prime 126041 := by norm_num
private theorem certP1512493 : Nat.Prime 1512493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 126041]
  · decide
  · simp [certP2, certP3, certP126041]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP2797 : Nat.Prime 2797 := by norm_num
private theorem certP9677621 : Nat.Prime 9677621 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 173, 2797]
  · decide
  · simp [certP2, certP5, certP173, certP2797]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP116131453 : Nat.Prime 116131453 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 9677621]
  · decide
  · simp [certP2, certP3, certP9677621]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP167047 : Nat.Prime 167047 := by norm_num
private theorem certP9530362771249 : Nat.Prime 9530362771249 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 11, 11, 11, 19, 47, 167047]
  · decide
  · simp [certP2, certP3, certP11, certP19, certP47, certP167047]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1159 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1159*q^2) := by
  apply repeatCertificate 1159 1 1159 482254 1080 1159 1 [(2,4), (13,1), (29,1), (12113,1), (1512493,1), (116131453,1), (9530362771249,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP29, certP12113, certP1512493, certP116131453, certP9530362771249]
  · decide +kernel
private theorem certP203821 : Nat.Prime 203821 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP11813 : Nat.Prime 11813 := by norm_num
private theorem certP600407539 : Nat.Prime 600407539 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 43, 197, 11813]
  · decide
  · simp [certP2, certP3, certP43, certP197, certP11813]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17791 : Nat.Prime 17791 := by norm_num
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP2311 : Nat.Prime 2311 := by norm_num
private theorem certP2685383 : Nat.Prime 2685383 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 83, 2311]
  · decide
  · simp [certP2, certP7, certP83, certP2311]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22029972335614968320257 : Nat.Prime 22029972335614968320257 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 600407539, 17791, 2685383]
  · decide
  · simp [certP2, certP3, certP600407539, certP17791, certP2685383]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1160 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1160*q^2) := by
  apply repeatCertificate 1160 2 580 241127 448 2375680 7 [(53,1), (203821,1), (22029972335614968320257,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP53, certP203821, certP22029972335614968320257]
  · decide +kernel
private theorem certP653 : Nat.Prime 653 := by norm_num
private theorem certP133633 : Nat.Prime 133633 := by norm_num
private theorem certP139 : Nat.Prime 139 := by norm_num
private theorem certP12893 : Nat.Prime 12893 := by norm_num
private theorem certP193549717 : Nat.Prime 193549717 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 139, 12893]
  · decide
  · simp [certP2, certP3, certP139, certP12893]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4567 : Nat.Prime 4567 := by norm_num
private theorem certP6622151 : Nat.Prime 6622151 := by
  apply prime_of_lucas_residues _ 14 [2, 5, 5, 29, 4567]
  · decide
  · simp [certP2, certP5, certP29, certP4567]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP62221730797 : Nat.Prime 62221730797 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 29, 6622151]
  · decide
  · simp [certP2, certP3, certP29, certP6622151]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1161 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1161*q^2) := by
  apply repeatCertificate 1161 1 1161 482254 756 617003001 5 [(2,4), (5,1), (653,1), (133633,1), (193549717,1), (62221730797,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP653, certP133633, certP193549717, certP62221730797]
  · decide +kernel
private theorem certP19441 : Nat.Prime 19441 := by norm_num
private theorem certP311713 : Nat.Prime 311713 := by norm_num
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP7057693 : Nat.Prime 7057693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 3, 53, 137]
  · decide
  · simp [certP2, certP3, certP53, certP137]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9857 : Nat.Prime 9857 := by norm_num
private theorem certP727 : Nat.Prime 727 := by norm_num
private theorem certP2207 : Nat.Prime 2207 := by norm_num
private theorem certP14026442839 : Nat.Prime 14026442839 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 31, 47, 727, 2207]
  · decide
  · simp [certP2, certP3, certP31, certP47, certP727, certP2207]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1659103764768277 : Nat.Prime 1659103764768277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 9857, 14026442839]
  · decide
  · simp [certP2, certP3, certP9857, certP14026442839]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1162 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1162*q^2) := by
  apply repeatCertificate 1162 2 581 241127 492 581 1 [(2,4), (19441,1), (311713,1), (7057693,1), (1659103764768277,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP19441, certP311713, certP7057693, certP1659103764768277]
  · decide +kernel
private theorem certP41281 : Nat.Prime 41281 := by norm_num
private theorem certP129593 : Nat.Prime 129593 := by norm_num
private theorem certP1555117 : Nat.Prime 1555117 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 129593]
  · decide
  · simp [certP2, certP3, certP129593]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP1613201 : Nat.Prime 1613201 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 5, 37, 109]
  · decide
  · simp [certP2, certP5, certP37, certP109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6091 : Nat.Prime 6091 := by norm_num
private theorem certP29163709 : Nat.Prime 29163709 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 7, 19, 6091]
  · decide
  · simp [certP2, certP3, certP7, certP19, certP6091]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1153 : Nat.Prime 1153 := by norm_num
private theorem certP3198053041 : Nat.Prime 3198053041 := by
  apply prime_of_lucas_residues _ 22 [2, 2, 2, 2, 3, 5, 7, 13, 127, 1153]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP13, certP127, certP1153]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1163 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1163*q^2) := by
  apply repeatCertificate 1163 1 1163 482254 1162 1163 1 [(2,4), (41281,1), (1555117,1), (1613201,1), (29163709,1), (3198053041,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41281, certP1555117, certP1613201, certP29163709, certP3198053041]
  · decide +kernel
private theorem certP4127 : Nat.Prime 4127 := by norm_num
private theorem certP66560257 : Nat.Prime 66560257 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 4127]
  · decide
  · simp [certP2, certP3, certP7, certP4127]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP98533 : Nat.Prime 98533 := by norm_num
private theorem certP28968703 : Nat.Prime 28968703 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 7, 98533]
  · decide
  · simp [certP2, certP3, certP7, certP98533]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP115874813 : Nat.Prime 115874813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 28968703]
  · decide
  · simp [certP2, certP28968703]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP501971 : Nat.Prime 501971 := by norm_num
private theorem certP6023653 : Nat.Prime 6023653 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 501971]
  · decide
  · simp [certP2, certP3, certP501971]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP998673478177 : Nat.Prime 998673478177 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 11, 157, 6023653]
  · decide
  · simp [certP2, certP3, certP11, certP157, certP6023653]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1164 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1164*q^2) := by
  apply repeatCertificate 1164 2 582 241127 384 12068352 9 [(5,1), (66560257,1), (115874813,1), (998673478177,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP66560257, certP115874813, certP998673478177]
  · decide +kernel
private theorem certP48437 : Nat.Prime 48437 := by norm_num
private theorem certP10462393 : Nat.Prime 10462393 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 3, 3, 48437]
  · decide
  · simp [certP2, certP3, certP48437]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP82813355959049 : Nat.Prime 82813355959049 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 11, 13, 17, 37, 10462393]
  · decide
  · simp [certP2, certP11, certP13, certP17, certP37, certP10462393]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP31039 : Nat.Prime 31039 := by norm_num
private theorem certP64783 : Nat.Prime 64783 := by norm_num
private theorem certP302400120770357 : Nat.Prime 302400120770357 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 41, 131, 31039, 64783]
  · decide
  · simp [certP2, certP7, certP41, certP131, certP31039, certP64783]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1165 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1165*q^2) := by
  apply repeatCertificate 1165 1 1165 482254 928 1165 1 [(2,4), (17,1), (73,1), (157,1), (82813355959049,1), (302400120770357,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP73, certP157, certP82813355959049, certP302400120770357]
  · decide +kernel
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP62987 : Nat.Prime 62987 := by norm_num
private theorem certP12975323 : Nat.Prime 12975323 := by
  apply prime_of_lucas_residues _ 2 [2, 103, 62987]
  · decide
  · simp [certP2, certP103, certP62987]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP467111629 : Nat.Prime 467111629 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 12975323]
  · decide
  · simp [certP2, certP3, certP12975323]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP42040046611 : Nat.Prime 42040046611 := by
  apply prime_of_lucas_residues _ 15 [2, 3, 3, 5, 467111629]
  · decide
  · simp [certP2, certP3, certP5, certP467111629]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP48430133695873 : Nat.Prime 48430133695873 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 42040046611]
  · decide
  · simp [certP2, certP3, certP42040046611]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1567 : Nat.Prime 1567 := by norm_num
private theorem certP331 : Nat.Prime 331 := by norm_num
private theorem certP443 : Nat.Prime 443 := by norm_num
private theorem certP27186911 : Nat.Prime 27186911 := by
  apply prime_of_lucas_residues _ 13 [2, 5, 17, 19, 19, 443]
  · decide
  · simp [certP2, certP5, certP17, certP19, certP443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP719909403281 : Nat.Prime 719909403281 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 5, 331, 27186911]
  · decide
  · simp [certP2, certP5, certP331, certP27186911]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP101528823144719431 : Nat.Prime 101528823144719431 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5, 1567, 719909403281]
  · decide
  · simp [certP2, certP3, certP5, certP1567, certP719909403281]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1624461170315510897 : Nat.Prime 1624461170315510897 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 101528823144719431]
  · decide
  · simp [certP2, certP101528823144719431]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1166 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1166*q^2) := by
  apply repeatCertificate 1166 2 583 241127 520 583 1 [(2,4), (48430133695873,1), (1624461170315510897,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP48430133695873, certP1624461170315510897]
  · decide +kernel
private theorem certP337 : Nat.Prime 337 := by norm_num
private theorem certP503 : Nat.Prime 503 := by norm_num
private theorem certP1093 : Nat.Prime 1093 := by norm_num
private theorem certP149539889 : Nat.Prime 149539889 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 17, 503, 1093]
  · decide
  · simp [certP2, certP17, certP503, certP1093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP8291 : Nat.Prime 8291 := by norm_num
private theorem certP39398833 : Nat.Prime 39398833 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 3, 3, 11, 8291]
  · decide
  · simp [certP2, certP3, certP11, certP8291]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP866774327 : Nat.Prime 866774327 := by
  apply prime_of_lucas_residues _ 5 [2, 11, 39398833]
  · decide
  · simp [certP2, certP11, certP39398833]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17548713024443 : Nat.Prime 17548713024443 := by
  apply prime_of_lucas_residues _ 2 [2, 53, 191, 866774327]
  · decide
  · simp [certP2, certP53, certP191, certP866774327]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1730162714505884257 : Nat.Prime 1730162714505884257 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 3, 13, 79, 17548713024443]
  · decide
  · simp [certP2, certP3, certP13, certP79, certP17548713024443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1167 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1167*q^2) := by
  apply repeatCertificate 1167 1 1167 482254 776 1167 1 [(2,4), (29,2), (41,1), (337,1), (149539889,1), (1730162714505884257,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP41, certP337, certP149539889, certP1730162714505884257]
  · decide +kernel
private theorem certP457 : Nat.Prime 457 := by norm_num
private theorem certP709 : Nat.Prime 709 := by norm_num
private theorem certP8537 : Nat.Prime 8537 := by norm_num
private theorem certP157669 : Nat.Prime 157669 := by norm_num
private theorem certP4176049 : Nat.Prime 4176049 := by
  apply prime_of_lucas_residues _ 35 [2, 2, 2, 2, 3, 19, 19, 241]
  · decide
  · simp [certP2, certP3, certP19, certP241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP1181 : Nat.Prime 1181 := by norm_num
private theorem certP12820937 : Nat.Prime 12820937 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 23, 59, 1181]
  · decide
  · simp [certP2, certP23, certP59, certP1181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1168 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1168*q^2) := by
  apply repeatCertificate 1168 2 584 241127 576 38273024 7 [(457,1), (709,1), (8537,1), (157669,1), (4176049,1), (12820937,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP457, certP709, certP8537, certP157669, certP4176049, certP12820937]
  · decide +kernel
private theorem certP827 : Nat.Prime 827 := by norm_num
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP1409 : Nat.Prime 1409 := by norm_num
private theorem certP1613 : Nat.Prime 1613 := by norm_num
private theorem certP1783 : Nat.Prime 1783 := by norm_num
private theorem certP7127 : Nat.Prime 7127 := by norm_num
private theorem certP210853 : Nat.Prime 210853 := by norm_num
private theorem certP21507007 : Nat.Prime 21507007 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 17, 210853]
  · decide
  · simp [certP2, certP3, certP17, certP210853]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8695838684511526651307 : Nat.Prime 8695838684511526651307 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 1409, 1613, 1783, 7127, 21507007]
  · decide
  · simp [certP2, certP7, certP1409, certP1613, certP1783, certP7127, certP21507007]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP364165097663777950117779861017 : Nat.Prime 364165097663777950117779861017 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 29, 107, 241, 8695838684511526651307]
  · decide
  · simp [certP2, certP7, certP29, certP107, certP241, certP8695838684511526651307]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1204658143071777458989615780244237 : Nat.Prime 1204658143071777458989615780244237 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 827, 364165097663777950117779861017]
  · decide
  · simp [certP2, certP827, certP364165097663777950117779861017]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1169 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1169*q^2) := by
  apply repeatCertificate 1169 1 1169 482254 996 1169 1 [(2,4), (5,1), (1204658143071777458989615780244237,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP1204658143071777458989615780244237]
  · decide +kernel
private theorem certP1193 : Nat.Prime 1193 := by norm_num
private theorem certP339389 : Nat.Prime 339389 := by norm_num
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP114451 : Nat.Prime 114451 := by norm_num
private theorem certP796578961 : Nat.Prime 796578961 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 5, 29, 114451]
  · decide
  · simp [certP2, certP3, certP5, certP29, certP114451]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP606792430383829 : Nat.Prime 606792430383829 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 19, 257, 796578961]
  · decide
  · simp [certP2, certP3, certP13, certP19, certP257, certP796578961]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16475094092442987238481 : Nat.Prime 16475094092442987238481 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 339389, 606792430383829]
  · decide
  · simp [certP2, certP5, certP339389, certP606792430383829]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4876627851363124222590377 : Nat.Prime 4876627851363124222590377 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 37, 16475094092442987238481]
  · decide
  · simp [certP2, certP37, certP16475094092442987238481]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1170 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1170*q^2) := by
  apply repeatCertificate 1170 2 585 241127 288 3838185 5 [(2,4), (1193,1), (4876627851363124222590377,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1193, certP4876627851363124222590377]
  · decide +kernel
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP6277 : Nat.Prime 6277 := by norm_num
private theorem certP11027 : Nat.Prime 11027 := by norm_num
private theorem certP207484033 : Nat.Prime 207484033 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 2, 2, 2, 2, 2, 3, 7, 7, 11027]
  · decide
  · simp [certP2, certP3, certP7, certP11027]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP234529 : Nat.Prime 234529 := by norm_num
private theorem certP130423 : Nat.Prime 130423 := by norm_num
private theorem certP16701034768783 : Nat.Prime 16701034768783 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 13, 234529, 130423]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP234529, certP130423]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP367422764913227 : Nat.Prime 367422764913227 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 16701034768783]
  · decide
  · simp [certP2, certP11, certP16701034768783]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22045365894793621 : Nat.Prime 22045365894793621 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 367422764913227]
  · decide
  · simp [certP2, certP3, certP5, certP367422764913227]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3968165861062851781 : Nat.Prime 3968165861062851781 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 22045365894793621]
  · decide
  · simp [certP2, certP3, certP5, certP22045365894793621]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1171 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1171*q^2) := by
  apply repeatCertificate 1171 1 1171 482254 1170 1171 1 [(2,4), (17,1), (113,1), (6277,1), (207484033,1), (3968165861062851781,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP113, certP6277, certP207484033, certP3968165861062851781]
  · decide +kernel
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP1553 : Nat.Prime 1553 := by norm_num
private theorem certP3541 : Nat.Prime 3541 := by norm_num
private theorem certP142151 : Nat.Prime 142151 := by norm_num
private theorem certP47407 : Nat.Prime 47407 := by norm_num
private theorem certP519011837 : Nat.Prime 519011837 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 17, 23, 47407]
  · decide
  · simp [certP2, certP7, certP17, certP23, certP47407]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP152589480079 : Nat.Prime 152589480079 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 7, 519011837]
  · decide
  · simp [certP2, certP3, certP7, certP519011837]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP153613871547951717179 : Nat.Prime 153613871547951717179 := by
  apply prime_of_lucas_residues _ 2 [2, 3541, 142151, 152589480079]
  · decide
  · simp [certP2, certP3541, certP142151, certP152589480079]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP46084161464385515153701 : Nat.Prime 46084161464385515153701 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 5, 153613871547951717179]
  · decide
  · simp [certP2, certP3, certP5, certP153613871547951717179]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1172 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1172*q^2) := by
  apply repeatCertificate 1172 2 586 241127 584 150016 9 [(13,1), (61,1), (109,1), (1553,1), (46084161464385515153701,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP61, certP109, certP1553, certP46084161464385515153701]
  · decide +kernel
private theorem certP340693 : Nat.Prime 340693 := by norm_num
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP739 : Nat.Prime 739 := by norm_num
private theorem certP2917 : Nat.Prime 2917 := by norm_num
private theorem certP189041 : Nat.Prime 189041 := by norm_num
private theorem certP2185876608777613 : Nat.Prime 2185876608777613 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 149, 739, 2917, 189041]
  · decide
  · simp [certP2, certP3, certP149, certP739, certP2917, certP189041]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11123296529605944604457 : Nat.Prime 11123296529605944604457 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 17, 31, 71, 2185876608777613]
  · decide
  · simp [certP2, certP17, certP31, certP71, certP2185876608777613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1735234258618527358295293 : Nat.Prime 1735234258618527358295293 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 11123296529605944604457]
  · decide
  · simp [certP2, certP3, certP13, certP11123296529605944604457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1173 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1173*q^2) := by
  apply repeatCertificate 1173 1 1173 482254 704 1173 1 [(2,4), (37,1), (109,1), (340693,1), (1735234258618527358295293,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP109, certP340693, certP1735234258618527358295293]
  · decide +kernel
private theorem certP163 : Nat.Prime 163 := by norm_num
private theorem certP3733 : Nat.Prime 3733 := by norm_num
private theorem certP31729 : Nat.Prime 31729 := by norm_num
private theorem certP223 : Nat.Prime 223 := by norm_num
private theorem certP14092709 : Nat.Prime 14092709 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 37, 61, 223]
  · decide
  · simp [certP2, certP7, certP37, certP61, certP223]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2099559972239 : Nat.Prime 2099559972239 := by
  apply prime_of_lucas_residues _ 7 [2, 163, 457, 14092709]
  · decide
  · simp [certP2, certP163, certP457, certP14092709]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6166092704470107151 : Nat.Prime 6166092704470107151 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 5, 5, 7, 2797, 2099559972239]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP2797, certP2099559972239]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19999600042814534915987994501289 : Nat.Prime 19999600042814534915987994501289 := by
  apply prime_of_lucas_residues _ 22 [2, 2, 2, 3, 7, 163, 3733, 31729, 6166092704470107151]
  · decide
  · simp [certP2, certP3, certP7, certP163, certP3733, certP31729, certP6166092704470107151]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1174 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1174*q^2) := by
  apply repeatCertificate 1174 2 587 241127 586 587 1 [(2,4), (5,1), (19999600042814534915987994501289,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP19999600042814534915987994501289]
  · decide +kernel
private theorem certP401 : Nat.Prime 401 := by norm_num
private theorem certP6569 : Nat.Prime 6569 := by norm_num
private theorem certP55823 : Nat.Prime 55823 := by norm_num
private theorem certP16868259203 : Nat.Prime 16868259203 := by
  apply prime_of_lucas_residues _ 2 [2, 23, 6569, 55823]
  · decide
  · simp [certP2, certP23, certP6569, certP55823]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP202419110437 : Nat.Prime 202419110437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 16868259203]
  · decide
  · simp [certP2, certP3, certP16868259203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3929 : Nat.Prime 3929 := by norm_num
private theorem certP242419 : Nat.Prime 242419 := by norm_num
private theorem certP547866941 : Nat.Prime 547866941 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 113, 242419]
  · decide
  · simp [certP2, certP5, certP113, certP242419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2009575939589 : Nat.Prime 2009575939589 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 131, 547866941]
  · decide
  · simp [certP2, certP7, certP131, certP547866941]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP94747486399742173 : Nat.Prime 94747486399742173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3929, 2009575939589]
  · decide
  · simp [certP2, certP3, certP3929, certP2009575939589]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1175 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1175*q^2) := by
  apply repeatCertificate 1175 1 1175 482254 920 734375 3 [(2,4), (401,1), (202419110437,1), (94747486399742173,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP401, certP202419110437, certP94747486399742173]
  · decide +kernel
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP997 : Nat.Prime 997 := by norm_num
private theorem certP69739 : Nat.Prime 69739 := by norm_num
private theorem certP1668714793 : Nat.Prime 1668714793 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 997, 69739]
  · decide
  · simp [certP2, certP3, certP997, certP69739]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP106669 : Nat.Prime 106669 := by norm_num
private theorem certP827041 : Nat.Prime 827041 := by norm_num
private theorem certP9924493 : Nat.Prime 9924493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 827041]
  · decide
  · simp [certP2, certP3, certP827041]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1176 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1176*q^2) := by
  apply repeatCertificate 1176 2 588 241127 336 468397375488 7 [(5,1), (101,1), (1668714793,1), (106669,1), (9924493,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP101, certP1668714793, certP106669, certP9924493]
  · decide +kernel
private theorem certP769 : Nat.Prime 769 := by norm_num
private theorem certP5021 : Nat.Prime 5021 := by norm_num
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP1129 : Nat.Prime 1129 := by norm_num
private theorem certP1205773 : Nat.Prime 1205773 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 89, 1129]
  · decide
  · simp [certP2, certP3, certP89, certP1129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12821 : Nat.Prime 12821 := by norm_num
private theorem certP15795473 : Nat.Prime 15795473 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 7, 11, 12821]
  · decide
  · simp [certP2, certP7, certP11, certP12821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10267 : Nat.Prime 10267 := by norm_num
private theorem certP3122869 : Nat.Prime 3122869 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 7, 7, 47, 113]
  · decide
  · simp [certP2, certP3, certP7, certP47, certP113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12491477 : Nat.Prime 12491477 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3122869]
  · decide
  · simp [certP2, certP3122869]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1025999954873 : Nat.Prime 1025999954873 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 10267, 12491477]
  · decide
  · simp [certP2, certP10267, certP12491477]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1177 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1177*q^2) := by
  apply repeatCertificate 1177 1 1177 482254 1060 1177 1 [(2,4), (97,1), (769,1), (5021,1), (1205773,1), (15795473,1), (1025999954873,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP97, certP769, certP5021, certP1205773, certP15795473, certP1025999954873]
  · decide +kernel
private theorem certP62347 : Nat.Prime 62347 := by norm_num
private theorem certP1745717 : Nat.Prime 1745717 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 62347]
  · decide
  · simp [certP2, certP7, certP62347]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15307 : Nat.Prime 15307 := by norm_num
private theorem certP77081 : Nat.Prime 77081 := by norm_num
private theorem certP571 : Nat.Prime 571 := by norm_num
private theorem certP40401677 : Nat.Prime 40401677 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 7, 19, 19, 571]
  · decide
  · simp [certP2, certP7, certP19, certP571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP141567476209 : Nat.Prime 141567476209 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 3, 73, 40401677]
  · decide
  · simp [certP2, certP3, certP73, certP40401677]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20102581621679 : Nat.Prime 20102581621679 := by
  apply prime_of_lucas_residues _ 7 [2, 71, 141567476209]
  · decide
  · simp [certP2, certP71, certP141567476209]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3794977796409862585230881 : Nat.Prime 3794977796409862585230881 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 15307, 77081, 20102581621679]
  · decide
  · simp [certP2, certP5, certP15307, certP77081, certP20102581621679]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1178 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1178*q^2) := by
  apply repeatCertificate 1178 2 589 241127 540 589 1 [(2,4), (13,1), (1745717,1), (3794977796409862585230881,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP1745717, certP3794977796409862585230881]
  · decide +kernel
private theorem certP3251 : Nat.Prime 3251 := by norm_num
private theorem certP5578717 : Nat.Prime 5578717 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 13, 3251]
  · decide
  · simp [certP2, certP3, certP11, certP13, certP3251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1693 : Nat.Prime 1693 := by norm_num
private theorem certP110281 : Nat.Prime 110281 := by norm_num
private theorem certP2987291729 : Nat.Prime 2987291729 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 1693, 110281]
  · decide
  · simp [certP2, certP1693, certP110281]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1549 : Nat.Prime 1549 := by norm_num
private theorem certP2677 : Nat.Prime 2677 := by norm_num
private theorem certP3029817893 : Nat.Prime 3029817893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 97, 2677, 2917]
  · decide
  · simp [certP2, certP97, certP2677, certP2917]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37545503330057 : Nat.Prime 37545503330057 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 1549, 3029817893]
  · decide
  · simp [certP2, certP1549, certP3029817893]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1179 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1179*q^2) := by
  apply repeatCertificate 1179 1 1179 482254 780 95499 3 [(2,4), (61,1), (5578717,1), (2987291729,1), (37545503330057,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP5578717, certP2987291729, certP37545503330057]
  · decide +kernel
private theorem certP533249 : Nat.Prime 533249 := by norm_num
private theorem certP95984821 : Nat.Prime 95984821 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 533249]
  · decide
  · simp [certP2, certP3, certP5, certP533249]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15667 : Nat.Prime 15667 := by norm_num
private theorem certP56909 : Nat.Prime 56909 := by norm_num
private theorem certP5349559819 : Nat.Prime 5349559819 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 15667, 56909]
  · decide
  · simp [certP2, certP3, certP15667, certP56909]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21398239277 : Nat.Prime 21398239277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5349559819]
  · decide
  · simp [certP2, certP5349559819]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14741 : Nat.Prime 14741 := by norm_num
private theorem certP19458121 : Nat.Prime 19458121 := by
  apply prime_of_lucas_residues _ 26 [2, 2, 2, 3, 5, 11, 14741]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP14741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2039833740673 : Nat.Prime 2039833740673 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 13, 19458121]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP19458121]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1180 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1180*q^2) := by
  apply repeatCertificate 1180 2 590 241127 464 151040 9 [(95984821,1), (21398239277,1), (2039833740673,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP95984821, certP21398239277, certP2039833740673]
  · decide +kernel
private theorem certP4657 : Nat.Prime 4657 := by norm_num
private theorem certP293 : Nat.Prime 293 := by norm_num
private theorem certP144751 : Nat.Prime 144751 := by norm_num
private theorem certP6761 : Nat.Prime 6761 := by norm_num
private theorem certP72997 : Nat.Prime 72997 := by norm_num
private theorem certP172218241597151 : Nat.Prime 172218241597151 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 5, 7, 997, 6761, 72997]
  · decide
  · simp [certP2, certP5, certP7, certP997, certP6761, certP72997]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP204939707500609691 : Nat.Prime 204939707500609691 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 7, 17, 172218241597151]
  · decide
  · simp [certP2, certP5, certP7, certP17, certP172218241597151]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP237321820803366027055529 : Nat.Prime 237321820803366027055529 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 144751, 204939707500609691]
  · decide
  · simp [certP2, certP144751, certP204939707500609691]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2781411739815449837090799881 : Nat.Prime 2781411739815449837090799881 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 293, 237321820803366027055529]
  · decide
  · simp [certP2, certP5, certP293, certP237321820803366027055529]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1181 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1181*q^2) := by
  apply repeatCertificate 1181 1 1181 482254 1180 1181 1 [(2,4), (13,1), (61,1), (4657,1), (2781411739815449837090799881,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP61, certP4657, certP2781411739815449837090799881]
  · decide +kernel
private theorem certP677 : Nat.Prime 677 := by norm_num
private theorem certP55381 : Nat.Prime 55381 := by norm_num
private theorem certP37379 : Nat.Prime 37379 := by norm_num
private theorem certP11662249 : Nat.Prime 11662249 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 13, 37379]
  · decide
  · simp [certP2, certP3, certP13, certP37379]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP46648997 : Nat.Prime 46648997 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11662249]
  · decide
  · simp [certP2, certP11662249]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP395407 : Nat.Prime 395407 := by norm_num
private theorem certP71173261 : Nat.Prime 71173261 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 395407]
  · decide
  · simp [certP2, certP3, certP5, certP395407]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP128621 : Nat.Prime 128621 := by norm_num
private theorem certP429079657 : Nat.Prime 429079657 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 139, 128621]
  · decide
  · simp [certP2, certP3, certP139, certP128621]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1182 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1182*q^2) := by
  apply repeatCertificate 1182 2 591 241127 392 591 1 [(2,4), (677,1), (55381,1), (46648997,1), (71173261,1), (429079657,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP677, certP55381, certP46648997, certP71173261, certP429079657]
  · decide +kernel
private theorem certP554017 : Nat.Prime 554017 := by norm_num
private theorem certP892841 : Nat.Prime 892841 := by norm_num
private theorem certP5849 : Nat.Prime 5849 := by norm_num
private theorem certP87587 : Nat.Prime 87587 := by norm_num
private theorem certP5122963631 : Nat.Prime 5122963631 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 5849, 87587]
  · decide
  · simp [certP2, certP5, certP5849, certP87587]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP428279759551601 : Nat.Prime 428279759551601 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 5, 11, 19, 5122963631]
  · decide
  · simp [certP2, certP5, certP11, certP19, certP5122963631]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1183 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1183*q^2) := by
  apply repeatCertificate 1183 1 1183 482254 936 33787663 3 [(2,4), (29,2), (554017,1), (892841,1), (428279759551601,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP554017, certP892841, certP428279759551601]
  · decide +kernel
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP2213 : Nat.Prime 2213 := by norm_num
private theorem certP14057 : Nat.Prime 14057 := by norm_num
private theorem certP104579 : Nat.Prime 104579 := by norm_num
private theorem certP378746652929 : Nat.Prime 378746652929 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 7, 43, 47, 104579]
  · decide
  · simp [certP2, certP7, certP43, certP47, certP104579]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1184 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1184*q^2) := by
  apply repeatCertificate 1184 2 592 241127 576 620756992 6 [(5,2), (29,1), (269,1), (653,1), (2213,1), (14057,1), (378746652929,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP29, certP269, certP653, certP2213, certP14057, certP378746652929]
  · decide +kernel
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP439 : Nat.Prime 439 := by norm_num
private theorem certP9819553 : Nat.Prime 9819553 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 3, 233, 439]
  · decide
  · simp [certP2, certP3, certP233, certP439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2503 : Nat.Prime 2503 := by norm_num
private theorem certP269897 : Nat.Prime 269897 := by norm_num
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP1931 : Nat.Prime 1931 := by norm_num
private theorem certP2883465751 : Nat.Prime 2883465751 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 5, 5, 5, 11, 181, 1931]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP181, certP1931]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3232803791583425639 : Nat.Prime 3232803791583425639 := by
  apply prime_of_lucas_residues _ 13 [2, 31, 67, 269897, 2883465751]
  · decide
  · simp [certP2, certP31, certP67, certP269897, certP2883465751]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2330411872415994539832097 : Nat.Prime 2330411872415994539832097 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 3, 3, 2503, 3232803791583425639]
  · decide
  · simp [certP2, certP3, certP2503, certP3232803791583425639]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1185 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1185*q^2) := by
  apply repeatCertificate 1185 1 1185 482254 624 95985 5 [(2,4), (9819553,1), (2330411872415994539832097,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP9819553, certP2330411872415994539832097]
  · decide +kernel
private theorem certP224951 : Nat.Prime 224951 := by norm_num
private theorem certP136556504551 : Nat.Prime 136556504551 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 3, 5, 5, 19, 71, 224951]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP71, certP224951]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4057 : Nat.Prime 4057 := by norm_num
private theorem certP251 : Nat.Prime 251 := by norm_num
private theorem certP3401051 : Nat.Prime 3401051 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 5, 251, 271]
  · decide
  · simp [certP2, certP5, certP251, certP271]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP122437837 : Nat.Prime 122437837 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3401051]
  · decide
  · simp [certP2, certP3, certP3401051]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP202665964321273 : Nat.Prime 202665964321273 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 17, 4057, 122437837]
  · decide
  · simp [certP2, certP3, certP17, certP4057, certP122437837]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5313668290400778249717777217 : Nat.Prime 5313668290400778249717777217 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 3, 136556504551, 202665964321273]
  · decide
  · simp [certP2, certP3, certP136556504551, certP202665964321273]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1186 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1186*q^2) := by
  apply repeatCertificate 1186 2 593 241127 592 593 1 [(2,4), (17,1), (1153,1), (5313668290400778249717777217,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP1153, certP5313668290400778249717777217]
  · decide +kernel
private theorem certP23813 : Nat.Prime 23813 := by norm_num
private theorem certP166013 : Nat.Prime 166013 := by norm_num
private theorem certP211500563 : Nat.Prime 211500563 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 7, 13, 166013]
  · decide
  · simp [certP2, certP7, certP13, certP166013]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5076013513 : Nat.Prime 5076013513 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 211500563]
  · decide
  · simp [certP2, certP3, certP211500563]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28703 : Nat.Prime 28703 := by norm_num
private theorem certP859 : Nat.Prime 859 := by norm_num
private theorem certP420349 : Nat.Prime 420349 := by norm_num
private theorem certP74822123 : Nat.Prime 74822123 := by
  apply prime_of_lucas_residues _ 2 [2, 89, 420349]
  · decide
  · simp [certP2, certP89, certP420349]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP514177629257 : Nat.Prime 514177629257 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 859, 74822123]
  · decide
  · simp [certP2, certP859, certP74822123]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP767438905613310893 : Nat.Prime 767438905613310893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 28703, 514177629257]
  · decide
  · simp [certP2, certP13, certP28703, certP514177629257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1187 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1187*q^2) := by
  apply repeatCertificate 1187 1 1187 482254 1186 1187 1 [(2,4), (113,1), (23813,1), (5076013513,1), (767438905613310893,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP23813, certP5076013513, certP767438905613310893]
  · decide +kernel
private theorem certP20739101 : Nat.Prime 20739101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 23, 71, 127]
  · decide
  · simp [certP2, certP5, certP23, certP71, certP127]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP617237 : Nat.Prime 617237 := by norm_num
private theorem certP333307981 : Nat.Prime 333307981 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 5, 617237]
  · decide
  · simp [certP2, certP3, certP5, certP617237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1217 : Nat.Prime 1217 := by norm_num
private theorem certP1451 : Nat.Prime 1451 := by norm_num
private theorem certP3983795953 : Nat.Prime 3983795953 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 47, 1217, 1451]
  · decide
  · simp [certP2, certP3, certP47, certP1217, certP1451]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1188 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1188*q^2) := by
  apply repeatCertificate 1188 2 594 241127 360 997691904 9 [(17,1), (20739101,1), (333307981,1), (3983795953,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP20739101, certP333307981, certP3983795953]
  · decide +kernel
private theorem certP2633 : Nat.Prime 2633 := by norm_num
private theorem certP39343 : Nat.Prime 39343 := by norm_num
private theorem certP179 : Nat.Prime 179 := by norm_num
private theorem certP13879 : Nat.Prime 13879 := by norm_num
private theorem certP941 : Nat.Prime 941 := by norm_num
private theorem certP2009977 : Nat.Prime 2009977 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 89, 941]
  · decide
  · simp [certP2, certP3, certP89, certP941]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP948480006623 : Nat.Prime 948480006623 := by
  apply prime_of_lucas_residues _ 5 [2, 17, 13879, 2009977]
  · decide
  · simp [certP2, certP17, certP13879, certP2009977]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1174216530501982005747001 : Nat.Prime 1174216530501982005747001 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 5, 5, 5, 47, 179, 181, 271, 948480006623]
  · decide
  · simp [certP2, certP3, certP5, certP47, certP179, certP181, certP271, certP948480006623]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3326198469086842419751506744697 : Nat.Prime 3326198469086842419751506744697 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 39343, 1174216530501982005747001]
  · decide
  · simp [certP2, certP3, certP39343, certP1174216530501982005747001]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1189 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1189*q^2) := by
  apply repeatCertificate 1189 1 1189 482254 1120 1189 1 [(2,4), (2633,1), (3326198469086842419751506744697,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2633, certP3326198469086842419751506744697]
  · decide +kernel
private theorem certP11113 : Nat.Prime 11113 := by norm_num
private theorem certP19847819 : Nat.Prime 19847819 := by
  apply prime_of_lucas_residues _ 2 [2, 19, 47, 11113]
  · decide
  · simp [certP2, certP19, certP47, certP11113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10301 : Nat.Prime 10301 := by norm_num
private theorem certP467 : Nat.Prime 467 := by norm_num
private theorem certP2003 : Nat.Prime 2003 := by norm_num
private theorem certP26191229 : Nat.Prime 26191229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 467, 2003]
  · decide
  · simp [certP2, certP7, certP467, certP2003]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP52382459 : Nat.Prime 52382459 := by
  apply prime_of_lucas_residues _ 2 [2, 26191229]
  · decide
  · simp [certP2, certP26191229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP701469223206701 : Nat.Prime 701469223206701 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 13, 10301, 52382459]
  · decide
  · simp [certP2, certP5, certP13, certP10301, certP52382459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP585335386039046085918472999 : Nat.Prime 585335386039046085918472999 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 7, 11, 13, 19847819, 701469223206701]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP13, certP19847819, certP701469223206701]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53101626221462260914523870469281 : Nat.Prime 53101626221462260914523870469281 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 7, 585335386039046085918472999]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP585335386039046085918472999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1190 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1190*q^2) := by
  apply repeatCertificate 1190 2 595 241127 384 595 1 [(2,4), (53101626221462260914523870469281,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53101626221462260914523870469281]
  · decide +kernel
private theorem certP6199 : Nat.Prime 6199 := by norm_num
private theorem certP1512557 : Nat.Prime 1512557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 61, 6199]
  · decide
  · simp [certP2, certP61, certP6199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11131 : Nat.Prime 11131 := by norm_num
private theorem certP3138943 : Nat.Prime 3138943 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 47, 11131]
  · decide
  · simp [certP2, certP3, certP47, certP11131]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP283 : Nat.Prime 283 := by norm_num
private theorem certP359 : Nat.Prime 359 := by norm_num
private theorem certP81359 : Nat.Prime 81359 := by norm_num
private theorem certP677798086487 : Nat.Prime 677798086487 := by
  apply prime_of_lucas_residues _ 5 [2, 41, 283, 359, 81359]
  · decide
  · simp [certP2, certP41, certP283, certP359, certP81359]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12872280917759617730068949 : Nat.Prime 12872280917759617730068949 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1512557, 3138943, 677798086487]
  · decide
  · simp [certP2, certP1512557, certP3138943, certP677798086487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP40271497231571345491700829980257 : Nat.Prime 40271497231571345491700829980257 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 3, 3, 3, 3, 17, 71, 12872280917759617730068949]
  · decide
  · simp [certP2, certP3, certP17, certP71, certP12872280917759617730068949]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1191 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1191*q^2) := by
  apply repeatCertificate 1191 1 1191 482254 792 96471 5 [(2,4), (40271497231571345491700829980257,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP40271497231571345491700829980257]
  · decide +kernel
private theorem certP5209 : Nat.Prime 5209 := by norm_num
private theorem certP10272149 : Nat.Prime 10272149 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 29, 5209]
  · decide
  · simp [certP2, certP17, certP29, certP5209]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP199 : Nat.Prime 199 := by norm_num
private theorem certP773 : Nat.Prime 773 := by norm_num
private theorem certP1051 : Nat.Prime 1051 := by norm_num
private theorem certP4967 : Nat.Prime 4967 := by norm_num
private theorem certP8940601 : Nat.Prime 8940601 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 5, 5, 4967]
  · decide
  · simp [certP2, certP3, certP5, certP4967]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP221049231243061877857 : Nat.Prime 221049231243061877857 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 3, 3, 3, 59, 199, 773, 1051, 8940601]
  · decide
  · simp [certP2, certP3, certP59, certP199, certP773, certP1051, certP8940601]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1192 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1192*q^2) := by
  apply repeatCertificate 1192 2 596 241127 592 2441216 7 [(181,1), (10272149,1), (221049231243061877857,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP181, certP10272149, certP221049231243061877857]
  · decide +kernel
private theorem certP281 : Nat.Prime 281 := by norm_num
private theorem certP31220801 : Nat.Prime 31220801 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 5, 5, 13, 19, 79]
  · decide
  · simp [certP2, certP5, certP13, certP19, certP79]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP367 : Nat.Prime 367 := by norm_num
private theorem certP883 : Nat.Prime 883 := by norm_num
private theorem certP14747 : Nat.Prime 14747 := by norm_num
private theorem certP36741223 : Nat.Prime 36741223 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 7, 37, 37, 71]
  · decide
  · simp [certP2, certP3, certP7, certP37, certP71]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16701516164012271227921 : Nat.Prime 16701516164012271227921 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 29, 41, 367, 883, 14747, 36741223]
  · decide
  · simp [certP2, certP5, certP29, certP41, certP367, certP883, certP14747, certP36741223]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1193 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1193*q^2) := by
  apply repeatCertificate 1193 1 1193 482254 1192 1193 1 [(2,4), (73,1), (281,1), (31220801,1), (16701516164012271227921,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP281, certP31220801, certP16701516164012271227921]
  · decide +kernel
private theorem certP224363 : Nat.Prime 224363 := by norm_num
private theorem certP4340077873 : Nat.Prime 4340077873 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 13, 31, 224363]
  · decide
  · simp [certP2, certP3, certP13, certP31, certP224363]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6203 : Nat.Prime 6203 := by norm_num
private theorem certP36191 : Nat.Prime 36191 := by norm_num
private theorem certP3591884369 : Nat.Prime 3591884369 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 6203, 36191]
  · decide
  · simp [certP2, certP6203, certP36191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1313552113743301 : Nat.Prime 1313552113743301 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 23, 53, 3591884369]
  · decide
  · simp [certP2, certP3, certP5, certP23, certP53, certP3591884369]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1194 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1194*q^2) := by
  apply repeatCertificate 1194 2 597 241127 396 48357 5 [(2,4), (5,1), (13,1), (17,1), (109,1), (4340077873,1), (1313552113743301,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP17, certP109, certP4340077873, certP1313552113743301]
  · decide +kernel
private theorem certP342343 : Nat.Prime 342343 := by norm_num
private theorem certP10270291 : Nat.Prime 10270291 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 342343]
  · decide
  · simp [certP2, certP3, certP5, certP342343]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP35494125697 : Nat.Prime 35494125697 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 10270291]
  · decide
  · simp [certP2, certP3, certP10270291]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1307 : Nat.Prime 1307 := by norm_num
private theorem certP344273 : Nat.Prime 344273 := by norm_num
private theorem certP83133698621117 : Nat.Prime 83133698621117 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 11, 13, 17, 19, 1307, 344273]
  · decide
  · simp [certP2, certP11, certP13, certP17, certP19, certP1307, certP344273]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1536975820107211097 : Nat.Prime 1536975820107211097 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2311, 83133698621117]
  · decide
  · simp [certP2, certP2311, certP83133698621117]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1195 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1195*q^2) := by
  apply repeatCertificate 1195 1 1195 482254 952 1195 1 [(2,4), (37,1), (2677,1), (35494125697,1), (1536975820107211097,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP2677, certP35494125697, certP1536975820107211097]
  · decide +kernel
private theorem certP148921 : Nat.Prime 148921 := by norm_num
private theorem certP156229 : Nat.Prime 156229 := by norm_num
private theorem certP179089 : Nat.Prime 179089 := by norm_num
private theorem certP106020689 : Nat.Prime 106020689 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 37, 179089]
  · decide
  · simp [certP2, certP37, certP179089]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP692771 : Nat.Prime 692771 := by norm_num
private theorem certP4156627 : Nat.Prime 4156627 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 692771]
  · decide
  · simp [certP2, certP3, certP692771]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP191204843 : Nat.Prime 191204843 := by
  apply prime_of_lucas_residues _ 2 [2, 23, 4156627]
  · decide
  · simp [certP2, certP23, certP4156627]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19885303673 : Nat.Prime 19885303673 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 191204843]
  · decide
  · simp [certP2, certP13, certP191204843]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1196 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1196*q^2) := by
  apply repeatCertificate 1196 2 598 241127 528 153088 9 [(109,1), (148921,1), (156229,1), (106020689,1), (19885303673,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP109, certP148921, certP156229, certP106020689, certP19885303673]
  · decide +kernel
private theorem certP641 : Nat.Prime 641 := by norm_num
private theorem certP682147 : Nat.Prime 682147 := by norm_num
private theorem certP4092883 : Nat.Prime 4092883 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 682147]
  · decide
  · simp [certP2, certP3, certP682147]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP609359 : Nat.Prime 609359 := by norm_num
private theorem certP211 : Nat.Prime 211 := by norm_num
private theorem certP9275561 : Nat.Prime 9275561 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 7, 157, 211]
  · decide
  · simp [certP2, certP5, certP7, certP157, certP211]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10548910032173206104553 : Nat.Prime 10548910032173206104553 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 19, 4092883, 609359, 9275561]
  · decide
  · simp [certP2, certP3, certP19, certP4092883, certP609359, certP9275561]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP486768904524600422488493633 : Nat.Prime 486768904524600422488493633 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 7, 103, 10548910032173206104553]
  · decide
  · simp [certP2, certP7, certP103, certP10548910032173206104553]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1197 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1197*q^2) := by
  apply repeatCertificate 1197 1 1197 482254 648 7853517 5 [(2,4), (641,1), (486768904524600422488493633,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP641, certP486768904524600422488493633]
  · decide +kernel
private theorem certP38153 : Nat.Prime 38153 := by norm_num
private theorem certP8887 : Nat.Prime 8887 := by norm_num
private theorem certP142618577 : Nat.Prime 142618577 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 17, 59, 8887]
  · decide
  · simp [certP2, certP17, certP59, certP8887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14980681 : Nat.Prime 14980681 := by
  apply prime_of_lucas_residues _ 46 [2, 2, 2, 3, 3, 3, 5, 11, 13, 97]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP13, certP97]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP89884087 : Nat.Prime 89884087 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 14980681]
  · decide
  · simp [certP2, certP3, certP14980681]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP167184401821 : Nat.Prime 167184401821 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 31, 89884087]
  · decide
  · simp [certP2, certP3, certP5, certP31, certP89884087]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP687184065443321857 : Nat.Prime 687184065443321857 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 223, 167184401821]
  · decide
  · simp [certP2, certP3, certP223, certP167184401821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1198 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1198*q^2) := by
  apply repeatCertificate 1198 2 599 241127 598 599 1 [(2,4), (29,1), (38153,1), (142618577,1), (687184065443321857,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP38153, certP142618577, certP687184065443321857]
  · decide +kernel
private theorem certP31237 : Nat.Prime 31237 := by norm_num
private theorem certP1471 : Nat.Prime 1471 := by norm_num
private theorem certP18005041 : Nat.Prime 18005041 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 3, 5, 17, 1471]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP1471]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP821 : Nat.Prime 821 := by norm_num
private theorem certP16011143 : Nat.Prime 16011143 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 7, 199, 821]
  · decide
  · simp [certP2, certP7, certP199, certP821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP192133717 : Nat.Prime 192133717 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 16011143]
  · decide
  · simp [certP2, certP3, certP16011143]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP62251324309 : Nat.Prime 62251324309 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 192133717]
  · decide
  · simp [certP2, certP3, certP192133717]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3119 : Nat.Prime 3119 := by norm_num
private theorem certP7321 : Nat.Prime 7321 := by norm_num
private theorem certP225236538937 : Nat.Prime 225236538937 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 137, 3119, 7321]
  · decide
  · simp [certP2, certP3, certP137, certP3119, certP7321]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1199 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1199*q^2) := by
  apply repeatCertificate 1199 1 1199 482254 1080 1199 1 [(2,4), (31237,1), (18005041,1), (62251324309,1), (225236538937,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP31237, certP18005041, certP62251324309, certP225236538937]
  · decide +kernel
private theorem certP300043 : Nat.Prime 300043 := by norm_num
private theorem certP205229413 : Nat.Prime 205229413 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 19, 300043]
  · decide
  · simp [certP2, certP3, certP19, certP300043]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12343 : Nat.Prime 12343 := by norm_num
private theorem certP46829 : Nat.Prime 46829 := by norm_num
private theorem certP56645014006001 : Nat.Prime 56645014006001 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 5, 5, 7, 7, 12343, 46829]
  · decide
  · simp [certP2, certP5, certP7, certP12343, certP46829]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1200 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1200*q^2) := by
  apply repeatCertificate 1200 2 600 241127 320 24576000000 7 [(37,1), (41,1), (205229413,1), (56645014006001,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP37, certP41, certP205229413, certP56645014006001]
  · decide +kernel
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP5506717 : Nat.Prime 5506717 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 31, 113, 131]
  · decide
  · simp [certP2, certP3, certP31, certP113, certP131]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP76607 : Nat.Prime 76607 := by norm_num
private theorem certP302138009 : Nat.Prime 302138009 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 17, 29, 76607]
  · decide
  · simp [certP2, certP17, certP29, certP76607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1231 : Nat.Prime 1231 := by norm_num
private theorem certP11743741 : Nat.Prime 11743741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 53, 1231]
  · decide
  · simp [certP2, certP3, certP5, certP53, certP1231]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP867110860477 : Nat.Prime 867110860477 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 7, 293, 11743741]
  · decide
  · simp [certP2, certP3, certP7, certP293, certP11743741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8671108604771 : Nat.Prime 8671108604771 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 867110860477]
  · decide
  · simp [certP2, certP5, certP867110860477]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10986365935300795637560867892519761 : Nat.Prime 10986365935300795637560867892519761 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 5, 19, 167, 5506717, 302138009, 8671108604771]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP167, certP5506717, certP302138009, certP8671108604771]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1201 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1201*q^2) := by
  apply repeatCertificate 1201 1 1201 482254 1200 1201 1 [(2,4), (10986365935300795637560867892519761,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP10986365935300795637560867892519761]
  · decide +kernel
private theorem certP1741 : Nat.Prime 1741 := by norm_num
private theorem certP194717 : Nat.Prime 194717 := by norm_num
private theorem certP19937 : Nat.Prime 19937 := by norm_num
private theorem certP1543 : Nat.Prime 1543 := by norm_num
private theorem certP2454656863 : Nat.Prime 2454656863 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 7, 7, 7, 773, 1543]
  · decide
  · simp [certP2, certP3, certP7, certP773, certP1543]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3915079510210481 : Nat.Prime 3915079510210481 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 5, 19937, 2454656863]
  · decide
  · simp [certP2, certP5, certP19937, certP2454656863]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP521435455300923492551869 : Nat.Prime 521435455300923492551869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 19, 194717, 3915079510210481]
  · decide
  · simp [certP2, certP3, certP19, certP194717, certP3915079510210481]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2073458887618625416416924173837 : Nat.Prime 2073458887618625416416924173837 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 571, 1741, 521435455300923492551869]
  · decide
  · simp [certP2, certP571, certP1741, certP521435455300923492551869]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1202 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1202*q^2) := by
  apply repeatCertificate 1202 2 601 241127 600 601 1 [(2,4), (53,1), (2073458887618625416416924173837,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP2073458887618625416416924173837]
  · decide +kernel
private theorem certP449 : Nat.Prime 449 := by norm_num
private theorem certP16083181 : Nat.Prime 16083181 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 199, 449]
  · decide
  · simp [certP2, certP3, certP5, certP199, certP449]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP619 : Nat.Prime 619 := by norm_num
private theorem certP4080449 : Nat.Prime 4080449 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 103, 619]
  · decide
  · simp [certP2, certP103, certP619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21467 : Nat.Prime 21467 := by norm_num
private theorem certP23699569 : Nat.Prime 23699569 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 3, 23, 21467]
  · decide
  · simp [certP2, certP3, certP23, certP21467]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24660518708813666849 : Nat.Prime 24660518708813666849 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 13, 613, 4080449, 23699569]
  · decide
  · simp [certP2, certP13, certP613, certP4080449, certP23699569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP493210374176273336981 : Nat.Prime 493210374176273336981 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 24660518708813666849]
  · decide
  · simp [certP2, certP5, certP24660518708813666849]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1203 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1203*q^2) := by
  apply repeatCertificate 1203 1 1203 482254 800 1203 1 [(2,4), (41,1), (53,1), (197,1), (16083181,1), (493210374176273336981,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP53, certP197, certP16083181, certP493210374176273336981]
  · decide +kernel
private theorem certP55249 : Nat.Prime 55249 := by norm_num
private theorem certP1117 : Nat.Prime 1117 := by norm_num
private theorem certP1662961 : Nat.Prime 1662961 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 5, 13, 13, 41]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP41]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4168291568629 : Nat.Prime 4168291568629 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 11, 17, 1117, 1662961]
  · decide
  · simp [certP2, certP3, certP11, certP17, certP1117, certP1662961]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP105373295586849017624761 : Nat.Prime 105373295586849017624761 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 3, 5, 31, 41, 55249, 4168291568629]
  · decide
  · simp [certP2, certP3, certP5, certP31, certP41, certP55249, certP4168291568629]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1204 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1204*q^2) := by
  apply repeatCertificate 1204 2 602 241127 504 370022912 9 [(5,2), (13,1), (61,1), (105373295586849017624761,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP13, certP61, certP105373295586849017624761]
  · decide +kernel
private theorem certP1877 : Nat.Prime 1877 := by norm_num
private theorem certP9337 : Nat.Prime 9337 := by norm_num
private theorem certP102859 : Nat.Prime 102859 := by norm_num
private theorem certP811 : Nat.Prime 811 := by norm_num
private theorem certP10271 : Nat.Prime 10271 := by norm_num
private theorem certP99957373 : Nat.Prime 99957373 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 811, 10271]
  · decide
  · simp [certP2, certP3, certP811, certP10271]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP413823524221 : Nat.Prime 413823524221 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 3, 3, 5, 23, 99957373]
  · decide
  · simp [certP2, certP3, certP5, certP23, certP99957373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2482941145327 : Nat.Prime 2482941145327 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 413823524221]
  · decide
  · simp [certP2, certP3, certP413823524221]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP566110581134557 : Nat.Prime 566110581134557 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 19, 2482941145327]
  · decide
  · simp [certP2, certP3, certP19, certP2482941145327]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1397509638358065563113 : Nat.Prime 1397509638358065563113 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 102859, 566110581134557]
  · decide
  · simp [certP2, certP3, certP102859, certP566110581134557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1205 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1205*q^2) := by
  apply repeatCertificate 1205 1 1205 482254 960 3765625 6 [(2,4), (73,1), (1877,1), (9337,1), (1397509638358065563113,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP1877, certP9337, certP1397509638358065563113]
  · decide +kernel
private theorem certP461 : Nat.Prime 461 := by norm_num
private theorem certP9013 : Nat.Prime 9013 := by norm_num
private theorem certP126641 : Nat.Prime 126641 := by norm_num
private theorem certP124303 : Nat.Prime 124303 := by norm_num
private theorem certP5226107 : Nat.Prime 5226107 := by
  apply prime_of_lucas_residues _ 2 [2, 17, 23, 41, 163]
  · decide
  · simp [certP2, certP17, certP23, certP41, certP163]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP194886233526301 : Nat.Prime 194886233526301 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 124303, 5226107]
  · decide
  · simp [certP2, certP3, certP5, certP124303, certP5226107]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1206 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1206*q^2) := by
  apply repeatCertificate 1206 2 603 241127 396 3956283 5 [(2,4), (5,1), (17,1), (461,1), (9013,1), (126641,1), (194886233526301,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP17, certP461, certP9013, certP126641, certP194886233526301]
  · decide +kernel
private theorem certP11353 : Nat.Prime 11353 := by norm_num
private theorem certP4019 : Nat.Prime 4019 := by norm_num
private theorem certP1237853 : Nat.Prime 1237853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 11, 4019]
  · decide
  · simp [certP2, certP7, certP11, certP4019]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29708473 : Nat.Prime 29708473 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 1237853]
  · decide
  · simp [certP2, certP3, certP1237853]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP158209 : Nat.Prime 158209 := by norm_num
private theorem certP3257 : Nat.Prime 3257 := by norm_num
private theorem certP1201 : Nat.Prime 1201 := by norm_num
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP11579 : Nat.Prime 11579 := by norm_num
private theorem certP3496859 : Nat.Prime 3496859 := by
  apply prime_of_lucas_residues _ 6 [2, 151, 11579]
  · decide
  · simp [certP2, certP151, certP11579]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP159589651043 : Nat.Prime 159589651043 := by
  apply prime_of_lucas_residues _ 2 [2, 19, 1201, 3496859]
  · decide
  · simp [certP2, certP19, certP1201, certP3496859]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5197834934470511 : Nat.Prime 5197834934470511 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 3257, 159589651043]
  · decide
  · simp [certP2, certP5, certP3257, certP159589651043]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26315016548724642393569 : Nat.Prime 26315016548724642393569 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 158209, 5197834934470511]
  · decide
  · simp [certP2, certP158209, certP5197834934470511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1207 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1207*q^2) := by
  apply repeatCertificate 1207 1 1207 482254 1120 1207 1 [(2,4), (11353,1), (29708473,1), (26315016548724642393569,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP11353, certP29708473, certP26315016548724642393569]
  · decide +kernel
private theorem certP7309 : Nat.Prime 7309 := by norm_num
private theorem certP1019 : Nat.Prime 1019 := by norm_num
private theorem certP1222801 : Nat.Prime 1222801 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 5, 5, 1019]
  · decide
  · simp [certP2, certP3, certP5, certP1019]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP685417 : Nat.Prime 685417 := by norm_num
private theorem certP1531 : Nat.Prime 1531 := by norm_num
private theorem certP64531651 : Nat.Prime 64531651 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 5, 281, 1531]
  · decide
  · simp [certP2, certP3, certP5, certP281, certP1531]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12128165051696651401 : Nat.Prime 12128165051696651401 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 5, 457, 685417, 64531651]
  · decide
  · simp [certP2, certP3, certP5, certP457, certP685417, certP64531651]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1208 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1208*q^2) := by
  apply repeatCertificate 1208 2 604 241127 600 9895936 8 [(7309,1), (1222801,1), (12128165051696651401,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP7309, certP1222801, certP12128165051696651401]
  · decide +kernel
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP937 : Nat.Prime 937 := by norm_num
private theorem certP14897 : Nat.Prime 14897 := by norm_num
private theorem certP29927000417 : Nat.Prime 29927000417 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 67, 937, 14897]
  · decide
  · simp [certP2, certP67, certP937, certP14897]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20849 : Nat.Prime 20849 := by norm_num
private theorem certP10259 : Nat.Prime 10259 := by norm_num
private theorem certP97103 : Nat.Prime 97103 := by norm_num
private theorem certP864683959637 : Nat.Prime 864683959637 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 31, 10259, 97103]
  · decide
  · simp [certP2, certP7, certP31, certP10259, certP97103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1189834527715139659 : Nat.Prime 1189834527715139659 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 11, 20849, 864683959637]
  · decide
  · simp [certP2, certP3, certP11, certP20849, certP864683959637]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4759338110860558637 : Nat.Prime 4759338110860558637 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1189834527715139659]
  · decide
  · simp [certP2, certP1189834527715139659]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1209 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1209*q^2) := by
  apply repeatCertificate 1209 1 1209 482254 720 97929 5 [(2,4), (229,1), (29927000417,1), (4759338110860558637,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP229, certP29927000417, certP4759338110860558637]
  · decide +kernel
private theorem certP9497 : Nat.Prime 9497 := by norm_num
private theorem certP25121 : Nat.Prime 25121 := by norm_num
private theorem certP1025197 : Nat.Prime 1025197 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 37, 2309]
  · decide
  · simp [certP2, certP3, certP37, certP2309]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5103430667 : Nat.Prime 5103430667 := by
  apply prime_of_lucas_residues _ 2 [2, 19, 131, 1025197]
  · decide
  · simp [certP2, certP19, certP131, certP1025197]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4817638549649 : Nat.Prime 4817638549649 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 59, 5103430667]
  · decide
  · simp [certP2, certP59, certP5103430667]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31708261277501922599 : Nat.Prime 31708261277501922599 := by
  apply prime_of_lucas_residues _ 13 [2, 131, 25121, 4817638549649]
  · decide
  · simp [certP2, certP131, certP25121, certP4817638549649]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP760998270660046142377 : Nat.Prime 760998270660046142377 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 31708261277501922599]
  · decide
  · simp [certP2, certP3, certP31708261277501922599]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1210 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1210*q^2) := by
  apply repeatCertificate 1210 2 605 241127 440 5536128125 5 [(2,4), (9497,1), (760998270660046142377,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP9497, certP760998270660046142377]
  · decide +kernel
private theorem certP733 : Nat.Prime 733 := by norm_num
private theorem certP355643 : Nat.Prime 355643 := by norm_num
private theorem certP218364803 : Nat.Prime 218364803 := by
  apply prime_of_lucas_residues _ 2 [2, 307, 355643]
  · decide
  · simp [certP2, certP307, certP355643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP226697 : Nat.Prime 226697 := by norm_num
private theorem certP29759 : Nat.Prime 29759 := by norm_num
private theorem certP603333967 : Nat.Prime 603333967 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 31, 109, 29759]
  · decide
  · simp [certP2, certP3, certP31, certP109, certP29759]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2070832493682570059374155193 : Nat.Prime 2070832493682570059374155193 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 3, 107, 218364803, 226697, 603333967]
  · decide
  · simp [certP2, certP3, certP107, certP218364803, certP226697, certP603333967]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1211 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1211*q^2) := by
  apply repeatCertificate 1211 1 1211 482254 1032 1211 1 [(2,4), (17,1), (269,1), (733,1), (2070832493682570059374155193,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP269, certP733, certP2070832493682570059374155193]
  · decide +kernel
private theorem certP3975281 : Nat.Prime 3975281 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 5, 17, 37, 79]
  · decide
  · simp [certP2, certP5, certP17, certP37, certP79]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP20521 : Nat.Prime 20521 := by norm_num
private theorem certP15842213 : Nat.Prime 15842213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 193, 20521]
  · decide
  · simp [certP2, certP193, certP20521]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP953851 : Nat.Prime 953851 := by norm_num
private theorem certP9538511 : Nat.Prime 9538511 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 953851]
  · decide
  · simp [certP2, certP5, certP953851]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2909 : Nat.Prime 2909 := by norm_num
private theorem certP72701729 : Nat.Prime 72701729 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 11, 71, 2909]
  · decide
  · simp [certP2, certP11, certP71, certP2909]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP58251164309983597 : Nat.Prime 58251164309983597 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 9538511, 72701729]
  · decide
  · simp [certP2, certP3, certP7, certP9538511, certP72701729]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1212 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1212*q^2) := by
  apply repeatCertificate 1212 2 606 241127 400 155136 9 [(3975281,1), (15842213,1), (58251164309983597,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP3975281, certP15842213, certP58251164309983597]
  · decide +kernel
private theorem certP225569 : Nat.Prime 225569 := by norm_num
private theorem certP373 : Nat.Prime 373 := by norm_num
private theorem certP1528367501 : Nat.Prime 1528367501 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 5, 5, 11, 149, 373]
  · decide
  · simp [certP2, certP5, certP11, certP149, certP373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30259 : Nat.Prime 30259 := by norm_num
private theorem certP17377 : Nat.Prime 17377 := by norm_num
private theorem certP8431 : Nat.Prime 8431 := by norm_num
private theorem certP5615047 : Nat.Prime 5615047 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 37, 8431]
  · decide
  · simp [certP2, certP3, certP37, certP8431]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7025232363769 : Nat.Prime 7025232363769 := by
  apply prime_of_lucas_residues _ 34 [2, 2, 2, 3, 3, 17377, 5615047]
  · decide
  · simp [certP2, certP3, certP17377, certP5615047]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33161934950864642677 : Nat.Prime 33161934950864642677 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 30259, 7025232363769]
  · decide
  · simp [certP2, certP3, certP13, certP30259, certP7025232363769]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1213 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1213*q^2) := by
  apply repeatCertificate 1213 1 1213 482254 1212 1213 1 [(2,4), (225569,1), (1528367501,1), (33161934950864642677,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP225569, certP1528367501, certP33161934950864642677]
  · decide +kernel
private theorem certP227 : Nat.Prime 227 := by norm_num
private theorem certP8831 : Nat.Prime 8831 := by norm_num
private theorem certP509 : Nat.Prime 509 := by norm_num
private theorem certP3793 : Nat.Prime 3793 := by norm_num
private theorem certP235951 : Nat.Prime 235951 := by norm_num
private theorem certP3644285846297 : Nat.Prime 3644285846297 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 509, 3793, 235951]
  · decide
  · simp [certP2, certP509, certP3793, certP235951]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP579288389555678527 : Nat.Prime 579288389555678527 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 8831, 3644285846297]
  · decide
  · simp [certP2, certP3, certP8831, certP3644285846297]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP108361686150285225260621 : Nat.Prime 108361686150285225260621 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 47, 199, 579288389555678527]
  · decide
  · simp [certP2, certP5, certP47, certP199, certP579288389555678527]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP351851261823465328703038471969 : Nat.Prime 351851261823465328703038471969 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 149, 227, 108361686150285225260621]
  · decide
  · simp [certP2, certP3, certP149, certP227, certP108361686150285225260621]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1214 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1214*q^2) := by
  apply repeatCertificate 1214 2 607 241127 606 607 1 [(2,4), (5,2), (13,1), (351851261823465328703038471969,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP351851261823465328703038471969]
  · decide +kernel
private theorem certP4877069 : Nat.Prime 4877069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 7, 149, 167]
  · decide
  · simp [certP2, certP7, certP149, certP167]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11731 : Nat.Prime 11731 := by norm_num
private theorem certP90000233 : Nat.Prime 90000233 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 137, 11731]
  · decide
  · simp [certP2, certP7, certP137, certP11731]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP383 : Nat.Prime 383 := by norm_num
private theorem certP87281 : Nat.Prime 87281 := by norm_num
private theorem certP6552010109 : Nat.Prime 6552010109 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 7, 383, 87281]
  · decide
  · simp [certP2, certP7, certP383, certP87281]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1215 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1215*q^2) := by
  apply repeatCertificate 1215 1 1215 482254 648 52301766015 5 [(2,4), (17,1), (4877069,1), (90000233,1), (6552010109,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP4877069, certP90000233, certP6552010109]
  · decide +kernel
private theorem certP349 : Nat.Prime 349 := by norm_num
private theorem certP977 : Nat.Prime 977 := by norm_num
private theorem certP2113 : Nat.Prime 2113 := by norm_num
private theorem certP25439 : Nat.Prime 25439 := by norm_num
private theorem certP663499999 : Nat.Prime 663499999 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 3, 3, 7, 23, 25439]
  · decide
  · simp [certP2, certP3, certP7, certP23, certP25439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5732639991361 : Nat.Prime 5732639991361 := by
  apply prime_of_lucas_residues _ 22 [2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 663499999]
  · decide
  · simp [certP2, certP3, certP5, certP663499999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14535681962094951601 : Nat.Prime 14535681962094951601 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 2, 3, 5, 5, 2113, 5732639991361]
  · decide
  · simp [certP2, certP3, certP5, certP2113, certP5732639991361]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1216 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1216*q^2) := by
  apply repeatCertificate 1216 2 608 241127 576 40802189312 7 [(5,1), (349,1), (977,1), (14535681962094951601,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP349, certP977, certP14535681962094951601]
  · decide +kernel
theorem range1153_1216 (s : ℕ) (lo : 1153 ≤ s) (hi : s ≤ 1216) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row1153
  · exact row1154
  · exact row1155
  · exact row1156
  · exact row1157
  · exact row1158
  · exact row1159
  · exact row1160
  · exact row1161
  · exact row1162
  · exact row1163
  · exact row1164
  · exact row1165
  · exact row1166
  · exact row1167
  · exact row1168
  · exact row1169
  · exact row1170
  · exact row1171
  · exact row1172
  · exact row1173
  · exact row1174
  · exact row1175
  · exact row1176
  · exact row1177
  · exact row1178
  · exact row1179
  · exact row1180
  · exact row1181
  · exact row1182
  · exact row1183
  · exact row1184
  · exact row1185
  · exact row1186
  · exact row1187
  · exact row1188
  · exact row1189
  · exact row1190
  · exact row1191
  · exact row1192
  · exact row1193
  · exact row1194
  · exact row1195
  · exact row1196
  · exact row1197
  · exact row1198
  · exact row1199
  · exact row1200
  · exact row1201
  · exact row1202
  · exact row1203
  · exact row1204
  · exact row1205
  · exact row1206
  · exact row1207
  · exact row1208
  · exact row1209
  · exact row1210
  · exact row1211
  · exact row1212
  · exact row1213
  · exact row1214
  · exact row1215
  · exact row1216
end TotientCounterexample.RepeatedRange_1153_1216
#print axioms TotientCounterexample.RepeatedRange_1153_1216.range1153_1216
