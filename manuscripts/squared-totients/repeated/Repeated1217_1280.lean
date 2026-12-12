import Repeated
namespace TotientCounterexample.RepeatedRange_1217_1280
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
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP6967657 : Nat.Prime 6967657 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 29, 47, 71]
  · decide
  · simp [certP2, certP3, certP29, certP47, certP71]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP479201 : Nat.Prime 479201 := by norm_num
private theorem certP2390254589 : Nat.Prime 2390254589 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 29, 43, 479201]
  · decide
  · simp [certP2, certP29, certP43, certP479201]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP172098330409 : Nat.Prime 172098330409 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 2390254589]
  · decide
  · simp [certP2, certP3, certP2390254589]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14112063093539 : Nat.Prime 14112063093539 := by
  apply prime_of_lucas_residues _ 2 [2, 41, 172098330409]
  · decide
  · simp [certP2, certP41, certP172098330409]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10632854595966409308451 : Nat.Prime 10632854595966409308451 := by
  apply prime_of_lucas_residues _ 21 [2, 3, 5, 5, 13, 67, 73, 79, 14112063093539]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP67, certP73, certP79, certP14112063093539]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP891107415411966173655046257224597 : Nat.Prime 891107415411966173655046257224597 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 31, 97, 6967657, 10632854595966409308451]
  · decide
  · simp [certP2, certP31, certP97, certP6967657, certP10632854595966409308451]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1217 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1217*q^2) := by
  apply repeatCertificate 1217 1 1217 482254 1216 1217 1 [(2,4), (13,1), (891107415411966173655046257224597,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP891107415411966173655046257224597]
  · decide +kernel
private theorem certP769 : Nat.Prime 769 := by norm_num
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP817013 : Nat.Prime 817013 := by norm_num
private theorem certP1634027 : Nat.Prime 1634027 := by
  apply prime_of_lucas_residues _ 2 [2, 817013]
  · decide
  · simp [certP2, certP817013]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2120967047 : Nat.Prime 2120967047 := by
  apply prime_of_lucas_residues _ 5 [2, 11, 59, 1634027]
  · decide
  · simp [certP2, certP11, certP59, certP1634027]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16967736377 : Nat.Prime 16967736377 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2120967047]
  · decide
  · simp [certP2, certP2120967047]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP13259 : Nat.Prime 13259 := by norm_num
private theorem certP399107 : Nat.Prime 399107 := by norm_num
private theorem certP2434209467981 : Nat.Prime 2434209467981 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 23, 13259, 399107]
  · decide
  · simp [certP2, certP5, certP23, certP13259, certP399107]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19473675743849 : Nat.Prime 19473675743849 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2434209467981]
  · decide
  · simp [certP2, certP2434209467981]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1218 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1218*q^2) := by
  apply repeatCertificate 1218 2 609 241127 336 118438929 5 [(2,4), (769,1), (16967736377,1), (19473675743849,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP769, certP16967736377, certP19473675743849]
  · decide +kernel
private theorem certP733 : Nat.Prime 733 := by norm_num
private theorem certP21019 : Nat.Prime 21019 := by norm_num
private theorem certP210127 : Nat.Prime 210127 := by norm_num
private theorem certP77697872393497 : Nat.Prime 77697872393497 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 733, 21019, 210127]
  · decide
  · simp [certP2, certP3, certP733, certP21019, certP210127]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP977 : Nat.Prime 977 := by norm_num
private theorem certP8867 : Nat.Prime 8867 := by norm_num
private theorem certP296041 : Nat.Prime 296041 := by norm_num
private theorem certP72727 : Nat.Prime 72727 := by norm_num
private theorem certP24620265908079020917 : Nat.Prime 24620265908079020917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 977, 8867, 296041, 72727]
  · decide
  · simp [certP2, certP3, certP11, certP977, certP8867, certP296041, certP72727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1219 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1219*q^2) := by
  apply repeatCertificate 1219 1 1219 482254 1144 1219 1 [(2,4), (5,1), (77697872393497,1), (24620265908079020917,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP77697872393497, certP24620265908079020917]
  · decide +kernel
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP52817 : Nat.Prime 52817 := by norm_num
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP22871 : Nat.Prime 22871 := by norm_num
private theorem certP99901 : Nat.Prime 99901 := by norm_num
private theorem certP210204890933 : Nat.Prime 210204890933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 22871, 99901]
  · decide
  · simp [certP2, certP23, certP22871, certP99901]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14555253838524741343 : Nat.Prime 14555253838524741343 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 3, 3, 3, 7, 7, 11, 13, 61, 210204890933]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP13, certP61, certP210204890933]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27675534311617005486476317 : Nat.Prime 27675534311617005486476317 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 52817, 14555253838524741343]
  · decide
  · simp [certP2, certP3, certP52817, certP14555253838524741343]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1220 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1220*q^2) := by
  apply repeatCertificate 1220 2 610 241127 480 97600000 9 [(277,1), (27675534311617005486476317,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP277, certP27675534311617005486476317]
  · decide +kernel
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP3881 : Nat.Prime 3881 := by norm_num
private theorem certP48593 : Nat.Prime 48593 := by norm_num
private theorem certP754357733 : Nat.Prime 754357733 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3881, 48593]
  · decide
  · simp [certP2, certP3881, certP48593]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP72418342369 : Nat.Prime 72418342369 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 754357733]
  · decide
  · simp [certP2, certP3, certP754357733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP5903 : Nat.Prime 5903 := by norm_num
private theorem certP439 : Nat.Prime 439 := by norm_num
private theorem certP3323 : Nat.Prime 3323 := by norm_num
private theorem certP29175941 : Nat.Prime 29175941 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 439, 3323]
  · decide
  · simp [certP2, certP5, certP439, certP3323]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3676168567 : Nat.Prime 3676168567 := by
  apply prime_of_lucas_residues _ 10 [2, 3, 3, 7, 29175941]
  · decide
  · simp [certP2, certP3, certP7, certP29175941]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP58818697073 : Nat.Prime 58818697073 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 3676168567]
  · decide
  · simp [certP2, certP3676168567]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11293189838017 : Nat.Prime 11293189838017 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 3, 58818697073]
  · decide
  · simp [certP2, certP3, certP58818697073]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4533131573739375869 : Nat.Prime 4533131573739375869 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 5903, 11293189838017]
  · decide
  · simp [certP2, certP17, certP5903, certP11293189838017]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1221 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1221*q^2) := by
  apply repeatCertificate 1221 1 1221 482254 720 98901 5 [(2,4), (101,1), (72418342369,1), (4533131573739375869,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP101, certP72418342369, certP4533131573739375869]
  · decide +kernel
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP116009 : Nat.Prime 116009 := by norm_num
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP2657 : Nat.Prime 2657 := by norm_num
private theorem certP4038641 : Nat.Prime 4038641 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 19, 2657]
  · decide
  · simp [certP2, certP5, certP19, certP2657]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP736007 : Nat.Prime 736007 := by norm_num
private theorem certP482820593 : Nat.Prime 482820593 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 41, 736007]
  · decide
  · simp [certP2, certP41, certP736007]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP337 : Nat.Prime 337 := by norm_num
private theorem certP5051 : Nat.Prime 5051 := by norm_num
private theorem certP2900526649 : Nat.Prime 2900526649 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 71, 337, 5051]
  · decide
  · simp [certP2, certP3, certP71, certP337, certP5051]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11602106597 : Nat.Prime 11602106597 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2900526649]
  · decide
  · simp [certP2, certP2900526649]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1222 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1222*q^2) := by
  apply repeatCertificate 1222 2 611 241127 552 611 1 [(2,4), (37,1), (116009,1), (4038641,1), (482820593,1), (11602106597,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP116009, certP4038641, certP482820593, certP11602106597]
  · decide +kernel
private theorem certP9883 : Nat.Prime 9883 := by norm_num
private theorem certP307321769 : Nat.Prime 307321769 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 13, 23, 9883]
  · decide
  · simp [certP2, certP13, certP23, certP9883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP16443901 : Nat.Prime 16443901 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 3, 5, 5, 11, 11, 151]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP151]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4933170301 : Nat.Prime 4933170301 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 5, 5, 16443901]
  · decide
  · simp [certP2, certP3, certP5, certP16443901]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP97423 : Nat.Prime 97423 := by norm_num
private theorem certP556799 : Nat.Prime 556799 := by norm_num
private theorem certP1113599 : Nat.Prime 1113599 := by
  apply prime_of_lucas_residues _ 7 [2, 556799]
  · decide
  · simp [certP2, certP556799]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15839562685043 : Nat.Prime 15839562685043 := by
  apply prime_of_lucas_residues _ 2 [2, 73, 97423, 1113599]
  · decide
  · simp [certP2, certP73, certP97423, certP1113599]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7793064841041157 : Nat.Prime 7793064841041157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 41, 15839562685043]
  · decide
  · simp [certP2, certP3, certP41, certP15839562685043]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1223 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1223*q^2) := by
  apply repeatCertificate 1223 1 1223 482254 1222 1223 1 [(2,4), (307321769,1), (4933170301,1), (7793064841041157,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP307321769, certP4933170301, certP7793064841041157]
  · decide +kernel
private theorem certP47981 : Nat.Prime 47981 := by norm_num
private theorem certP240017 : Nat.Prime 240017 := by norm_num
private theorem certP827 : Nat.Prime 827 := by norm_num
private theorem certP124213 : Nat.Prime 124213 := by norm_num
private theorem certP24345749 : Nat.Prime 24345749 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 7, 124213]
  · decide
  · simp [certP2, certP7, certP124213]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1752893929 : Nat.Prime 1752893929 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 24345749]
  · decide
  · simp [certP2, certP3, certP24345749]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP34791438702793 : Nat.Prime 34791438702793 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 827, 1752893929]
  · decide
  · simp [certP2, certP3, certP827, certP1752893929]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1224 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1224*q^2) := by
  apply repeatCertificate 1224 2 612 241127 384 203046912 7 [(5,2), (277,1), (47981,1), (240017,1), (34791438702793,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP277, certP47981, certP240017, certP34791438702793]
  · decide +kernel
private theorem certP303587 : Nat.Prime 303587 := by norm_num
private theorem certP672748793 : Nat.Prime 672748793 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 277, 303587]
  · decide
  · simp [certP2, certP277, certP303587]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP71633 : Nat.Prime 71633 := by norm_num
private theorem certP12253 : Nat.Prime 12253 := by norm_num
private theorem certP645347 : Nat.Prime 645347 := by norm_num
private theorem certP5162777 : Nat.Prime 5162777 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 645347]
  · decide
  · simp [certP2, certP645347]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6832026710749 : Nat.Prime 6832026710749 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 12253, 5162777]
  · decide
  · simp [certP2, certP3, certP12253, certP5162777]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3915188554968664937 : Nat.Prime 3915188554968664937 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 71633, 6832026710749]
  · decide
  · simp [certP2, certP71633, certP6832026710749]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1225 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1225*q^2) := by
  apply repeatCertificate 1225 1 1225 482254 840 1838265625 3 [(2,4), (672748793,1), (3915188554968664937,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP672748793, certP3915188554968664937]
  · decide +kernel
private theorem certP24091 : Nat.Prime 24091 := by norm_num
private theorem certP1237 : Nat.Prime 1237 := by norm_num
private theorem certP1625419 : Nat.Prime 1625419 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 73, 1237]
  · decide
  · simp [certP2, certP3, certP73, certP1237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP391579691291 : Nat.Prime 391579691291 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 24091, 1625419]
  · decide
  · simp [certP2, certP5, certP24091, certP1625419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5741 : Nat.Prime 5741 := by norm_num
private theorem certP14859521 : Nat.Prime 14859521 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 2, 2, 2, 2, 5, 13, 19, 47]
  · decide
  · simp [certP2, certP5, certP13, certP19, certP47]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11620145423 : Nat.Prime 11620145423 := by
  apply prime_of_lucas_residues _ 5 [2, 17, 23, 14859521]
  · decide
  · simp [certP2, certP17, certP23, certP14859521]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP667112548734431 : Nat.Prime 667112548734431 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 5741, 11620145423]
  · decide
  · simp [certP2, certP5, certP5741, certP11620145423]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4002675292406587 : Nat.Prime 4002675292406587 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 667112548734431]
  · decide
  · simp [certP2, certP3, certP667112548734431]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP118944297973942088874216497504497 : Nat.Prime 118944297973942088874216497504497 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 3, 17, 31, 391579691291, 4002675292406587]
  · decide
  · simp [certP2, certP3, certP17, certP31, certP391579691291, certP4002675292406587]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1226 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1226*q^2) := by
  apply repeatCertificate 1226 2 613 241127 612 613 1 [(2,4), (118944297973942088874216497504497,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP118944297973942088874216497504497]
  · decide +kernel
private theorem certP4493 : Nat.Prime 4493 := by norm_num
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP1847 : Nat.Prime 1847 := by norm_num
private theorem certP1422191 : Nat.Prime 1422191 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 7, 11, 1847]
  · decide
  · simp [certP2, certP5, certP7, certP11, certP1847]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1325482013 : Nat.Prime 1325482013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 233, 1422191]
  · decide
  · simp [certP2, certP233, certP1422191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10093 : Nat.Prime 10093 := by norm_num
private theorem certP373 : Nat.Prime 373 := by norm_num
private theorem certP98701769 : Nat.Prime 98701769 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 11, 31, 97, 373]
  · decide
  · simp [certP2, certP11, certP31, certP97, certP373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7619256999898369849 : Nat.Prime 7619256999898369849 := by
  apply prime_of_lucas_residues _ 53 [2, 2, 2, 3, 3, 3, 3, 11, 29, 37, 10093, 98701769]
  · decide
  · simp [certP2, certP3, certP11, certP29, certP37, certP10093, certP98701769]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1227 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1227*q^2) := by
  apply repeatCertificate 1227 1 1227 482254 816 99387 5 [(2,4), (4493,1), (1325482013,1), (7619256999898369849,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP4493, certP1325482013, certP7619256999898369849]
  · decide +kernel
private theorem certP3389 : Nat.Prime 3389 := by norm_num
private theorem certP3797 : Nat.Prime 3797 := by norm_num
private theorem certP180569 : Nat.Prime 180569 := by norm_num
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP601 : Nat.Prime 601 := by norm_num
private theorem certP953 : Nat.Prime 953 := by norm_num
private theorem certP11460787531 : Nat.Prime 11460787531 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 23, 29, 601, 953]
  · decide
  · simp [certP2, certP3, certP5, certP23, certP29, certP601, certP953]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2047102947212159 : Nat.Prime 2047102947212159 := by
  apply prime_of_lucas_residues _ 7 [2, 11, 23, 353, 11460787531]
  · decide
  · simp [certP2, certP11, certP23, certP353, certP11460787531]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP72450093086729858340317 : Nat.Prime 72450093086729858340317 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 7, 180569, 2047102947212159]
  · decide
  · simp [certP2, certP7, certP180569, certP2047102947212159]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1228 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1228*q^2) := by
  apply repeatCertificate 1228 2 614 241127 612 1257472 12 [(3389,1), (3797,1), (72450093086729858340317,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP3389, certP3797, certP72450093086729858340317]
  · decide +kernel
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP1999 : Nat.Prime 1999 := by norm_num
private theorem certP6449 : Nat.Prime 6449 := by norm_num
private theorem certP191827 : Nat.Prime 191827 := by norm_num
private theorem certP281 : Nat.Prime 281 := by norm_num
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP473009 : Nat.Prime 473009 := by norm_num
private theorem certP15859045753 : Nat.Prime 15859045753 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 11, 127, 473009]
  · decide
  · simp [certP2, certP3, certP11, certP127, certP473009]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8912783713187 : Nat.Prime 8912783713187 := by
  apply prime_of_lucas_residues _ 2 [2, 281, 15859045753]
  · decide
  · simp [certP2, certP281, certP15859045753]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP34207394047325856085730305649 : Nat.Prime 34207394047325856085730305649 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 97, 1999, 6449, 191827, 8912783713187]
  · decide
  · simp [certP2, certP97, certP1999, certP6449, certP191827, certP8912783713187]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1229 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1229*q^2) := by
  apply repeatCertificate 1229 1 1229 482254 1228 1229 1 [(2,4), (5,2), (73,1), (193,1), (34207394047325856085730305649,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP73, certP193, certP34207394047325856085730305649]
  · decide +kernel
private theorem certP647 : Nat.Prime 647 := by norm_num
private theorem certP1177541 : Nat.Prime 1177541 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 7, 13, 647]
  · decide
  · simp [certP2, certP5, certP7, certP13, certP647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP331 : Nat.Prime 331 := by norm_num
private theorem certP5557 : Nat.Prime 5557 := by norm_num
private theorem certP1300339 : Nat.Prime 1300339 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 13, 5557]
  · decide
  · simp [certP2, certP3, certP13, certP5557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP239 : Nat.Prime 239 := by norm_num
private theorem certP263 : Nat.Prime 263 := by norm_num
private theorem certP131363 : Nat.Prime 131363 := by norm_num
private theorem certP38494526032243 : Nat.Prime 38494526032243 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 7, 37, 239, 263, 131363]
  · decide
  · simp [certP2, certP3, certP7, certP37, certP239, certP263, certP131363]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP66274055935782859419149 : Nat.Prime 66274055935782859419149 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 331, 1300339, 38494526032243]
  · decide
  · simp [certP2, certP331, certP1300339, certP38494526032243]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1230 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1230*q^2) := by
  apply repeatCertificate 1230 2 615 241127 320 384375 5 [(2,4), (1177541,1), (66274055935782859419149,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1177541, certP66274055935782859419149]
  · decide +kernel
private theorem certP461 : Nat.Prime 461 := by norm_num
private theorem certP238229 : Nat.Prime 238229 := by norm_num
private theorem certP619 : Nat.Prime 619 := by norm_num
private theorem certP1439 : Nat.Prime 1439 := by norm_num
private theorem certP85511137 : Nat.Prime 85511137 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 619, 1439]
  · decide
  · simp [certP2, certP3, certP619, certP1439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP509 : Nat.Prime 509 := by norm_num
private theorem certP1105548001 : Nat.Prime 1105548001 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 5, 5, 5, 181, 509]
  · decide
  · simp [certP2, certP3, certP5, certP181, certP509]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP50383 : Nat.Prime 50383 := by norm_num
private theorem certP2317619 : Nat.Prime 2317619 := by
  apply prime_of_lucas_residues _ 2 [2, 23, 50383]
  · decide
  · simp [certP2, certP23, certP50383]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1168079977 : Nat.Prime 1168079977 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 7, 2317619]
  · decide
  · simp [certP2, certP3, certP7, certP2317619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1231 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1231*q^2) := by
  apply repeatCertificate 1231 1 1231 482254 1230 1231 1 [(2,4), (461,1), (238229,1), (85511137,1), (1105548001,1), (1168079977,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP461, certP238229, certP85511137, certP1105548001, certP1168079977]
  · decide +kernel
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP991 : Nat.Prime 991 := by norm_num
private theorem certP1283 : Nat.Prime 1283 := by norm_num
private theorem certP13959041 : Nat.Prime 13959041 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 5, 17, 1283]
  · decide
  · simp [certP2, certP5, certP17, certP1283]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1327 : Nat.Prime 1327 := by norm_num
private theorem certP11584711 : Nat.Prime 11584711 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 5, 97, 1327]
  · decide
  · simp [certP2, certP3, certP5, certP97, certP1327]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP116384355727192431759841 : Nat.Prime 116384355727192431759841 := by
  apply prime_of_lucas_residues _ 29 [2, 2, 2, 2, 2, 3, 5, 17, 89, 991, 13959041, 11584711]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP89, certP991, certP13959041, certP11584711]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1232 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1232*q^2) := by
  apply repeatCertificate 1232 2 616 241127 480 40370176 7 [(37,1), (61,1), (73,1), (116384355727192431759841,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP37, certP61, certP73, certP116384355727192431759841]
  · decide +kernel
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP11941 : Nat.Prime 11941 := by norm_num
private theorem certP18457 : Nat.Prime 18457 := by norm_num
private theorem certP18513183109 : Nat.Prime 18513183109 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 11941, 18457]
  · decide
  · simp [certP2, certP3, certP7, certP11941, certP18457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5419 : Nat.Prime 5419 := by norm_num
private theorem certP641 : Nat.Prime 641 := by norm_num
private theorem certP547478101 : Nat.Prime 547478101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 5, 13, 73, 641]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP73, certP641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP100781646681966431 : Nat.Prime 100781646681966431 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 43, 79, 5419, 547478101]
  · decide
  · simp [certP2, certP5, certP43, certP79, certP5419, certP547478101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1209379760183597173 : Nat.Prime 1209379760183597173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 100781646681966431]
  · decide
  · simp [certP2, certP3, certP100781646681966431]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1233 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1233*q^2) := by
  apply repeatCertificate 1233 1 1233 482254 816 99873 3 [(2,4), (13,1), (157,1), (18513183109,1), (1209379760183597173,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP157, certP18513183109, certP1209379760183597173]
  · decide +kernel
private theorem certP2593 : Nat.Prime 2593 := by norm_num
private theorem certP2153 : Nat.Prime 2153 := by norm_num
private theorem certP1550161 : Nat.Prime 1550161 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 3, 5, 2153]
  · decide
  · simp [certP2, certP3, certP5, certP2153]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP557 : Nat.Prime 557 := by norm_num
private theorem certP260299469 : Nat.Prime 260299469 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 11, 13, 19, 43, 557]
  · decide
  · simp [certP2, certP11, certP13, certP19, certP43, certP557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP571 : Nat.Prime 571 := by norm_num
private theorem certP12097 : Nat.Prime 12097 := by norm_num
private theorem certP3439878727 : Nat.Prime 3439878727 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 83, 571, 12097]
  · decide
  · simp [certP2, certP3, certP83, certP571, certP12097]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23336137283969 : Nat.Prime 23336137283969 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 53, 3439878727]
  · decide
  · simp [certP2, certP53, certP3439878727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1234 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1234*q^2) := by
  apply repeatCertificate 1234 2 617 241127 616 617 1 [(2,4), (5,1), (2593,1), (1550161,1), (260299469,1), (23336137283969,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP2593, certP1550161, certP260299469, certP23336137283969]
  · decide +kernel
private theorem certP162564001 : Nat.Prime 162564001 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 5, 5, 5, 19, 23, 31]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP23, certP31]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP463 : Nat.Prime 463 := by norm_num
private theorem certP499 : Nat.Prime 499 := by norm_num
private theorem certP163259 : Nat.Prime 163259 := by norm_num
private theorem certP2036818957483 : Nat.Prime 2036818957483 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 3, 3, 463, 499, 163259]
  · decide
  · simp [certP2, certP3, certP463, certP499, certP163259]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2110144439952389 : Nat.Prime 2110144439952389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 37, 2036818957483]
  · decide
  · simp [certP2, certP7, certP37, certP2036818957483]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17282082963210065911 : Nat.Prime 17282082963210065911 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5, 7, 13, 2110144439952389]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP13, certP2110144439952389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26478916232911934586197761 : Nat.Prime 26478916232911934586197761 := by
  apply prime_of_lucas_residues _ 22 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 19, 17282082963210065911]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP19, certP17282082963210065911]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1235 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1235*q^2) := by
  apply repeatCertificate 1235 1 1235 482254 864 1235 1 [(2,4), (162564001,1), (26478916232911934586197761,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP162564001, certP26478916232911934586197761]
  · decide +kernel
private theorem certP419 : Nat.Prime 419 := by norm_num
private theorem certP1181581 : Nat.Prime 1181581 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 47, 419]
  · decide
  · simp [certP2, certP3, certP5, certP47, certP419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1213 : Nat.Prime 1213 := by norm_num
private theorem certP972373 : Nat.Prime 972373 := by norm_num
private theorem certP6869340726977 : Nat.Prime 6869340726977 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 7, 13, 1213, 972373]
  · decide
  · simp [certP2, certP7, certP13, certP1213, certP972373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12045156808514960585309 : Nat.Prime 12045156808514960585309 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 53, 1181581, 6869340726977]
  · decide
  · simp [certP2, certP7, certP53, certP1181581, certP6869340726977]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP803219236619011631670745357 : Nat.Prime 803219236619011631670745357 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5557, 12045156808514960585309]
  · decide
  · simp [certP2, certP3, certP5557, certP12045156808514960585309]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1236 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1236*q^2) := by
  apply repeatCertificate 1236 2 618 241127 408 12814848 9 [(61,1), (803219236619011631670745357,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP61, certP803219236619011631670745357]
  · decide +kernel
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP983 : Nat.Prime 983 := by norm_num
private theorem certP46358281 : Nat.Prime 46358281 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 5, 131, 983]
  · decide
  · simp [certP2, certP3, certP5, certP131, certP983]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP303713 : Nat.Prime 303713 := by norm_num
private theorem certP286705073 : Nat.Prime 286705073 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 59, 303713]
  · decide
  · simp [certP2, certP59, certP303713]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP464462218261 : Nat.Prime 464462218261 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 3, 3, 3, 5, 286705073]
  · decide
  · simp [certP2, certP3, certP5, certP286705073]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4919 : Nat.Prime 4919 := by norm_num
private theorem certP854363 : Nat.Prime 854363 := by norm_num
private theorem certP605176069969 : Nat.Prime 605176069969 := by
  apply prime_of_lucas_residues _ 37 [2, 2, 2, 2, 3, 3, 4919, 854363]
  · decide
  · simp [certP2, certP3, certP4919, certP854363]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1237 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1237*q^2) := by
  apply repeatCertificate 1237 1 1237 482254 1236 1237 1 [(2,4), (13,1), (73,1), (46358281,1), (464462218261,1), (605176069969,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP73, certP46358281, certP464462218261, certP605176069969]
  · decide +kernel
private theorem certP1013 : Nat.Prime 1013 := by norm_num
private theorem certP2081 : Nat.Prime 2081 := by norm_num
private theorem certP3623 : Nat.Prime 3623 := by norm_num
private theorem certP1681073 : Nat.Prime 1681073 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 29, 3623]
  · decide
  · simp [certP2, certP29, certP3623]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9871 : Nat.Prime 9871 := by norm_num
private theorem certP1895233 : Nat.Prime 1895233 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 2, 2, 3, 9871]
  · decide
  · simp [certP2, certP3, certP9871]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1733 : Nat.Prime 1733 := by norm_num
private theorem certP985301 : Nat.Prime 985301 := by norm_num
private theorem certP6830106533 : Nat.Prime 6830106533 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1733, 985301]
  · decide
  · simp [certP2, certP1733, certP985301]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18413967212969 : Nat.Prime 18413967212969 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 337, 6830106533]
  · decide
  · simp [certP2, certP337, certP6830106533]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1238 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1238*q^2) := by
  apply repeatCertificate 1238 2 619 241127 618 619 1 [(2,4), (1013,1), (2081,1), (1681073,1), (1895233,1), (18413967212969,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1013, certP2081, certP1681073, certP1895233, certP18413967212969]
  · decide +kernel
private theorem certP1741 : Nat.Prime 1741 := by norm_num
private theorem certP5237 : Nat.Prime 5237 := by norm_num
private theorem certP163 : Nat.Prime 163 := by norm_num
private theorem certP593 : Nat.Prime 593 := by norm_num
private theorem certP53629 : Nat.Prime 53629 := by norm_num
private theorem certP1607 : Nat.Prime 1607 := by norm_num
private theorem certP9967 : Nat.Prime 9967 := by norm_num
private theorem certP94307913473 : Nat.Prime 94307913473 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 23, 1607, 9967]
  · decide
  · simp [certP2, certP23, certP1607, certP9967]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1955465347836682838813 : Nat.Prime 1955465347836682838813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 163, 593, 53629, 94307913473]
  · decide
  · simp [certP2, certP163, certP593, certP53629, certP94307913473]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1239 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1239*q^2) := by
  apply repeatCertificate 1239 1 1239 482254 696 100359 5 [(2,4), (5,1), (353,1), (1741,1), (5237,1), (1955465347836682838813,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP353, certP1741, certP5237, certP1955465347836682838813]
  · decide +kernel
private theorem certP26693 : Nat.Prime 26693 := by norm_num
private theorem certP1823 : Nat.Prime 1823 := by norm_num
private theorem certP2903 : Nat.Prime 2903 := by norm_num
private theorem certP26881781 : Nat.Prime 26881781 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 463, 2903]
  · decide
  · simp [certP2, certP5, certP463, certP2903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP126828242759 : Nat.Prime 126828242759 := by
  apply prime_of_lucas_residues _ 7 [2, 7, 337, 26881781]
  · decide
  · simp [certP2, certP7, certP337, certP26881781]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2312078865496571 : Nat.Prime 2312078865496571 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 1823, 126828242759]
  · decide
  · simp [certP2, certP5, certP1823, certP126828242759]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP128893772593702840109 : Nat.Prime 128893772593702840109 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 11, 181, 2312078865496571]
  · decide
  · simp [certP2, certP7, certP11, certP181, certP2312078865496571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1240 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1240*q^2) := by
  apply repeatCertificate 1240 2 620 241127 480 7936000000 7 [(29,1), (26693,1), (128893772593702840109,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP29, certP26693, certP128893772593702840109]
  · decide +kernel
private theorem certP231571 : Nat.Prime 231571 := by norm_num
private theorem certP11115409 : Nat.Prime 11115409 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 231571]
  · decide
  · simp [certP2, certP3, certP231571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP312031 : Nat.Prime 312031 := by norm_num
private theorem certP199 : Nat.Prime 199 := by norm_num
private theorem certP185567 : Nat.Prime 185567 := by norm_num
private theorem certP1113403 : Nat.Prime 1113403 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 185567]
  · decide
  · simp [certP2, certP3, certP185567]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP94387625923 : Nat.Prime 94387625923 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 71, 199, 1113403]
  · decide
  · simp [certP2, certP3, certP71, certP199, certP1113403]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP335264847278497 : Nat.Prime 335264847278497 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 37, 94387625923]
  · decide
  · simp [certP2, certP3, certP37, certP94387625923]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30809372931965136639940757 : Nat.Prime 30809372931965136639940757 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 61, 71, 312031, 335264847278497]
  · decide
  · simp [certP2, certP17, certP61, certP71, certP312031, certP335264847278497]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1241 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1241*q^2) := by
  apply repeatCertificate 1241 1 1241 482254 1152 1241 1 [(2,4), (29,1), (11115409,1), (30809372931965136639940757,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP11115409, certP30809372931965136639940757]
  · decide +kernel
private theorem certP541 : Nat.Prime 541 := by norm_num
private theorem certP1697 : Nat.Prime 1697 := by norm_num
private theorem certP9109 : Nat.Prime 9109 := by norm_num
private theorem certP223 : Nat.Prime 223 := by norm_num
private theorem certP222823 : Nat.Prime 222823 := by norm_num
private theorem certP271 : Nat.Prime 271 := by norm_num
private theorem certP1566923 : Nat.Prime 1566923 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 7, 59, 271]
  · decide
  · simp [certP2, certP7, certP59, certP271]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18803077 : Nat.Prime 18803077 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 1566923]
  · decide
  · simp [certP2, certP3, certP1566923]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11211792478568797 : Nat.Prime 11211792478568797 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 223, 222823, 18803077]
  · decide
  · simp [certP2, certP3, certP223, certP222823, certP18803077]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1242 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1242*q^2) := by
  apply repeatCertificate 1242 2 621 241127 396 4074381 4 [(2,4), (101,1), (541,1), (1697,1), (9109,1), (11211792478568797,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP101, certP541, certP1697, certP9109, certP11211792478568797]
  · decide +kernel
private theorem certP397 : Nat.Prime 397 := by norm_num
private theorem certP3581 : Nat.Prime 3581 := by norm_num
private theorem certP2971 : Nat.Prime 2971 := by norm_num
private theorem certP1117 : Nat.Prime 1117 := by norm_num
private theorem certP15877 : Nat.Prime 15877 := by norm_num
private theorem certP5285447969 : Nat.Prime 5285447969 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 17, 19, 61, 83, 101]
  · decide
  · simp [certP2, certP17, certP19, certP61, certP83, certP101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10570895939 : Nat.Prime 10570895939 := by
  apply prime_of_lucas_residues _ 2 [2, 5285447969]
  · decide
  · simp [certP2, certP5285447969]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP84567167513 : Nat.Prime 84567167513 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 10570895939]
  · decide
  · simp [certP2, certP10570895939]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2036681752809396972287 : Nat.Prime 2036681752809396972287 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 97, 1117, 15877, 84567167513]
  · decide
  · simp [certP2, certP7, certP97, certP1117, certP15877, certP84567167513]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP121019629751934368093293541 : Nat.Prime 121019629751934368093293541 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 2971, 2036681752809396972287]
  · decide
  · simp [certP2, certP5, certP2971, certP2036681752809396972287]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1243 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1243*q^2) := by
  apply repeatCertificate 1243 1 1243 482254 1120 1243 1 [(2,4), (53,1), (397,1), (3581,1), (121019629751934368093293541,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP397, certP3581, certP121019629751934368093293541]
  · decide +kernel
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP1123 : Nat.Prime 1123 := by norm_num
private theorem certP1951 : Nat.Prime 1951 := by norm_num
private theorem certP8106600101 : Nat.Prime 8106600101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 37, 1123, 1951]
  · decide
  · simp [certP2, certP5, certP37, certP1123, certP1951]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP335775376183421 : Nat.Prime 335775376183421 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 5, 19, 109, 8106600101]
  · decide
  · simp [certP2, certP5, certP19, certP109, certP8106600101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2887 : Nat.Prime 2887 := by norm_num
private theorem certP27017 : Nat.Prime 27017 := by norm_num
private theorem certP103001 : Nat.Prime 103001 := by norm_num
private theorem certP2924332369168757 : Nat.Prime 2924332369168757 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 13, 2887, 27017, 103001]
  · decide
  · simp [certP2, certP7, certP13, certP2887, certP27017, certP103001]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1244 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1244*q^2) := by
  apply repeatCertificate 1244 2 622 241127 620 1273856 12 [(335775376183421,1), (2924332369168757,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP335775376183421, certP2924332369168757]
  · decide +kernel
private theorem certP18253 : Nat.Prime 18253 := by norm_num
private theorem certP487 : Nat.Prime 487 := by norm_num
private theorem certP13046731 : Nat.Prime 13046731 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 19, 47, 487]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP47, certP487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP365308469 : Nat.Prime 365308469 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 13046731]
  · decide
  · simp [certP2, certP7, certP13046731]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP83299 : Nat.Prime 83299 := by norm_num
private theorem certP1889 : Nat.Prime 1889 := by norm_num
private theorem certP71807 : Nat.Prime 71807 := by norm_num
private theorem certP226795803257 : Nat.Prime 226795803257 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 11, 19, 1889, 71807]
  · decide
  · simp [certP2, certP11, certP19, certP1889, certP71807]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19949807977973114209 : Nat.Prime 19949807977973114209 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 11, 83299, 226795803257]
  · decide
  · simp [certP2, certP3, certP11, certP83299, certP226795803257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1245 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1245*q^2) := by
  apply repeatCertificate 1245 1 1245 482254 656 1245 1 [(2,4), (17,1), (18253,1), (365308469,1), (19949807977973114209,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP18253, certP365308469, certP19949807977973114209]
  · decide +kernel
private theorem certP653 : Nat.Prime 653 := by norm_num
private theorem certP10837 : Nat.Prime 10837 := by norm_num
private theorem certP2774273 : Nat.Prime 2774273 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 10837]
  · decide
  · simp [certP2, certP10837]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16645639 : Nat.Prime 16645639 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 2774273]
  · decide
  · simp [certP2, certP3, certP2774273]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2996215021 : Nat.Prime 2996215021 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 16645639]
  · decide
  · simp [certP2, certP3, certP5, certP16645639]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP649123 : Nat.Prime 649123 := by norm_num
private theorem certP35449 : Nat.Prime 35449 := by norm_num
private theorem certP1063471 : Nat.Prime 1063471 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 35449]
  · decide
  · simp [certP2, certP3, certP5, certP35449]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP618940123 : Nat.Prime 618940123 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 97, 1063471]
  · decide
  · simp [certP2, certP3, certP97, certP1063471]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8838901928166839 : Nat.Prime 8838901928166839 := by
  apply prime_of_lucas_residues _ 7 [2, 11, 649123, 618940123]
  · decide
  · simp [certP2, certP11, certP649123, certP618940123]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP48012915273802269449 : Nat.Prime 48012915273802269449 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 97, 8838901928166839]
  · decide
  · simp [certP2, certP7, certP97, certP8838901928166839]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1246 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1246*q^2) := by
  apply repeatCertificate 1246 2 623 241127 528 623 1 [(2,4), (653,1), (2996215021,1), (48012915273802269449,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP653, certP2996215021, certP48012915273802269449]
  · decide +kernel
private theorem certP189977 : Nat.Prime 189977 := by norm_num
private theorem certP131779 : Nat.Prime 131779 := by norm_num
private theorem certP250380101 : Nat.Prime 250380101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 19, 131779]
  · decide
  · simp [certP2, certP5, certP19, certP131779]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP49921 : Nat.Prime 49921 := by norm_num
private theorem certP58307729 : Nat.Prime 58307729 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 73, 49921]
  · decide
  · simp [certP2, certP73, certP49921]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP466461833 : Nat.Prime 466461833 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 58307729]
  · decide
  · simp [certP2, certP58307729]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP504547 : Nat.Prime 504547 := by norm_num
private theorem certP63572923 : Nat.Prime 63572923 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 7, 504547]
  · decide
  · simp [certP2, certP3, certP7, certP504547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP479339839421 : Nat.Prime 479339839421 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 13, 29, 63572923]
  · decide
  · simp [certP2, certP5, certP13, certP29, certP63572923]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1247 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1247*q^2) := by
  apply repeatCertificate 1247 1 1247 482254 1176 1247 1 [(2,4), (189977,1), (250380101,1), (466461833,1), (479339839421,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP189977, certP250380101, certP466461833, certP479339839421]
  · decide +kernel
private theorem certP19861 : Nat.Prime 19861 := by norm_num
private theorem certP32015933 : Nat.Prime 32015933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 31, 19861]
  · decide
  · simp [certP2, certP13, certP31, certP19861]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP877937 : Nat.Prime 877937 := by norm_num
private theorem certP111643736543 : Nat.Prime 111643736543 := by
  apply prime_of_lucas_residues _ 5 [2, 13, 67, 73, 877937]
  · decide
  · simp [certP2, certP13, certP67, certP73, certP877937]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11610948600473 : Nat.Prime 11610948600473 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 111643736543]
  · decide
  · simp [certP2, certP13, certP111643736543]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP358035211044185429 : Nat.Prime 358035211044185429 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 593, 11610948600473]
  · decide
  · simp [certP2, certP13, certP593, certP11610948600473]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1248 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1248*q^2) := by
  apply repeatCertificate 1248 2 624 241127 384 52999225344 6 [(32015933,1), (358035211044185429,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP32015933, certP358035211044185429]
  · decide +kernel
private theorem certP666637 : Nat.Prime 666637 := by norm_num
private theorem certP975523 : Nat.Prime 975523 := by norm_num
private theorem certP139 : Nat.Prime 139 := by norm_num
private theorem certP183917 : Nat.Prime 183917 := by norm_num
private theorem certP307 : Nat.Prime 307 := by norm_num
private theorem certP821 : Nat.Prime 821 := by norm_num
private theorem certP1291 : Nat.Prime 1291 := by norm_num
private theorem certP9761780311 : Nat.Prime 9761780311 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 5, 307, 821, 1291]
  · decide
  · simp [certP2, certP3, certP5, certP307, certP821, certP1291]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP247059124858941113071 : Nat.Prime 247059124858941113071 := by
  apply prime_of_lucas_residues _ 12 [2, 3, 3, 5, 11, 139, 183917, 9761780311]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP139, certP183917, certP9761780311]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3856189738556300983141778129 : Nat.Prime 3856189738556300983141778129 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 975523, 247059124858941113071]
  · decide
  · simp [certP2, certP975523, certP247059124858941113071]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1249 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1249*q^2) := by
  apply repeatCertificate 1249 1 1249 482254 1248 1249 1 [(2,4), (5,1), (666637,1), (3856189738556300983141778129,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP666637, certP3856189738556300983141778129]
  · decide +kernel
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP337013 : Nat.Prime 337013 := by norm_num
private theorem certP40441561 : Nat.Prime 40441561 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 5, 337013]
  · decide
  · simp [certP2, certP3, certP5, certP337013]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2426493661 : Nat.Prime 2426493661 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 40441561]
  · decide
  · simp [certP2, certP3, certP5, certP40441561]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1801 : Nat.Prime 1801 := by norm_num
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP2220497 : Nat.Prime 2220497 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 137, 1013]
  · decide
  · simp [certP2, certP137, certP1013]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31992920777 : Nat.Prime 31992920777 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 1801, 2220497]
  · decide
  · simp [certP2, certP1801, certP2220497]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1250 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1250*q^2) := by
  apply repeatCertificate 1250 2 625 241127 500 152587890625 4 [(2,4), (17,1), (269,1), (2426493661,1), (31992920777,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP269, certP2426493661, certP31992920777]
  · decide +kernel
private theorem certP349 : Nat.Prime 349 := by norm_num
private theorem certP857 : Nat.Prime 857 := by norm_num
private theorem certP396833 : Nat.Prime 396833 := by norm_num
private theorem certP9523993 : Nat.Prime 9523993 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 396833]
  · decide
  · simp [certP2, certP3, certP396833]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP380959721 : Nat.Prime 380959721 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 9523993]
  · decide
  · simp [certP2, certP5, certP9523993]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP761919443 : Nat.Prime 761919443 := by
  apply prime_of_lucas_residues _ 2 [2, 380959721]
  · decide
  · simp [certP2, certP380959721]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP582983 : Nat.Prime 582983 := by norm_num
private theorem certP631 : Nat.Prime 631 := by norm_num
private theorem certP12100057 : Nat.Prime 12100057 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 17, 47, 631]
  · decide
  · simp [certP2, certP3, certP17, certP47, certP631]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1713468500335734800064451333 : Nat.Prime 1713468500335734800064451333 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 31, 857, 761919443, 582983, 12100057]
  · decide
  · simp [certP2, certP3, certP31, certP857, certP761919443, certP582983, certP12100057]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1251 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1251*q^2) := by
  apply repeatCertificate 1251 1 1251 482254 828 8207811 5 [(2,4), (349,1), (1713468500335734800064451333,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP349, certP1713468500335734800064451333]
  · decide +kernel
private theorem certP55819 : Nat.Prime 55819 := by norm_num
private theorem certP1562933 : Nat.Prime 1562933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 55819]
  · decide
  · simp [certP2, certP7, certP55819]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP276499 : Nat.Prime 276499 := by norm_num
private theorem certP389 : Nat.Prime 389 := by norm_num
private theorem certP80251 : Nat.Prime 80251 := by norm_num
private theorem certP14445181 : Nat.Prime 14445181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 80251]
  · decide
  · simp [certP2, certP3, certP5, certP80251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP433355431 : Nat.Prime 433355431 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 14445181]
  · decide
  · simp [certP2, certP3, certP5, certP14445181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4662569245801230121 : Nat.Prime 4662569245801230121 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 5, 7, 19, 389, 1733, 433355431]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP19, certP389, certP1733, certP433355431]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5156782935579177308905517 : Nat.Prime 5156782935579177308905517 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 276499, 4662569245801230121]
  · decide
  · simp [certP2, certP276499, certP4662569245801230121]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1252 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1252*q^2) := by
  apply repeatCertificate 1252 2 626 241127 624 160256 9 [(1562933,1), (5156782935579177308905517,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP1562933, certP5156782935579177308905517]
  · decide +kernel
private theorem certP421 : Nat.Prime 421 := by norm_num
private theorem certP87473 : Nat.Prime 87473 := by norm_num
private theorem certP719057 : Nat.Prime 719057 := by norm_num
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP313 : Nat.Prime 313 := by norm_num
private theorem certP18493 : Nat.Prime 18493 := by norm_num
private theorem certP286271641 : Nat.Prime 286271641 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 5, 43, 18493]
  · decide
  · simp [certP2, certP3, certP5, certP43, certP18493]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2150472567193 : Nat.Prime 2150472567193 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 313, 286271641]
  · decide
  · simp [certP2, certP3, certP313, certP286271641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21504725671931 : Nat.Prime 21504725671931 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 2150472567193]
  · decide
  · simp [certP2, certP5, certP2150472567193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP229842507981598529 : Nat.Prime 229842507981598529 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 167, 21504725671931]
  · decide
  · simp [certP2, certP167, certP21504725671931]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP300634000439930875933 : Nat.Prime 300634000439930875933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 109, 229842507981598529]
  · decide
  · simp [certP2, certP3, certP109, certP229842507981598529]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1253 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1253*q^2) := by
  apply repeatCertificate 1253 1 1253 482254 1068 1253 1 [(2,4), (421,1), (87473,1), (719057,1), (300634000439930875933,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP421, certP87473, certP719057, certP300634000439930875933]
  · decide +kernel
private theorem certP74317 : Nat.Prime 74317 := by norm_num
private theorem certP169063 : Nat.Prime 169063 := by norm_num
private theorem certP4057513 : Nat.Prime 4057513 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 169063]
  · decide
  · simp [certP2, certP3, certP169063]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1021 : Nat.Prime 1021 := by norm_num
private theorem certP335813 : Nat.Prime 335813 := by norm_num
private theorem certP14775773 : Nat.Prime 14775773 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 335813]
  · decide
  · simp [certP2, certP11, certP335813]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29551547 : Nat.Prime 29551547 := by
  apply prime_of_lucas_residues _ 2 [2, 14775773]
  · decide
  · simp [certP2, certP14775773]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP709237129 : Nat.Prime 709237129 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 29551547]
  · decide
  · simp [certP2, certP3, certP29551547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP260687199135241 : Nat.Prime 260687199135241 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 5, 1021, 709237129]
  · decide
  · simp [certP2, certP3, certP5, certP1021, certP709237129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1254 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1254*q^2) := by
  apply repeatCertificate 1254 2 627 241127 360 50787 5 [(2,4), (13,1), (17,1), (41,1), (74317,1), (4057513,1), (260687199135241,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP17, certP41, certP74317, certP4057513, certP260687199135241]
  · decide +kernel
private theorem certP9137 : Nat.Prime 9137 := by norm_num
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP1229 : Nat.Prime 1229 := by norm_num
private theorem certP2197453 : Nat.Prime 2197453 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 149, 1229]
  · decide
  · simp [certP2, certP3, certP149, certP1229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13184719 : Nat.Prime 13184719 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 2197453]
  · decide
  · simp [certP2, certP3, certP2197453]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2891250660073 : Nat.Prime 2891250660073 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 9137, 13184719]
  · decide
  · simp [certP2, certP3, certP9137, certP13184719]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP351733 : Nat.Prime 351733 := by norm_num
private theorem certP2110399 : Nat.Prime 2110399 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 351733]
  · decide
  · simp [certP2, certP3, certP351733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP179 : Nat.Prime 179 := by norm_num
private theorem certP315631 : Nat.Prime 315631 := by norm_num
private theorem certP451983593 : Nat.Prime 451983593 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 179, 315631]
  · decide
  · simp [certP2, certP179, certP315631]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP903967187 : Nat.Prime 903967187 := by
  apply prime_of_lucas_residues _ 2 [2, 451983593]
  · decide
  · simp [certP2, certP451983593]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP68678332109194069 : Nat.Prime 68678332109194069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 2110399, 903967187]
  · decide
  · simp [certP2, certP3, certP2110399, certP903967187]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1255 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1255*q^2) := by
  apply repeatCertificate 1255 1 1255 482254 1000 784375 5 [(2,4), (53,1), (2891250660073,1), (68678332109194069,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP2891250660073, certP68678332109194069]
  · decide +kernel
private theorem certP929 : Nat.Prime 929 := by norm_num
private theorem certP383 : Nat.Prime 383 := by norm_num
private theorem certP15444122641 : Nat.Prime 15444122641 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 5, 19, 37, 239, 383]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP37, certP239, certP383]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP241973 : Nat.Prime 241973 := by norm_num
private theorem certP822781 : Nat.Prime 822781 := by norm_num
private theorem certP14334536657737 : Nat.Prime 14334536657737 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 241973, 822781]
  · decide
  · simp [certP2, certP3, certP241973, certP822781]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1256 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1256*q^2) := by
  apply repeatCertificate 1256 2 628 241127 624 2572288 7 [(5,1), (17,1), (29,1), (929,1), (15444122641,1), (14334536657737,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP17, certP29, certP929, certP15444122641, certP14334536657737]
  · decide +kernel
private theorem certP906881 : Nat.Prime 906881 := by norm_num
private theorem certP54412861 : Nat.Prime 54412861 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 906881]
  · decide
  · simp [certP2, certP3, certP5, certP906881]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP219371 : Nat.Prime 219371 := by norm_num
private theorem certP29873 : Nat.Prime 29873 := by norm_num
private theorem certP877 : Nat.Prime 877 := by norm_num
private theorem certP1607201 : Nat.Prime 1607201 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 5, 7, 7, 41]
  · decide
  · simp [certP2, certP5, certP7, certP41]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP304455299833 : Nat.Prime 304455299833 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 3, 877, 1607201]
  · decide
  · simp [certP2, certP3, certP877, certP1607201]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2011139169092256500175313 : Nat.Prime 2011139169092256500175313 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 7, 219371, 29873, 304455299833]
  · decide
  · simp [certP2, certP3, certP7, certP219371, certP29873, certP304455299833]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1257 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1257*q^2) := by
  apply repeatCertificate 1257 1 1257 482254 836 1257 1 [(2,4), (37,1), (54412861,1), (2011139169092256500175313,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP54412861, certP2011139169092256500175313]
  · decide +kernel
private theorem certP3929 : Nat.Prime 3929 := by norm_num
private theorem certP4993 : Nat.Prime 4993 := by norm_num
private theorem certP528413 : Nat.Prime 528413 := by norm_num
private theorem certP587595257 : Nat.Prime 587595257 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 139, 528413]
  · decide
  · simp [certP2, certP139, certP528413]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14057 : Nat.Prime 14057 := by norm_num
private theorem certP77431 : Nat.Prime 77431 := by norm_num
private theorem certP3561827 : Nat.Prime 3561827 := by
  apply prime_of_lucas_residues _ 2 [2, 23, 77431]
  · decide
  · simp [certP2, certP23, certP77431]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP303015180145229 : Nat.Prime 303015180145229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 89, 14057, 3561827]
  · decide
  · simp [certP2, certP17, certP89, certP14057, certP3561827]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP712201130609348526315413 : Nat.Prime 712201130609348526315413 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 587595257, 303015180145229]
  · decide
  · simp [certP2, certP587595257, certP303015180145229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28448161961059817535142856873 : Nat.Prime 28448161961059817535142856873 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 4993, 712201130609348526315413]
  · decide
  · simp [certP2, certP4993, certP712201130609348526315413]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1258 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1258*q^2) := by
  apply repeatCertificate 1258 2 629 241127 576 629 1 [(2,4), (3929,1), (28448161961059817535142856873,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP3929, certP28448161961059817535142856873]
  · decide +kernel
private theorem certP68219 : Nat.Prime 68219 := by norm_num
private theorem certP4911769 : Nat.Prime 4911769 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 3, 68219]
  · decide
  · simp [certP2, certP3, certP68219]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4253 : Nat.Prime 4253 := by norm_num
private theorem certP44987 : Nat.Prime 44987 := by norm_num
private theorem certP3443934799 : Nat.Prime 3443934799 := by
  apply prime_of_lucas_residues _ 13 [2, 3, 3, 4253, 44987]
  · decide
  · simp [certP2, certP3, certP4253, certP44987]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP82654435177 : Nat.Prime 82654435177 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3443934799]
  · decide
  · simp [certP2, certP3, certP3443934799]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP66403 : Nat.Prime 66403 := by norm_num
private theorem certP180419 : Nat.Prime 180419 := by norm_num
private theorem certP502887711285433 : Nat.Prime 502887711285433 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 11, 53, 66403, 180419]
  · decide
  · simp [certP2, certP3, certP11, certP53, certP66403, certP180419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1259 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1259*q^2) := by
  apply repeatCertificate 1259 1 1259 482254 1258 1259 1 [(2,4), (5,1), (13,1), (4911769,1), (82654435177,1), (502887711285433,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP4911769, certP82654435177, certP502887711285433]
  · decide +kernel
private theorem certP31069 : Nat.Prime 31069 := by norm_num
private theorem certP41017 : Nat.Prime 41017 := by norm_num
private theorem certP2797687537 : Nat.Prime 2797687537 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 7, 7, 29, 41017]
  · decide
  · simp [certP2, certP3, certP7, certP29, certP41017]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2473 : Nat.Prime 2473 := by norm_num
private theorem certP1056161 : Nat.Prime 1056161 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 7, 23, 41]
  · decide
  · simp [certP2, certP5, certP7, certP23, certP41]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP179547371 : Nat.Prime 179547371 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 17, 1056161]
  · decide
  · simp [certP2, certP5, certP17, certP1056161]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5328247781797 : Nat.Prime 5328247781797 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 2473, 179547371]
  · decide
  · simp [certP2, certP3, certP2473, certP179547371]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1260 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1260*q^2) := by
  apply repeatCertificate 1260 2 630 241127 288 1058158080 9 [(31069,1), (2797687537,1), (5328247781797,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP31069, certP2797687537, certP5328247781797]
  · decide +kernel
private theorem certP21871 : Nat.Prime 21871 := by norm_num
private theorem certP745363681 : Nat.Prime 745363681 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 5, 71, 21871]
  · decide
  · simp [certP2, certP3, certP5, certP71, certP21871]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP866112597323 : Nat.Prime 866112597323 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 83, 745363681]
  · decide
  · simp [certP2, certP7, certP83, certP745363681]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10393351167877 : Nat.Prime 10393351167877 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 866112597323]
  · decide
  · simp [certP2, certP3, certP866112597323]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP62191 : Nat.Prime 62191 := by norm_num
private theorem certP4099 : Nat.Prime 4099 := by norm_num
private theorem certP35983 : Nat.Prime 35983 := by norm_num
private theorem certP3374374984327 : Nat.Prime 3374374984327 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 31, 41, 4099, 35983]
  · decide
  · simp [certP2, certP3, certP31, certP41, certP4099, certP35983]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP969533586484295711341 : Nat.Prime 969533586484295711341 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 7, 11, 62191, 3374374984327]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP11, certP62191, certP3374374984327]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1261 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1261*q^2) := by
  apply repeatCertificate 1261 1 1261 482254 1152 1261 1 [(2,4), (10393351167877,1), (969533586484295711341,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP10393351167877, certP969533586484295711341]
  · decide +kernel
private theorem certP1993 : Nat.Prime 1993 := by norm_num
private theorem certP15241 : Nat.Prime 15241 := by norm_num
private theorem certP38285393 : Nat.Prime 38285393 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 157, 15241]
  · decide
  · simp [certP2, certP157, certP15241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10337056111 : Nat.Prime 10337056111 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 5, 38285393]
  · decide
  · simp [certP2, certP3, certP5, certP38285393]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP103370561111 : Nat.Prime 103370561111 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 10337056111]
  · decide
  · simp [certP2, certP5, certP10337056111]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7442680399993 : Nat.Prime 7442680399993 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 103370561111]
  · decide
  · simp [certP2, certP3, certP103370561111]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1039 : Nat.Prime 1039 := by norm_num
private theorem certP1481 : Nat.Prime 1481 := by norm_num
private theorem certP11817669121 : Nat.Prime 11817669121 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 1039, 1481]
  · decide
  · simp [certP2, certP3, certP5, certP1039, certP1481]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10966796944289 : Nat.Prime 10966796944289 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 29, 11817669121]
  · decide
  · simp [certP2, certP29, certP11817669121]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1262 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1262*q^2) := by
  apply repeatCertificate 1262 2 631 241127 630 631 1 [(2,4), (821,1), (1993,1), (7442680399993,1), (10966796944289,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP821, certP1993, certP7442680399993, certP10966796944289]
  · decide +kernel
private theorem certP5701 : Nat.Prime 5701 := by norm_num
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP1877 : Nat.Prime 1877 := by norm_num
private theorem certP8443 : Nat.Prime 8443 := by norm_num
private theorem certP31695023 : Nat.Prime 31695023 := by
  apply prime_of_lucas_residues _ 5 [2, 1877, 8443]
  · decide
  · simp [certP2, certP1877, certP8443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP324683815613 : Nat.Prime 324683815613 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 197, 31695023]
  · decide
  · simp [certP2, certP13, certP197, certP31695023]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12143 : Nat.Prime 12143 := by norm_num
private theorem certP23630279 : Nat.Prime 23630279 := by
  apply prime_of_lucas_residues _ 7 [2, 7, 139, 12143]
  · decide
  · simp [certP2, certP7, certP139, certP12143]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP47260559 : Nat.Prime 47260559 := by
  apply prime_of_lucas_residues _ 11 [2, 23630279]
  · decide
  · simp [certP2, certP23630279]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP252527722989173 : Nat.Prime 252527722989173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 29, 73, 631, 47260559]
  · decide
  · simp [certP2, certP29, certP73, certP631, certP47260559]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1263 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1263*q^2) := by
  apply repeatCertificate 1263 1 1263 482254 840 102303 5 [(2,4), (109,1), (5701,1), (324683815613,1), (252527722989173,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP109, certP5701, certP324683815613, certP252527722989173]
  · decide +kernel
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP28661 : Nat.Prime 28661 := by norm_num
private theorem certP23531 : Nat.Prime 23531 := by norm_num
private theorem certP4141457 : Nat.Prime 4141457 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 11, 23531]
  · decide
  · simp [certP2, certP11, certP23531]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP379 : Nat.Prime 379 := by norm_num
private theorem certP3187 : Nat.Prime 3187 := by norm_num
private theorem certP26152523 : Nat.Prime 26152523 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 373, 3187]
  · decide
  · simp [certP2, certP11, certP373, certP3187]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1070475071437 : Nat.Prime 1070475071437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 379, 26152523]
  · decide
  · simp [certP2, certP3, certP379, certP26152523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1264 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1264*q^2) := by
  apply repeatCertificate 1264 2 632 241127 624 165675008 7 [(5,1), (73,1), (173,1), (28661,1), (4141457,1), (1070475071437,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP73, certP173, certP28661, certP4141457, certP1070475071437]
  · decide +kernel
private theorem certP14891 : Nat.Prime 14891 := by norm_num
private theorem certP2501689 : Nat.Prime 2501689 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 7, 14891]
  · decide
  · simp [certP2, certP3, certP7, certP14891]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27551 : Nat.Prime 27551 := by norm_num
private theorem certP8089 : Nat.Prime 8089 := by norm_num
private theorem certP13729 : Nat.Prime 13729 := by norm_num
private theorem certP3738073634461 : Nat.Prime 3738073634461 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 11, 17, 8089, 13729]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP17, certP8089, certP13729]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP40783116014401864357 : Nat.Prime 40783116014401864357 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 11, 27551, 3738073634461]
  · decide
  · simp [certP2, certP3, certP11, certP27551, certP3738073634461]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1265 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1265*q^2) := by
  apply repeatCertificate 1265 1 1265 482254 880 57877703125 6 [(2,4), (2501689,1), (40783116014401864357,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2501689, certP40783116014401864357]
  · decide +kernel
private theorem certP5209 : Nat.Prime 5209 := by norm_num
private theorem certP2383 : Nat.Prime 2383 := by norm_num
private theorem certP521314613 : Nat.Prime 521314613 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 13, 601, 2383]
  · decide
  · simp [certP2, certP7, certP13, certP601, certP2383]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP334637 : Nat.Prime 334637 := by norm_num
private theorem certP164057 : Nat.Prime 164057 := by norm_num
private theorem certP4521949517125566903887 : Nat.Prime 4521949517125566903887 := by
  apply prime_of_lucas_residues _ 5 [2, 79, 521314613, 334637, 164057]
  · decide
  · simp [certP2, certP79, certP521314613, certP334637, certP164057]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9803586553128229047627017 : Nat.Prime 9803586553128229047627017 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 271, 4521949517125566903887]
  · decide
  · simp [certP2, certP271, certP4521949517125566903887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1266 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1266*q^2) := by
  apply repeatCertificate 1266 2 633 241127 420 51273 5 [(2,4), (17,1), (5209,1), (9803586553128229047627017,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP5209, certP9803586553128229047627017]
  · decide +kernel
private theorem certP2137 : Nat.Prime 2137 := by norm_num
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP811 : Nat.Prime 811 := by norm_num
private theorem certP1206157 : Nat.Prime 1206157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 83, 173]
  · decide
  · simp [certP2, certP3, certP7, certP83, certP173]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33258573119 : Nat.Prime 33258573119 := by
  apply prime_of_lucas_residues _ 7 [2, 17, 811, 1206157]
  · decide
  · simp [certP2, certP17, certP811, certP1206157]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP874796851119744309199 : Nat.Prime 874796851119744309199 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 13, 23, 89, 257, 641, 33258573119]
  · decide
  · simp [certP2, certP3, certP13, certP23, certP89, certP257, certP641, certP33258573119]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1253324947786662150766644097 : Nat.Prime 1253324947786662150766644097 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 2, 2, 3, 7, 13, 41, 874796851119744309199]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP41, certP874796851119744309199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP105279295614079620664398104149 : Nat.Prime 105279295614079620664398104149 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 7, 1253324947786662150766644097]
  · decide
  · simp [certP2, certP3, certP7, certP1253324947786662150766644097]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1267 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1267*q^2) := by
  apply repeatCertificate 1267 1 1267 482254 1080 1267 1 [(2,4), (37,1), (2137,1), (105279295614079620664398104149,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP2137, certP105279295614079620664398104149]
  · decide +kernel
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP1613 : Nat.Prime 1613 := by norm_num
private theorem certP3109 : Nat.Prime 3109 := by norm_num
private theorem certP4373 : Nat.Prime 4373 := by norm_num
private theorem certP359 : Nat.Prime 359 := by norm_num
private theorem certP563 : Nat.Prime 563 := by norm_num
private theorem certP109951649 : Nat.Prime 109951649 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 17, 359, 563]
  · decide
  · simp [certP2, certP17, certP359, certP563]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9383655037978733 : Nat.Prime 9383655037978733 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 17, 41, 4373, 109951649]
  · decide
  · simp [certP2, certP7, certP17, certP41, certP4373, certP109951649]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1268 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1268*q^2) := by
  apply repeatCertificate 1268 2 634 241127 632 162304 9 [(13,1), (97,1), (241,1), (593,1), (1613,1), (3109,1), (9383655037978733,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP97, certP241, certP593, certP1613, certP3109, certP9383655037978733]
  · decide +kernel
private theorem certP10433 : Nat.Prime 10433 := by norm_num
private theorem certP60083 : Nat.Prime 60083 := by norm_num
private theorem certP8651953 : Nat.Prime 8651953 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 60083]
  · decide
  · simp [certP2, certP3, certP60083]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP547 : Nat.Prime 547 := by norm_num
private theorem certP70009 : Nat.Prime 70009 := by norm_num
private theorem certP229769539 : Nat.Prime 229769539 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 547, 70009]
  · decide
  · simp [certP2, certP3, certP547, certP70009]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1026610300253 : Nat.Prime 1026610300253 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1117, 229769539]
  · decide
  · simp [certP2, certP1117, certP229769539]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1269 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1269*q^2) := by
  apply repeatCertificate 1269 1 1269 482254 828 8325909 4 [(2,4), (5,2), (29,1), (61,1), (149,1), (10433,1), (8651953,1), (1026610300253,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP29, certP61, certP149, certP10433, certP8651953, certP1026610300253]
  · decide +kernel
private theorem certP1399 : Nat.Prime 1399 := by norm_num
private theorem certP58427 : Nat.Prime 58427 := by norm_num
private theorem certP203040602533 : Nat.Prime 203040602533 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 23, 1399, 58427]
  · decide
  · simp [certP2, certP3, certP23, certP1399, certP58427]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2381 : Nat.Prime 2381 := by norm_num
private theorem certP15901 : Nat.Prime 15901 := by norm_num
private theorem certP49752952467721 : Nat.Prime 49752952467721 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 5, 47, 233, 2381, 15901]
  · decide
  · simp [certP2, certP3, certP5, certP47, certP233, certP2381, certP15901]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6567389725739173 : Nat.Prime 6567389725739173 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 11, 49752952467721]
  · decide
  · simp [certP2, certP3, certP11, certP49752952467721]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP449288265917268303277 : Nat.Prime 449288265917268303277 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 5701, 6567389725739173]
  · decide
  · simp [certP2, certP3, certP5701, certP6567389725739173]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1270 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1270*q^2) := by
  apply repeatCertificate 1270 2 635 241127 504 635 1 [(2,4), (203040602533,1), (449288265917268303277,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP203040602533, certP449288265917268303277]
  · decide +kernel
private theorem certP521 : Nat.Prime 521 := by norm_num
private theorem certP433 : Nat.Prime 433 := by norm_num
private theorem certP22541 : Nat.Prime 22541 := by norm_num
private theorem certP886591 : Nat.Prime 886591 := by norm_num
private theorem certP103840229610277 : Nat.Prime 103840229610277 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 433, 22541, 886591]
  · decide
  · simp [certP2, certP3, certP433, certP22541, certP886591]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP520571 : Nat.Prime 520571 := by norm_num
private theorem certP6883 : Nat.Prime 6883 := by norm_num
private theorem certP23897777 : Nat.Prime 23897777 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 7, 31, 6883]
  · decide
  · simp [certP2, certP7, certP31, certP6883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP212931421203136373 : Nat.Prime 212931421203136373 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 389, 520571, 23897777]
  · decide
  · simp [certP2, certP11, certP389, certP520571, certP23897777]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1271 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1271*q^2) := by
  apply repeatCertificate 1271 1 1271 482254 1200 1271 1 [(2,4), (521,1), (103840229610277,1), (212931421203136373,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP521, certP103840229610277, certP212931421203136373]
  · decide +kernel
private theorem certP1249 : Nat.Prime 1249 := by norm_num
private theorem certP2371 : Nat.Prime 2371 := by norm_num
private theorem certP25037 : Nat.Prime 25037 := by norm_num
private theorem certP2797 : Nat.Prime 2797 := by norm_num
private theorem certP10516721 : Nat.Prime 10516721 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 5, 47, 2797]
  · decide
  · simp [certP2, certP5, certP47, certP2797]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1053228574709 : Nat.Prime 1053228574709 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 25037, 10516721]
  · decide
  · simp [certP2, certP25037, certP10516721]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5453895612186925177 : Nat.Prime 5453895612186925177 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 7, 13, 2371, 1053228574709]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP2371, certP1053228574709]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1272 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1272*q^2) := by
  apply repeatCertificate 1272 2 636 241127 416 2605056 7 [(1249,1), (4993,1), (8089,1), (5453895612186925177,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP1249, certP4993, certP8089, certP5453895612186925177]
  · decide +kernel
private theorem certP1201 : Nat.Prime 1201 := by norm_num
private theorem certP4637 : Nat.Prime 4637 := by norm_num
private theorem certP1789 : Nat.Prime 1789 := by norm_num
private theorem certP1016153 : Nat.Prime 1016153 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 71, 1789]
  · decide
  · simp [certP2, certP71, certP1789]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8162051 : Nat.Prime 8162051 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 5, 13, 29, 433]
  · decide
  · simp [certP2, certP5, certP13, certP29, certP433]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16324103 : Nat.Prime 16324103 := by
  apply prime_of_lucas_residues _ 5 [2, 8162051]
  · decide
  · simp [certP2, certP8162051]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9623 : Nat.Prime 9623 := by norm_num
private theorem certP209242513 : Nat.Prime 209242513 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 151, 9623]
  · decide
  · simp [certP2, certP3, certP151, certP9623]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP36408197263 : Nat.Prime 36408197263 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 29, 209242513]
  · decide
  · simp [certP2, certP3, certP29, certP209242513]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP40359795305544390832661647137949 : Nat.Prime 40359795305544390832661647137949 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1201, 4637, 1016153, 16324103, 36408197263]
  · decide
  · simp [certP2, certP3, certP1201, certP4637, certP1016153, certP16324103, certP36408197263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1273 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1273*q^2) := by
  apply repeatCertificate 1273 1 1273 482254 1188 1273 1 [(2,4), (277,1), (40359795305544390832661647137949,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP277, certP40359795305544390832661647137949]
  · decide +kernel
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP251 : Nat.Prime 251 := by norm_num
private theorem certP134857 : Nat.Prime 134857 := by norm_num
private theorem certP473887499 : Nat.Prime 473887499 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 251, 134857]
  · decide
  · simp [certP2, certP7, certP251, certP134857]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1131643347613 : Nat.Prime 1131643347613 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 199, 473887499]
  · decide
  · simp [certP2, certP3, certP199, certP473887499]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP273233 : Nat.Prime 273233 := by norm_num
private theorem certP7937965117 : Nat.Prime 7937965117 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 3, 269, 273233]
  · decide
  · simp [certP2, certP3, certP269, certP273233]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1460585581529 : Nat.Prime 1460585581529 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 23, 7937965117]
  · decide
  · simp [certP2, certP23, certP7937965117]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1274 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1274*q^2) := by
  apply repeatCertificate 1274 2 637 241127 504 1529437 3 [(2,4), (5,1), (41,1), (113,1), (1131643347613,1), (1460585581529,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP41, certP113, certP1131643347613, certP1460585581529]
  · decide +kernel
private theorem certP6269 : Nat.Prime 6269 := by norm_num
private theorem certP9733 : Nat.Prime 9733 := by norm_num
private theorem certP99510193 : Nat.Prime 99510193 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 71, 9733]
  · decide
  · simp [certP2, certP3, certP71, certP9733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP597061159 : Nat.Prime 597061159 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 99510193]
  · decide
  · simp [certP2, certP3, certP99510193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2388244637 : Nat.Prime 2388244637 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 597061159]
  · decide
  · simp [certP2, certP597061159]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2281 : Nat.Prime 2281 := by norm_num
private theorem certP19379 : Nat.Prime 19379 := by norm_num
private theorem certP109541 : Nat.Prime 109541 := by norm_num
private theorem certP63683851171 : Nat.Prime 63683851171 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 19379, 109541]
  · decide
  · simp [certP2, certP3, certP5, certP19379, certP109541]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP240555303646860457 : Nat.Prime 240555303646860457 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 23, 2281, 63683851171]
  · decide
  · simp [certP2, certP3, certP23, certP2281, certP63683851171]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1275 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1275*q^2) := by
  apply repeatCertificate 1275 1 1275 482254 640 796875 3 [(2,4), (6269,1), (2388244637,1), (240555303646860457,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP6269, certP2388244637, certP240555303646860457]
  · decide +kernel
private theorem certP191 : Nat.Prime 191 := by norm_num
private theorem certP1123081 : Nat.Prime 1123081 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 3, 5, 7, 7, 191]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17969297 : Nat.Prime 17969297 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 1123081]
  · decide
  · simp [certP2, certP1123081]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP36871 : Nat.Prime 36871 := by norm_num
private theorem certP30897899 : Nat.Prime 30897899 := by
  apply prime_of_lucas_residues _ 2 [2, 419, 36871]
  · decide
  · simp [certP2, certP419, certP36871]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2297 : Nat.Prime 2297 := by norm_num
private theorem certP49993 : Nat.Prime 49993 := by norm_num
private theorem certP689003527 : Nat.Prime 689003527 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 2297, 49993]
  · decide
  · simp [certP2, certP3, certP2297, certP49993]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17797404520275850229 : Nat.Prime 17797404520275850229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 19, 30897899, 689003527]
  · decide
  · simp [certP2, certP11, certP19, certP30897899, certP689003527]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1276 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1276*q^2) := by
  apply repeatCertificate 1276 2 638 241127 560 163328 9 [(13,1), (17,1), (97,1), (17969297,1), (17797404520275850229,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP17, certP97, certP17969297, certP17797404520275850229]
  · decide +kernel
private theorem certP2969 : Nat.Prime 2969 := by norm_num
private theorem certP3727 : Nat.Prime 3727 := by norm_num
private theorem certP4621481 : Nat.Prime 4621481 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 31, 3727]
  · decide
  · simp [certP2, certP5, certP31, certP3727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP892763 : Nat.Prime 892763 := by norm_num
private theorem certP5356579 : Nat.Prime 5356579 := by
  apply prime_of_lucas_residues _ 10 [2, 3, 892763]
  · decide
  · simp [certP2, certP3, certP892763]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP96418423 : Nat.Prime 96418423 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5356579]
  · decide
  · simp [certP2, certP3, certP5356579]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP426311 : Nat.Prime 426311 := by norm_num
private theorem certP34104881 : Nat.Prime 34104881 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 426311]
  · decide
  · simp [certP2, certP5, certP426311]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP171274712383 : Nat.Prime 171274712383 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 3, 31, 34104881]
  · decide
  · simp [certP2, certP3, certP31, certP34104881]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24969224953634117197609 : Nat.Prime 24969224953634117197609 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 3, 7, 96418423, 171274712383]
  · decide
  · simp [certP2, certP3, certP7, certP96418423, certP171274712383]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1277 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1277*q^2) := by
  apply repeatCertificate 1277 1 1277 482254 1276 1277 1 [(2,4), (41,1), (2969,1), (4621481,1), (24969224953634117197609,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP2969, certP4621481, certP24969224953634117197609]
  · decide +kernel
private theorem certP5981 : Nat.Prime 5981 := by norm_num
private theorem certP1597 : Nat.Prime 1597 := by norm_num
private theorem certP66939853 : Nat.Prime 66939853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 499, 1597]
  · decide
  · simp [certP2, certP3, certP7, certP499, certP1597]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP101719 : Nat.Prime 101719 := by norm_num
private theorem certP16921 : Nat.Prime 16921 := by norm_num
private theorem certP102841 : Nat.Prime 102841 := by norm_num
private theorem certP20882070733 : Nat.Prime 20882070733 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 16921, 102841]
  · decide
  · simp [certP2, certP3, certP16921, certP102841]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2226060313828748297 : Nat.Prime 2226060313828748297 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 131, 101719, 20882070733]
  · decide
  · simp [certP2, certP131, certP101719, certP20882070733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1278 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1278*q^2) := by
  apply repeatCertificate 1278 2 639 241127 420 51759 3 [(2,4), (5981,1), (66939853,1), (2226060313828748297,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5981, certP66939853, certP2226060313828748297]
  · decide +kernel
private theorem certP19013 : Nat.Prime 19013 := by norm_num
private theorem certP457 : Nat.Prime 457 := by norm_num
private theorem certP5354213 : Nat.Prime 5354213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 29, 101, 457]
  · decide
  · simp [certP2, certP29, certP101, certP457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP648199 : Nat.Prime 648199 := by norm_num
private theorem certP1093 : Nat.Prime 1093 := by norm_num
private theorem certP7717 : Nat.Prime 7717 := by norm_num
private theorem certP1754413649 : Nat.Prime 1754413649 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 13, 1093, 7717]
  · decide
  · simp [certP2, certP13, certP1093, certP7717]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP52632409471 : Nat.Prime 52632409471 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 5, 1754413649]
  · decide
  · simp [certP2, certP3, certP5, certP1754413649]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30022322164289601521 : Nat.Prime 30022322164289601521 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 11, 648199, 52632409471]
  · decide
  · simp [certP2, certP5, certP11, certP648199, certP52632409471]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1279 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1279*q^2) := by
  apply repeatCertificate 1279 1 1279 482254 1278 1279 1 [(2,4), (5,3), (37,1), (19013,1), (5354213,1), (30022322164289601521,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP37, certP19013, certP5354213, certP30022322164289601521]
  · decide +kernel
private theorem certP971 : Nat.Prime 971 := by norm_num
private theorem certP22699 : Nat.Prime 22699 := by norm_num
private theorem certP40639 : Nat.Prime 40639 := by norm_num
private theorem certP37619953804903 : Nat.Prime 37619953804903 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 7, 971, 22699, 40639]
  · decide
  · simp [certP2, certP3, certP7, certP971, certP22699, certP40639]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP300207231363125941 : Nat.Prime 300207231363125941 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 7, 19, 37619953804903]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP19, certP37619953804903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP355001055231523687751321 : Nat.Prime 355001055231523687751321 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 17, 37, 47, 300207231363125941]
  · decide
  · simp [certP2, certP5, certP17, certP37, certP47, certP300207231363125941]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1280 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1280*q^2) := by
  apply repeatCertificate 1280 2 640 241127 512 2748779069440 6 [(355001055231523687751321,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP355001055231523687751321]
  · decide +kernel
theorem range1217_1280 (s : ℕ) (lo : 1217 ≤ s) (hi : s ≤ 1280) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row1217
  · exact row1218
  · exact row1219
  · exact row1220
  · exact row1221
  · exact row1222
  · exact row1223
  · exact row1224
  · exact row1225
  · exact row1226
  · exact row1227
  · exact row1228
  · exact row1229
  · exact row1230
  · exact row1231
  · exact row1232
  · exact row1233
  · exact row1234
  · exact row1235
  · exact row1236
  · exact row1237
  · exact row1238
  · exact row1239
  · exact row1240
  · exact row1241
  · exact row1242
  · exact row1243
  · exact row1244
  · exact row1245
  · exact row1246
  · exact row1247
  · exact row1248
  · exact row1249
  · exact row1250
  · exact row1251
  · exact row1252
  · exact row1253
  · exact row1254
  · exact row1255
  · exact row1256
  · exact row1257
  · exact row1258
  · exact row1259
  · exact row1260
  · exact row1261
  · exact row1262
  · exact row1263
  · exact row1264
  · exact row1265
  · exact row1266
  · exact row1267
  · exact row1268
  · exact row1269
  · exact row1270
  · exact row1271
  · exact row1272
  · exact row1273
  · exact row1274
  · exact row1275
  · exact row1276
  · exact row1277
  · exact row1278
  · exact row1279
  · exact row1280
end TotientCounterexample.RepeatedRange_1217_1280
#print axioms TotientCounterexample.RepeatedRange_1217_1280.range1217_1280
