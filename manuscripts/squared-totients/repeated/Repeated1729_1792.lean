import Repeated
namespace TotientCounterexample.RepeatedRange_1729_1792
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
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP4099 : Nat.Prime 4099 := by norm_num
private theorem certP283861 : Nat.Prime 283861 := by norm_num
private theorem certP584723 : Nat.Prime 584723 := by norm_num
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP227 : Nat.Prime 227 := by norm_num
private theorem certP467 : Nat.Prime 467 := by norm_num
private theorem certP27457 : Nat.Prime 27457 := by norm_num
private theorem certP64035160487 : Nat.Prime 64035160487 := by
  apply prime_of_lucas_residues _ 5 [2, 11, 227, 467, 27457]
  · decide
  · simp [certP2, certP11, certP227, certP467, certP27457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP48871634483678401 : Nat.Prime 48871634483678401 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 53, 64035160487]
  · decide
  · simp [certP2, certP3, certP5, certP53, certP64035160487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP797998232647230784491403430198329 : Nat.Prime 797998232647230784491403430198329 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 4099, 283861, 584723, 48871634483678401]
  · decide
  · simp [certP2, certP3, certP4099, certP283861, certP584723, certP48871634483678401]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1729 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1729*q^2) := by
  apply repeatCertificate 1729 1 1729 482254 1296 1729 1 [(2,4), (5,2), (797998232647230784491403430198329,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP797998232647230784491403430198329]
  · decide +kernel
private theorem certP39877 : Nat.Prime 39877 := by norm_num
private theorem certP443 : Nat.Prime 443 := by norm_num
private theorem certP7177 : Nat.Prime 7177 := by norm_num
private theorem certP91997 : Nat.Prime 91997 := by norm_num
private theorem certP1320524939 : Nat.Prime 1320524939 := by
  apply prime_of_lucas_residues _ 2 [2, 7177, 91997]
  · decide
  · simp [certP2, certP7177, certP91997]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28079642302897 : Nat.Prime 28079642302897 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 443, 1320524939]
  · decide
  · simp [certP2, certP3, certP443, certP1320524939]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP16447 : Nat.Prime 16447 := by norm_num
private theorem certP97387 : Nat.Prime 97387 := by norm_num
private theorem certP192206878681 : Nat.Prime 192206878681 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 3, 5, 16447, 97387]
  · decide
  · simp [certP2, certP3, certP5, certP16447, certP97387]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1153241272087 : Nat.Prime 1153241272087 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 192206878681]
  · decide
  · simp [certP2, certP3, certP192206878681]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP281390870389229 : Nat.Prime 281390870389229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 61, 1153241272087]
  · decide
  · simp [certP2, certP61, certP1153241272087]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1730 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1730*q^2) := by
  apply repeatCertificate 1730 2 865 241127 688 865 1 [(2,4), (39877,1), (28079642302897,1), (281390870389229,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP39877, certP28079642302897, certP281390870389229]
  · decide +kernel
private theorem certP701 : Nat.Prime 701 := by norm_num
private theorem certP389173 : Nat.Prime 389173 := by norm_num
private theorem certP14010229 : Nat.Prime 14010229 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 389173]
  · decide
  · simp [certP2, certP3, certP389173]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP181141 : Nat.Prime 181141 := by norm_num
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP331 : Nat.Prime 331 := by norm_num
private theorem certP1151 : Nat.Prime 1151 := by norm_num
private theorem certP1579 : Nat.Prime 1579 := by norm_num
private theorem certP333069504538333 : Nat.Prime 333069504538333 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 29, 37, 43, 331, 1151, 1579]
  · decide
  · simp [certP2, certP3, certP29, certP37, certP43, certP331, certP1151, certP1579]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18341093108959766097713 : Nat.Prime 18341093108959766097713 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 19, 181141, 333069504538333]
  · decide
  · simp [certP2, certP19, certP181141, certP333069504538333]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1731 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1731*q^2) := by
  apply repeatCertificate 1731 1 1731 482254 1152 140211 5 [(2,4), (701,1), (14010229,1), (18341093108959766097713,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP701, certP14010229, certP18341093108959766097713]
  · decide +kernel
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP6529 : Nat.Prime 6529 := by norm_num
private theorem certP1201337 : Nat.Prime 1201337 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 23, 6529]
  · decide
  · simp [certP2, certP23, certP6529]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP355595753 : Nat.Prime 355595753 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 37, 1201337]
  · decide
  · simp [certP2, certP37, certP1201337]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8501 : Nat.Prime 8501 := by norm_num
private theorem certP9351101 : Nat.Prime 9351101 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 5, 11, 8501]
  · decide
  · simp [certP2, certP5, certP11, certP8501]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP74808809 : Nat.Prime 74808809 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 9351101]
  · decide
  · simp [certP2, certP9351101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1795411417 : Nat.Prime 1795411417 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 74808809]
  · decide
  · simp [certP2, certP3, certP74808809]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2861 : Nat.Prime 2861 := by norm_num
private theorem certP868891 : Nat.Prime 868891 := by norm_num
private theorem certP19887177209 : Nat.Prime 19887177209 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2861, 868891]
  · decide
  · simp [certP2, certP2861, certP868891]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1732 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1732*q^2) := by
  apply repeatCertificate 1732 2 866 241127 864 221696 9 [(17,1), (137,1), (355595753,1), (1795411417,1), (19887177209,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP137, certP355595753, certP1795411417, certP19887177209]
  · decide +kernel
private theorem certP17137 : Nat.Prime 17137 := by norm_num
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP142223 : Nat.Prime 142223 := by norm_num
private theorem certP110365049 : Nat.Prime 110365049 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 97, 142223]
  · decide
  · simp [certP2, certP97, certP142223]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1789 : Nat.Prime 1789 := by norm_num
private theorem certP119813 : Nat.Prime 119813 := by norm_num
private theorem certP1714763657 : Nat.Prime 1714763657 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 1789, 119813]
  · decide
  · simp [certP2, certP1789, certP119813]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3881 : Nat.Prime 3881 := by norm_num
private theorem certP435571 : Nat.Prime 435571 := by norm_num
private theorem certP114950671469 : Nat.Prime 114950671469 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 3881, 435571]
  · decide
  · simp [certP2, certP17, certP3881, certP435571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14713685948033 : Nat.Prime 14713685948033 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 114950671469]
  · decide
  · simp [certP2, certP114950671469]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1733 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1733*q^2) := by
  apply repeatCertificate 1733 1 1733 482254 1732 1733 1 [(2,4), (17137,1), (110365049,1), (1714763657,1), (14713685948033,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17137, certP110365049, certP1714763657, certP14713685948033]
  · decide +kernel
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP1109 : Nat.Prime 1109 := by norm_num
private theorem certP6949 : Nat.Prime 6949 := by norm_num
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP19433 : Nat.Prime 19433 := by norm_num
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP3707497 : Nat.Prime 3707497 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 13, 17, 233]
  · decide
  · simp [certP2, certP3, certP13, certP17, certP233]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11383550693759 : Nat.Prime 11383550693759 := by
  apply prime_of_lucas_residues _ 17 [2, 79, 19433, 3707497]
  · decide
  · simp [certP2, certP79, certP19433, certP3707497]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22767101387519 : Nat.Prime 22767101387519 := by
  apply prime_of_lucas_residues _ 11 [2, 11383550693759]
  · decide
  · simp [certP2, certP11383550693759]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8651498527257221 : Nat.Prime 8651498527257221 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 19, 22767101387519]
  · decide
  · simp [certP2, certP5, certP19, certP22767101387519]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1734 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1734*q^2) := by
  apply repeatCertificate 1734 2 867 241127 544 72412707 3 [(2,4), (5,1), (53,1), (157,1), (1109,1), (6949,1), (8651498527257221,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP53, certP157, certP1109, certP6949, certP8651498527257221]
  · decide +kernel
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP281993 : Nat.Prime 281993 := by norm_num
private theorem certP41170979 : Nat.Prime 41170979 := by
  apply prime_of_lucas_residues _ 2 [2, 73, 281993]
  · decide
  · simp [certP2, certP73, certP281993]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3643 : Nat.Prime 3643 := by norm_num
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP98081 : Nat.Prime 98081 := by norm_num
private theorem certP203669 : Nat.Prime 203669 := by norm_num
private theorem certP1579107478890451 : Nat.Prime 1579107478890451 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 5, 17, 31, 98081, 203669]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP31, certP98081, certP203669]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP195591410550329041763 : Nat.Prime 195591410550329041763 := by
  apply prime_of_lucas_residues _ 2 [2, 17, 3643, 1579107478890451]
  · decide
  · simp [certP2, certP17, certP3643, certP1579107478890451]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27282513233306940728091451170077 : Nat.Prime 27282513233306940728091451170077 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 11, 11, 41170979, 195591410550329041763]
  · decide
  · simp [certP2, certP7, certP11, certP41170979, certP195591410550329041763]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1855210899864871969510218679565237 : Nat.Prime 1855210899864871969510218679565237 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 27282513233306940728091451170077]
  · decide
  · simp [certP2, certP17, certP27282513233306940728091451170077]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1735 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1735*q^2) := by
  apply repeatCertificate 1735 1 1735 482254 1384 1735 1 [(2,4), (13,1), (1855210899864871969510218679565237,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP1855210899864871969510218679565237]
  · decide +kernel
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP139 : Nat.Prime 139 := by norm_num
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP2500889 : Nat.Prime 2500889 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 139, 173]
  · decide
  · simp [certP2, certP13, certP139, certP173]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1100391161 : Nat.Prime 1100391161 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 11, 2500889]
  · decide
  · simp [certP2, certP5, certP11, certP2500889]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13204693933 : Nat.Prime 13204693933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1100391161]
  · decide
  · simp [certP2, certP3, certP1100391161]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP316912654393 : Nat.Prime 316912654393 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 13204693933]
  · decide
  · simp [certP2, certP3, certP13204693933]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP5101 : Nat.Prime 5101 := by norm_num
private theorem certP8837 : Nat.Prime 8837 := by norm_num
private theorem certP673458402781 : Nat.Prime 673458402781 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 3, 3, 5, 83, 5101, 8837]
  · decide
  · simp [certP2, certP3, certP5, certP83, certP5101, certP8837]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1736 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1736*q^2) := by
  apply repeatCertificate 1736 2 868 241127 720 3555328 7 [(13,1), (37,1), (41,1), (317,1), (316912654393,1), (673458402781,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP37, certP41, certP317, certP316912654393, certP673458402781]
  · decide +kernel
private theorem certP941 : Nat.Prime 941 := by norm_num
private theorem certP1319 : Nat.Prime 1319 := by norm_num
private theorem certP3119 : Nat.Prime 3119 := by norm_num
private theorem certP4231 : Nat.Prime 4231 := by norm_num
private theorem certP3879767767 : Nat.Prime 3879767767 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 7, 3119, 4231]
  · decide
  · simp [certP2, certP3, certP7, certP3119, certP4231]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP41719 : Nat.Prime 41719 := by norm_num
private theorem certP302045561 : Nat.Prime 302045561 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 181, 41719]
  · decide
  · simp [certP2, certP5, certP181, certP41719]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24731073396098134184849 : Nat.Prime 24731073396098134184849 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 1319, 3879767767, 302045561]
  · decide
  · simp [certP2, certP1319, certP3879767767, certP302045561]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1737 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1737*q^2) := by
  apply repeatCertificate 1737 1 1737 482254 1152 11396457 5 [(2,4), (137,1), (701,1), (941,1), (24731073396098134184849,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP137, certP701, certP941, certP24731073396098134184849]
  · decide +kernel
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP6481 : Nat.Prime 6481 := by norm_num
private theorem certP664109 : Nat.Prime 664109 := by norm_num
private theorem certP610980281 : Nat.Prime 610980281 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 23, 664109]
  · decide
  · simp [certP2, certP5, certP23, certP664109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP401 : Nat.Prime 401 := by norm_num
private theorem certP827 : Nat.Prime 827 := by norm_num
private theorem certP2767 : Nat.Prime 2767 := by norm_num
private theorem certP329516497 : Nat.Prime 329516497 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 827, 2767]
  · decide
  · simp [certP2, certP3, certP827, certP2767]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1318065989 : Nat.Prime 1318065989 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 329516497]
  · decide
  · simp [certP2, certP329516497]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP348839344648741 : Nat.Prime 348839344648741 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 5, 11, 401, 1318065989]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP401, certP1318065989]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP665585469589797829 : Nat.Prime 665585469589797829 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 53, 348839344648741]
  · decide
  · simp [certP2, certP3, certP53, certP348839344648741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1738 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1738*q^2) := by
  apply repeatCertificate 1738 2 869 241127 780 869 1 [(2,4), (149,1), (6481,1), (610980281,1), (665585469589797829,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP149, certP6481, certP610980281, certP665585469589797829]
  · decide +kernel
private theorem certP4201 : Nat.Prime 4201 := by norm_num
private theorem certP21517 : Nat.Prime 21517 := by norm_num
private theorem certP10079 : Nat.Prime 10079 := by norm_num
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP38299 : Nat.Prime 38299 := by norm_num
private theorem certP166294259 : Nat.Prime 166294259 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 167, 38299]
  · decide
  · simp [certP2, certP13, certP167, certP38299]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP757699 : Nat.Prime 757699 := by norm_num
private theorem certP1516913399 : Nat.Prime 1516913399 := by
  apply prime_of_lucas_residues _ 7 [2, 7, 11, 13, 757699]
  · decide
  · simp [certP2, certP7, certP11, certP13, certP757699]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP913181866199 : Nat.Prime 913181866199 := by
  apply prime_of_lucas_residues _ 13 [2, 7, 43, 1516913399]
  · decide
  · simp [certP2, certP7, certP43, certP1516913399]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18366788555495648444180869 : Nat.Prime 18366788555495648444180869 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 10079, 166294259, 913181866199]
  · decide
  · simp [certP2, certP3, certP10079, certP166294259, certP913181866199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1739 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1739*q^2) := by
  apply repeatCertificate 1739 1 1739 482254 1656 1739 1 [(2,4), (5,2), (4201,1), (21517,1), (18366788555495648444180869,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP4201, certP21517, certP18366788555495648444180869]
  · decide +kernel
private theorem certP59333 : Nat.Prime 59333 := by norm_num
private theorem certP42649 : Nat.Prime 42649 := by norm_num
private theorem certP4776689 : Nat.Prime 4776689 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 42649]
  · decide
  · simp [certP2, certP7, certP42649]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP91499 : Nat.Prime 91499 := by norm_num
private theorem certP169307 : Nat.Prime 169307 := by norm_num
private theorem certP45606743992193 : Nat.Prime 45606743992193 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 23, 91499, 169307]
  · decide
  · simp [certP2, certP23, certP91499, certP169307]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13682023197657901 : Nat.Prime 13682023197657901 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 45606743992193]
  · decide
  · simp [certP2, certP3, certP5, certP45606743992193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3283685567437896241 : Nat.Prime 3283685567437896241 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 3, 5, 13682023197657901]
  · decide
  · simp [certP2, certP3, certP5, certP13682023197657901]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1740 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1740*q^2) := by
  apply repeatCertificate 1740 2 870 241127 448 222720 9 [(13,1), (59333,1), (4776689,1), (3283685567437896241,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP59333, certP4776689, certP3283685567437896241]
  · decide +kernel
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP620827 : Nat.Prime 620827 := by norm_num
private theorem certP1706032596001 : Nat.Prime 1706032596001 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 5, 5, 5, 229, 620827]
  · decide
  · simp [certP2, certP3, certP5, certP229, certP620827]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP540989 : Nat.Prime 540989 := by norm_num
private theorem certP1081979 : Nat.Prime 1081979 := by
  apply prime_of_lucas_residues _ 2 [2, 540989]
  · decide
  · simp [certP2, certP540989]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP86558321 : Nat.Prime 86558321 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 5, 1081979]
  · decide
  · simp [certP2, certP5, certP1081979]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP51511 : Nat.Prime 51511 := by norm_num
private theorem certP42342043 : Nat.Prime 42342043 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 137, 51511]
  · decide
  · simp [certP2, certP3, certP137, certP51511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28491560099481962153521 : Nat.Prime 28491560099481962153521 := by
  apply prime_of_lucas_residues _ 26 [2, 2, 2, 2, 3, 3, 3, 5, 59, 61, 86558321, 42342043]
  · decide
  · simp [certP2, certP3, certP5, certP59, certP61, certP86558321, certP42342043]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1741 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1741*q^2) := by
  apply repeatCertificate 1741 1 1741 482254 1740 1741 1 [(2,4), (1706032596001,1), (28491560099481962153521,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1706032596001, certP28491560099481962153521]
  · decide +kernel
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP3049 : Nat.Prime 3049 := by norm_num
private theorem certP27241 : Nat.Prime 27241 := by norm_num
private theorem certP77146513 : Nat.Prime 77146513 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 59, 27241]
  · decide
  · simp [certP2, certP3, certP59, certP27241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP925758157 : Nat.Prime 925758157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 77146513]
  · decide
  · simp [certP2, certP3, certP77146513]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP367 : Nat.Prime 367 := by norm_num
private theorem certP383 : Nat.Prime 383 := by norm_num
private theorem certP2064371 : Nat.Prime 2064371 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 7, 7, 11, 383]
  · decide
  · simp [certP2, certP5, certP7, certP11, certP383]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4128743 : Nat.Prime 4128743 := by
  apply prime_of_lucas_residues _ 5 [2, 2064371]
  · decide
  · simp [certP2, certP2064371]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2382539 : Nat.Prime 2382539 := by
  apply prime_of_lucas_residues _ 2 [2, 59, 61, 331]
  · decide
  · simp [certP2, certP59, certP61, certP331]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14440556308724237 : Nat.Prime 14440556308724237 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 367, 4128743, 2382539]
  · decide
  · simp [certP2, certP367, certP4128743, certP2382539]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1742 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1742*q^2) := by
  apply repeatCertificate 1742 2 871 241127 792 871 1 [(2,4), (37,1), (269,1), (3049,1), (925758157,1), (14440556308724237,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP269, certP3049, certP925758157, certP14440556308724237]
  · decide +kernel
private theorem certP433 : Nat.Prime 433 := by norm_num
private theorem certP3433 : Nat.Prime 3433 := by norm_num
private theorem certP164893 : Nat.Prime 164893 := by norm_num
private theorem certP3767 : Nat.Prime 3767 := by norm_num
private theorem certP13331 : Nat.Prime 13331 := by norm_num
private theorem certP2008715081 : Nat.Prime 2008715081 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 3767, 13331]
  · decide
  · simp [certP2, certP5, certP3767, certP13331]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP4938779 : Nat.Prime 4938779 := by
  apply prime_of_lucas_residues _ 2 [2, 13, 41, 41, 113]
  · decide
  · simp [certP2, certP13, certP41, certP113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP253161811541 : Nat.Prime 253161811541 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 11, 233, 4938779]
  · decide
  · simp [certP2, certP5, certP11, certP233, certP4938779]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1743 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1743*q^2) := by
  apply repeatCertificate 1743 1 1743 482254 984 141183 5 [(2,4), (433,1), (3433,1), (164893,1), (2008715081,1), (253161811541,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP433, certP3433, certP164893, certP2008715081, certP253161811541]
  · decide +kernel
private theorem certP31769 : Nat.Prime 31769 := by norm_num
private theorem certP64969 : Nat.Prime 64969 := by norm_num
private theorem certP521 : Nat.Prime 521 := by norm_num
private theorem certP4768193 : Nat.Prime 4768193 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 11, 13, 521]
  · decide
  · simp [certP2, certP11, certP13, certP521]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15299 : Nat.Prime 15299 := by norm_num
private theorem certP1223921 : Nat.Prime 1223921 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 15299]
  · decide
  · simp [certP2, certP5, certP15299]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2447843 : Nat.Prime 2447843 := by
  apply prime_of_lucas_residues _ 2 [2, 1223921]
  · decide
  · simp [certP2, certP1223921]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6521053753 : Nat.Prime 6521053753 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 37, 2447843]
  · decide
  · simp [certP2, certP3, certP37, certP2447843]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1744 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1744*q^2) := by
  apply repeatCertificate 1744 2 872 241127 864 57147392 7 [(5,2), (73,1), (31769,1), (64969,1), (4768193,1), (6521053753,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP73, certP31769, certP64969, certP4768193, certP6521053753]
  · decide +kernel
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP809 : Nat.Prime 809 := by norm_num
private theorem certP4889 : Nat.Prime 4889 := by norm_num
private theorem certP833893 : Nat.Prime 833893 := by norm_num
private theorem certP3335573 : Nat.Prime 3335573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 833893]
  · decide
  · simp [certP2, certP833893]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1399 : Nat.Prime 1399 := by norm_num
private theorem certP844744181 : Nat.Prime 844744181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 19, 227, 1399]
  · decide
  · simp [certP2, certP5, certP7, certP19, certP227, certP1399]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP4931 : Nat.Prime 4931 := by norm_num
private theorem certP2073534811 : Nat.Prime 2073534811 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 107, 131, 4931]
  · decide
  · simp [certP2, certP3, certP5, certP107, certP131, certP4931]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21019277588318217493 : Nat.Prime 21019277588318217493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 844744181, 2073534811]
  · decide
  · simp [certP2, certP3, certP844744181, certP2073534811]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1745 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1745*q^2) := by
  apply repeatCertificate 1745 1 1745 482254 1392 1745 1 [(2,4), (89,1), (809,1), (4889,1), (3335573,1), (21019277588318217493,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP89, certP809, certP4889, certP3335573, certP21019277588318217493]
  · decide +kernel
private theorem certP3697 : Nat.Prime 3697 := by norm_num
private theorem certP3313 : Nat.Prime 3313 := by norm_num
private theorem certP31627 : Nat.Prime 31627 := by norm_num
private theorem certP1411180420469 : Nat.Prime 1411180420469 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 13, 37, 3313, 31627]
  · decide
  · simp [certP2, certP7, certP13, certP37, certP3313, certP31627]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP907 : Nat.Prime 907 := by norm_num
private theorem certP1231 : Nat.Prime 1231 := by norm_num
private theorem certP2511241 : Nat.Prime 2511241 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 17, 1231]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP1231]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1475946740377 : Nat.Prime 1475946740377 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 3, 3, 907, 2511241]
  · decide
  · simp [certP2, certP3, certP907, certP2511241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1746 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1746*q^2) := by
  apply repeatCertificate 1746 2 873 241127 576 5727753 5 [(2,4), (5,1), (3697,1), (1411180420469,1), (1475946740377,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP3697, certP1411180420469, certP1475946740377]
  · decide +kernel
private theorem certP4001 : Nat.Prime 4001 := by norm_num
private theorem certP679501 : Nat.Prime 679501 := by norm_num
private theorem certP903037 : Nat.Prime 903037 := by norm_num
private theorem certP2753 : Nat.Prime 2753 := by norm_num
private theorem certP7561 : Nat.Prime 7561 := by norm_num
private theorem certP640727 : Nat.Prime 640727 := by norm_num
private theorem certP116031986476181701 : Nat.Prime 116031986476181701 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 29, 2753, 7561, 640727]
  · decide
  · simp [certP2, certP3, certP5, certP29, certP2753, certP7561, certP640727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1747 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1747*q^2) := by
  apply repeatCertificate 1747 1 1747 482254 1746 1747 1 [(2,4), (173,1), (4001,1), (679501,1), (903037,1), (116031986476181701,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP173, certP4001, certP679501, certP903037, certP116031986476181701]
  · decide +kernel
private theorem certP2344973 : Nat.Prime 2344973 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 89, 941]
  · decide
  · simp [certP2, certP7, certP89, certP941]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP1002511 : Nat.Prime 1002511 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 5, 47, 79]
  · decide
  · simp [certP2, certP3, certP5, certP47, certP79]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP67427 : Nat.Prime 67427 := by norm_num
private theorem certP21576641 : Nat.Prime 21576641 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 5, 67427]
  · decide
  · simp [certP2, certP5, certP67427]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP43261639891103 : Nat.Prime 43261639891103 := by
  apply prime_of_lucas_residues _ 5 [2, 1002511, 21576641]
  · decide
  · simp [certP2, certP1002511, certP21576641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP56672748257344931 : Nat.Prime 56672748257344931 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 131, 43261639891103]
  · decide
  · simp [certP2, certP5, certP131, certP43261639891103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5100547343161043791 : Nat.Prime 5100547343161043791 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 5, 56672748257344931]
  · decide
  · simp [certP2, certP3, certP5, certP56672748257344931]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP112212041549542963403 : Nat.Prime 112212041549542963403 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 5100547343161043791]
  · decide
  · simp [certP2, certP11, certP5100547343161043791]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP623101803853861582479414745793 : Nat.Prime 623101803853861582479414745793 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 37, 2344973, 112212041549542963403]
  · decide
  · simp [certP2, certP37, certP2344973, certP112212041549542963403]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1748 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1748*q^2) := by
  apply repeatCertificate 1748 2 874 241127 792 223744 9 [(41,1), (623101803853861582479414745793,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP41, certP623101803853861582479414745793]
  · decide +kernel
private theorem certP112543 : Nat.Prime 112543 := by norm_num
private theorem certP4271 : Nat.Prime 4271 := by norm_num
private theorem certP199 : Nat.Prime 199 := by norm_num
private theorem certP256567 : Nat.Prime 256567 := by norm_num
private theorem certP130134166518731 : Nat.Prime 130134166518731 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 11, 17, 29, 47, 199, 256567]
  · decide
  · simp [certP2, certP5, certP11, certP17, certP29, certP47, certP199, certP256567]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP260268333037463 : Nat.Prime 260268333037463 := by
  apply prime_of_lucas_residues _ 5 [2, 130134166518731]
  · decide
  · simp [certP2, certP130134166518731]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP89011769898812347 : Nat.Prime 89011769898812347 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 19, 260268333037463]
  · decide
  · simp [certP2, certP3, certP19, certP260268333037463]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2064319131961403509820911 : Nat.Prime 2064319131961403509820911 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 5, 181, 4271, 89011769898812347]
  · decide
  · simp [certP2, certP3, certP5, certP181, certP4271, certP89011769898812347]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9292986722733289408230991466921 : Nat.Prime 9292986722733289408230991466921 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 112543, 2064319131961403509820911]
  · decide
  · simp [certP2, certP5, certP112543, certP2064319131961403509820911]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1749 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1749*q^2) := by
  apply repeatCertificate 1749 1 1749 482254 1040 1749 1 [(2,4), (17,1), (73,1), (9292986722733289408230991466921,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP73, certP9292986722733289408230991466921]
  · decide +kernel
private theorem certP33013 : Nat.Prime 33013 := by norm_num
private theorem certP13759 : Nat.Prime 13759 := by norm_num
private theorem certP5696227 : Nat.Prime 5696227 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 23, 13759]
  · decide
  · simp [certP2, certP3, certP23, certP13759]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP421 : Nat.Prime 421 := by norm_num
private theorem certP17189 : Nat.Prime 17189 := by norm_num
private theorem certP57892553 : Nat.Prime 57892553 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 421, 17189]
  · decide
  · simp [certP2, certP421, certP17189]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30330257254230838655759 : Nat.Prime 30330257254230838655759 := by
  apply prime_of_lucas_residues _ 7 [2, 7, 199, 33013, 5696227, 57892553]
  · decide
  · simp [certP2, certP7, certP199, certP33013, certP5696227, certP57892553]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP40278581633618553734847953 : Nat.Prime 40278581633618553734847953 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 83, 30330257254230838655759]
  · decide
  · simp [certP2, certP83, certP30330257254230838655759]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1750 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1750*q^2) := by
  apply repeatCertificate 1750 2 875 241127 600 341796875 4 [(2,4), (17,1), (40278581633618553734847953,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP40278581633618553734847953]
  · decide +kernel
private theorem certP1861 : Nat.Prime 1861 := by norm_num
private theorem certP14009 : Nat.Prime 14009 := by norm_num
private theorem certP15061 : Nat.Prime 15061 := by norm_num
private theorem certP15551 : Nat.Prime 15551 := by norm_num
private theorem certP22953277 : Nat.Prime 22953277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 41, 15551]
  · decide
  · simp [certP2, certP3, certP41, certP15551]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16831 : Nat.Prime 16831 := by norm_num
private theorem certP787207 : Nat.Prime 787207 := by norm_num
private theorem certP52997924069 : Nat.Prime 52997924069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 16831, 787207]
  · decide
  · simp [certP2, certP16831, certP787207]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1751 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1751*q^2) := by
  apply repeatCertificate 1751 1 1751 482254 1632 146245271 5 [(2,4), (1861,1), (14009,1), (15061,1), (22953277,1), (52997924069,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1861, certP14009, certP15061, certP22953277, certP52997924069]
  · decide +kernel
private theorem certP4621 : Nat.Prime 4621 := by norm_num
private theorem certP38677 : Nat.Prime 38677 := by norm_num
private theorem certP1072358503 : Nat.Prime 1072358503 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 4621, 38677]
  · decide
  · simp [certP2, certP3, certP4621, certP38677]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP360312457009 : Nat.Prime 360312457009 := by
  apply prime_of_lucas_residues _ 26 [2, 2, 2, 2, 3, 7, 1072358503]
  · decide
  · simp [certP2, certP3, certP7, certP1072358503]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1441249828037 : Nat.Prime 1441249828037 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 360312457009]
  · decide
  · simp [certP2, certP360312457009]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP661 : Nat.Prime 661 := by norm_num
private theorem certP115603 : Nat.Prime 115603 := by norm_num
private theorem certP11167943419 : Nat.Prime 11167943419 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 3, 1789, 115603]
  · decide
  · simp [certP2, certP3, certP1789, certP115603]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP29528042399837 : Nat.Prime 29528042399837 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 661, 11167943419]
  · decide
  · simp [certP2, certP661, certP11167943419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1752 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1752*q^2) := by
  apply repeatCertificate 1752 2 876 241127 576 290635776 7 [(17,2), (1441249828037,1), (29528042399837,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP1441249828037, certP29528042399837]
  · decide +kernel
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP52081 : Nat.Prime 52081 := by norm_num
private theorem certP697457 : Nat.Prime 697457 := by norm_num
private theorem certP605069 : Nat.Prime 605069 := by norm_num
private theorem certP544562101 : Nat.Prime 544562101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 5, 605069]
  · decide
  · simp [certP2, certP3, certP5, certP605069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP419 : Nat.Prime 419 := by norm_num
private theorem certP251 : Nat.Prime 251 := by norm_num
private theorem certP5503 : Nat.Prime 5503 := by norm_num
private theorem certP1063564811 : Nat.Prime 1063564811 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 7, 11, 251, 5503]
  · decide
  · simp [certP2, certP5, certP7, certP11, certP251, certP5503]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1782534623237 : Nat.Prime 1782534623237 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 419, 1063564811]
  · decide
  · simp [certP2, certP419, certP1063564811]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1753 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1753*q^2) := by
  apply repeatCertificate 1753 1 1753 482254 1752 1753 1 [(2,4), (13,1), (109,1), (52081,1), (697457,1), (544562101,1), (1782534623237,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP109, certP52081, certP697457, certP544562101, certP1782534623237]
  · decide +kernel
private theorem certP857 : Nat.Prime 857 := by norm_num
private theorem certP322459 : Nat.Prime 322459 := by norm_num
private theorem certP67716391 : Nat.Prime 67716391 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 7, 322459]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP322459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6500773537 : Nat.Prime 6500773537 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 67716391]
  · decide
  · simp [certP2, certP3, certP67716391]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP313 : Nat.Prime 313 := by norm_num
private theorem certP463 : Nat.Prime 463 := by norm_num
private theorem certP2377 : Nat.Prime 2377 := by norm_num
private theorem certP769 : Nat.Prime 769 := by norm_num
private theorem certP1045841 : Nat.Prime 1045841 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 17, 769]
  · decide
  · simp [certP2, certP5, certP17, certP769]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4767447626455523 : Nat.Prime 4767447626455523 := by
  apply prime_of_lucas_residues _ 2 [2, 19, 109, 463, 2377, 1045841]
  · decide
  · simp [certP2, certP19, certP109, certP463, certP2377, certP1045841]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17906533284966944389 : Nat.Prime 17906533284966944389 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 313, 4767447626455523]
  · decide
  · simp [certP2, certP3, certP313, certP4767447626455523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1754 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1754*q^2) := by
  apply repeatCertificate 1754 2 877 241127 876 877 1 [(2,4), (5,1), (857,1), (6500773537,1), (17906533284966944389,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP857, certP6500773537, certP17906533284966944389]
  · decide +kernel
private theorem certP741721 : Nat.Prime 741721 := by norm_num
private theorem certP439 : Nat.Prime 439 := by norm_num
private theorem certP420799 : Nat.Prime 420799 := by norm_num
private theorem certP17734153057 : Nat.Prime 17734153057 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 439, 420799]
  · decide
  · simp [certP2, certP3, certP439, certP420799]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP55987 : Nat.Prime 55987 := by norm_num
private theorem certP30056285029 : Nat.Prime 30056285029 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 7, 7, 11, 83, 55987]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP83, certP55987]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1755 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1755*q^2) := by
  apply repeatCertificate 1755 1 1755 482254 864 932678955 5 [(2,4), (37,1), (741721,1), (17734153057,1), (30056285029,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP741721, certP17734153057, certP30056285029]
  · decide +kernel
private theorem certP11177 : Nat.Prime 11177 := by norm_num
private theorem certP21937 : Nat.Prime 21937 := by norm_num
private theorem certP438203 : Nat.Prime 438203 := by norm_num
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP18353 : Nat.Prime 18353 := by norm_num
private theorem certP6074108881 : Nat.Prime 6074108881 := by
  apply prime_of_lucas_residues _ 29 [2, 2, 2, 2, 3, 5, 7, 197, 18353]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP197, certP18353]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3385673157623632297 : Nat.Prime 3385673157623632297 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 53, 438203, 6074108881]
  · decide
  · simp [certP2, certP3, certP53, certP438203, certP6074108881]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1756 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1756*q^2) := by
  apply repeatCertificate 1756 2 878 241127 876 1798144 12 [(5,1), (941,1), (11177,1), (21937,1), (3385673157623632297,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP941, certP11177, certP21937, certP3385673157623632297]
  · decide +kernel
private theorem certP270833 : Nat.Prime 270833 := by norm_num
private theorem certP10903 : Nat.Prime 10903 := by norm_num
private theorem certP142189 : Nat.Prime 142189 := by norm_num
private theorem certP27905160007 : Nat.Prime 27905160007 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 10903, 142189]
  · decide
  · simp [certP2, certP3, certP10903, certP142189]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP111620640029 : Nat.Prime 111620640029 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 27905160007]
  · decide
  · simp [certP2, certP27905160007]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP149711 : Nat.Prime 149711 := by norm_num
private theorem certP3673 : Nat.Prime 3673 := by norm_num
private theorem certP28010299 : Nat.Prime 28010299 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 31, 41, 3673]
  · decide
  · simp [certP2, certP3, certP31, certP41, certP3673]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3270890901399421 : Nat.Prime 3270890901399421 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 13, 149711, 28010299]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP149711, certP28010299]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1757 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1757*q^2) := by
  apply repeatCertificate 1757 1 1757 482254 1500 1757 1 [(2,4), (313,1), (270833,1), (111620640029,1), (3270890901399421,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP313, certP270833, certP111620640029, certP3270890901399421]
  · decide +kernel
private theorem certP557 : Nat.Prime 557 := by norm_num
private theorem certP281 : Nat.Prime 281 := by norm_num
private theorem certP12841 : Nat.Prime 12841 := by norm_num
private theorem certP630473 : Nat.Prime 630473 := by norm_num
private theorem certP50048877248327 : Nat.Prime 50048877248327 := by
  apply prime_of_lucas_residues _ 5 [2, 11, 281, 12841, 630473]
  · decide
  · simp [certP2, certP11, certP281, certP12841, certP630473]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP34819 : Nat.Prime 34819 := by norm_num
private theorem certP648173 : Nat.Prime 648173 := by norm_num
private theorem certP66113647 : Nat.Prime 66113647 := by
  apply prime_of_lucas_residues _ 23 [2, 3, 17, 648173]
  · decide
  · simp [certP2, certP3, certP17, certP648173]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2247863999 : Nat.Prime 2247863999 := by
  apply prime_of_lucas_residues _ 23 [2, 17, 66113647]
  · decide
  · simp [certP2, certP17, certP66113647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP469610259487087 : Nat.Prime 469610259487087 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 34819, 2247863999]
  · decide
  · simp [certP2, certP3, certP34819, certP2247863999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP470069324632484145178977068981 : Nat.Prime 470069324632484145178977068981 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 50048877248327, 469610259487087]
  · decide
  · simp [certP2, certP5, certP50048877248327, certP469610259487087]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1758 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1758*q^2) := by
  apply repeatCertificate 1758 2 879 241127 584 879 1 [(2,4), (557,1), (470069324632484145178977068981,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP557, certP470069324632484145178977068981]
  · decide +kernel
private theorem certP838403 : Nat.Prime 838403 := by norm_num
private theorem certP209333 : Nat.Prime 209333 := by norm_num
private theorem certP822299 : Nat.Prime 822299 := by norm_num
private theorem certP179 : Nat.Prime 179 := by norm_num
private theorem certP761 : Nat.Prime 761 := by norm_num
private theorem certP28477 : Nat.Prime 28477 := by norm_num
private theorem certP597382703303 : Nat.Prime 597382703303 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 11, 179, 761, 28477]
  · decide
  · simp [certP2, certP7, certP11, certP179, certP761, certP28477]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP86023109275633 : Nat.Prime 86023109275633 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 597382703303]
  · decide
  · simp [certP2, certP3, certP597382703303]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP516138655653799 : Nat.Prime 516138655653799 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 86023109275633]
  · decide
  · simp [certP2, certP3, certP86023109275633]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3020735941322412608354393123 : Nat.Prime 3020735941322412608354393123 := by
  apply prime_of_lucas_residues _ 6 [2, 17, 209333, 822299, 516138655653799]
  · decide
  · simp [certP2, certP17, certP209333, certP822299, certP516138655653799]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10130376301650138792328593030010277 : Nat.Prime 10130376301650138792328593030010277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 838403, 3020735941322412608354393123]
  · decide
  · simp [certP2, certP838403, certP3020735941322412608354393123]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1759 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1759*q^2) := by
  apply repeatCertificate 1759 1 1759 482254 1758 1759 1 [(2,4), (5,1), (10130376301650138792328593030010277,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP10130376301650138792328593030010277]
  · decide +kernel
private theorem certP223 : Nat.Prime 223 := by norm_num
private theorem certP601 : Nat.Prime 601 := by norm_num
private theorem certP8737 : Nat.Prime 8737 := by norm_num
private theorem certP18735343217 : Nat.Prime 18735343217 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 223, 601, 8737]
  · decide
  · simp [certP2, certP223, certP601, certP8737]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23399 : Nat.Prime 23399 := by norm_num
private theorem certP320011 : Nat.Prime 320011 := by norm_num
private theorem certP385658727283057 : Nat.Prime 385658727283057 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 29, 37, 23399, 320011]
  · decide
  · simp [certP2, certP3, certP29, certP37, certP23399, certP320011]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1760 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1760*q^2) := by
  apply repeatCertificate 1760 2 880 241127 640 576716800000 6 [(18735343217,1), (385658727283057,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP18735343217, certP385658727283057]
  · decide +kernel
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP31183 : Nat.Prime 31183 := by norm_num
private theorem certP7599733663 : Nat.Prime 7599733663 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 151, 269, 31183]
  · decide
  · simp [certP2, certP3, certP151, certP269, certP31183]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP577579758389 : Nat.Prime 577579758389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 19, 7599733663]
  · decide
  · simp [certP2, certP19, certP7599733663]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP69761 : Nat.Prime 69761 := by norm_num
private theorem certP2929963 : Nat.Prime 2929963 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 69761]
  · decide
  · simp [certP2, certP3, certP7, certP69761]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP759623 : Nat.Prime 759623 := by norm_num
private theorem certP14694147313 : Nat.Prime 14694147313 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 13, 31, 759623]
  · decide
  · simp [certP2, certP3, certP13, certP31, certP759623]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2309038308764821 : Nat.Prime 2309038308764821 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 5, 97, 14694147313]
  · decide
  · simp [certP2, certP3, certP5, certP97, certP14694147313]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27061587241054004926493 : Nat.Prime 27061587241054004926493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2929963, 2309038308764821]
  · decide
  · simp [certP2, certP2929963, certP2309038308764821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1761 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1761*q^2) := by
  apply repeatCertificate 1761 1 1761 482254 1172 1761 1 [(2,4), (577579758389,1), (27061587241054004926493,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP577579758389, certP27061587241054004926493]
  · decide +kernel
private theorem certP293 : Nat.Prime 293 := by norm_num
private theorem certP1613 : Nat.Prime 1613 := by norm_num
private theorem certP991 : Nat.Prime 991 := by norm_num
private theorem certP5720053 : Nat.Prime 5720053 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 13, 37, 991]
  · decide
  · simp [certP2, certP3, certP13, certP37, certP991]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP312679 : Nat.Prime 312679 := by norm_num
private theorem certP3126791 : Nat.Prime 3126791 := by
  apply prime_of_lucas_residues _ 26 [2, 5, 312679]
  · decide
  · simp [certP2, certP5, certP312679]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP175100297 : Nat.Prime 175100297 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 7, 3126791]
  · decide
  · simp [certP2, certP7, certP3126791]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP767881 : Nat.Prime 767881 := by norm_num
private theorem certP1073119840549 : Nat.Prime 1073119840549 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 127, 131, 767881]
  · decide
  · simp [certP2, certP3, certP7, certP127, certP131, certP767881]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1762 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1762*q^2) := by
  apply repeatCertificate 1762 2 881 241127 880 881 1 [(2,4), (293,1), (1613,1), (5720053,1), (175100297,1), (1073119840549,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP293, certP1613, certP5720053, certP175100297, certP1073119840549]
  · decide +kernel
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP393587 : Nat.Prime 393587 := by norm_num
private theorem certP61399573 : Nat.Prime 61399573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 393587]
  · decide
  · simp [certP2, certP3, certP13, certP393587]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1213 : Nat.Prime 1213 := by norm_num
private theorem certP631 : Nat.Prime 631 := by norm_num
private theorem certP1637 : Nat.Prime 1637 := by norm_num
private theorem certP800399 : Nat.Prime 800399 := by norm_num
private theorem certP846612219753473 : Nat.Prime 846612219753473 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 631, 1637, 800399]
  · decide
  · simp [certP2, certP631, certP1637, certP800399]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP228424456557480066185569 : Nat.Prime 228424456557480066185569 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 2, 3, 7, 331, 1213, 846612219753473]
  · decide
  · simp [certP2, certP3, certP7, certP331, certP1213, certP846612219753473]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1763 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1763*q^2) := by
  apply repeatCertificate 1763 1 1763 482254 1680 1763 1 [(2,4), (13,1), (241,1), (61399573,1), (228424456557480066185569,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP241, certP61399573, certP228424456557480066185569]
  · decide +kernel
private theorem certP163 : Nat.Prime 163 := by norm_num
private theorem certP367501 : Nat.Prime 367501 := by norm_num
private theorem certP15859 : Nat.Prime 15859 := by norm_num
private theorem certP189149 : Nat.Prime 189149 := by norm_num
private theorem certP11348941 : Nat.Prime 11348941 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 189149]
  · decide
  · simp [certP2, certP3, certP5, certP189149]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15838491268073 : Nat.Prime 15838491268073 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 15859, 11348941]
  · decide
  · simp [certP2, certP11, certP15859, certP11348941]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP178368347313646080739013 : Nat.Prime 178368347313646080739013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 47, 163, 367501, 15838491268073]
  · decide
  · simp [certP2, certP47, certP163, certP367501, certP15838491268073]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1764 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1764*q^2) := by
  apply repeatCertificate 1764 2 882 241127 504 3556892570112 9 [(5,1), (178368347313646080739013,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP178368347313646080739013]
  · decide +kernel
private theorem certP64013 : Nat.Prime 64013 := by norm_num
private theorem certP1849849 : Nat.Prime 1849849 := by
  apply prime_of_lucas_residues _ 23 [2, 2, 2, 3, 7, 7, 11, 11, 13]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP13]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP290113 : Nat.Prime 290113 := by norm_num
private theorem certP11604521 : Nat.Prime 11604521 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 290113]
  · decide
  · simp [certP2, certP5, certP290113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1163 : Nat.Prime 1163 := by norm_num
private theorem certP181176052333 : Nat.Prime 181176052333 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 59, 83, 241, 1163]
  · decide
  · simp [certP2, certP3, certP11, certP59, certP83, certP241, certP1163]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP172479601821017 : Nat.Prime 172479601821017 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 17, 181176052333]
  · decide
  · simp [certP2, certP7, certP17, certP181176052333]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1765 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1765*q^2) := by
  apply repeatCertificate 1765 1 1765 482254 1408 1765 1 [(2,4), (109,1), (64013,1), (1849849,1), (11604521,1), (172479601821017,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP109, certP64013, certP1849849, certP11604521, certP172479601821017]
  · decide +kernel
private theorem certP66293 : Nat.Prime 66293 := by norm_num
private theorem certP733 : Nat.Prime 733 := by norm_num
private theorem certP222974203 : Nat.Prime 222974203 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 11, 11, 419, 733]
  · decide
  · simp [certP2, certP3, certP11, certP419, certP733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP891896813 : Nat.Prime 891896813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 222974203]
  · decide
  · simp [certP2, certP222974203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31907 : Nat.Prime 31907 := by norm_num
private theorem certP292879 : Nat.Prime 292879 := by norm_num
private theorem certP12300919 : Nat.Prime 12300919 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 292879]
  · decide
  · simp [certP2, certP3, certP7, certP292879]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP784970845067 : Nat.Prime 784970845067 := by
  apply prime_of_lucas_residues _ 2 [2, 31907, 12300919]
  · decide
  · simp [certP2, certP31907, certP12300919]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33605423760632355430609 : Nat.Prime 33605423760632355430609 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 891896813, 784970845067]
  · decide
  · simp [certP2, certP3, certP891896813, certP784970845067]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP126759658425105244684257149 : Nat.Prime 126759658425105244684257149 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 41, 33605423760632355430609]
  · decide
  · simp [certP2, certP23, certP41, certP33605423760632355430609]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1766 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1766*q^2) := by
  apply repeatCertificate 1766 2 883 241127 882 883 1 [(2,4), (61,1), (66293,1), (126759658425105244684257149,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP66293, certP126759658425105244684257149]
  · decide +kernel
private theorem certP99929 : Nat.Prime 99929 := by norm_num
private theorem certP1129 : Nat.Prime 1129 := by norm_num
private theorem certP1535441 : Nat.Prime 1535441 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 5, 17, 1129]
  · decide
  · simp [certP2, certP5, certP17, certP1129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP214961741 : Nat.Prime 214961741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 1535441]
  · decide
  · simp [certP2, certP5, certP7, certP1535441]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4447 : Nat.Prime 4447 := by norm_num
private theorem certP52243357 : Nat.Prime 52243357 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 89, 4447]
  · decide
  · simp [certP2, certP3, certP11, certP89, certP4447]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP3677 : Nat.Prime 3677 := by norm_num
private theorem certP226113439 : Nat.Prime 226113439 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 37, 277, 3677]
  · decide
  · simp [certP2, certP3, certP37, certP277, certP3677]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP47251700464698893 : Nat.Prime 47251700464698893 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 52243357, 226113439]
  · decide
  · simp [certP2, certP52243357, certP226113439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7371265272493027309 : Nat.Prime 7371265272493027309 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 47251700464698893]
  · decide
  · simp [certP2, certP3, certP13, certP47251700464698893]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1767 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1767*q^2) := by
  apply repeatCertificate 1767 1 1767 482254 1080 143127 5 [(2,4), (99929,1), (214961741,1), (7371265272493027309,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP99929, certP214961741, certP7371265272493027309]
  · decide +kernel
private theorem certP67153 : Nat.Prime 67153 := by norm_num
private theorem certP212437 : Nat.Prime 212437 := by norm_num
private theorem certP27616811 : Nat.Prime 27616811 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 13, 212437]
  · decide
  · simp [certP2, certP5, certP13, certP212437]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP55233623 : Nat.Prime 55233623 := by
  apply prime_of_lucas_residues _ 5 [2, 27616811]
  · decide
  · simp [certP2, certP27616811]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20789 : Nat.Prime 20789 := by norm_num
private theorem certP14419042511 : Nat.Prime 14419042511 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 43, 1613, 20789]
  · decide
  · simp [certP2, certP5, certP43, certP1613, certP20789]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23100204147114855683235601 : Nat.Prime 23100204147114855683235601 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 3, 5, 5, 7, 1151, 55233623, 14419042511]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP1151, certP55233623, certP14419042511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1768 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1768*q^2) := by
  apply repeatCertificate 1768 2 884 241127 768 3620864 7 [(67153,1), (23100204147114855683235601,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP67153, certP23100204147114855683235601]
  · decide +kernel
private theorem certP3329 : Nat.Prime 3329 := by norm_num
private theorem certP55109 : Nat.Prime 55109 := by norm_num
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP69827 : Nat.Prime 69827 := by norm_num
private theorem certP28210109 : Nat.Prime 28210109 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 101, 69827]
  · decide
  · simp [certP2, certP101, certP69827]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1883532557713 : Nat.Prime 1883532557713 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 13, 107, 28210109]
  · decide
  · simp [certP2, certP3, certP13, certP107, certP28210109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP163543 : Nat.Prime 163543 := by norm_num
private theorem certP393484459 : Nat.Prime 393484459 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 401, 163543]
  · decide
  · simp [certP2, certP3, certP401, certP163543]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3446923860841 : Nat.Prime 3446923860841 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 73, 393484459]
  · decide
  · simp [certP2, certP3, certP5, certP73, certP393484459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1769 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1769*q^2) := by
  apply repeatCertificate 1769 1 1769 482254 1680 1769 1 [(2,4), (37,1), (3329,1), (55109,1), (1883532557713,1), (3446923860841,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP3329, certP55109, certP1883532557713, certP3446923860841]
  · decide +kernel
private theorem certP541 : Nat.Prime 541 := by norm_num
private theorem certP118037 : Nat.Prime 118037 := by norm_num
private theorem certP26440289 : Nat.Prime 26440289 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 7, 118037]
  · decide
  · simp [certP2, certP7, certP118037]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3604657479949 : Nat.Prime 3604657479949 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 7, 541, 26440289]
  · decide
  · simp [certP2, certP3, certP7, certP541, certP26440289]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP211 : Nat.Prime 211 := by norm_num
private theorem certP1069 : Nat.Prime 1069 := by norm_num
private theorem certP28517 : Nat.Prime 28517 := by norm_num
private theorem certP182908039 : Nat.Prime 182908039 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 1069, 28517]
  · decide
  · simp [certP2, certP3, certP1069, certP28517]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP210257912255593 : Nat.Prime 210257912255593 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 211, 227, 182908039]
  · decide
  · simp [certP2, certP3, certP211, certP227, certP182908039]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1770 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1770*q^2) := by
  apply repeatCertificate 1770 2 885 241127 464 885 1 [(2,4), (13,1), (41,1), (521,1), (3604657479949,1), (210257912255593,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP41, certP521, certP3604657479949, certP210257912255593]
  · decide +kernel
private theorem certP2161 : Nat.Prime 2161 := by norm_num
private theorem certP41333 : Nat.Prime 41333 := by norm_num
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP498397 : Nat.Prime 498397 := by norm_num
private theorem certP400711189 : Nat.Prime 400711189 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 67, 498397]
  · decide
  · simp [certP2, certP3, certP67, certP498397]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP811 : Nat.Prime 811 := by norm_num
private theorem certP20771 : Nat.Prime 20771 := by norm_num
private theorem certP1163177 : Nat.Prime 1163177 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 20771]
  · decide
  · simp [certP2, certP7, certP20771]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP41257767219593 : Nat.Prime 41257767219593 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 11, 71, 811, 1163177]
  · decide
  · simp [certP2, certP7, certP11, certP71, certP811, certP1163177]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1771 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1771*q^2) := by
  apply repeatCertificate 1771 1 1771 482254 1320 25929211 5 [(2,4), (2161,1), (41333,1), (400711189,1), (41257767219593,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2161, certP41333, certP400711189, certP41257767219593]
  · decide +kernel
private theorem certP797 : Nat.Prime 797 := by norm_num
private theorem certP1482421 : Nat.Prime 1482421 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 31, 797]
  · decide
  · simp [certP2, certP3, certP5, certP31, certP797]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP394201 : Nat.Prime 394201 := by norm_num
private theorem certP11037629 : Nat.Prime 11037629 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 394201]
  · decide
  · simp [certP2, certP7, certP394201]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2539 : Nat.Prime 2539 := by norm_num
private theorem certP165719 : Nat.Prime 165719 := by norm_num
private theorem certP94104859903 : Nat.Prime 94104859903 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 31, 43, 71, 165719]
  · decide
  · simp [certP2, certP3, certP31, certP43, certP71, certP165719]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP247533799908290813 : Nat.Prime 247533799908290813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 37, 2539, 94104859903]
  · decide
  · simp [certP2, certP7, certP37, certP2539, certP94104859903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1772 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1772*q^2) := by
  apply repeatCertificate 1772 2 886 241127 884 1814528 12 [(1482421,1), (11037629,1), (247533799908290813,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP1482421, certP11037629, certP247533799908290813]
  · decide +kernel
private theorem certP613 : Nat.Prime 613 := by norm_num
private theorem certP19640521 : Nat.Prime 19640521 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 3, 5, 89, 613]
  · decide
  · simp [certP2, certP3, certP5, certP89, certP613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP991409 : Nat.Prime 991409 := by norm_num
private theorem certP1193 : Nat.Prime 1193 := by norm_num
private theorem certP316301 : Nat.Prime 316301 := by norm_num
private theorem certP138079 : Nat.Prime 138079 := by norm_num
private theorem certP2396770625699963 : Nat.Prime 2396770625699963 := by
  apply prime_of_lucas_residues _ 2 [2, 23, 1193, 316301, 138079]
  · decide
  · simp [certP2, certP23, certP1193, certP316301, certP138079]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP769882310038482176188909 : Nat.Prime 769882310038482176188909 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 991409, 2396770625699963]
  · decide
  · simp [certP2, certP3, certP991409, certP2396770625699963]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1773 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1773*q^2) := by
  apply repeatCertificate 1773 1 1773 482254 1176 143613 3 [(2,4), (13,1), (19640521,1), (769882310038482176188909,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP19640521, certP769882310038482176188909]
  · decide +kernel
private theorem certP560173 : Nat.Prime 560173 := by norm_num
private theorem certP643 : Nat.Prime 643 := by norm_num
private theorem certP3449 : Nat.Prime 3449 := by norm_num
private theorem certP143249 : Nat.Prime 143249 := by norm_num
private theorem certP168747323 : Nat.Prime 168747323 := by
  apply prime_of_lucas_residues _ 2 [2, 19, 31, 143249]
  · decide
  · simp [certP2, certP19, certP31, certP143249]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP93336484447376820289 : Nat.Prime 93336484447376820289 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 3, 3, 433, 643, 3449, 168747323]
  · decide
  · simp [certP2, certP3, certP433, certP643, certP3449, certP168747323]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP35030667596568078419672497991 : Nat.Prime 35030667596568078419672497991 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 67, 560173, 93336484447376820289]
  · decide
  · simp [certP2, certP5, certP67, certP560173, certP93336484447376820289]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP700613351931361568393449959821 : Nat.Prime 700613351931361568393449959821 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 35030667596568078419672497991]
  · decide
  · simp [certP2, certP5, certP35030667596568078419672497991]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1774 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1774*q^2) := by
  apply repeatCertificate 1774 2 887 241127 886 887 1 [(2,4), (5,1), (149,1), (700613351931361568393449959821,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP149, certP700613351931361568393449959821]
  · decide +kernel
private theorem certP92857 : Nat.Prime 92857 := by norm_num
private theorem certP15541 : Nat.Prime 15541 := by norm_num
private theorem certP2797381 : Nat.Prime 2797381 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 3, 5, 15541]
  · decide
  · simp [certP2, certP3, certP5, certP15541]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP287141 : Nat.Prime 287141 := by norm_num
private theorem certP598787375586497 : Nat.Prime 598787375586497 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 23, 41, 109, 317, 287141]
  · decide
  · simp [certP2, certP23, certP41, certP109, certP317, certP287141]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1775 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1775*q^2) := by
  apply repeatCertificate 1775 1 1775 482254 1400 693359375 5 [(2,4), (421,1), (92857,1), (2797381,1), (598787375586497,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP421, certP92857, certP2797381, certP598787375586497]
  · decide +kernel
private theorem certP33769 : Nat.Prime 33769 := by norm_num
private theorem certP12043 : Nat.Prime 12043 := by norm_num
private theorem certP178447 : Nat.Prime 178447 := by norm_num
private theorem certP155003 : Nat.Prime 155003 := by norm_num
private theorem certP885114250913 : Nat.Prime 885114250913 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 178447, 155003]
  · decide
  · simp [certP2, certP178447, certP155003]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11128445884390050397 : Nat.Prime 11128445884390050397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 29, 12043, 885114250913]
  · decide
  · simp [certP2, certP3, certP29, certP12043, certP885114250913]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1776 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1776*q^2) := by
  apply repeatCertificate 1776 2 888 241127 576 4713873408 7 [(5,3), (17,1), (33769,1), (11128445884390050397,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP17, certP33769, certP11128445884390050397]
  · decide +kernel
private theorem certP1039 : Nat.Prime 1039 := by norm_num
private theorem certP491 : Nat.Prime 491 := by norm_num
private theorem certP1549 : Nat.Prime 1549 := by norm_num
private theorem certP8017 : Nat.Prime 8017 := by norm_num
private theorem certP182922045091 : Nat.Prime 182922045091 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 491, 1549, 8017]
  · decide
  · simp [certP2, certP3, certP5, certP491, certP1549, certP8017]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11403360290972941 : Nat.Prime 11403360290972941 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 1039, 182922045091]
  · decide
  · simp [certP2, certP3, certP5, certP1039, certP182922045091]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1901 : Nat.Prime 1901 := by norm_num
private theorem certP17261081 : Nat.Prime 17261081 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 227, 1901]
  · decide
  · simp [certP2, certP5, certP227, certP1901]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP62497 : Nat.Prime 62497 := by norm_num
private theorem certP305985313 : Nat.Prime 305985313 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 3, 17, 62497]
  · decide
  · simp [certP2, certP3, certP17, certP62497]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP63379647270040237 : Nat.Prime 63379647270040237 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 17261081, 305985313]
  · decide
  · simp [certP2, certP3, certP17261081, certP305985313]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1777 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1777*q^2) := by
  apply repeatCertificate 1777 1 1777 482254 1776 1777 1 [(2,4), (73,1), (11403360290972941,1), (63379647270040237,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP73, certP11403360290972941, certP63379647270040237]
  · decide +kernel
private theorem certP659 : Nat.Prime 659 := by norm_num
private theorem certP99829 : Nat.Prime 99829 := by norm_num
private theorem certP789447733 : Nat.Prime 789447733 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 659, 99829]
  · decide
  · simp [certP2, certP3, certP659, certP99829]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP983 : Nat.Prime 983 := by norm_num
private theorem certP318281 : Nat.Prime 318281 := by norm_num
private theorem certP353928473 : Nat.Prime 353928473 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 139, 318281]
  · decide
  · simp [certP2, certP139, certP318281]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31312052006311 : Nat.Prime 31312052006311 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 5, 983, 353928473]
  · decide
  · simp [certP2, certP3, certP5, certP983, certP353928473]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21354819468304103 : Nat.Prime 21354819468304103 := by
  apply prime_of_lucas_residues _ 5 [2, 11, 31, 31312052006311]
  · decide
  · simp [certP2, certP11, certP31, certP31312052006311]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5039737394519768309 : Nat.Prime 5039737394519768309 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 59, 21354819468304103]
  · decide
  · simp [certP2, certP59, certP21354819468304103]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1778 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1778*q^2) := by
  apply repeatCertificate 1778 2 889 241127 756 2134489 5 [(2,4), (41,1), (789447733,1), (5039737394519768309,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP789447733, certP5039737394519768309]
  · decide +kernel
private theorem certP4357 : Nat.Prime 4357 := by norm_num
private theorem certP1889 : Nat.Prime 1889 := by norm_num
private theorem certP1571 : Nat.Prime 1571 := by norm_num
private theorem certP10651 : Nat.Prime 10651 := by norm_num
private theorem certP4787 : Nat.Prime 4787 := by norm_num
private theorem certP35491 : Nat.Prime 35491 := by norm_num
private theorem certP1537213733017 : Nat.Prime 1537213733017 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 13, 29, 4787, 35491]
  · decide
  · simp [certP2, certP3, certP13, certP29, certP4787, certP35491]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP617322444286606782169 : Nat.Prime 617322444286606782169 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 1571, 10651, 1537213733017]
  · decide
  · simp [certP2, certP3, certP1571, certP10651, certP1537213733017]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP625964958506619277119367 : Nat.Prime 625964958506619277119367 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 13, 13, 617322444286606782169]
  · decide
  · simp [certP2, certP3, certP13, certP617322444286606782169]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP747307013783210410750402054217 : Nat.Prime 747307013783210410750402054217 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 79, 1889, 625964958506619277119367]
  · decide
  · simp [certP2, certP79, certP1889, certP625964958506619277119367]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1779 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1779*q^2) := by
  apply repeatCertificate 1779 1 1779 482254 1184 1779 1 [(2,4), (5,1), (4357,1), (747307013783210410750402054217,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP4357, certP747307013783210410750402054217]
  · decide +kernel
private theorem certP3061 : Nat.Prime 3061 := by norm_num
private theorem certP33879149 : Nat.Prime 33879149 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 2767, 3061]
  · decide
  · simp [certP2, certP2767, certP3061]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3559 : Nat.Prime 3559 := by norm_num
private theorem certP164995241 : Nat.Prime 164995241 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 19, 61, 3559]
  · decide
  · simp [certP2, certP5, certP19, certP61, certP3559]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP117127 : Nat.Prime 117127 := by norm_num
private theorem certP224527 : Nat.Prime 224527 := by norm_num
private theorem certP363284687 : Nat.Prime 363284687 := by
  apply prime_of_lucas_residues _ 5 [2, 809, 224527]
  · decide
  · simp [certP2, certP809, certP224527]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3914640989150909 : Nat.Prime 3914640989150909 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 117127, 363284687]
  · decide
  · simp [certP2, certP23, certP117127, certP363284687]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1780 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1780*q^2) := by
  apply repeatCertificate 1780 2 890 241127 704 227840 9 [(33879149,1), (164995241,1), (3914640989150909,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP33879149, certP164995241, certP3914640989150909]
  · decide +kernel
private theorem certP1097 : Nat.Prime 1097 := by norm_num
private theorem certP1361 : Nat.Prime 1361 := by norm_num
private theorem certP373 : Nat.Prime 373 := by norm_num
private theorem certP1013 : Nat.Prime 1013 := by norm_num
private theorem certP61211539 : Nat.Prime 61211539 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 3, 373, 1013]
  · decide
  · simp [certP2, certP3, certP373, certP1013]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2938153873 : Nat.Prime 2938153873 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 61211539]
  · decide
  · simp [certP2, certP3, certP61211539]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2796943 : Nat.Prime 2796943 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 17, 17, 1613]
  · decide
  · simp [certP2, certP3, certP17, certP1613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17903791531601 : Nat.Prime 17903791531601 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 5, 13, 1231, 2796943]
  · decide
  · simp [certP2, certP5, certP13, certP1231, certP2796943]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP644536495137637 : Nat.Prime 644536495137637 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 17903791531601]
  · decide
  · simp [certP2, certP3, certP17903791531601]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9234918902332062937 : Nat.Prime 9234918902332062937 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 2, 3, 3, 199, 644536495137637]
  · decide
  · simp [certP2, certP3, certP199, certP644536495137637]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1781 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1781*q^2) := by
  apply repeatCertificate 1781 1 1781 482254 1632 1781 1 [(2,4), (1097,1), (1361,1), (2938153873,1), (9234918902332062937,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1097, certP1361, certP2938153873, certP9234918902332062937]
  · decide +kernel
private theorem certP677 : Nat.Prime 677 := by norm_num
private theorem certP1433 : Nat.Prime 1433 := by norm_num
private theorem certP5820847 : Nat.Prime 5820847 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 677, 1433]
  · decide
  · simp [certP2, certP3, certP677, certP1433]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2363263883 : Nat.Prime 2363263883 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 29, 5820847]
  · decide
  · simp [certP2, certP7, certP29, certP5820847]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28359166597 : Nat.Prime 28359166597 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 2363263883]
  · decide
  · simp [certP2, certP3, certP2363263883]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2371 : Nat.Prime 2371 := by norm_num
private theorem certP389 : Nat.Prime 389 := by norm_num
private theorem certP40927 : Nat.Prime 40927 := by norm_num
private theorem certP95523619 : Nat.Prime 95523619 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 389, 40927]
  · decide
  · simp [certP2, certP3, certP389, certP40927]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5435676015577 : Nat.Prime 5435676015577 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 2371, 95523619]
  · decide
  · simp [certP2, certP3, certP2371, certP95523619]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16502712383291773 : Nat.Prime 16502712383291773 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 23, 5435676015577]
  · decide
  · simp [certP2, certP3, certP11, certP23, certP5435676015577]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1782 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1782*q^2) := by
  apply repeatCertificate 1782 2 891 241127 540 473513931 4 [(2,4), (28359166597,1), (16502712383291773,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP28359166597, certP16502712383291773]
  · decide +kernel
private theorem certP4969 : Nat.Prime 4969 := by norm_num
private theorem certP3511 : Nat.Prime 3511 := by norm_num
private theorem certP33045533 : Nat.Prime 33045533 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 181, 3511]
  · decide
  · simp [certP2, certP13, certP181, certP3511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26568608533 : Nat.Prime 26568608533 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 67, 33045533]
  · decide
  · simp [certP2, certP3, certP67, certP33045533]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7817 : Nat.Prime 7817 := by norm_num
private theorem certP8955731 : Nat.Prime 8955731 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 7, 7, 7, 7, 373]
  · decide
  · simp [certP2, certP5, certP7, certP373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP107468773 : Nat.Prime 107468773 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 8955731]
  · decide
  · simp [certP2, certP3, certP8955731]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1680166797083 : Nat.Prime 1680166797083 := by
  apply prime_of_lucas_residues _ 2 [2, 7817, 107468773]
  · decide
  · simp [certP2, certP7817, certP107468773]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP255385353156617 : Nat.Prime 255385353156617 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 19, 1680166797083]
  · decide
  · simp [certP2, certP19, certP1680166797083]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1783 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1783*q^2) := by
  apply repeatCertificate 1783 1 1783 482254 1782 1783 1 [(2,4), (13,1), (17,1), (4969,1), (7177,1), (26568608533,1), (255385353156617,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP17, certP4969, certP7177, certP26568608533, certP255385353156617]
  · decide +kernel
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP719 : Nat.Prime 719 := by norm_num
private theorem certP8821 : Nat.Prime 8821 := by norm_num
private theorem certP266376559 : Nat.Prime 266376559 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 719, 8821]
  · decide
  · simp [certP2, certP3, certP7, certP719, certP8821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1423 : Nat.Prime 1423 := by norm_num
private theorem certP32381 : Nat.Prime 32381 := by norm_num
private theorem certP5252910583 : Nat.Prime 5252910583 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 19, 1423, 32381]
  · decide
  · simp [certP2, certP3, certP19, certP1423, certP32381]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP136089258506602614939808321 : Nat.Prime 136089258506602614939808321 := by
  apply prime_of_lucas_residues _ 31 [2, 2, 2, 2, 2, 2, 3, 5, 7, 41, 353, 266376559, 5252910583]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP41, certP353, certP266376559, certP5252910583]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1784 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1784*q^2) := by
  apply repeatCertificate 1784 2 892 241127 888 14614528 8 [(5,1), (761,1), (136089258506602614939808321,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP761, certP136089258506602614939808321]
  · decide +kernel
private theorem certP1873 : Nat.Prime 1873 := by norm_num
private theorem certP729121441 : Nat.Prime 729121441 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 2, 3, 5, 811, 1873]
  · decide
  · simp [certP2, certP3, certP5, certP811, certP1873]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1216174563589 : Nat.Prime 1216174563589 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 139, 729121441]
  · decide
  · simp [certP2, certP3, certP139, certP729121441]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2113 : Nat.Prime 2113 := by norm_num
private theorem certP26237 : Nat.Prime 26237 := by norm_num
private theorem certP12323 : Nat.Prime 12323 := by norm_num
private theorem certP223381 : Nat.Prime 223381 := by norm_num
private theorem certP99098066269 : Nat.Prime 99098066269 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 12323, 223381]
  · decide
  · simp [certP2, certP3, certP12323, certP223381]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP65926511920926937069 : Nat.Prime 65926511920926937069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 2113, 26237, 99098066269]
  · decide
  · simp [certP2, certP3, certP2113, certP26237, certP99098066269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1785 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1785*q^2) := by
  apply repeatCertificate 1785 1 1785 482254 768 144585 5 [(2,4), (1216174563589,1), (65926511920926937069,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1216174563589, certP65926511920926937069]
  · decide +kernel
private theorem certP6007 : Nat.Prime 6007 := by norm_num
private theorem certP34384069 : Nat.Prime 34384069 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 53, 6007]
  · decide
  · simp [certP2, certP3, certP53, certP6007]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP2399 : Nat.Prime 2399 := by norm_num
private theorem certP5711 : Nat.Prime 5711 := by norm_num
private theorem certP3438023 : Nat.Prime 3438023 := by
  apply prime_of_lucas_residues _ 5 [2, 7, 43, 5711]
  · decide
  · simp [certP2, certP7, certP43, certP5711]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP451947390030893 : Nat.Prime 451947390030893 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 19, 103, 2399, 3438023]
  · decide
  · simp [certP2, certP7, certP19, certP103, certP2399, certP3438023]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP119567879427658098419501 : Nat.Prime 119567879427658098419501 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 5, 7, 269, 281, 451947390030893]
  · decide
  · simp [certP2, certP5, certP7, certP269, certP281, certP451947390030893]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1786 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1786*q^2) := by
  apply repeatCertificate 1786 2 893 241127 828 893 1 [(2,4), (113,1), (34384069,1), (119567879427658098419501,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP34384069, certP119567879427658098419501]
  · decide +kernel
private theorem certP937 : Nat.Prime 937 := by norm_num
private theorem certP160373 : Nat.Prime 160373 := by norm_num
private theorem certP2459 : Nat.Prime 2459 := by norm_num
private theorem certP1003273 : Nat.Prime 1003273 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 17, 2459]
  · decide
  · simp [certP2, certP3, certP17, certP2459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1483 : Nat.Prime 1483 := by norm_num
private theorem certP259321 : Nat.Prime 259321 := by norm_num
private theorem certP1132714129 : Nat.Prime 1132714129 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 7, 13, 259321]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP259321]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9673315773371557921 : Nat.Prime 9673315773371557921 := by
  apply prime_of_lucas_residues _ 21 [2, 2, 2, 2, 2, 3, 3, 3, 5, 31, 43, 1483, 1132714129]
  · decide
  · simp [certP2, certP3, certP5, certP31, certP43, certP1483, certP1132714129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1787 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1787*q^2) := by
  apply repeatCertificate 1787 1 1787 482254 1786 1787 1 [(2,4), (37,1), (937,1), (160373,1), (1003273,1), (9673315773371557921,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP937, certP160373, certP1003273, certP9673315773371557921]
  · decide +kernel
private theorem certP10799 : Nat.Prime 10799 := by norm_num
private theorem certP6306617 : Nat.Prime 6306617 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 73, 10799]
  · decide
  · simp [certP2, certP73, certP10799]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP72461 : Nat.Prime 72461 := by norm_num
private theorem certP17390641 : Nat.Prime 17390641 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 2, 3, 5, 72461]
  · decide
  · simp [certP2, certP3, certP5, certP72461]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2921627689 : Nat.Prime 2921627689 := by
  apply prime_of_lucas_residues _ 26 [2, 2, 2, 3, 7, 17390641]
  · decide
  · simp [certP2, certP3, certP7, certP17390641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2549 : Nat.Prime 2549 := by norm_num
private theorem certP14323 : Nat.Prime 14323 := by norm_num
private theorem certP2463557 : Nat.Prime 2463557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 43, 14323]
  · decide
  · simp [certP2, certP43, certP14323]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4641341389 : Nat.Prime 4641341389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 157, 2463557]
  · decide
  · simp [certP2, certP3, certP157, certP2463557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP946462336044881 : Nat.Prime 946462336044881 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 2549, 4641341389]
  · decide
  · simp [certP2, certP5, certP2549, certP4641341389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1788 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1788*q^2) := by
  apply repeatCertificate 1788 2 894 241127 592 228864 9 [(6306617,1), (2921627689,1), (946462336044881,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP6306617, certP2921627689, certP946462336044881]
  · decide +kernel
private theorem certP1811 : Nat.Prime 1811 := by norm_num
private theorem certP6917 : Nat.Prime 6917 := by norm_num
private theorem certP450960733 : Nat.Prime 450960733 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 1811, 6917]
  · decide
  · simp [certP2, certP3, certP1811, certP6917]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1803842933 : Nat.Prime 1803842933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 450960733]
  · decide
  · simp [certP2, certP450960733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP563 : Nat.Prime 563 := by norm_num
private theorem certP947 : Nat.Prime 947 := by norm_num
private theorem certP72931 : Nat.Prime 72931 := by norm_num
private theorem certP632165909 : Nat.Prime 632165909 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 197, 72931]
  · decide
  · simp [certP2, certP11, certP197, certP72931]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27317153259709 : Nat.Prime 27317153259709 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 277, 632165909]
  · decide
  · simp [certP2, certP3, certP13, certP277, certP632165909]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP462275349376424800129261 : Nat.Prime 462275349376424800129261 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 23, 23, 563, 947, 27317153259709]
  · decide
  · simp [certP2, certP3, certP5, certP23, certP563, certP947, certP27317153259709]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1789 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1789*q^2) := by
  apply repeatCertificate 1789 1 1789 482254 1788 1789 1 [(2,4), (5,1), (13,1), (1803842933,1), (462275349376424800129261,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP1803842933, certP462275349376424800129261]
  · decide +kernel
private theorem certP547 : Nat.Prime 547 := by norm_num
private theorem certP101273 : Nat.Prime 101273 := by norm_num
private theorem certP1994267917 : Nat.Prime 1994267917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 547, 101273]
  · decide
  · simp [certP2, certP3, certP547, certP101273]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP56209 : Nat.Prime 56209 := by norm_num
private theorem certP1979 : Nat.Prime 1979 := by norm_num
private theorem certP8009 : Nat.Prime 8009 := by norm_num
private theorem certP1874107 : Nat.Prime 1874107 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 13, 8009]
  · decide
  · simp [certP2, certP3, certP13, certP8009]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP74177155061 : Nat.Prime 74177155061 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 1979, 1874107]
  · decide
  · simp [certP2, certP5, certP1979, certP1874107]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP148354310123 : Nat.Prime 148354310123 := by
  apply prime_of_lucas_residues _ 2 [2, 74177155061]
  · decide
  · simp [certP2, certP74177155061]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6170747089100743181 : Nat.Prime 6170747089100743181 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 37, 56209, 148354310123]
  · decide
  · simp [certP2, certP5, certP37, certP56209, certP148354310123]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1790 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1790*q^2) := by
  apply repeatCertificate 1790 2 895 241127 712 895 1 [(2,4), (149,1), (197,1), (1994267917,1), (6170747089100743181,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP149, certP197, certP1994267917, certP6170747089100743181]
  · decide +kernel
private theorem certP69109 : Nat.Prime 69109 := by norm_num
private theorem certP996563 : Nat.Prime 996563 := by norm_num
private theorem certP1993127 : Nat.Prime 1993127 := by
  apply prime_of_lucas_residues _ 5 [2, 996563]
  · decide
  · simp [certP2, certP996563]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8822017 : Nat.Prime 8822017 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 547]
  · decide
  · simp [certP2, certP3, certP7, certP547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP208687 : Nat.Prime 208687 := by norm_num
private theorem certP1252123 : Nat.Prime 1252123 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 208687]
  · decide
  · simp [certP2, certP3, certP208687]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10194785467 : Nat.Prime 10194785467 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 23, 59, 1252123]
  · decide
  · simp [certP2, certP3, certP23, certP59, certP1252123]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP36568834695628966430643613 : Nat.Prime 36568834695628966430643613 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 17, 1993127, 8822017, 10194785467]
  · decide
  · simp [certP2, certP3, certP17, certP1993127, certP8822017, certP10194785467]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1791 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1791*q^2) := by
  apply repeatCertificate 1791 1 1791 482254 1188 11750751 5 [(2,4), (69109,1), (36568834695628966430643613,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP69109, certP36568834695628966430643613]
  · decide +kernel
private theorem certP11447 : Nat.Prime 11447 := by norm_num
private theorem certP571525817 : Nat.Prime 571525817 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 79, 79, 11447]
  · decide
  · simp [certP2, certP79, certP11447]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP402601 : Nat.Prime 402601 := by norm_num
private theorem certP2415607 : Nat.Prime 2415607 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 402601]
  · decide
  · simp [certP2, certP3, certP402601]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2560543421 : Nat.Prime 2560543421 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 53, 2415607]
  · decide
  · simp [certP2, certP5, certP53, certP2415607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23014164267949 : Nat.Prime 23014164267949 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 3, 7, 107, 2560543421]
  · decide
  · simp [certP2, certP3, certP7, certP107, certP2560543421]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1792 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1792*q^2) := by
  apply repeatCertificate 1792 2 896 241127 768 15393162788864 6 [(29,1), (571525817,1), (23014164267949,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP29, certP571525817, certP23014164267949]
  · decide +kernel
theorem range1729_1792 (s : ℕ) (lo : 1729 ≤ s) (hi : s ≤ 1792) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row1729
  · exact row1730
  · exact row1731
  · exact row1732
  · exact row1733
  · exact row1734
  · exact row1735
  · exact row1736
  · exact row1737
  · exact row1738
  · exact row1739
  · exact row1740
  · exact row1741
  · exact row1742
  · exact row1743
  · exact row1744
  · exact row1745
  · exact row1746
  · exact row1747
  · exact row1748
  · exact row1749
  · exact row1750
  · exact row1751
  · exact row1752
  · exact row1753
  · exact row1754
  · exact row1755
  · exact row1756
  · exact row1757
  · exact row1758
  · exact row1759
  · exact row1760
  · exact row1761
  · exact row1762
  · exact row1763
  · exact row1764
  · exact row1765
  · exact row1766
  · exact row1767
  · exact row1768
  · exact row1769
  · exact row1770
  · exact row1771
  · exact row1772
  · exact row1773
  · exact row1774
  · exact row1775
  · exact row1776
  · exact row1777
  · exact row1778
  · exact row1779
  · exact row1780
  · exact row1781
  · exact row1782
  · exact row1783
  · exact row1784
  · exact row1785
  · exact row1786
  · exact row1787
  · exact row1788
  · exact row1789
  · exact row1790
  · exact row1791
  · exact row1792
end TotientCounterexample.RepeatedRange_1729_1792
#print axioms TotientCounterexample.RepeatedRange_1729_1792.range1729_1792
