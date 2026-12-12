import Repeated
namespace TotientCounterexample.RepeatedRange_961_1024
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
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP199 : Nat.Prime 199 := by norm_num
private theorem certP27361 : Nat.Prime 27361 := by norm_num
private theorem certP130676137 : Nat.Prime 130676137 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 199, 27361]
  · decide
  · simp [certP2, certP3, certP199, certP27361]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP2381 : Nat.Prime 2381 := by norm_num
private theorem certP80251 : Nat.Prime 80251 := by norm_num
private theorem certP1937527178341 : Nat.Prime 1937527178341 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 13, 13, 2381, 80251]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP2381, certP80251]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31000434853457 : Nat.Prime 31000434853457 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 1937527178341]
  · decide
  · simp [certP2, certP1937527178341]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP121645706364965269 : Nat.Prime 121645706364965269 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 109, 31000434853457]
  · decide
  · simp [certP2, certP3, certP109, certP31000434853457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row961 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (961*q^2) := by
  apply repeatCertificate 961 1 961 482254 930 887503681 3 [(2,4), (277,1), (130676137,1), (121645706364965269,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP277, certP130676137, certP121645706364965269]
  · decide +kernel
private theorem certP6037 : Nat.Prime 6037 := by norm_num
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP773 : Nat.Prime 773 := by norm_num
private theorem certP1307 : Nat.Prime 1307 := by norm_num
private theorem certP11329 : Nat.Prime 11329 := by norm_num
private theorem certP44684455197377 : Nat.Prime 44684455197377 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 61, 773, 1307, 11329]
  · decide
  · simp [certP2, certP61, certP773, certP1307, certP11329]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP263 : Nat.Prime 263 := by norm_num
private theorem certP48307841 : Nat.Prime 48307841 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 5, 7, 41, 263]
  · decide
  · simp [certP2, certP5, certP7, certP41, certP263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP105890787473 : Nat.Prime 105890787473 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 137, 48307841]
  · decide
  · simp [certP2, certP137, certP48307841]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP136810897415117 : Nat.Prime 136810897415117 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 17, 19, 105890787473]
  · decide
  · simp [certP2, certP17, certP19, certP105890787473]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row962 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (962*q^2) := by
  apply repeatCertificate 962 2 481 241127 432 481 1 [(2,4), (6037,1), (44684455197377,1), (136810897415117,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP6037, certP44684455197377, certP136810897415117]
  · decide +kernel
private theorem certP113021 : Nat.Prime 113021 := by norm_num
private theorem certP544373 : Nat.Prime 544373 := by norm_num
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP10267 : Nat.Prime 10267 := by norm_num
private theorem certP758269 : Nat.Prime 758269 := by norm_num
private theorem certP274862700086544605569 : Nat.Prime 274862700086544605569 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 2, 2, 3, 13, 23, 61, 71, 71, 10267, 758269]
  · decide
  · simp [certP2, certP3, certP13, certP23, certP61, certP71, certP10267, certP758269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row963 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (963*q^2) := by
  apply repeatCertificate 963 1 963 482254 636 78003 3 [(2,4), (113021,1), (544373,1), (274862700086544605569,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113021, certP544373, certP274862700086544605569]
  · decide +kernel
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP43711 : Nat.Prime 43711 := by norm_num
private theorem certP478157 : Nat.Prime 478157 := by norm_num
private theorem certP46901217086989 : Nat.Prime 46901217086989 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 11, 17, 43711, 478157]
  · decide
  · simp [certP2, certP3, certP11, certP17, certP43711, certP478157]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP294029 : Nat.Prime 294029 := by norm_num
private theorem certP159902486154557 : Nat.Prime 159902486154557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 19, 37, 41, 53, 89, 294029]
  · decide
  · simp [certP2, certP19, certP37, certP41, certP53, certP89, certP294029]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row964 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (964*q^2) := by
  apply repeatCertificate 964 2 482 241127 480 123392 9 [(13,1), (29,1), (46901217086989,1), (159902486154557,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP29, certP46901217086989, certP159902486154557]
  · decide +kernel
private theorem certP4931 : Nat.Prime 4931 := by norm_num
private theorem certP6827 : Nat.Prime 6827 := by norm_num
private theorem certP2020793 : Nat.Prime 2020793 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 37, 6827]
  · decide
  · simp [certP2, certP37, certP6827]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP159432484529 : Nat.Prime 159432484529 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 4931, 2020793]
  · decide
  · simp [certP2, certP4931, certP2020793]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6151 : Nat.Prime 6151 := by norm_num
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP6263 : Nat.Prime 6263 := by norm_num
private theorem certP10121009 : Nat.Prime 10121009 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 101, 6263]
  · decide
  · simp [certP2, certP101, certP6263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP242904217 : Nat.Prime 242904217 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 10121009]
  · decide
  · simp [certP2, certP3, certP10121009]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP23905661420273 : Nat.Prime 23905661420273 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 6151, 242904217]
  · decide
  · simp [certP2, certP6151, certP242904217]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7753179734468620453 : Nat.Prime 7753179734468620453 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 3, 3, 7, 11, 13, 23905661420273]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP13, certP23905661420273]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row965 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (965*q^2) := by
  apply repeatCertificate 965 1 965 482254 768 965 1 [(2,4), (17,1), (109,1), (159432484529,1), (7753179734468620453,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP109, certP159432484529, certP7753179734468620453]
  · decide +kernel
private theorem certP1553 : Nat.Prime 1553 := by norm_num
private theorem certP2017 : Nat.Prime 2017 := by norm_num
private theorem certP4637 : Nat.Prime 4637 := by norm_num
private theorem certP172607 : Nat.Prime 172607 := by norm_num
private theorem certP4142569 : Nat.Prime 4142569 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 172607]
  · decide
  · simp [certP2, certP3, certP172607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP313 : Nat.Prime 313 := by norm_num
private theorem certP1783 : Nat.Prime 1783 := by norm_num
private theorem certP2232317 : Nat.Prime 2232317 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 313, 1783]
  · decide
  · simp [certP2, certP313, certP1783]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP795508486121 : Nat.Prime 795508486121 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 59, 151, 2232317]
  · decide
  · simp [certP2, certP5, certP59, certP151, certP2232317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row966 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (966*q^2) := by
  apply repeatCertificate 966 2 483 241127 264 39123 5 [(2,4), (5,1), (1553,1), (2017,1), (4637,1), (4142569,1), (795508486121,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP1553, certP2017, certP4637, certP4142569, certP795508486121]
  · decide +kernel
private theorem certP312563 : Nat.Prime 312563 := by norm_num
private theorem certP10002017 : Nat.Prime 10002017 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 312563]
  · decide
  · simp [certP2, certP312563]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP32983 : Nat.Prime 32983 := by norm_num
private theorem certP417881 : Nat.Prime 417881 := by norm_num
private theorem certP449417 : Nat.Prime 449417 := by norm_num
private theorem certP3413 : Nat.Prime 3413 := by norm_num
private theorem certP30409831 : Nat.Prime 30409831 := by
  apply prime_of_lucas_residues _ 11 [2, 3, 3, 3, 3, 5, 11, 3413]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP3413]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1130205804522876312534727 : Nat.Prime 1130205804522876312534727 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 32983, 417881, 449417, 30409831]
  · decide
  · simp [certP2, certP3, certP32983, certP417881, certP449417, certP30409831]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27124939308549031500833449 : Nat.Prime 27124939308549031500833449 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 1130205804522876312534727]
  · decide
  · simp [certP2, certP3, certP1130205804522876312534727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row967 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (967*q^2) := by
  apply repeatCertificate 967 1 967 482254 966 967 1 [(2,4), (17,1), (10002017,1), (27124939308549031500833449,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP10002017, certP27124939308549031500833449]
  · decide +kernel
private theorem certP26591 : Nat.Prime 26591 := by norm_num
private theorem certP71795701 : Nat.Prime 71795701 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 5, 5, 26591]
  · decide
  · simp [certP2, certP3, certP5, certP26591]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1103 : Nat.Prime 1103 := by norm_num
private theorem certP8761 : Nat.Prime 8761 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP100069 : Nat.Prime 100069 := by norm_num
private theorem certP464720437 : Nat.Prime 464720437 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 3, 43, 100069]
  · decide
  · simp [certP2, certP3, certP43, certP100069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP35926172565266969 : Nat.Prime 35926172565266969 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 1103, 8761, 464720437]
  · decide
  · simp [certP2, certP1103, certP8761, certP464720437]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row968 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (968*q^2) := by
  apply repeatCertificate 968 2 484 241127 440 116101021696 8 [(71795701,1), (35926172565266969,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP71795701, certP35926172565266969]
  · decide +kernel
private theorem certP27427 : Nat.Prime 27427 := by norm_num
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP227 : Nat.Prime 227 := by norm_num
private theorem certP367 : Nat.Prime 367 := by norm_num
private theorem certP61981897 : Nat.Prime 61981897 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 31, 227, 367]
  · decide
  · simp [certP2, certP3, certP31, certP227, certP367]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP88398829428989 : Nat.Prime 88398829428989 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 27427, 61981897]
  · decide
  · simp [certP2, certP13, certP27427, certP61981897]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP37831 : Nat.Prime 37831 := by norm_num
private theorem certP104113 : Nat.Prime 104113 := by norm_num
private theorem certP23632193419 : Nat.Prime 23632193419 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 37831, 104113]
  · decide
  · simp [certP2, certP3, certP37831, certP104113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7609566280919 : Nat.Prime 7609566280919 := by
  apply prime_of_lucas_residues _ 7 [2, 7, 23, 23632193419]
  · decide
  · simp [certP2, certP7, certP23, certP23632193419]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30316512063181297 : Nat.Prime 30316512063181297 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 83, 7609566280919]
  · decide
  · simp [certP2, certP3, certP83, certP7609566280919]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row969 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (969*q^2) := by
  apply repeatCertificate 969 1 969 482254 576 78489 5 [(2,4), (5,1), (88398829428989,1), (30316512063181297,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP88398829428989, certP30316512063181297]
  · decide +kernel
private theorem certP5039 : Nat.Prime 5039 := by norm_num
private theorem certP379 : Nat.Prime 379 := by norm_num
private theorem certP7803611 : Nat.Prime 7803611 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 29, 71, 379]
  · decide
  · simp [certP2, certP5, certP29, certP71, certP379]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP934567 : Nat.Prime 934567 := by norm_num
private theorem certP49943 : Nat.Prime 49943 := by norm_num
private theorem certP18678683 : Nat.Prime 18678683 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 17, 49943]
  · decide
  · simp [certP2, certP11, certP17, certP49943]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2388778645481296078699764121 : Nat.Prime 2388778645481296078699764121 := by
  apply prime_of_lucas_residues _ 22 [2, 2, 2, 3, 5, 29, 5039, 7803611, 934567, 18678683]
  · decide
  · simp [certP2, certP3, certP5, certP29, certP5039, certP7803611, certP934567, certP18678683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2379223530899370894384965064517 : Nat.Prime 2379223530899370894384965064517 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 3, 83, 2388778645481296078699764121]
  · decide
  · simp [certP2, certP3, certP83, certP2388778645481296078699764121]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row970 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (970*q^2) := by
  apply repeatCertificate 970 2 485 241127 384 485 1 [(2,4), (13,1), (2379223530899370894384965064517,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP2379223530899370894384965064517]
  · decide +kernel
private theorem certP4793 : Nat.Prime 4793 := by norm_num
private theorem certP676373 : Nat.Prime 676373 := by norm_num
private theorem certP11447 : Nat.Prime 11447 := by norm_num
private theorem certP32429 : Nat.Prime 32429 := by norm_num
private theorem certP63848939237 : Nat.Prime 63848939237 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 43, 11447, 32429]
  · decide
  · simp [certP2, certP43, certP11447, certP32429]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP39371 : Nat.Prime 39371 := by norm_num
private theorem certP72871 : Nat.Prime 72871 := by norm_num
private theorem certP22653656697337 : Nat.Prime 22653656697337 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 7, 47, 39371, 72871]
  · decide
  · simp [certP2, certP3, certP7, certP47, certP39371, certP72871]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row971 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (971*q^2) := by
  apply repeatCertificate 971 1 971 482254 970 971 1 [(2,4), (4793,1), (676373,1), (63848939237,1), (22653656697337,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP4793, certP676373, certP63848939237, certP22653656697337]
  · decide +kernel
private theorem certP56941 : Nat.Prime 56941 := by norm_num
private theorem certP116443 : Nat.Prime 116443 := by norm_num
private theorem certP1800420706261 : Nat.Prime 1800420706261 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 3, 3, 3, 5, 11, 19, 137, 116443]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP19, certP137, certP116443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4461162645518493965117 : Nat.Prime 4461162645518493965117 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 23, 43, 56941, 1800420706261]
  · decide
  · simp [certP2, certP11, certP23, certP43, certP56941, certP1800420706261]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row972 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (972*q^2) := by
  apply repeatCertificate 972 2 486 241127 324 42845606719488 12 [(4461162645518493965117,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP4461162645518493965117]
  · decide +kernel
private theorem certP1013 : Nat.Prime 1013 := by norm_num
private theorem certP176321 : Nat.Prime 176321 := by norm_num
private theorem certP271 : Nat.Prime 271 := by norm_num
private theorem certP82141 : Nat.Prime 82141 := by norm_num
private theorem certP26267048981 : Nat.Prime 26267048981 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 59, 271, 82141]
  · decide
  · simp [certP2, certP5, certP59, certP271, certP82141]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP457 : Nat.Prime 457 := by norm_num
private theorem certP5227 : Nat.Prime 5227 := by norm_num
private theorem certP7526881 : Nat.Prime 7526881 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 3, 5, 5227]
  · decide
  · simp [certP2, certP3, certP5, certP5227]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP880584861953 : Nat.Prime 880584861953 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 457, 7526881]
  · decide
  · simp [certP2, certP457, certP7526881]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row973 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (973*q^2) := by
  apply repeatCertificate 973 1 973 482254 828 973 1 [(2,4), (17,1), (41,1), (1013,1), (176321,1), (26267048981,1), (880584861953,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP41, certP1013, certP176321, certP26267048981, certP880584861953]
  · decide +kernel
private theorem certP9041 : Nat.Prime 9041 := by norm_num
private theorem certP2178653 : Nat.Prime 2178653 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 17, 23, 199]
  · decide
  · simp [certP2, certP7, certP17, certP23, certP199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28069 : Nat.Prime 28069 := by norm_num
private theorem certP5838353 : Nat.Prime 5838353 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 13, 28069]
  · decide
  · simp [certP2, certP13, certP28069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP983 : Nat.Prime 983 := by norm_num
private theorem certP19121 : Nat.Prime 19121 := by norm_num
private theorem certP155109553 : Nat.Prime 155109553 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 13, 13, 19121]
  · decide
  · simp [certP2, certP3, certP13, certP19121]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP82335252923461 : Nat.Prime 82335252923461 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 5, 983, 155109553]
  · decide
  · simp [certP2, certP3, certP5, certP983, certP155109553]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row974 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (974*q^2) := by
  apply repeatCertificate 974 2 487 241127 486 487 1 [(2,4), (5,1), (9041,1), (2178653,1), (5838353,1), (82335252923461,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP9041, certP2178653, certP5838353, certP82335252923461]
  · decide +kernel
private theorem certP2437 : Nat.Prime 2437 := by norm_num
private theorem certP20753 : Nat.Prime 20753 := by norm_num
private theorem certP189617 : Nat.Prime 189617 := by norm_num
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP337 : Nat.Prime 337 := by norm_num
private theorem certP1511 : Nat.Prime 1511 := by norm_num
private theorem certP955765244377 : Nat.Prime 955765244377 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 3, 131, 199, 337, 1511]
  · decide
  · simp [certP2, certP3, certP131, certP199, certP337, certP1511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1525401330025693 : Nat.Prime 1525401330025693 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 3, 7, 19, 955765244377]
  · decide
  · simp [certP2, certP3, certP7, certP19, certP955765244377]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row975 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (975*q^2) := by
  apply repeatCertificate 975 1 975 482254 480 49359375 5 [(2,4), (2437,1), (20753,1), (189617,1), (1525401330025693,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2437, certP20753, certP189617, certP1525401330025693]
  · decide +kernel
private theorem certP1523 : Nat.Prime 1523 := by norm_num
private theorem certP8492249 : Nat.Prime 8492249 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 17, 41, 1523]
  · decide
  · simp [certP2, certP17, certP41, certP1523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP24239 : Nat.Prime 24239 := by norm_num
private theorem certP329165621 : Nat.Prime 329165621 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 97, 24239]
  · decide
  · simp [certP2, certP5, certP7, certP97, certP24239]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP991 : Nat.Prime 991 := by norm_num
private theorem certP5563 : Nat.Prime 5563 := by norm_num
private theorem certP20411 : Nat.Prime 20411 := by norm_num
private theorem certP4050881116669 : Nat.Prime 4050881116669 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 991, 5563, 20411]
  · decide
  · simp [certP2, certP3, certP991, certP5563, certP20411]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row976 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (976*q^2) := by
  apply repeatCertificate 976 2 488 241127 480 31981568 7 [(8492249,1), (329165621,1), (4050881116669,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP8492249, certP329165621, certP4050881116669]
  · decide +kernel
private theorem certP761 : Nat.Prime 761 := by norm_num
private theorem certP599 : Nat.Prime 599 := by norm_num
private theorem certP281 : Nat.Prime 281 := by norm_num
private theorem certP317 : Nat.Prime 317 := by norm_num
private theorem certP4810159 : Nat.Prime 4810159 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 3, 3, 281, 317]
  · decide
  · simp [certP2, certP3, certP281, certP317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP12032247166417 : Nat.Prime 12032247166417 := by
  apply prime_of_lucas_residues _ 15 [2, 2, 2, 2, 3, 3, 29, 599, 4810159]
  · decide
  · simp [certP2, certP3, certP29, certP599, certP4810159]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26729 : Nat.Prime 26729 := by norm_num
private theorem certP235601 : Nat.Prime 235601 := by norm_num
private theorem certP5667641216101 : Nat.Prime 5667641216101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 5, 26729, 235601]
  · decide
  · simp [certP2, certP3, certP5, certP26729, certP235601]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP294717343237253 : Nat.Prime 294717343237253 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 5667641216101]
  · decide
  · simp [certP2, certP13, certP5667641216101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row977 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (977*q^2) := by
  apply repeatCertificate 977 1 977 482254 976 977 1 [(2,4), (13,1), (137,1), (761,1), (12032247166417,1), (294717343237253,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP137, certP761, certP12032247166417, certP294717343237253]
  · decide +kernel
private theorem certP421 : Nat.Prime 421 := by norm_num
private theorem certP1597 : Nat.Prime 1597 := by norm_num
private theorem certP16741 : Nat.Prime 16741 := by norm_num
private theorem certP14797 : Nat.Prime 14797 := by norm_num
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP14897 : Nat.Prime 14897 := by norm_num
private theorem certP16931 : Nat.Prime 16931 := by norm_num
private theorem certP2522211071 : Nat.Prime 2522211071 := by
  apply prime_of_lucas_residues _ 14 [2, 5, 14897, 16931]
  · decide
  · simp [certP2, certP5, certP14897, certP16931]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4055715402169 : Nat.Prime 4055715402169 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 3, 67, 2522211071]
  · decide
  · simp [certP2, certP3, certP67, certP2522211071]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row978 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (978*q^2) := by
  apply repeatCertificate 978 2 489 241127 324 39609 5 [(2,4), (421,1), (457,1), (1597,1), (16741,1), (14797,1), (4055715402169,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP421, certP457, certP1597, certP16741, certP14797, certP4055715402169]
  · decide +kernel
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP38377 : Nat.Prime 38377 := by norm_num
private theorem certP1259 : Nat.Prime 1259 := by norm_num
private theorem certP628207 : Nat.Prime 628207 := by norm_num
private theorem certP47454756781 : Nat.Prime 47454756781 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 1259, 628207]
  · decide
  · simp [certP2, certP3, certP5, certP1259, certP628207]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1564488421556009 : Nat.Prime 1564488421556009 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 317, 47454756781]
  · decide
  · simp [certP2, certP13, certP317, certP47454756781]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17553372351247834258921 : Nat.Prime 17553372351247834258921 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 5, 7, 19, 19, 37, 1564488421556009]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP19, certP37, certP1564488421556009]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row979 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (979*q^2) := by
  apply repeatCertificate 979 1 979 482254 880 14333539 5 [(2,4), (353,1), (38377,1), (17553372351247834258921,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP353, certP38377, certP17553372351247834258921]
  · decide +kernel
private theorem certP20731 : Nat.Prime 20731 := by norm_num
private theorem certP10282577 : Nat.Prime 10282577 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 31, 20731]
  · decide
  · simp [certP2, certP31, certP20731]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3467 : Nat.Prime 3467 := by norm_num
private theorem certP14731 : Nat.Prime 14731 := by norm_num
private theorem certP373 : Nat.Prime 373 := by norm_num
private theorem certP967 : Nat.Prime 967 := by norm_num
private theorem certP1009 : Nat.Prime 1009 := by norm_num
private theorem certP3902813 : Nat.Prime 3902813 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 967, 1009]
  · decide
  · simp [certP2, certP967, certP1009]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11645993993 : Nat.Prime 11645993993 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 373, 3902813]
  · decide
  · simp [certP2, certP373, certP3902813]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP66616322724025912433 : Nat.Prime 66616322724025912433 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 3467, 14731, 11645993993]
  · decide
  · simp [certP2, certP7, certP3467, certP14731, certP11645993993]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row980 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (980*q^2) := by
  apply repeatCertificate 980 2 490 241127 336 301181440 9 [(10282577,1), (66616322724025912433,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP10282577, certP66616322724025912433]
  · decide +kernel
private theorem certP14177 : Nat.Prime 14177 := by norm_num
private theorem certP4639 : Nat.Prime 4639 := by norm_num
private theorem certP17761 : Nat.Prime 17761 := by norm_num
private theorem certP16349 : Nat.Prime 16349 := by norm_num
private theorem certP35111 : Nat.Prime 35111 := by norm_num
private theorem certP1150236361 : Nat.Prime 1150236361 := by
  apply prime_of_lucas_residues _ 33 [2, 2, 2, 3, 3, 5, 7, 13, 35111]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP13, certP35111]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37610428531979 : Nat.Prime 37610428531979 := by
  apply prime_of_lucas_residues _ 2 [2, 16349, 1150236361]
  · decide
  · simp [certP2, certP16349, certP1150236361]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15866094240485919586001921 : Nat.Prime 15866094240485919586001921 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 4639, 17761, 37610428531979]
  · decide
  · simp [certP2, certP5, certP4639, certP17761, certP37610428531979]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row981 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (981*q^2) := by
  apply repeatCertificate 981 1 981 482254 648 6436341 5 [(2,4), (14177,1), (15866094240485919586001921,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP14177, certP15866094240485919586001921]
  · decide +kernel
private theorem certP881 : Nat.Prime 881 := by norm_num
private theorem certP439 : Nat.Prime 439 := by norm_num
private theorem certP487 : Nat.Prime 487 := by norm_num
private theorem certP92358577 : Nat.Prime 92358577 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 3, 439, 487]
  · decide
  · simp [certP2, certP3, certP439, certP487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP32999 : Nat.Prime 32999 := by norm_num
private theorem certP257 : Nat.Prime 257 := by norm_num
private theorem certP59399 : Nat.Prime 59399 := by norm_num
private theorem certP3434930361517 : Nat.Prime 3434930361517 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 17, 257, 1103, 59399]
  · decide
  · simp [certP2, certP3, certP17, certP257, certP1103, certP59399]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP680095601998196899 : Nat.Prime 680095601998196899 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 32999, 3434930361517]
  · decide
  · simp [certP2, certP3, certP32999, certP3434930361517]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP35364971303906238749 : Nat.Prime 35364971303906238749 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 680095601998196899]
  · decide
  · simp [certP2, certP13, certP680095601998196899]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row982 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (982*q^2) := by
  apply repeatCertificate 982 2 491 241127 490 491 1 [(2,4), (17,1), (881,1), (92358577,1), (35364971303906238749,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP881, certP92358577, certP35364971303906238749]
  · decide +kernel
private theorem certP1987 : Nat.Prime 1987 := by norm_num
private theorem certP1049137 : Nat.Prime 1049137 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 11, 1987]
  · decide
  · simp [certP2, certP3, certP11, certP1987]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP61283 : Nat.Prime 61283 := by norm_num
private theorem certP49210249001 : Nat.Prime 49210249001 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 5, 5, 11, 73, 61283]
  · decide
  · simp [certP2, certP5, certP11, certP73, certP61283]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33829 : Nat.Prime 33829 := by norm_num
private theorem certP35591 : Nat.Prime 35591 := by norm_num
private theorem certP52976349317 : Nat.Prime 52976349317 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 11, 33829, 35591]
  · decide
  · simp [certP2, certP11, certP33829, certP35591]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP198343451842849 : Nat.Prime 198343451842849 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 2, 3, 3, 13, 52976349317]
  · decide
  · simp [certP2, certP3, certP13, certP52976349317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row983 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (983*q^2) := by
  apply repeatCertificate 983 1 983 482254 982 983 1 [(2,4), (13,1), (37,1), (1049137,1), (49210249001,1), (198343451842849,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP37, certP1049137, certP49210249001, certP198343451842849]
  · decide +kernel
private theorem certP387089 : Nat.Prime 387089 := by norm_num
private theorem certP347 : Nat.Prime 347 := by norm_num
private theorem certP2063 : Nat.Prime 2063 := by norm_num
private theorem certP377974609 : Nat.Prime 377974609 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 11, 347, 2063]
  · decide
  · simp [certP2, certP3, certP11, certP347, certP2063]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP1151 : Nat.Prime 1151 := by norm_num
private theorem certP46867 : Nat.Prime 46867 := by norm_num
private theorem certP323663503 : Nat.Prime 323663503 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 1151, 46867]
  · decide
  · simp [certP2, certP3, certP1151, certP46867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP39352303348753 : Nat.Prime 39352303348753 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 17, 149, 323663503]
  · decide
  · simp [certP2, certP3, certP17, certP149, certP323663503]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row984 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (984*q^2) := by
  apply repeatCertificate 984 2 492 241127 320 2015232 7 [(17,1), (387089,1), (377974609,1), (39352303348753,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP387089, certP377974609, certP39352303348753]
  · decide +kernel
private theorem certP1637 : Nat.Prime 1637 := by norm_num
private theorem certP145219 : Nat.Prime 145219 := by norm_num
private theorem certP209959 : Nat.Prime 209959 := by norm_num
private theorem certP11830133976149 : Nat.Prime 11830133976149 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 97, 145219, 209959]
  · decide
  · simp [certP2, certP97, certP145219, certP209959]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP3616453 : Nat.Prime 3616453 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 7, 113, 127]
  · decide
  · simp [certP2, certP3, certP7, certP113, certP127]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP523 : Nat.Prime 523 := by norm_num
private theorem certP4439148689 : Nat.Prime 4439148689 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 13, 13, 43, 73, 523]
  · decide
  · simp [certP2, certP13, certP43, certP73, certP523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP128431780750240937 : Nat.Prime 128431780750240937 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 3616453, 4439148689]
  · decide
  · simp [certP2, certP3616453, certP4439148689]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row985 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (985*q^2) := by
  apply repeatCertificate 985 1 985 482254 784 985 1 [(2,4), (1637,1), (11830133976149,1), (128431780750240937,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1637, certP11830133976149, certP128431780750240937]
  · decide +kernel
private theorem certP3137 : Nat.Prime 3137 := by norm_num
private theorem certP4397 : Nat.Prime 4397 := by norm_num
private theorem certP54121 : Nat.Prime 54121 := by norm_num
private theorem certP331 : Nat.Prime 331 := by norm_num
private theorem certP6553801 : Nat.Prime 6553801 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 3, 5, 5, 11, 331]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP331]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP383 : Nat.Prime 383 := by norm_num
private theorem certP3492961 : Nat.Prime 3492961 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 5, 19, 383]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP383]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP654022017641 : Nat.Prime 654022017641 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 31, 151, 3492961]
  · decide
  · simp [certP2, certP5, certP31, certP151, certP3492961]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row986 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (986*q^2) := by
  apply repeatCertificate 986 2 493 241127 448 493 1 [(2,4), (13,1), (3137,1), (4397,1), (54121,1), (6553801,1), (654022017641,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP3137, certP4397, certP54121, certP6553801, certP654022017641]
  · decide +kernel
private theorem certP191 : Nat.Prime 191 := by norm_num
private theorem certP488749 : Nat.Prime 488749 := by norm_num
private theorem certP28347443 : Nat.Prime 28347443 := by
  apply prime_of_lucas_residues _ 2 [2, 29, 488749]
  · decide
  · simp [certP2, certP29, certP488749]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21657446453 : Nat.Prime 21657446453 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 191, 28347443]
  · decide
  · simp [certP2, certP191, certP28347443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP387677 : Nat.Prime 387677 := by norm_num
private theorem certP719 : Nat.Prime 719 := by norm_num
private theorem certP2593 : Nat.Prime 2593 := by norm_num
private theorem certP48473543 : Nat.Prime 48473543 := by
  apply prime_of_lucas_residues _ 5 [2, 13, 719, 2593]
  · decide
  · simp [certP2, certP13, certP719, certP2593]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28968100572661734167 : Nat.Prime 28968100572661734167 := by
  apply prime_of_lucas_residues _ 5 [2, 23, 23, 31, 47, 387677, 48473543]
  · decide
  · simp [certP2, certP23, certP31, certP47, certP387677, certP48473543]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP579362011453234683341 : Nat.Prime 579362011453234683341 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 28968100572661734167]
  · decide
  · simp [certP2, certP5, certP28968100572661734167]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row987 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (987*q^2) := by
  apply repeatCertificate 987 1 987 482254 552 79947 5 [(2,4), (21657446453,1), (579362011453234683341,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP21657446453, certP579362011453234683341]
  · decide +kernel
private theorem certP25849 : Nat.Prime 25849 := by norm_num
private theorem certP25903 : Nat.Prime 25903 := by norm_num
private theorem certP3108361 : Nat.Prime 3108361 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 3, 5, 25903]
  · decide
  · simp [certP2, certP3, certP5, certP25903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP251 : Nat.Prime 251 := by norm_num
private theorem certP3253 : Nat.Prime 3253 := by norm_num
private theorem certP1633007 : Nat.Prime 1633007 := by
  apply prime_of_lucas_residues _ 5 [2, 251, 3253]
  · decide
  · simp [certP2, certP251, certP3253]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16561 : Nat.Prime 16561 := by norm_num
private theorem certP22059253 : Nat.Prime 22059253 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 37, 16561]
  · decide
  · simp [certP2, certP3, certP37, certP16561]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP253953001166059466202709 : Nat.Prime 253953001166059466202709 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 3, 7, 3108361, 1633007, 22059253]
  · decide
  · simp [certP2, certP3, certP7, certP3108361, certP1633007, certP22059253]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row988 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (988*q^2) := by
  apply repeatCertificate 988 2 494 241127 432 126464 9 [(373,1), (25849,1), (253953001166059466202709,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP373, certP25849, certP253953001166059466202709]
  · decide +kernel
private theorem certP614101 : Nat.Prime 614101 := by norm_num
private theorem certP6427 : Nat.Prime 6427 := by norm_num
private theorem certP1272547 : Nat.Prime 1272547 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 11, 6427]
  · decide
  · simp [certP2, certP3, certP11, certP6427]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7703999539 : Nat.Prime 7703999539 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 1009, 1272547]
  · decide
  · simp [certP2, certP3, certP1009, certP1272547]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1193 : Nat.Prime 1193 := by norm_num
private theorem certP17471 : Nat.Prime 17471 := by norm_num
private theorem certP513727 : Nat.Prime 513727 := by norm_num
private theorem certP9247087 : Nat.Prime 9247087 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 513727]
  · decide
  · simp [certP2, certP3, certP513727]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3083778197976977 : Nat.Prime 3083778197976977 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 1193, 17471, 9247087]
  · decide
  · simp [certP2, certP1193, certP17471, certP9247087]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1330415845673201366274361769 : Nat.Prime 1330415845673201366274361769 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 7703999539, 3083778197976977]
  · decide
  · simp [certP2, certP7, certP7703999539, certP3083778197976977]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row989 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (989*q^2) := by
  apply repeatCertificate 989 1 989 482254 924 989 1 [(2,4), (5,1), (614101,1), (1330415845673201366274361769,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP614101, certP1330415845673201366274361769]
  · decide +kernel
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP6121 : Nat.Prime 6121 := by norm_num
private theorem certP1321 : Nat.Prime 1321 := by norm_num
private theorem certP4493 : Nat.Prime 4493 := by norm_num
private theorem certP213669109 : Nat.Prime 213669109 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 3, 1321, 4493]
  · decide
  · simp [certP2, certP3, certP1321, certP4493]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP854676437 : Nat.Prime 854676437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 213669109]
  · decide
  · simp [certP2, certP213669109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP7451 : Nat.Prime 7451 := by norm_num
private theorem certP955516241 : Nat.Prime 955516241 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 7, 229, 7451]
  · decide
  · simp [certP2, certP5, certP7, certP229, certP7451]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9317686442902929744897449 : Nat.Prime 9317686442902929744897449 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 233, 6121, 854676437, 955516241]
  · decide
  · simp [certP2, certP233, certP6121, certP854676437, certP955516241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row990 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (990*q^2) := by
  apply repeatCertificate 990 2 495 241127 240 25059375 5 [(2,4), (41,1), (9317686442902929744897449,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP9317686442902929744897449]
  · decide +kernel
private theorem certP223 : Nat.Prime 223 := by norm_num
private theorem certP219761 : Nat.Prime 219761 := by norm_num
private theorem certP19778491 : Nat.Prime 19778491 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 5, 219761]
  · decide
  · simp [certP2, certP3, certP5, certP219761]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP118670947 : Nat.Prime 118670947 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 19778491]
  · decide
  · simp [certP2, certP3, certP19778491]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP45569643649 : Nat.Prime 45569643649 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 2, 2, 3, 118670947]
  · decide
  · simp [certP2, certP3, certP118670947]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP530603 : Nat.Prime 530603 := by norm_num
private theorem certP480839 : Nat.Prime 480839 := by norm_num
private theorem certP1020538463669 : Nat.Prime 1020538463669 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 530603, 480839]
  · decide
  · simp [certP2, certP530603, certP480839]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP32657230837409 : Nat.Prime 32657230837409 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 1020538463669]
  · decide
  · simp [certP2, certP1020538463669]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP63378540499234634364766201309 : Nat.Prime 63378540499234634364766201309 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 3, 7, 13, 13, 45569643649, 32657230837409]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP45569643649, certP32657230837409]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5088029231278556446803430641086521 : Nat.Prime 5088029231278556446803430641086521 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 3, 5, 223, 63378540499234634364766201309]
  · decide
  · simp [certP2, certP3, certP5, certP223, certP63378540499234634364766201309]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row991 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (991*q^2) := by
  apply repeatCertificate 991 1 991 482254 990 991 1 [(2,4), (5088029231278556446803430641086521,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5088029231278556446803430641086521]
  · decide +kernel
private theorem certP521 : Nat.Prime 521 := by norm_num
private theorem certP1298333 : Nat.Prime 1298333 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 89, 521]
  · decide
  · simp [certP2, certP7, certP89, certP521]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1199659693 : Nat.Prime 1199659693 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 3, 7, 11, 1298333]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP1298333]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP34319 : Nat.Prime 34319 := by norm_num
private theorem certP1621 : Nat.Prime 1621 := by norm_num
private theorem certP23957 : Nat.Prime 23957 := by norm_num
private theorem certP370246187599 : Nat.Prime 370246187599 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 227, 1621, 23957]
  · decide
  · simp [certP2, certP3, certP7, certP227, certP1621, certP23957]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP152477746946520973 : Nat.Prime 152477746946520973 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 34319, 370246187599]
  · decide
  · simp [certP2, certP3, certP34319, certP370246187599]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row992 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (992*q^2) := by
  apply repeatCertificate 992 2 496 241127 480 2080374784 7 [(1199659693,1), (152477746946520973,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP1199659693, certP152477746946520973]
  · decide +kernel
private theorem certP12613 : Nat.Prime 12613 := by norm_num
private theorem certP3089 : Nat.Prime 3089 := by norm_num
private theorem certP433 : Nat.Prime 433 := by norm_num
private theorem certP2486287 : Nat.Prime 2486287 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 11, 29, 433]
  · decide
  · simp [certP2, certP3, certP11, certP29, certP433]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5821 : Nat.Prime 5821 := by norm_num
private theorem certP7637153 : Nat.Prime 7637153 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 41, 5821]
  · decide
  · simp [certP2, certP41, certP5821]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15274307 : Nat.Prime 15274307 := by
  apply prime_of_lucas_residues _ 2 [2, 7637153]
  · decide
  · simp [certP2, certP7637153]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP91645843 : Nat.Prime 91645843 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 15274307]
  · decide
  · simp [certP2, certP3, certP15274307]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP153965016241 : Nat.Prime 153965016241 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 2, 3, 5, 7, 91645843]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP91645843]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16628221754029 : Nat.Prime 16628221754029 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 153965016241]
  · decide
  · simp [certP2, certP3, certP153965016241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP53126145301262881743062753 : Nat.Prime 53126145301262881743062753 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 13, 3089, 2486287, 16628221754029]
  · decide
  · simp [certP2, certP13, certP3089, certP2486287, certP16628221754029]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row993 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (993*q^2) := by
  apply repeatCertificate 993 1 993 482254 660 80433 5 [(2,4), (29,1), (12613,1), (53126145301262881743062753,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP12613, certP53126145301262881743062753]
  · decide +kernel
private theorem certP13967 : Nat.Prime 13967 := by norm_num
private theorem certP607 : Nat.Prime 607 := by norm_num
private theorem certP6073 : Nat.Prime 6073 := by norm_num
private theorem certP921577751 : Nat.Prime 921577751 := by
  apply prime_of_lucas_residues _ 37 [2, 5, 5, 5, 607, 6073]
  · decide
  · simp [certP2, certP5, certP607, certP6073]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP43019 : Nat.Prime 43019 := by norm_num
private theorem certP858229051 : Nat.Prime 858229051 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 5, 5, 7, 19, 43019]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP19, certP43019]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP71362629442542829526352821 : Nat.Prime 71362629442542829526352821 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 5, 17, 19, 13967, 921577751, 858229051]
  · decide
  · simp [certP2, certP5, certP17, certP19, certP13967, certP921577751, certP858229051]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row994 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (994*q^2) := by
  apply repeatCertificate 994 2 497 241127 420 1193297 5 [(2,4), (13,1), (17,1), (71362629442542829526352821,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP17, certP71362629442542829526352821]
  · decide +kernel
private theorem certP94781 : Nat.Prime 94781 := by norm_num
private theorem certP45557 : Nat.Prime 45557 := by norm_num
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP1319 : Nat.Prime 1319 := by norm_num
private theorem certP135649 : Nat.Prime 135649 := by norm_num
private theorem certP14650093 : Nat.Prime 14650093 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 135649]
  · decide
  · simp [certP2, certP3, certP135649]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6479856030261113 : Nat.Prime 6479856030261113 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 167, 251, 1319, 14650093]
  · decide
  · simp [certP2, certP167, certP251, certP1319, certP14650093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1607524492152123021222015973 : Nat.Prime 1607524492152123021222015973 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 67, 521, 45557, 6479856030261113]
  · decide
  · simp [certP2, certP3, certP13, certP67, certP521, certP45557, certP6479856030261113]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row995 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (995*q^2) := by
  apply repeatCertificate 995 1 995 482254 792 995 1 [(2,4), (17,1), (94781,1), (1607524492152123021222015973,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP94781, certP1607524492152123021222015973]
  · decide +kernel
private theorem certP5675801 : Nat.Prime 5675801 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 13, 37, 59]
  · decide
  · simp [certP2, certP5, certP13, certP37, certP59]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP1861 : Nat.Prime 1861 := by norm_num
private theorem certP34501 : Nat.Prime 34501 := by norm_num
private theorem certP19261908301 : Nat.Prime 19261908301 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 1861, 34501]
  · decide
  · simp [certP2, certP3, certP5, certP1861, certP34501]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP22198386221487451 : Nat.Prime 22198386221487451 := by
  apply prime_of_lucas_residues _ 12 [2, 3, 3, 5, 5, 13, 197, 19261908301]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP197, certP19261908301]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1271023665941905771969356089 : Nat.Prime 1271023665941905771969356089 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 97, 5675801, 22198386221487451]
  · decide
  · simp [certP2, certP13, certP97, certP5675801, certP22198386221487451]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row996 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (996*q^2) := by
  apply repeatCertificate 996 2 498 241127 328 127488 9 [(13,1), (101,1), (1271023665941905771969356089,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP101, certP1271023665941905771969356089]
  · decide +kernel
private theorem certP1097909 : Nat.Prime 1097909 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 7, 113, 347]
  · decide
  · simp [certP2, certP7, certP113, certP347]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP5507 : Nat.Prime 5507 := by norm_num
private theorem certP394271 : Nat.Prime 394271 := by norm_num
private theorem certP182867 : Nat.Prime 182867 := by norm_num
private theorem certP1097203 : Nat.Prime 1097203 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 182867]
  · decide
  · simp [certP2, certP3, certP182867]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP329160901 : Nat.Prime 329160901 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 5, 1097203]
  · decide
  · simp [certP2, certP3, certP5, certP1097203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4018396279409 : Nat.Prime 4018396279409 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 109, 329160901]
  · decide
  · simp [certP2, certP7, certP109, certP329160901]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP66542159018112365239 : Nat.Prime 66542159018112365239 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 394271, 4018396279409]
  · decide
  · simp [certP2, certP3, certP7, certP394271, certP4018396279409]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4747696008798321568828917389 : Nat.Prime 4747696008798321568828917389 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 41, 79, 5507, 66542159018112365239]
  · decide
  · simp [certP2, certP41, certP79, certP5507, certP66542159018112365239]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row997 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (997*q^2) := by
  apply repeatCertificate 997 1 997 482254 996 997 1 [(2,4), (1097909,1), (4747696008798321568828917389,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1097909, certP4747696008798321568828917389]
  · decide +kernel
private theorem certP42181 : Nat.Prime 42181 := by norm_num
private theorem certP7577 : Nat.Prime 7577 := by norm_num
private theorem certP29363 : Nat.Prime 29363 := by norm_num
private theorem certP679369 : Nat.Prime 679369 := by norm_num
private theorem certP54311 : Nat.Prime 54311 := by norm_num
private theorem certP80513 : Nat.Prime 80513 := by norm_num
private theorem certP26236449259 : Nat.Prime 26236449259 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 54311, 80513]
  · decide
  · simp [certP2, certP3, certP54311, certP80513]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1237266035558180313609306553 : Nat.Prime 1237266035558180313609306553 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 13, 7577, 29363, 679369, 26236449259]
  · decide
  · simp [certP2, certP3, certP13, certP7577, certP29363, certP679369, certP26236449259]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row998 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (998*q^2) := by
  apply repeatCertificate 998 2 499 241127 498 499 1 [(2,4), (42181,1), (1237266035558180313609306553,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP42181, certP1237266035558180313609306553]
  · decide +kernel
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP115522081 : Nat.Prime 115522081 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 5, 29, 43, 193]
  · decide
  · simp [certP2, certP3, certP5, certP29, certP43, certP193]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2741 : Nat.Prime 2741 := by norm_num
private theorem certP255361 : Nat.Prime 255361 := by norm_num
private theorem certP1399889003 : Nat.Prime 1399889003 := by
  apply prime_of_lucas_residues _ 2 [2, 2741, 255361]
  · decide
  · simp [certP2, certP2741, certP255361]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP290473546793776669 : Nat.Prime 290473546793776669 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 7, 7, 19, 41, 151, 1399889003]
  · decide
  · simp [certP2, certP3, certP7, certP19, certP41, certP151, certP1399889003]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row999 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (999*q^2) := by
  apply repeatCertificate 999 1 999 482254 648 530909559 5 [(2,4), (5,1), (17,1), (115522081,1), (290473546793776669,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP17, certP115522081, certP290473546793776669]
  · decide +kernel
private theorem certP10831 : Nat.Prime 10831 := by norm_num
private theorem certP33343 : Nat.Prime 33343 := by norm_num
private theorem certP55949 : Nat.Prime 55949 := by norm_num
private theorem certP41402261 : Nat.Prime 41402261 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 37, 55949]
  · decide
  · simp [certP2, certP5, certP37, certP55949]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1839565987008168762617 : Nat.Prime 1839565987008168762617 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 7, 13, 13, 13, 10831, 33343, 41402261]
  · decide
  · simp [certP2, certP7, certP13, certP10831, certP33343, certP41402261]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1000 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1000*q^2) := by
  apply repeatCertificate 1000 2 500 241127 400 800000000000 7 [(193,1), (1839565987008168762617,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP193, certP1839565987008168762617]
  · decide +kernel
private theorem certP673 : Nat.Prime 673 := by norm_num
private theorem certP14321 : Nat.Prime 14321 := by norm_num
private theorem certP1546669 : Nat.Prime 1546669 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 14321]
  · decide
  · simp [certP2, certP3, certP14321]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9433 : Nat.Prime 9433 := by norm_num
private theorem certP3221 : Nat.Prime 3221 := by norm_num
private theorem certP176791 : Nat.Prime 176791 := by norm_num
private theorem certP1060747 : Nat.Prime 1060747 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 176791]
  · decide
  · simp [certP2, certP3, certP176791]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP433315259817689 : Nat.Prime 433315259817689 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 83, 191, 3221, 1060747]
  · decide
  · simp [certP2, certP83, certP191, certP3221, certP1060747]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1921908680272110969416053 : Nat.Prime 1921908680272110969416053 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 37, 353, 9433, 433315259817689]
  · decide
  · simp [certP2, certP3, certP37, certP353, certP9433, certP433315259817689]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1001 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1001*q^2) := by
  apply repeatCertificate 1001 1 1001 482254 720 1001 1 [(2,4), (673,1), (1546669,1), (1921908680272110969416053,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP673, certP1546669, certP1921908680272110969416053]
  · decide +kernel
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP641 : Nat.Prime 641 := by norm_num
private theorem certP1453 : Nat.Prime 1453 := by norm_num
private theorem certP67058857 : Nat.Prime 67058857 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 641, 1453]
  · decide
  · simp [certP2, certP3, certP641, certP1453]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP449 : Nat.Prime 449 := by norm_num
private theorem certP21587 : Nat.Prime 21587 := by norm_num
private theorem certP4492851882769 : Nat.Prime 4492851882769 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 3, 3, 29, 37, 449, 21587]
  · decide
  · simp [certP2, certP3, certP29, certP37, certP449, certP21587]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP54147850891131989 : Nat.Prime 54147850891131989 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 131, 4492851882769]
  · decide
  · simp [certP2, certP23, certP131, certP4492851882769]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8880247546145646197 : Nat.Prime 8880247546145646197 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 41, 54147850891131989]
  · decide
  · simp [certP2, certP41, certP54147850891131989]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP71041980369165169577 : Nat.Prime 71041980369165169577 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 8880247546145646197]
  · decide
  · simp [certP2, certP8880247546145646197]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1705007528859964069849 : Nat.Prime 1705007528859964069849 := by
  apply prime_of_lucas_residues _ 21 [2, 2, 2, 3, 71041980369165169577]
  · decide
  · simp [certP2, certP3, certP71041980369165169577]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1002 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1002*q^2) := by
  apply repeatCertificate 1002 2 501 241127 332 501 1 [(2,4), (241,1), (67058857,1), (1705007528859964069849,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP241, certP67058857, certP1705007528859964069849]
  · decide +kernel
private theorem certP821 : Nat.Prime 821 := by norm_num
private theorem certP5569 : Nat.Prime 5569 := by norm_num
private theorem certP283 : Nat.Prime 283 := by norm_num
private theorem certP4387633 : Nat.Prime 4387633 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 3, 17, 19, 283]
  · decide
  · simp [certP2, certP3, certP17, certP19, certP283]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP293 : Nat.Prime 293 := by norm_num
private theorem certP2339 : Nat.Prime 2339 := by norm_num
private theorem certP5519 : Nat.Prime 5519 := by norm_num
private theorem certP7879 : Nat.Prime 7879 := by norm_num
private theorem certP47979444200150471 : Nat.Prime 47979444200150471 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 7, 23, 293, 2339, 5519, 7879]
  · decide
  · simp [certP2, certP5, certP7, certP23, certP293, certP2339, certP5519, certP7879]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5106820533509524640666619074653 : Nat.Prime 5106820533509524640666619074653 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 11, 11, 5569, 4387633, 47979444200150471]
  · decide
  · simp [certP2, certP3, certP11, certP5569, certP4387633, certP47979444200150471]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1003 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1003*q^2) := by
  apply repeatCertificate 1003 1 1003 482254 928 1003 1 [(2,4), (821,1), (5106820533509524640666619074653,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP821, certP5106820533509524640666619074653]
  · decide +kernel
private theorem certP4201 : Nat.Prime 4201 := by norm_num
private theorem certP593 : Nat.Prime 593 := by norm_num
private theorem certP6653 : Nat.Prime 6653 := by norm_num
private theorem certP15780917 : Nat.Prime 15780917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 593, 6653]
  · decide
  · simp [certP2, certP593, certP6653]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1325597029 : Nat.Prime 1325597029 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 15780917]
  · decide
  · simp [certP2, certP3, certP7, certP15780917]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10559 : Nat.Prime 10559 := by norm_num
private theorem certP12821 : Nat.Prime 12821 := by norm_num
private theorem certP32843 : Nat.Prime 32843 := by norm_num
private theorem certP11495051 : Nat.Prime 11495051 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 5, 7, 32843]
  · decide
  · simp [certP2, certP5, certP7, certP32843]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP74695911265386673 : Nat.Prime 74695911265386673 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 3, 10559, 12821, 11495051]
  · decide
  · simp [certP2, certP3, certP10559, certP12821, certP11495051]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1004 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1004*q^2) := by
  apply repeatCertificate 1004 2 502 241127 500 1028096 12 [(4201,1), (1325597029,1), (74695911265386673,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP4201, certP1325597029, certP74695911265386673]
  · decide +kernel
private theorem certP4801 : Nat.Prime 4801 := by norm_num
private theorem certP3803 : Nat.Prime 3803 := by norm_num
private theorem certP6282557 : Nat.Prime 6282557 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 59, 3803]
  · decide
  · simp [certP2, certP7, certP59, certP3803]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14537 : Nat.Prime 14537 := by norm_num
private theorem certP24207901 : Nat.Prime 24207901 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 5, 19, 31, 137]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP31, certP137]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4717296836267 : Nat.Prime 4717296836267 := by
  apply prime_of_lucas_residues _ 2 [2, 7, 31, 449, 24207901]
  · decide
  · simp [certP2, certP7, certP31, certP449, certP24207901]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6717430694844209 : Nat.Prime 6717430694844209 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 89, 4717296836267]
  · decide
  · simp [certP2, certP89, certP4717296836267]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP390605160043801064933 : Nat.Prime 390605160043801064933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 14537, 6717430694844209]
  · decide
  · simp [certP2, certP14537, certP6717430694844209]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1005 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1005*q^2) := by
  apply repeatCertificate 1005 1 1005 482254 528 81405 5 [(2,4), (4801,1), (6282557,1), (390605160043801064933,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP4801, certP6282557, certP390605160043801064933]
  · decide +kernel
private theorem certP1361 : Nat.Prime 1361 := by norm_num
private theorem certP757 : Nat.Prime 757 := by norm_num
private theorem certP1951 : Nat.Prime 1951 := by norm_num
private theorem certP70891537 : Nat.Prime 70891537 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 757, 1951]
  · decide
  · simp [certP2, certP3, certP757, certP1951]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP162263 : Nat.Prime 162263 := by norm_num
private theorem certP924683 : Nat.Prime 924683 := by norm_num
private theorem certP40408647101 : Nat.Prime 40408647101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 19, 23, 924683]
  · decide
  · simp [certP2, certP5, certP19, certP23, certP924683]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP42960339051408736777 : Nat.Prime 42960339051408736777 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 3, 7, 13, 162263, 40408647101]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP162263, certP40408647101]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1006 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1006*q^2) := by
  apply repeatCertificate 1006 2 503 241127 502 503 1 [(2,4), (13,1), (1361,1), (70891537,1), (42960339051408736777,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP1361, certP70891537, certP42960339051408736777]
  · decide +kernel
private theorem certP859 : Nat.Prime 859 := by norm_num
private theorem certP9623 : Nat.Prime 9623 := by norm_num
private theorem certP6312689 : Nat.Prime 6312689 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 41, 9623]
  · decide
  · simp [certP2, certP41, certP9623]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP43380798809 : Nat.Prime 43380798809 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 859, 6312689]
  · decide
  · simp [certP2, certP859, certP6312689]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP401 : Nat.Prime 401 := by norm_num
private theorem certP613 : Nat.Prime 613 := by norm_num
private theorem certP10010291 : Nat.Prime 10010291 := by
  apply prime_of_lucas_residues _ 6 [2, 5, 23, 71, 613]
  · decide
  · simp [certP2, certP5, certP23, certP71, certP613]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1481 : Nat.Prime 1481 := by norm_num
private theorem certP21977 : Nat.Prime 21977 := by norm_num
private theorem certP3710464819 : Nat.Prime 3710464819 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 19, 1481, 21977]
  · decide
  · simp [certP2, certP3, certP19, certP1481, certP21977]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP81630226019 : Nat.Prime 81630226019 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 3710464819]
  · decide
  · simp [certP2, certP11, certP3710464819]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP163260452039 : Nat.Prime 163260452039 := by
  apply prime_of_lucas_residues _ 11 [2, 81630226019]
  · decide
  · simp [certP2, certP81630226019]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP99612916993400241488249 : Nat.Prime 99612916993400241488249 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 19, 401, 10010291, 163260452039]
  · decide
  · simp [certP2, certP19, certP401, certP10010291, certP163260452039]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1007 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1007*q^2) := by
  apply repeatCertificate 1007 1 1007 482254 936 1007 1 [(2,4), (43380798809,1), (99612916993400241488249,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP43380798809, certP99612916993400241488249]
  · decide +kernel
private theorem certP3557 : Nat.Prime 3557 := by norm_num
private theorem certP31517 : Nat.Prime 31517 := by norm_num
private theorem certP4724902573 : Nat.Prime 4724902573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 31, 31, 31517]
  · decide
  · simp [certP2, certP3, certP13, certP31, certP31517]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP151553 : Nat.Prime 151553 := by norm_num
private theorem certP350281 : Nat.Prime 350281 := by norm_num
private theorem row1008 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1008*q^2) := by
  apply repeatCertificate 1008 2 504 241127 288 216710774784 7 [(3557,1), (4724902573,1), (151553,1), (350281,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP3557, certP4724902573, certP151553, certP350281]
  · decide +kernel
private theorem certP829 : Nat.Prime 829 := by norm_num
private theorem certP941 : Nat.Prime 941 := by norm_num
private theorem certP691 : Nat.Prime 691 := by norm_num
private theorem certP1607 : Nat.Prime 1607 := by norm_num
private theorem certP201577 : Nat.Prime 201577 := by norm_num
private theorem certP281791 : Nat.Prime 281791 := by norm_num
private theorem certP19427312957716004573 : Nat.Prime 19427312957716004573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 11, 691, 1607, 201577, 281791]
  · decide
  · simp [certP2, certP7, certP11, certP691, certP1607, certP201577, certP281791]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP731244059728430412127721 : Nat.Prime 731244059728430412127721 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 941, 19427312957716004573]
  · decide
  · simp [certP2, certP5, certP941, certP19427312957716004573]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1009 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1009*q^2) := by
  apply repeatCertificate 1009 1 1009 482254 1008 1009 1 [(2,4), (5,1), (13,1), (137,1), (829,1), (1013,1), (731244059728430412127721,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP137, certP829, certP1013, certP731244059728430412127721]
  · decide +kernel
private theorem certP139 : Nat.Prime 139 := by norm_num
private theorem certP2957 : Nat.Prime 2957 := by norm_num
private theorem certP237257 : Nat.Prime 237257 := by norm_num
private theorem certP41333 : Nat.Prime 41333 := by norm_num
private theorem certP26866451 : Nat.Prime 26866451 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 5, 13, 41333]
  · decide
  · simp [certP2, certP5, certP13, certP41333]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP63742535649071 : Nat.Prime 63742535649071 := by
  apply prime_of_lucas_residues _ 11 [2, 5, 237257, 26866451]
  · decide
  · simp [certP2, certP5, certP237257, certP26866451]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP77765893491866621 : Nat.Prime 77765893491866621 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 61, 63742535649071]
  · decide
  · simp [certP2, certP5, certP61, certP63742535649071]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP154598596261830842549 : Nat.Prime 154598596261830842549 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 71, 77765893491866621]
  · decide
  · simp [certP2, certP7, certP71, certP77765893491866621]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP254174315325305993588070509 : Nat.Prime 254174315325305993588070509 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 139, 2957, 154598596261830842549]
  · decide
  · simp [certP2, certP139, certP2957, certP154598596261830842549]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1010 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1010*q^2) := by
  apply repeatCertificate 1010 2 505 241127 400 315625 5 [(2,4), (229,1), (254174315325305993588070509,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP229, certP254174315325305993588070509]
  · decide +kernel
private theorem certP541 : Nat.Prime 541 := by norm_num
private theorem certP18661 : Nat.Prime 18661 := by norm_num
private theorem certP6577 : Nat.Prime 6577 := by norm_num
private theorem certP4380283 : Nat.Prime 4380283 := by
  apply prime_of_lucas_residues _ 14 [2, 3, 3, 37, 6577]
  · decide
  · simp [certP2, certP3, certP37, certP6577]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP853 : Nat.Prime 853 := by norm_num
private theorem certP31063 : Nat.Prime 31063 := by norm_num
private theorem certP17593834697 : Nat.Prime 17593834697 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 83, 853, 31063]
  · decide
  · simp [certP2, certP83, certP853, certP31063]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP38601194865904967181419354437 : Nat.Prime 38601194865904967181419354437 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 7, 11, 23, 421, 18661, 4380283, 17593834697]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP23, certP421, certP18661, certP4380283, certP17593834697]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1011 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1011*q^2) := by
  apply repeatCertificate 1011 1 1011 482254 672 81891 5 [(2,4), (541,1), (38601194865904967181419354437,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP541, certP38601194865904967181419354437]
  · decide +kernel
private theorem certP811 : Nat.Prime 811 := by norm_num
private theorem certP3386737 : Nat.Prime 3386737 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 29, 811]
  · decide
  · simp [certP2, certP3, certP29, certP811]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP30491 : Nat.Prime 30491 := by norm_num
private theorem certP712093 : Nat.Prime 712093 := by norm_num
private theorem certP130274565979 : Nat.Prime 130274565979 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 30491, 712093]
  · decide
  · simp [certP2, certP3, certP30491, certP712093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26576011459717 : Nat.Prime 26576011459717 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 17, 130274565979]
  · decide
  · simp [certP2, certP3, certP17, certP130274565979]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP182298074063700555223096601 : Nat.Prime 182298074063700555223096601 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 13, 19, 41, 3386737, 26576011459717]
  · decide
  · simp [certP2, certP5, certP13, certP19, certP41, certP3386737, certP26576011459717]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1012 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1012*q^2) := by
  apply repeatCertificate 1012 2 506 241127 440 1896536576 9 [(182298074063700555223096601,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP182298074063700555223096601]
  · decide +kernel
private theorem certP461 : Nat.Prime 461 := by norm_num
private theorem certP661 : Nat.Prime 661 := by norm_num
private theorem certP547 : Nat.Prime 547 := by norm_num
private theorem certP14057 : Nat.Prime 14057 := by norm_num
private theorem certP15378359 : Nat.Prime 15378359 := by
  apply prime_of_lucas_residues _ 17 [2, 547, 14057]
  · decide
  · simp [certP2, certP547, certP14057]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP27277 : Nat.Prime 27277 := by norm_num
private theorem certP993869 : Nat.Prime 993869 := by norm_num
private theorem certP28471669 : Nat.Prime 28471669 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 17, 233, 599]
  · decide
  · simp [certP2, certP3, certP17, certP233, certP599]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP74098583767335935713 : Nat.Prime 74098583767335935713 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 27277, 993869, 28471669]
  · decide
  · simp [certP2, certP3, certP27277, certP993869, certP28471669]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5555744564845309599520991017267313 : Nat.Prime 5555744564845309599520991017267313 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 461, 661, 15378359, 74098583767335935713]
  · decide
  · simp [certP2, certP461, certP661, certP15378359, certP74098583767335935713]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1013 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1013*q^2) := by
  apply repeatCertificate 1013 1 1013 482254 1012 1013 1 [(2,4), (5555744564845309599520991017267313,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5555744564845309599520991017267313]
  · decide +kernel
private theorem certP160877 : Nat.Prime 160877 := by norm_num
private theorem certP879961 : Nat.Prime 879961 := by norm_num
private theorem certP1759 : Nat.Prime 1759 := by norm_num
private theorem certP13229443 : Nat.Prime 13229443 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 97, 7577]
  · decide
  · simp [certP2, certP3, certP97, certP7577]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP139623541423 : Nat.Prime 139623541423 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 1759, 13229443]
  · decide
  · simp [certP2, certP3, certP1759, certP13229443]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP558494165693 : Nat.Prime 558494165693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 139623541423]
  · decide
  · simp [certP2, certP139623541423]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1014 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1014*q^2) := by
  apply repeatCertificate 1014 2 507 241127 312 1172914587 5 [(2,4), (5,1), (29,1), (160877,1), (879961,1), (558494165693,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP29, certP160877, certP879961, certP558494165693]
  · decide +kernel
private theorem certP278191 : Nat.Prime 278191 := by norm_num
private theorem certP307 : Nat.Prime 307 := by norm_num
private theorem certP389 : Nat.Prime 389 := by norm_num
private theorem certP85268023 : Nat.Prime 85268023 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 7, 17, 307, 389]
  · decide
  · simp [certP2, certP3, certP7, certP17, certP307, certP389]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13813419727 : Nat.Prime 13813419727 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 3, 85268023]
  · decide
  · simp [certP2, certP3, certP85268023]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6447421 : Nat.Prime 6447421 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 7, 7, 17, 43]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP17, certP43]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP64474211 : Nat.Prime 64474211 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 6447421]
  · decide
  · simp [certP2, certP5, certP6447421]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP128948423 : Nat.Prime 128948423 := by
  apply prime_of_lucas_residues _ 5 [2, 64474211]
  · decide
  · simp [certP2, certP64474211]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP85363856027 : Nat.Prime 85363856027 := by
  apply prime_of_lucas_residues _ 2 [2, 331, 128948423]
  · decide
  · simp [certP2, certP331, certP128948423]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP708552540784434569304210060241 : Nat.Prime 708552540784434569304210060241 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 3, 3, 5, 278191, 13813419727, 85363856027]
  · decide
  · simp [certP2, certP3, certP5, certP278191, certP13813419727, certP85363856027]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1015 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1015*q^2) := by
  apply repeatCertificate 1015 1 1015 482254 672 2437015 5 [(2,4), (708552540784434569304210060241,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP708552540784434569304210060241]
  · decide +kernel
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP6217 : Nat.Prime 6217 := by norm_num
private theorem certP25037 : Nat.Prime 25037 := by norm_num
private theorem certP643 : Nat.Prime 643 := by norm_num
private theorem certP271651 : Nat.Prime 271651 := by norm_num
private theorem certP35857933 : Nat.Prime 35857933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 271651]
  · decide
  · simp [certP2, certP3, certP11, certP271651]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1383399055141 : Nat.Prime 1383399055141 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 5, 643, 35857933]
  · decide
  · simp [certP2, certP3, certP5, certP643, certP35857933]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16600788661693 : Nat.Prime 16600788661693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1383399055141]
  · decide
  · simp [certP2, certP3, certP1383399055141]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP384075846476929249 : Nat.Prime 384075846476929249 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 241, 16600788661693]
  · decide
  · simp [certP2, certP3, certP241, certP16600788661693]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1016 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1016*q^2) := by
  apply repeatCertificate 1016 2 508 241127 504 8323072 8 [(5,1), (181,1), (6217,1), (25037,1), (384075846476929249,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP181, certP6217, certP25037, certP384075846476929249]
  · decide +kernel
private theorem certP9241 : Nat.Prime 9241 := by norm_num
private theorem certP2281 : Nat.Prime 2281 := by norm_num
private theorem certP38028833 : Nat.Prime 38028833 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 521, 2281]
  · decide
  · simp [certP2, certP521, certP2281]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7457 : Nat.Prime 7457 := by norm_num
private theorem certP856809301 : Nat.Prime 856809301 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 5, 383, 7457]
  · decide
  · simp [certP2, certP3, certP5, certP383, certP7457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17117 : Nat.Prime 17117 := by norm_num
private theorem certP29191 : Nat.Prime 29191 := by norm_num
private theorem certP69952728581 : Nat.Prime 69952728581 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 17117, 29191]
  · decide
  · simp [certP2, certP5, certP7, certP17117, certP29191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1017 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1017*q^2) := by
  apply repeatCertificate 1017 1 1017 482254 672 82377 3 [(2,4), (9241,1), (38028833,1), (856809301,1), (69952728581,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP9241, certP38028833, certP856809301, certP69952728581]
  · decide +kernel
private theorem certP349 : Nat.Prime 349 := by norm_num
private theorem certP4651 : Nat.Prime 4651 := by norm_num
private theorem certP66863 : Nat.Prime 66863 := by norm_num
private theorem certP532027 : Nat.Prime 532027 := by norm_num
private theorem certP52943890230704321 : Nat.Prime 52943890230704321 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 5, 4651, 66863, 532027]
  · decide
  · simp [certP2, certP5, certP4651, certP66863, certP532027]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20094747649283363626909 : Nat.Prime 20094747649283363626909 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 13, 811, 52943890230704321]
  · decide
  · simp [certP2, certP3, certP13, certP811, certP52943890230704321]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1018 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1018*q^2) := by
  apply repeatCertificate 1018 2 509 241127 508 509 1 [(2,4), (41,2), (349,1), (4793,1), (20094747649283363626909,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP41, certP349, certP4793, certP20094747649283363626909]
  · decide +kernel
private theorem certP39199 : Nat.Prime 39199 := by norm_num
private theorem certP68227 : Nat.Prime 68227 := by norm_num
private theorem certP246646648274753 : Nat.Prime 246646648274753 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 11, 131, 39199, 68227]
  · decide
  · simp [certP2, certP11, certP131, certP39199, certP68227]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP743 : Nat.Prime 743 := by norm_num
private theorem certP191339 : Nat.Prime 191339 := by norm_num
private theorem certP17948830358104741 : Nat.Prime 17948830358104741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 5, 37, 71, 89, 743, 191339]
  · decide
  · simp [certP2, certP3, certP5, certP37, certP71, certP89, certP743, certP191339]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1019 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1019*q^2) := by
  apply repeatCertificate 1019 1 1019 482254 1018 1019 1 [(2,4), (5,1), (257,1), (246646648274753,1), (17948830358104741,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP257, certP246646648274753, certP17948830358104741]
  · decide +kernel
private theorem certP318589 : Nat.Prime 318589 := by norm_num
private theorem certP2671 : Nat.Prime 2671 := by norm_num
private theorem certP2647 : Nat.Prime 2647 := by norm_num
private theorem certP774660433 : Nat.Prime 774660433 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 7, 13, 67, 2647]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP67, certP2647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP751815696830831 : Nat.Prime 751815696830831 := by
  apply prime_of_lucas_residues _ 47 [2, 5, 37, 43, 61, 774660433]
  · decide
  · simp [certP2, certP5, certP37, certP43, certP61, certP774660433]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9132837554917460385349 : Nat.Prime 9132837554917460385349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 379, 2671, 751815696830831]
  · decide
  · simp [certP2, certP3, certP379, certP2671, certP751815696830831]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1020 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1020*q^2) := by
  apply repeatCertificate 1020 2 510 241127 256 130560 9 [(13,1), (37,1), (318589,1), (9132837554917460385349,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP37, certP318589, certP9132837554917460385349]
  · decide +kernel
private theorem certP15773 : Nat.Prime 15773 := by norm_num
private theorem certP4129 : Nat.Prime 4129 := by norm_num
private theorem certP16229 : Nat.Prime 16229 := by norm_num
private theorem certP64731216607 : Nat.Prime 64731216607 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 7, 23, 4129, 16229]
  · decide
  · simp [certP2, certP3, certP7, certP23, certP4129, certP16229]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP26687 : Nat.Prime 26687 := by norm_num
private theorem certP128311 : Nat.Prime 128311 := by norm_num
private theorem certP787382443913209 : Nat.Prime 787382443913209 := by
  apply prime_of_lucas_residues _ 23 [2, 2, 2, 3, 11, 13, 67, 26687, 128311]
  · decide
  · simp [certP2, certP3, certP11, certP13, certP67, certP26687, certP128311]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP363505370212358058196578006917 : Nat.Prime 363505370212358058196578006917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1783, 64731216607, 787382443913209]
  · decide
  · simp [certP2, certP1783, certP64731216607, certP787382443913209]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1021 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1021*q^2) := by
  apply repeatCertificate 1021 1 1021 482254 1020 1021 1 [(2,4), (15773,1), (363505370212358058196578006917,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP15773, certP363505370212358058196578006917]
  · decide +kernel
private theorem certP94793 : Nat.Prime 94793 := by norm_num
private theorem certP391219 : Nat.Prime 391219 := by norm_num
private theorem certP1564877 : Nat.Prime 1564877 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 391219]
  · decide
  · simp [certP2, certP391219]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP499 : Nat.Prime 499 := by norm_num
private theorem certP3691 : Nat.Prime 3691 := by norm_num
private theorem certP7367237 : Nat.Prime 7367237 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 499, 3691]
  · decide
  · simp [certP2, certP499, certP3691]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP243644101 : Nat.Prime 243644101 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 5, 7, 181, 641]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP181, certP641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1022 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1022*q^2) := by
  apply repeatCertificate 1022 2 511 241127 432 511 1 [(2,4), (13,2), (941,1), (94793,1), (1564877,1), (7367237,1), (243644101,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP941, certP94793, certP1564877, certP7367237, certP243644101]
  · decide +kernel
private theorem certP61781 : Nat.Prime 61781 := by norm_num
private theorem certP62081 : Nat.Prime 62081 := by norm_num
private theorem certP3191 : Nat.Prime 3191 := by norm_num
private theorem certP368593 : Nat.Prime 368593 := by norm_num
private theorem certP164665236821 : Nat.Prime 164665236821 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 7, 3191, 368593]
  · decide
  · simp [certP2, certP5, certP7, certP3191, certP368593]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1129 : Nat.Prime 1129 := by norm_num
private theorem certP25545612041 : Nat.Prime 25545612041 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 13, 53, 821, 1129]
  · decide
  · simp [certP2, certP5, certP13, certP53, certP821, certP1129]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1023 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1023*q^2) := by
  apply repeatCertificate 1023 1 1023 482254 600 82863 5 [(2,4), (61781,1), (62081,1), (164665236821,1), (25545612041,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61781, certP62081, certP164665236821, certP25545612041]
  · decide +kernel
private theorem certP7109 : Nat.Prime 7109 := by norm_num
private theorem certP14593 : Nat.Prime 14593 := by norm_num
private theorem certP22901 : Nat.Prime 22901 := by norm_num
private theorem certP4580201 : Nat.Prime 4580201 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 22901]
  · decide
  · simp [certP2, certP5, certP22901]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21559 : Nat.Prime 21559 := by norm_num
private theorem certP5691577 : Nat.Prime 5691577 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 11, 21559]
  · decide
  · simp [certP2, certP3, certP11, certP21559]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1024 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1024*q^2) := by
  apply repeatCertificate 1024 2 512 241127 512 35184372088832 5 [(5,1), (7109,1), (14593,1), (4580201,1), (5691577,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP7109, certP14593, certP4580201, certP5691577]
  · decide +kernel
theorem range961_1024 (s : ℕ) (lo : 961 ≤ s) (hi : s ≤ 1024) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row961
  · exact row962
  · exact row963
  · exact row964
  · exact row965
  · exact row966
  · exact row967
  · exact row968
  · exact row969
  · exact row970
  · exact row971
  · exact row972
  · exact row973
  · exact row974
  · exact row975
  · exact row976
  · exact row977
  · exact row978
  · exact row979
  · exact row980
  · exact row981
  · exact row982
  · exact row983
  · exact row984
  · exact row985
  · exact row986
  · exact row987
  · exact row988
  · exact row989
  · exact row990
  · exact row991
  · exact row992
  · exact row993
  · exact row994
  · exact row995
  · exact row996
  · exact row997
  · exact row998
  · exact row999
  · exact row1000
  · exact row1001
  · exact row1002
  · exact row1003
  · exact row1004
  · exact row1005
  · exact row1006
  · exact row1007
  · exact row1008
  · exact row1009
  · exact row1010
  · exact row1011
  · exact row1012
  · exact row1013
  · exact row1014
  · exact row1015
  · exact row1016
  · exact row1017
  · exact row1018
  · exact row1019
  · exact row1020
  · exact row1021
  · exact row1022
  · exact row1023
  · exact row1024
end TotientCounterexample.RepeatedRange_961_1024
#print axioms TotientCounterexample.RepeatedRange_961_1024.range961_1024
