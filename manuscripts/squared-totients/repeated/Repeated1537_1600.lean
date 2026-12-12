import Repeated
namespace TotientCounterexample.RepeatedRange_1537_1600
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
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP132833 : Nat.Prime 132833 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP125621 : Nat.Prime 125621 := by norm_num
private theorem certP243453499 : Nat.Prime 243453499 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 17, 19, 125621]
  · decide
  · simp [certP2, certP3, certP17, certP19, certP125621]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP359 : Nat.Prime 359 := by norm_num
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP160877 : Nat.Prime 160877 := by norm_num
private theorem certP174451801261 : Nat.Prime 174451801261 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 11, 31, 53, 160877]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP31, certP53, certP160877]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP65759606485333951 : Nat.Prime 65759606485333951 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 5, 7, 359, 174451801261]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP359, certP174451801261]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1052153703765343217 : Nat.Prime 1052153703765343217 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 65759606485333951]
  · decide
  · simp [certP2, certP65759606485333951]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3073806008009787373374795397 : Nat.Prime 3073806008009787373374795397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 243453499, 1052153703765343217]
  · decide
  · simp [certP2, certP3, certP243453499, certP1052153703765343217]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1537 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1537*q^2) := by
  apply repeatCertificate 1537 1 1537 482254 1456 1537 1 [(2,4), (61,1), (132833,1), (3073806008009787373374795397,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP132833, certP3073806008009787373374795397]
  · decide +kernel
private theorem certP4241 : Nat.Prime 4241 := by norm_num
private theorem certP71 : Nat.Prime 71 := by norm_num
private theorem certP1319 : Nat.Prime 1319 := by norm_num
private theorem certP2622173 : Nat.Prime 2622173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 71, 1319]
  · decide
  · simp [certP2, certP7, certP71, certP1319]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP3823 : Nat.Prime 3823 := by norm_num
private theorem certP73493353 : Nat.Prime 73493353 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 3, 3, 89, 3823]
  · decide
  · simp [certP2, certP3, certP89, certP3823]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP356261 : Nat.Prime 356261 := by norm_num
private theorem certP4962709 : Nat.Prime 4962709 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 3, 3, 17, 17, 53]
  · decide
  · simp [certP2, certP3, certP17, certP53]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP360676012893997 : Nat.Prime 360676012893997 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 17, 356261, 4962709]
  · decide
  · simp [certP2, certP3, certP17, certP356261, certP4962709]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1538 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1538*q^2) := by
  apply repeatCertificate 1538 2 769 241127 768 769 1 [(2,4), (4241,1), (2622173,1), (73493353,1), (360676012893997,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP4241, certP2622173, certP73493353, certP360676012893997]
  · decide +kernel
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP173 : Nat.Prime 173 := by norm_num
private theorem certP313 : Nat.Prime 313 := by norm_num
private theorem certP1901 : Nat.Prime 1901 := by norm_num
private theorem certP151 : Nat.Prime 151 := by norm_num
private theorem certP84463 : Nat.Prime 84463 := by norm_num
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP4999 : Nat.Prime 4999 := by norm_num
private theorem certP2299541 : Nat.Prime 2299541 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 23, 4999]
  · decide
  · simp [certP2, certP5, certP23, certP4999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP351937750247197 : Nat.Prime 351937750247197 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 151, 84463, 2299541]
  · decide
  · simp [certP2, certP3, certP151, certP84463, certP2299541]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1539 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1539*q^2) := by
  apply repeatCertificate 1539 1 1539 482254 972 66248903619 5 [(2,4), (5,3), (41,1), (173,1), (313,1), (1901,1), (351937750247197,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP41, certP173, certP313, certP1901, certP351937750247197]
  · decide +kernel
private theorem certP149 : Nat.Prime 149 := by norm_num
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP733 : Nat.Prime 733 := by norm_num
private theorem certP1889 : Nat.Prime 1889 := by norm_num
private theorem certP47 : Nat.Prime 47 := by norm_num
private theorem certP27299 : Nat.Prime 27299 := by norm_num
private theorem certP7698319 : Nat.Prime 7698319 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 47, 27299]
  · decide
  · simp [certP2, certP3, certP47, certP27299]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP103 : Nat.Prime 103 := by norm_num
private theorem certP911 : Nat.Prime 911 := by norm_num
private theorem certP983 : Nat.Prime 983 := by norm_num
private theorem certP2029232459 : Nat.Prime 2029232459 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 103, 911, 983]
  · decide
  · simp [certP2, certP11, certP103, certP911, certP983]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP19207754761395107411389177 : Nat.Prime 19207754761395107411389177 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 37, 733, 1889, 7698319, 2029232459]
  · decide
  · simp [certP2, certP3, certP37, certP733, certP1889, certP7698319, certP2029232459]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1540 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1540*q^2) := by
  apply repeatCertificate 1540 2 770 241127 480 616000000 9 [(149,1), (19207754761395107411389177,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP149, certP19207754761395107411389177]
  · decide +kernel
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP36709 : Nat.Prime 36709 := by norm_num
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP463 : Nat.Prime 463 := by norm_num
private theorem certP211 : Nat.Prime 211 := by norm_num
private theorem certP533989 : Nat.Prime 533989 := by norm_num
private theorem certP2478776939 : Nat.Prime 2478776939 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 211, 533989]
  · decide
  · simp [certP2, certP11, certP211, certP533989]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP139 : Nat.Prime 139 := by norm_num
private theorem certP15859 : Nat.Prime 15859 := by norm_num
private theorem certP3518223997 : Nat.Prime 3518223997 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 3, 7, 19, 139, 15859]
  · decide
  · simp [certP2, certP3, certP7, certP19, certP139, certP15859]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP93224108383417495404943153 : Nat.Prime 93224108383417495404943153 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 13, 37, 463, 2478776939, 3518223997]
  · decide
  · simp [certP2, certP3, certP13, certP37, certP463, certP2478776939, certP3518223997]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP219018482857399861684483725022529 : Nat.Prime 219018482857399861684483725022529 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 36709, 93224108383417495404943153]
  · decide
  · simp [certP2, certP36709, certP93224108383417495404943153]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1541 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1541*q^2) := by
  apply repeatCertificate 1541 1 1541 482254 1452 1541 1 [(2,4), (113,1), (219018482857399861684483725022529,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP113, certP219018482857399861684483725022529]
  · decide +kernel
private theorem certP72797 : Nat.Prime 72797 := by norm_num
private theorem certP37277 : Nat.Prime 37277 := by norm_num
private theorem certP59 : Nat.Prime 59 := by norm_num
private theorem certP2777 : Nat.Prime 2777 := by norm_num
private theorem certP79 : Nat.Prime 79 := by norm_num
private theorem certP251 : Nat.Prime 251 := by norm_num
private theorem certP2731 : Nat.Prime 2731 := by norm_num
private theorem certP1556671 : Nat.Prime 1556671 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 5, 19, 2731]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP2731]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP370406751109 : Nat.Prime 370406751109 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 3, 79, 251, 1556671]
  · decide
  · simp [certP2, certP3, certP79, certP251, certP1556671]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8889762026617 : Nat.Prime 8889762026617 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 370406751109]
  · decide
  · simp [certP2, certP3, certP370406751109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP620479769163705889807 : Nat.Prime 620479769163705889807 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 59, 71, 2777, 8889762026617]
  · decide
  · simp [certP2, certP3, certP59, certP71, certP2777, certP8889762026617]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2127925440670622729798869589 : Nat.Prime 2127925440670622729798869589 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 23, 37277, 620479769163705889807]
  · decide
  · simp [certP2, certP23, certP37277, certP620479769163705889807]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1542 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1542*q^2) := by
  apply repeatCertificate 1542 2 771 241127 512 771 1 [(2,4), (72797,1), (2127925440670622729798869589,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP72797, certP2127925440670622729798869589]
  · decide +kernel
private theorem certP202921 : Nat.Prime 202921 := by norm_num
private theorem certP10039 : Nat.Prime 10039 := by norm_num
private theorem certP502271249 : Nat.Prime 502271249 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 53, 59, 10039]
  · decide
  · simp [certP2, certP53, certP59, certP10039]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP85049 : Nat.Prime 85049 := by norm_num
private theorem certP14893100489 : Nat.Prime 14893100489 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 7, 53, 59, 85049]
  · decide
  · simp [certP2, certP7, certP53, certP59, certP85049]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP107 : Nat.Prime 107 := by norm_num
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP397 : Nat.Prime 397 := by norm_num
private theorem certP19744579033 : Nat.Prime 19744579033 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 107, 107, 181, 397]
  · decide
  · simp [certP2, certP3, certP107, certP181, certP397]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1543 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1543*q^2) := by
  apply repeatCertificate 1543 1 1543 482254 1542 1543 1 [(2,4), (202921,1), (502271249,1), (14893100489,1), (19744579033,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP202921, certP502271249, certP14893100489, certP19744579033]
  · decide +kernel
private theorem certP343393 : Nat.Prime 343393 := by norm_num
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP27059 : Nat.Prime 27059 := by norm_num
private theorem certP9308297 : Nat.Prime 9308297 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 43, 27059]
  · decide
  · simp [certP2, certP43, certP27059]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP871621 : Nat.Prime 871621 := by norm_num
private theorem certP10459453 : Nat.Prime 10459453 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 871621]
  · decide
  · simp [certP2, certP3, certP871621]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP503 : Nat.Prime 503 := by norm_num
private theorem certP6217 : Nat.Prime 6217 := by norm_num
private theorem certP187629061 : Nat.Prime 187629061 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 5, 503, 6217]
  · decide
  · simp [certP2, certP3, certP5, certP503, certP6217]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1544 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1544*q^2) := by
  apply repeatCertificate 1544 2 772 241127 768 3162112 7 [(5,1), (37,1), (343393,1), (9308297,1), (10459453,1), (187629061,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP37, certP343393, certP9308297, certP10459453, certP187629061]
  · decide +kernel
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP101 : Nat.Prime 101 := by norm_num
private theorem certP229 : Nat.Prime 229 := by norm_num
private theorem certP171043 : Nat.Prime 171043 := by norm_num
private theorem certP30258190873 : Nat.Prime 30258190873 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 3, 3, 3, 3, 3, 7, 13, 171043]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP171043]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP67 : Nat.Prime 67 := by norm_num
private theorem certP3797 : Nat.Prime 3797 := by norm_num
private theorem certP158744977 : Nat.Prime 158744977 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 13, 67, 3797]
  · decide
  · simp [certP2, certP3, certP13, certP67, certP3797]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP25049004900739 : Nat.Prime 25049004900739 := by
  apply prime_of_lucas_residues _ 7 [2, 3, 7, 13, 17, 17, 158744977]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP17, certP158744977]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP100196019602957 : Nat.Prime 100196019602957 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 25049004900739]
  · decide
  · simp [certP2, certP25049004900739]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1545 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1545*q^2) := by
  apply repeatCertificate 1545 1 1545 482254 816 125145 5 [(2,4), (13,1), (73,1), (101,1), (229,1), (30258190873,1), (100196019602957,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP73, certP101, certP229, certP30258190873, certP100196019602957]
  · decide +kernel
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP197 : Nat.Prime 197 := by norm_num
private theorem certP5009 : Nat.Prime 5009 := by norm_num
private theorem certP785221 : Nat.Prime 785221 := by norm_num
private theorem certP46073 : Nat.Prime 46073 := by norm_num
private theorem certP89934497 : Nat.Prime 89934497 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 61, 46073]
  · decide
  · simp [certP2, certP61, certP46073]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP811 : Nat.Prime 811 := by norm_num
private theorem certP2857 : Nat.Prime 2857 := by norm_num
private theorem certP16069 : Nat.Prime 16069 := by norm_num
private theorem certP148929227453 : Nat.Prime 148929227453 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 811, 2857, 16069]
  · decide
  · simp [certP2, certP811, certP2857, certP16069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1546 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1546*q^2) := by
  apply repeatCertificate 1546 2 773 241127 772 773 1 [(2,4), (29,1), (197,1), (5009,1), (785221,1), (89934497,1), (148929227453,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP29, certP197, certP5009, certP785221, certP89934497, certP148929227453]
  · decide +kernel
private theorem certP10103 : Nat.Prime 10103 := by norm_num
private theorem certP640457 : Nat.Prime 640457 := by norm_num
private theorem certP1767661321 : Nat.Prime 1767661321 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 5, 23, 640457]
  · decide
  · simp [certP2, certP3, certP5, certP23, certP640457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17715812867454497 : Nat.Prime 17715812867454497 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 31, 10103, 1767661321]
  · decide
  · simp [certP2, certP31, certP10103, certP1767661321]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13381 : Nat.Prime 13381 := by norm_num
private theorem certP2007151 : Nat.Prime 2007151 := by
  apply prime_of_lucas_residues _ 22 [2, 3, 5, 5, 13381]
  · decide
  · simp [certP2, certP3, certP5, certP13381]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP7963 : Nat.Prime 7963 := by norm_num
private theorem certP7931149 : Nat.Prime 7931149 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 83, 7963]
  · decide
  · simp [certP2, certP3, certP83, certP7963]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP708587135432963489 : Nat.Prime 708587135432963489 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 13, 107, 2007151, 7931149]
  · decide
  · simp [certP2, certP13, certP107, certP2007151, certP7931149]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1547 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1547*q^2) := by
  apply repeatCertificate 1547 1 1547 482254 1152 1547 1 [(2,4), (17715812867454497,1), (708587135432963489,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17715812867454497, certP708587135432963489]
  · decide +kernel
private theorem certP719 : Nat.Prime 719 := by norm_num
private theorem certP3037057 : Nat.Prime 3037057 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 11, 719]
  · decide
  · simp [certP2, certP3, certP11, certP719]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP937 : Nat.Prime 937 := by norm_num
private theorem certP8807 : Nat.Prime 8807 := by norm_num
private theorem certP67421 : Nat.Prime 67421 := by norm_num
private theorem certP8629889 : Nat.Prime 8629889 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 67421]
  · decide
  · simp [certP2, certP67421]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP17259779 : Nat.Prime 17259779 := by
  apply prime_of_lucas_residues _ 2 [2, 8629889]
  · decide
  · simp [certP2, certP8629889]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP34519559 : Nat.Prime 34519559 := by
  apply prime_of_lucas_residues _ 7 [2, 17259779]
  · decide
  · simp [certP2, certP17259779]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1311743243 : Nat.Prime 1311743243 := by
  apply prime_of_lucas_residues _ 2 [2, 19, 34519559]
  · decide
  · simp [certP2, certP19, certP34519559]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP481916258750486079241 : Nat.Prime 481916258750486079241 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 5, 7, 53, 937, 8807, 1311743243]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP53, certP937, certP8807, certP1311743243]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1548 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1548*q^2) := by
  apply repeatCertificate 1548 2 774 241127 504 1300022784 9 [(3037057,1), (481916258750486079241,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP3037057, certP481916258750486079241]
  · decide +kernel
private theorem certP1091 : Nat.Prime 1091 := by norm_num
private theorem certP750571 : Nat.Prime 750571 := by norm_num
private theorem certP3534255699677 : Nat.Prime 3534255699677 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 83, 1091, 750571]
  · decide
  · simp [certP2, certP13, certP83, certP1091, certP750571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1171 : Nat.Prime 1171 := by norm_num
private theorem certP3001 : Nat.Prime 3001 := by norm_num
private theorem certP5153 : Nat.Prime 5153 := by norm_num
private theorem certP405439 : Nat.Prime 405439 := by norm_num
private theorem certP609780257 : Nat.Prime 609780257 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 47, 405439]
  · decide
  · simp [certP2, certP47, certP405439]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP132506638898695114693 : Nat.Prime 132506638898695114693 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 1171, 3001, 5153, 609780257]
  · decide
  · simp [certP2, certP3, certP1171, certP3001, certP5153, certP609780257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1549 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1549*q^2) := by
  apply repeatCertificate 1549 1 1549 482254 1548 1549 1 [(2,4), (5,1), (13,1), (3534255699677,1), (132506638898695114693,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP3534255699677, certP132506638898695114693]
  · decide +kernel
private theorem certP30047 : Nat.Prime 30047 := by norm_num
private theorem certP167 : Nat.Prime 167 := by norm_num
private theorem certP223 : Nat.Prime 223 := by norm_num
private theorem certP577 : Nat.Prime 577 := by norm_num
private theorem certP68087 : Nat.Prime 68087 := by norm_num
private theorem certP26335032065263 : Nat.Prime 26335032065263 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 167, 223, 577, 68087]
  · decide
  · simp [certP2, certP3, certP167, certP223, certP577, certP68087]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2354875196391713106337 : Nat.Prime 2354875196391713106337 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 3, 31, 30047, 26335032065263]
  · decide
  · simp [certP2, certP3, certP31, certP30047, certP26335032065263]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1550 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1550*q^2) := by
  apply repeatCertificate 1550 2 775 241127 600 7568359375 6 [(2,4), (37,1), (229,1), (2354875196391713106337,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP229, certP2354875196391713106337]
  · decide +kernel
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP15647 : Nat.Prime 15647 := by norm_num
private theorem certP6665623 : Nat.Prime 6665623 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 71, 15647]
  · decide
  · simp [certP2, certP3, certP71, certP15647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP159974953 : Nat.Prime 159974953 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 6665623]
  · decide
  · simp [certP2, certP3, certP6665623]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP298193312393 : Nat.Prime 298193312393 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 233, 159974953]
  · decide
  · simp [certP2, certP233, certP159974953]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP262897 : Nat.Prime 262897 := by norm_num
private theorem certP1481 : Nat.Prime 1481 := by norm_num
private theorem certP131009 : Nat.Prime 131009 := by norm_num
private theorem certP2620181 : Nat.Prime 2620181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 131009]
  · decide
  · simp [certP2, certP5, certP131009]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP62087808977 : Nat.Prime 62087808977 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 1481, 2620181]
  · decide
  · simp [certP2, certP1481, certP2620181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP267169932593740407793 : Nat.Prime 267169932593740407793 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 11, 31, 262897, 62087808977]
  · decide
  · simp [certP2, certP3, certP11, certP31, certP262897, certP62087808977]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1551 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1551*q^2) := by
  apply repeatCertificate 1551 1 1551 482254 920 1551 1 [(2,4), (89,1), (298193312393,1), (267169932593740407793,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP89, certP298193312393, certP267169932593740407793]
  · decide +kernel
private theorem certP281 : Nat.Prime 281 := by norm_num
private theorem certP599 : Nat.Prime 599 := by norm_num
private theorem certP10069 : Nat.Prime 10069 := by norm_num
private theorem certP474545123081 : Nat.Prime 474545123081 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 7, 281, 599, 10069]
  · decide
  · simp [certP2, certP5, certP7, certP281, certP599, certP10069]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP643 : Nat.Prime 643 := by norm_num
private theorem certP54751 : Nat.Prime 54751 := by norm_num
private theorem certP2542636441 : Nat.Prime 2542636441 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 3, 3, 5, 43, 54751]
  · decide
  · simp [certP2, certP3, certP5, certP43, certP54751]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15255818647 : Nat.Prime 15255818647 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 2542636441]
  · decide
  · simp [certP2, certP3, certP2542636441]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP61023274589 : Nat.Prime 61023274589 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 15255818647]
  · decide
  · simp [certP2, certP15255818647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3766844693829793 : Nat.Prime 3766844693829793 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 643, 61023274589]
  · decide
  · simp [certP2, certP3, certP643, certP61023274589]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1552 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1552*q^2) := by
  apply repeatCertificate 1552 2 776 241127 768 50855936 7 [(41,1), (474545123081,1), (3766844693829793,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP41, certP474545123081, certP3766844693829793]
  · decide +kernel
private theorem certP2837 : Nat.Prime 2837 := by norm_num
private theorem certP191 : Nat.Prime 191 := by norm_num
private theorem certP248533 : Nat.Prime 248533 := by norm_num
private theorem certP12923717 : Nat.Prime 12923717 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 248533]
  · decide
  · simp [certP2, certP13, certP248533]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8442030418741 : Nat.Prime 8442030418741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 19, 191, 12923717]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP191, certP12923717]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP252013 : Nat.Prime 252013 := by norm_num
private theorem certP740189 : Nat.Prime 740189 := by norm_num
private theorem certP2211684733 : Nat.Prime 2211684733 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 83, 740189]
  · decide
  · simp [certP2, certP3, certP83, certP740189]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP212321734369 : Nat.Prime 212321734369 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 3, 2211684733]
  · decide
  · simp [certP2, certP3, certP2211684733]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1284188093844835129 : Nat.Prime 1284188093844835129 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 252013, 212321734369]
  · decide
  · simp [certP2, certP3, certP252013, certP212321734369]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1553 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1553*q^2) := by
  apply repeatCertificate 1553 1 1553 482254 1552 1553 1 [(2,4), (2837,1), (8442030418741,1), (1284188093844835129,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP2837, certP8442030418741, certP1284188093844835129]
  · decide +kernel
private theorem certP1061 : Nat.Prime 1061 := by norm_num
private theorem certP83101 : Nat.Prime 83101 := by norm_num
private theorem certP177113 : Nat.Prime 177113 := by norm_num
private theorem certP25577 : Nat.Prime 25577 := by norm_num
private theorem certP808211 : Nat.Prime 808211 := by norm_num
private theorem certP9426255412633 : Nat.Prime 9426255412633 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 19, 25577, 808211]
  · decide
  · simp [certP2, certP3, certP19, certP25577, certP808211]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20850876972744197 : Nat.Prime 20850876972744197 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 79, 9426255412633]
  · decide
  · simp [certP2, certP7, certP79, certP9426255412633]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1554 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1554*q^2) := by
  apply repeatCertificate 1554 2 777 241127 432 62937 5 [(2,4), (5,1), (1061,1), (83101,1), (177113,1), (20850876972744197,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP1061, certP83101, certP177113, certP20850876972744197]
  · decide +kernel
private theorem certP3253 : Nat.Prime 3253 := by norm_num
private theorem certP66533 : Nat.Prime 66533 := by norm_num
private theorem certP3271 : Nat.Prime 3271 := by norm_num
private theorem certP311803 : Nat.Prime 311803 := by norm_num
private theorem certP4079630453 : Nat.Prime 4079630453 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3271, 311803]
  · decide
  · simp [certP2, certP3271, certP311803]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2767 : Nat.Prime 2767 := by norm_num
private theorem certP16363 : Nat.Prime 16363 := by norm_num
private theorem certP2650807 : Nat.Prime 2650807 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 3, 16363]
  · decide
  · simp [certP2, certP3, certP16363]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5633113320193 : Nat.Prime 5633113320193 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 2767, 2650807]
  · decide
  · simp [certP2, certP3, certP2767, certP2650807]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1555 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1555*q^2) := by
  apply repeatCertificate 1555 1 1555 482254 1240 4859375 6 [(2,4), (3253,1), (66533,1), (4079630453,1), (5633113320193,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP3253, certP66533, certP4079630453, certP5633113320193]
  · decide +kernel
private theorem certP263 : Nat.Prime 263 := by norm_num
private theorem certP740021 : Nat.Prime 740021 := by norm_num
private theorem certP4671012553 : Nat.Prime 4671012553 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 263, 740021]
  · decide
  · simp [certP2, certP3, certP263, certP740021]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP131 : Nat.Prime 131 := by norm_num
private theorem certP15161 : Nat.Prime 15161 := by norm_num
private theorem certP178597 : Nat.Prime 178597 := by norm_num
private theorem certP153701 : Nat.Prime 153701 := by norm_num
private theorem certP64554421 : Nat.Prime 64554421 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 5, 7, 153701]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP153701]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP824331306645024108013 : Nat.Prime 824331306645024108013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 131, 15161, 178597, 64554421]
  · decide
  · simp [certP2, certP3, certP131, certP15161, certP178597, certP64554421]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1556 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1556*q^2) := by
  apply repeatCertificate 1556 2 778 241127 776 199168 9 [(5,1), (4671012553,1), (824331306645024108013,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP4671012553, certP824331306645024108013]
  · decide +kernel
private theorem certP87701 : Nat.Prime 87701 := by norm_num
private theorem certP406932641 : Nat.Prime 406932641 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 2, 2, 5, 29, 87701]
  · decide
  · simp [certP2, certP5, certP29, certP87701]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3911 : Nat.Prime 3911 := by norm_num
private theorem certP7907 : Nat.Prime 7907 := by norm_num
private theorem certP4824187213 : Nat.Prime 4824187213 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 13, 3911, 7907]
  · decide
  · simp [certP2, certP3, certP13, certP3911, certP7907]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP700883 : Nat.Prime 700883 := by norm_num
private theorem certP269 : Nat.Prime 269 := by norm_num
private theorem certP4239979 : Nat.Prime 4239979 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 37, 71, 269]
  · decide
  · simp [certP2, certP3, certP37, certP71, certP269]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP59434584029141 : Nat.Prime 59434584029141 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 700883, 4239979]
  · decide
  · simp [certP2, certP5, certP700883, certP4239979]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1557 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1557*q^2) := by
  apply repeatCertificate 1557 1 1557 482254 1032 126117 3 [(2,4), (406932641,1), (4824187213,1), (59434584029141,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP406932641, certP4824187213, certP59434584029141]
  · decide +kernel
private theorem certP1021 : Nat.Prime 1021 := by norm_num
private theorem certP5657 : Nat.Prime 5657 := by norm_num
private theorem certP23143 : Nat.Prime 23143 := by norm_num
private theorem certP3286307 : Nat.Prime 3286307 := by
  apply prime_of_lucas_residues _ 2 [2, 71, 23143]
  · decide
  · simp [certP2, certP71, certP23143]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP74362554797 : Nat.Prime 74362554797 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5657, 3286307]
  · decide
  · simp [certP2, certP5657, certP3286307]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP293 : Nat.Prime 293 := by norm_num
private theorem certP277751 : Nat.Prime 277751 := by norm_num
private theorem certP205201 : Nat.Prime 205201 := by norm_num
private theorem certP66797885618573 : Nat.Prime 66797885618573 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 293, 277751, 205201]
  · decide
  · simp [certP2, certP293, certP277751, certP205201]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP13760364437426039 : Nat.Prime 13760364437426039 := by
  apply prime_of_lucas_residues _ 11 [2, 103, 66797885618573]
  · decide
  · simp [certP2, certP103, certP66797885618573]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP440331661997633249 : Nat.Prime 440331661997633249 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 13760364437426039]
  · decide
  · simp [certP2, certP13760364437426039]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3522653295981065993 : Nat.Prime 3522653295981065993 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 440331661997633249]
  · decide
  · simp [certP2, certP440331661997633249]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1558 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1558*q^2) := by
  apply repeatCertificate 1558 2 779 241127 720 779 1 [(2,4), (1021,1), (74362554797,1), (3522653295981065993,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP1021, certP74362554797, certP3522653295981065993]
  · decide +kernel
private theorem certP857 : Nat.Prime 857 := by norm_num
private theorem certP934441 : Nat.Prime 934441 := by norm_num
private theorem certP6335509981 : Nat.Prime 6335509981 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 113, 934441]
  · decide
  · simp [certP2, certP3, certP5, certP113, certP934441]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP20341 : Nat.Prime 20341 := by norm_num
private theorem certP194105985919 : Nat.Prime 194105985919 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 13, 19, 47, 137, 20341]
  · decide
  · simp [certP2, certP3, certP13, certP19, certP47, certP137, certP20341]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP36446962697783435283064235551 : Nat.Prime 36446962697783435283064235551 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 5, 5, 67, 983, 6335509981, 194105985919]
  · decide
  · simp [certP2, certP3, certP5, certP67, certP983, certP6335509981, certP194105985919]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP364469626977834352830642355511 : Nat.Prime 364469626977834352830642355511 := by
  apply prime_of_lucas_residues _ 13 [2, 5, 36446962697783435283064235551]
  · decide
  · simp [certP2, certP5, certP36446962697783435283064235551]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7289392539556687056612847110221 : Nat.Prime 7289392539556687056612847110221 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 364469626977834352830642355511]
  · decide
  · simp [certP2, certP5, certP364469626977834352830642355511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1559 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1559*q^2) := by
  apply repeatCertificate 1559 1 1559 482254 1558 1559 1 [(2,4), (5,1), (857,1), (7289392539556687056612847110221,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP857, certP7289392539556687056612847110221]
  · decide +kernel
private theorem certP7043 : Nat.Prime 7043 := by norm_num
private theorem certP300397 : Nat.Prime 300397 := by norm_num
private theorem certP25388352853 : Nat.Prime 25388352853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7043, 300397]
  · decide
  · simp [certP2, certP3, certP7043, certP300397]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4801 : Nat.Prime 4801 := by norm_num
private theorem certP75464068838341 : Nat.Prime 75464068838341 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 7, 13, 139, 139, 149, 4801]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP13, certP139, certP149, certP4801]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP229108912993203277 : Nat.Prime 229108912993203277 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 23, 75464068838341]
  · decide
  · simp [certP2, certP3, certP11, certP23, certP75464068838341]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1560 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1560*q^2) := by
  apply repeatCertificate 1560 2 780 241127 384 258785280 7 [(25388352853,1), (229108912993203277,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP25388352853, certP229108912993203277]
  · decide +kernel
private theorem certP960829 : Nat.Prime 960829 := by norm_num
private theorem certP883 : Nat.Prime 883 := by norm_num
private theorem certP18199 : Nat.Prime 18199 := by norm_num
private theorem certP2074687 : Nat.Prime 2074687 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 19, 18199]
  · decide
  · simp [certP2, certP3, certP19, certP18199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP176903 : Nat.Prime 176903 := by norm_num
private theorem certP130517 : Nat.Prime 130517 := by norm_num
private theorem certP38371999 : Nat.Prime 38371999 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 7, 130517]
  · decide
  · simp [certP2, certP3, certP7, certP130517]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2536840012860249670788349 : Nat.Prime 2536840012860249670788349 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 17, 883, 2074687, 176903, 38371999]
  · decide
  · simp [certP2, certP3, certP17, certP883, certP2074687, certP176903, certP38371999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1561 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1561*q^2) := by
  apply repeatCertificate 1561 1 1561 482254 1332 1561 1 [(2,4), (53,1), (149,1), (960829,1), (2536840012860249670788349,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP149, certP960829, certP2536840012860249670788349]
  · decide +kernel
private theorem certP12569 : Nat.Prime 12569 := by norm_num
private theorem certP964501 : Nat.Prime 964501 := by norm_num
private theorem certP149437855939 : Nat.Prime 149437855939 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 7, 17, 31, 964501]
  · decide
  · simp [certP2, certP3, certP7, certP17, certP31, certP964501]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3586508542537 : Nat.Prime 3586508542537 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 149437855939]
  · decide
  · simp [certP2, certP3, certP149437855939]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1471 : Nat.Prime 1471 := by norm_num
private theorem certP179849 : Nat.Prime 179849 := by norm_num
private theorem certP1416850423 : Nat.Prime 1416850423 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 13, 101, 179849]
  · decide
  · simp [certP2, certP3, certP13, certP101, certP179849]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP333469915557281 : Nat.Prime 333469915557281 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 5, 1471, 1416850423]
  · decide
  · simp [certP2, certP5, certP1471, certP1416850423]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1562 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1562*q^2) := by
  apply repeatCertificate 1562 2 781 241127 700 781 1 [(2,4), (17,1), (12569,1), (3586508542537,1), (333469915557281,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP12569, certP3586508542537, certP333469915557281]
  · decide +kernel
private theorem certP193 : Nat.Prime 193 := by norm_num
private theorem certP241141 : Nat.Prime 241141 := by norm_num
private theorem certP1087 : Nat.Prime 1087 := by norm_num
private theorem certP2203 : Nat.Prime 2203 := by norm_num
private theorem certP25373 : Nat.Prime 25373 := by norm_num
private theorem certP1370143 : Nat.Prime 1370143 := by
  apply prime_of_lucas_residues _ 5 [2, 3, 3, 3, 25373]
  · decide
  · simp [certP2, certP3, certP25373]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP523 : Nat.Prime 523 := by norm_num
private theorem certP473996993 : Nat.Prime 473996993 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 7, 7, 17, 17, 523]
  · decide
  · simp [certP2, certP7, certP17, certP523]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1298887323959999 : Nat.Prime 1298887323959999 := by
  apply prime_of_lucas_residues _ 7 [2, 1370143, 473996993]
  · decide
  · simp [certP2, certP1370143, certP473996993]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP57228975493677555941 : Nat.Prime 57228975493677555941 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 2203, 1298887323959999]
  · decide
  · simp [certP2, certP5, certP2203, certP1298887323959999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP208272037018728881074738717 : Nat.Prime 208272037018728881074738717 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 31, 1087, 57228975493677555941]
  · decide
  · simp [certP2, certP3, certP31, certP1087, certP57228975493677555941]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1563 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1563*q^2) := by
  apply repeatCertificate 1563 1 1563 482254 1040 1563 1 [(2,4), (193,1), (241141,1), (208272037018728881074738717,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP193, certP241141, certP208272037018728881074738717]
  · decide +kernel
private theorem certP337 : Nat.Prime 337 := by norm_num
private theorem certP1223 : Nat.Prime 1223 := by norm_num
private theorem certP17892491 : Nat.Prime 17892491 := by
  apply prime_of_lucas_residues _ 2 [2, 5, 7, 11, 19, 1223]
  · decide
  · simp [certP2, certP5, certP7, certP11, certP19, certP1223]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3767 : Nat.Prime 3767 := by norm_num
private theorem certP2027 : Nat.Prime 2027 := by norm_num
private theorem certP5412091 : Nat.Prime 5412091 := by
  apply prime_of_lucas_residues _ 10 [2, 3, 5, 89, 2027]
  · decide
  · simp [certP2, certP3, certP5, certP89, certP2027]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1051538573095667 : Nat.Prime 1051538573095667 := by
  apply prime_of_lucas_residues _ 2 [2, 17, 37, 41, 3767, 5412091]
  · decide
  · simp [certP2, certP17, certP37, certP41, certP3767, certP5412091]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP639697911479080173840899 : Nat.Prime 639697911479080173840899 := by
  apply prime_of_lucas_residues _ 2 [2, 17, 17892491, 1051538573095667]
  · decide
  · simp [certP2, certP17, certP17892491, certP1051538573095667]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9603145047123951569699575789 : Nat.Prime 9603145047123951569699575789 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 139, 639697911479080173840899]
  · decide
  · simp [certP2, certP3, certP139, certP639697911479080173840899]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1564 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1564*q^2) := by
  apply repeatCertificate 1564 2 782 241127 704 200192 9 [(5,1), (337,1), (9603145047123951569699575789,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP337, certP9603145047123951569699575789]
  · decide +kernel
private theorem certP1669 : Nat.Prime 1669 := by norm_num
private theorem certP727 : Nat.Prime 727 := by norm_num
private theorem certP4663 : Nat.Prime 4663 := by norm_num
private theorem certP198599 : Nat.Prime 198599 := by norm_num
private theorem certP503869 : Nat.Prime 503869 := by norm_num
private theorem certP8005430362481 : Nat.Prime 8005430362481 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 198599, 503869]
  · decide
  · simp [certP2, certP5, certP198599, certP503869]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP5210576051374262876353 : Nat.Prime 5210576051374262876353 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 2, 2, 2, 3, 727, 4663, 8005430362481]
  · decide
  · simp [certP2, certP3, certP727, certP4663, certP8005430362481]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1907070834802980212745199 : Nat.Prime 1907070834802980212745199 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 61, 5210576051374262876353]
  · decide
  · simp [certP2, certP3, certP61, certP5210576051374262876353]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6979879255378907578647428341 : Nat.Prime 6979879255378907578647428341 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 61, 1907070834802980212745199]
  · decide
  · simp [certP2, certP3, certP5, certP61, certP1907070834802980212745199]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1565 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1565*q^2) := by
  apply repeatCertificate 1565 1 1565 482254 1248 1565 1 [(2,4), (37,2), (1669,1), (6979879255378907578647428341,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP1669, certP6979879255378907578647428341]
  · decide +kernel
private theorem certP2089 : Nat.Prime 2089 := by norm_num
private theorem certP2383 : Nat.Prime 2383 := by norm_num
private theorem certP311 : Nat.Prime 311 := by norm_num
private theorem certP549097 : Nat.Prime 549097 := by norm_num
private theorem certP432203100143641 : Nat.Prime 432203100143641 := by
  apply prime_of_lucas_residues _ 19 [2, 2, 2, 3, 5, 7, 23, 131, 311, 549097]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP23, certP131, certP311, certP549097]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP43702413555637925215297 : Nat.Prime 43702413555637925215297 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 3, 13, 17, 2383, 432203100143641]
  · decide
  · simp [certP2, certP3, certP13, certP17, certP2383, certP432203100143641]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1566 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1566*q^2) := by
  apply repeatCertificate 1566 2 783 241127 504 5137263 4 [(2,4), (5,1), (53,1), (2089,1), (43702413555637925215297,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP53, certP2089, certP43702413555637925215297]
  · decide +kernel
private theorem certP1033 : Nat.Prime 1033 := by norm_num
private theorem certP166597 : Nat.Prime 166597 := by norm_num
private theorem certP372667 : Nat.Prime 372667 := by norm_num
private theorem certP9316675001 : Nat.Prime 9316675001 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 5, 5, 5, 5, 372667]
  · decide
  · simp [certP2, certP5, certP372667]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9967 : Nat.Prime 9967 := by norm_num
private theorem certP972319 : Nat.Prime 972319 := by norm_num
private theorem certP678377243111 : Nat.Prime 678377243111 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 7, 9967, 972319]
  · decide
  · simp [certP2, certP5, certP7, certP9967, certP972319]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP86832287118209 : Nat.Prime 86832287118209 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 678377243111]
  · decide
  · simp [certP2, certP678377243111]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1567 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1567*q^2) := by
  apply repeatCertificate 1567 1 1567 482254 1566 1567 1 [(2,4), (229,1), (1033,1), (166597,1), (9316675001,1), (86832287118209,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP229, certP1033, certP166597, certP9316675001, certP86832287118209]
  · decide +kernel
private theorem certP42611 : Nat.Prime 42611 := by norm_num
private theorem certP23521273 : Nat.Prime 23521273 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 23, 42611]
  · decide
  · simp [certP2, certP3, certP23, certP42611]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP39241 : Nat.Prime 39241 := by norm_num
private theorem certP29823161 : Nat.Prime 29823161 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 19, 39241]
  · decide
  · simp [certP2, certP5, certP19, certP39241]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1733 : Nat.Prime 1733 := by norm_num
private theorem certP4903 : Nat.Prime 4903 := by norm_num
private theorem certP16993799 : Nat.Prime 16993799 := by
  apply prime_of_lucas_residues _ 7 [2, 1733, 4903]
  · decide
  · simp [certP2, certP1733, certP4903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP543801569 : Nat.Prime 543801569 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 16993799]
  · decide
  · simp [certP2, certP16993799]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1568 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1568*q^2) := by
  apply repeatCertificate 1568 2 784 241127 672 7895290740736 7 [(23521273,1), (29823161,1), (543801569,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP23521273, certP29823161, certP543801569]
  · decide +kernel
private theorem certP1361 : Nat.Prime 1361 := by norm_num
private theorem certP45377 : Nat.Prime 45377 := by norm_num
private theorem certP39750253 : Nat.Prime 39750253 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 73, 45377]
  · decide
  · simp [certP2, certP3, certP73, certP45377]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP353 : Nat.Prime 353 := by norm_num
private theorem certP5158037 : Nat.Prime 5158037 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 281, 353]
  · decide
  · simp [certP2, certP13, certP281, certP353]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP191353 : Nat.Prime 191353 := by norm_num
private theorem certP385384943 : Nat.Prime 385384943 := by
  apply prime_of_lucas_residues _ 5 [2, 19, 53, 191353]
  · decide
  · simp [certP2, certP19, certP53, certP191353]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP10956917831345743193 : Nat.Prime 10956917831345743193 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 13, 53, 5158037, 385384943]
  · decide
  · simp [certP2, certP13, certP53, certP5158037, certP385384943]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1569 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1569*q^2) := by
  apply repeatCertificate 1569 1 1569 482254 1044 127089 5 [(2,4), (5,1), (41,1), (1361,1), (39750253,1), (10956917831345743193,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP41, certP1361, certP39750253, certP10956917831345743193]
  · decide +kernel
private theorem certP1549 : Nat.Prime 1549 := by norm_num
private theorem certP32687 : Nat.Prime 32687 := by norm_num
private theorem certP76631 : Nat.Prime 76631 := by norm_num
private theorem certP51347 : Nat.Prime 51347 := by norm_num
private theorem certP150446711 : Nat.Prime 150446711 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 293, 51347]
  · decide
  · simp [certP2, certP5, certP293, certP51347]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP300893423 : Nat.Prime 300893423 := by
  apply prime_of_lucas_residues _ 5 [2, 150446711]
  · decide
  · simp [certP2, certP150446711]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP154667042650999 : Nat.Prime 154667042650999 := by
  apply prime_of_lucas_residues _ 6 [2, 3, 3, 3, 3, 19, 167, 300893423]
  · decide
  · simp [certP2, certP3, certP19, certP167, certP300893423]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP38976094748051749 : Nat.Prime 38976094748051749 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 7, 154667042650999]
  · decide
  · simp [certP2, certP3, certP7, certP154667042650999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP390515134446179154366529013 : Nat.Prime 390515134446179154366529013 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 32687, 76631, 38976094748051749]
  · decide
  · simp [certP2, certP32687, certP76631, certP38976094748051749]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1570 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1570*q^2) := by
  apply repeatCertificate 1570 2 785 241127 624 785 1 [(2,4), (353,1), (1549,1), (390515134446179154366529013,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP353, certP1549, certP390515134446179154366529013]
  · decide +kernel
private theorem certP17417 : Nat.Prime 17417 := by norm_num
private theorem certP433 : Nat.Prime 433 := by norm_num
private theorem certP647 : Nat.Prime 647 := by norm_num
private theorem certP839332397 : Nat.Prime 839332397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 107, 433, 647]
  · decide
  · simp [certP2, certP7, certP107, certP433, certP647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP239 : Nat.Prime 239 := by norm_num
private theorem certP1721 : Nat.Prime 1721 := by norm_num
private theorem certP3203 : Nat.Prime 3203 := by norm_num
private theorem certP26469593 : Nat.Prime 26469593 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 1033, 3203]
  · decide
  · simp [certP2, certP1033, certP3203]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP182216678213 : Nat.Prime 182216678213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1721, 26469593]
  · decide
  · simp [certP2, certP1721, certP26469593]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP9929351229182797 : Nat.Prime 9929351229182797 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 19, 239, 182216678213]
  · decide
  · simp [certP2, certP3, certP19, certP239, certP182216678213]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1571 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1571*q^2) := by
  apply repeatCertificate 1571 1 1571 482254 1570 1571 1 [(2,4), (13,3), (101,1), (17417,1), (839332397,1), (9929351229182797,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP101, certP17417, certP839332397, certP9929351229182797]
  · decide +kernel
private theorem certP157 : Nat.Prime 157 := by norm_num
private theorem certP801517 : Nat.Prime 801517 := by norm_num
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP90793 : Nat.Prime 90793 := by norm_num
private theorem certP3813307 : Nat.Prime 3813307 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 7, 90793]
  · decide
  · simp [certP2, certP3, certP7, certP90793]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP33808779863 : Nat.Prime 33808779863 := by
  apply prime_of_lucas_residues _ 5 [2, 11, 13, 31, 3813307]
  · decide
  · simp [certP2, certP11, certP13, certP31, certP3813307]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4123994967688741 : Nat.Prime 4123994967688741 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 19, 107, 33808779863]
  · decide
  · simp [certP2, certP3, certP5, certP19, certP107, certP33808779863]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP82719289013659216037569 : Nat.Prime 82719289013659216037569 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 2, 2, 3, 3, 97, 359, 4123994967688741]
  · decide
  · simp [certP2, certP3, certP97, certP359, certP4123994967688741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1572 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1572*q^2) := by
  apply repeatCertificate 1572 2 786 241127 520 201216 9 [(157,1), (801517,1), (82719289013659216037569,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP157, certP801517, certP82719289013659216037569]
  · decide +kernel
private theorem certP29411 : Nat.Prime 29411 := by norm_num
private theorem certP101997349 : Nat.Prime 101997349 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 17, 17, 29411]
  · decide
  · simp [certP2, certP3, certP17, certP29411]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP407989397 : Nat.Prime 407989397 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 101997349]
  · decide
  · simp [certP2, certP101997349]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3079 : Nat.Prime 3079 := by norm_num
private theorem certP23827 : Nat.Prime 23827 := by norm_num
private theorem certP438712731341 : Nat.Prime 438712731341 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 13, 23, 3079, 23827]
  · decide
  · simp [certP2, certP5, certP13, certP23, certP3079, certP23827]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2632276388047 : Nat.Prime 2632276388047 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 438712731341]
  · decide
  · simp [certP2, certP3, certP438712731341]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7127122577544104741990940781 : Nat.Prime 7127122577544104741990940781 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 5, 7, 23, 229, 407989397, 2632276388047]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP23, certP229, certP407989397, certP2632276388047]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1573 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1573*q^2) := by
  apply repeatCertificate 1573 1 1573 482254 1320 23030293 3 [(2,4), (181,1), (7127122577544104741990940781,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP181, certP7127122577544104741990940781]
  · decide +kernel
private theorem certP22573 : Nat.Prime 22573 := by norm_num
private theorem certP50417 : Nat.Prime 50417 := by norm_num
private theorem certP2371 : Nat.Prime 2371 := by norm_num
private theorem certP1090493 : Nat.Prime 1090493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 67, 313]
  · decide
  · simp [certP2, certP13, certP67, certP313]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP428137 : Nat.Prime 428137 := by norm_num
private theorem certP68632352787330083 : Nat.Prime 68632352787330083 := by
  apply prime_of_lucas_residues _ 2 [2, 31, 2371, 1090493, 428137]
  · decide
  · simp [certP2, certP31, certP2371, certP1090493, certP428137]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP56830058872609652606989 : Nat.Prime 56830058872609652606989 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 3, 11, 17, 41, 68632352787330083]
  · decide
  · simp [certP2, certP3, certP11, certP17, certP41, certP68632352787330083]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1574 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1574*q^2) := by
  apply repeatCertificate 1574 2 787 241127 786 787 1 [(2,4), (5,1), (22573,1), (50417,1), (56830058872609652606989,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP22573, certP50417, certP56830058872609652606989]
  · decide +kernel
private theorem certP192391 : Nat.Prime 192391 := by norm_num
private theorem certP54383548753 : Nat.Prime 54383548753 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 3, 13, 151, 192391]
  · decide
  · simp [certP2, certP3, certP13, certP151, certP192391]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP6871 : Nat.Prime 6871 := by norm_num
private theorem certP118931 : Nat.Prime 118931 := by norm_num
private theorem certP530951220175741 : Nat.Prime 530951220175741 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 3, 5, 7, 7, 13, 17, 6871, 118931]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP13, certP17, certP6871, certP118931]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1575 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1575*q^2) := by
  apply repeatCertificate 1575 1 1575 482254 720 6458484375 5 [(2,4), (37,1), (54383548753,1), (530951220175741,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP37, certP54383548753, certP530951220175741]
  · decide +kernel
private theorem certP132169 : Nat.Prime 132169 := by norm_num
private theorem certP167033 : Nat.Prime 167033 := by norm_num
private theorem certP227 : Nat.Prime 227 := by norm_num
private theorem certP780193 : Nat.Prime 780193 := by norm_num
private theorem certP569 : Nat.Prime 569 := by norm_num
private theorem certP2969 : Nat.Prime 2969 := by norm_num
private theorem certP16113125219 : Nat.Prime 16113125219 := by
  apply prime_of_lucas_residues _ 2 [2, 19, 251, 569, 2969]
  · decide
  · simp [certP2, certP19, certP251, certP569, certP2969]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11414783533620438437 : Nat.Prime 11414783533620438437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 227, 780193, 16113125219]
  · decide
  · simp [certP2, certP227, certP780193, certP16113125219]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1576 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1576*q^2) := by
  apply repeatCertificate 1576 2 788 241127 784 3227648 7 [(5,1), (132169,1), (167033,1), (11414783533620438437,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP5, certP132169, certP167033, certP11414783533620438437]
  · decide +kernel
private theorem certP563 : Nat.Prime 563 := by norm_num
private theorem certP428512813 : Nat.Prime 428512813 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 7, 13, 17, 41, 563]
  · decide
  · simp [certP2, certP3, certP7, certP13, certP17, certP41, certP563]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP409 : Nat.Prime 409 := by norm_num
private theorem certP1709 : Nat.Prime 1709 := by norm_num
private theorem certP1141757 : Nat.Prime 1141757 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 11, 11, 337]
  · decide
  · simp [certP2, certP7, certP11, certP337]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14166167296381 : Nat.Prime 14166167296381 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 11, 11, 1709, 1141757]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP1709, certP1141757]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP821637703190099 : Nat.Prime 821637703190099 := by
  apply prime_of_lucas_residues _ 2 [2, 29, 14166167296381]
  · decide
  · simp [certP2, certP29, certP14166167296381]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3649306142871639576975221 : Nat.Prime 3649306142871639576975221 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 11, 13, 409, 3797, 821637703190099]
  · decide
  · simp [certP2, certP5, certP11, certP13, certP409, certP3797, certP821637703190099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1577 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1577*q^2) := by
  apply repeatCertificate 1577 1 1577 482254 1476 1577 1 [(2,4), (17,1), (428512813,1), (3649306142871639576975221,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP17, certP428512813, certP3649306142871639576975221]
  · decide +kernel
private theorem certP16741 : Nat.Prime 16741 := by norm_num
private theorem certP161441281 : Nat.Prime 161441281 := by
  apply prime_of_lucas_residues _ 37 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 7, 11, 13]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP11, certP13]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP92671 : Nat.Prime 92671 := by norm_num
private theorem certP708933151 : Nat.Prime 708933151 := by
  apply prime_of_lucas_residues _ 12 [2, 3, 3, 5, 5, 17, 92671]
  · decide
  · simp [certP2, certP3, certP5, certP17, certP92671]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP224326299104629 : Nat.Prime 224326299104629 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 3767, 708933151]
  · decide
  · simp [certP2, certP3, certP7, certP3767, certP708933151]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP325721786299921309 : Nat.Prime 325721786299921309 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 11, 224326299104629]
  · decide
  · simp [certP2, certP3, certP11, certP224326299104629]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1578 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1578*q^2) := by
  apply repeatCertificate 1578 2 789 241127 524 789 1 [(2,4), (193,1), (16741,1), (161441281,1), (325721786299921309,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP193, certP16741, certP161441281, certP325721786299921309]
  · decide +kernel
private theorem certP69557 : Nat.Prime 69557 := by norm_num
private theorem certP787 : Nat.Prime 787 := by norm_num
private theorem certP1423 : Nat.Prime 1423 := by norm_num
private theorem certP2557 : Nat.Prime 2557 := by norm_num
private theorem certP73043 : Nat.Prime 73043 := by norm_num
private theorem certP2241251413 : Nat.Prime 2241251413 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 2557, 73043]
  · decide
  · simp [certP2, certP3, certP2557, certP73043]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP295845186517 : Nat.Prime 295845186517 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 11, 2241251413]
  · decide
  · simp [certP2, certP3, certP11, certP2241251413]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP83307572084063657227 : Nat.Prime 83307572084063657227 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 13, 43, 59, 1423, 295845186517]
  · decide
  · simp [certP2, certP3, certP13, certP43, certP59, certP1423, certP295845186517]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3332302883362546289081 : Nat.Prime 3332302883362546289081 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 83307572084063657227]
  · decide
  · simp [certP2, certP5, certP83307572084063657227]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20980178953650591436053977 : Nat.Prime 20980178953650591436053977 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 787, 3332302883362546289081]
  · decide
  · simp [certP2, certP787, certP3332302883362546289081]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1579 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1579*q^2) := by
  apply repeatCertificate 1579 1 1579 482254 1578 1579 1 [(2,4), (5,2), (17,1), (53,1), (69557,1), (20980178953650591436053977,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP17, certP53, certP69557, certP20980178953650591436053977]
  · decide +kernel
private theorem certP4289 : Nat.Prime 4289 := by norm_num
private theorem certP4666433 : Nat.Prime 4666433 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 17, 4289]
  · decide
  · simp [certP2, certP17, certP4289]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1753 : Nat.Prime 1753 := by norm_num
private theorem certP241 : Nat.Prime 241 := by norm_num
private theorem certP571211 : Nat.Prime 571211 := by norm_num
private theorem certP1142423 : Nat.Prime 1142423 := by
  apply prime_of_lucas_residues _ 5 [2, 571211]
  · decide
  · simp [certP2, certP571211]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP119699 : Nat.Prime 119699 := by norm_num
private theorem certP5141136101892493 : Nat.Prime 5141136101892493 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 241, 1142423, 119699]
  · decide
  · simp [certP2, certP3, certP13, certP241, certP1142423, certP119699]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP170875323682268562741841 : Nat.Prime 170875323682268562741841 := by
  apply prime_of_lucas_residues _ 26 [2, 2, 2, 2, 3, 5, 79, 1753, 5141136101892493]
  · decide
  · simp [certP2, certP3, certP5, certP79, certP1753, certP5141136101892493]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1580 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1580*q^2) := by
  apply repeatCertificate 1580 2 790 241127 624 202240 9 [(17,1), (4666433,1), (170875323682268562741841,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP17, certP4666433, certP170875323682268562741841]
  · decide +kernel
private theorem certP1597 : Nat.Prime 1597 := by norm_num
private theorem certP1103 : Nat.Prime 1103 := by norm_num
private theorem certP5309 : Nat.Prime 5309 := by norm_num
private theorem certP859891 : Nat.Prime 859891 := by norm_num
private theorem certP299273024077 : Nat.Prime 299273024077 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 13, 23, 97, 859891]
  · decide
  · simp [certP2, certP3, certP13, certP23, certP97, certP859891]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31776809696495861 : Nat.Prime 31776809696495861 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5309, 299273024077]
  · decide
  · simp [certP2, certP5, certP5309, certP299273024077]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1910612459811510138487 : Nat.Prime 1910612459811510138487 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 11, 911, 31776809696495861]
  · decide
  · simp [certP2, certP3, certP11, certP911, certP31776809696495861]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1180147104176373582340650161 : Nat.Prime 1180147104176373582340650161 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 7, 1103, 1910612459811510138487]
  · decide
  · simp [certP2, certP5, certP7, certP1103, certP1910612459811510138487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1581 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1581*q^2) := by
  apply repeatCertificate 1581 1 1581 482254 960 128061 5 [(2,4), (53,1), (1597,1), (1180147104176373582340650161,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP53, certP1597, certP1180147104176373582340650161]
  · decide +kernel
private theorem certP282697 : Nat.Prime 282697 := by norm_num
private theorem certP23743 : Nat.Prime 23743 := by norm_num
private theorem certP56508341 : Nat.Prime 56508341 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 7, 17, 23743]
  · decide
  · simp [certP2, certP5, certP7, certP17, certP23743]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1695250231 : Nat.Prime 1695250231 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 56508341]
  · decide
  · simp [certP2, certP3, certP5, certP56508341]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1847 : Nat.Prime 1847 := by norm_num
private theorem certP104337031 : Nat.Prime 104337031 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 7, 269, 1847]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP269, certP1847]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP14815858403 : Nat.Prime 14815858403 := by
  apply prime_of_lucas_residues _ 2 [2, 71, 104337031]
  · decide
  · simp [certP2, certP71, certP104337031]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP361076060177022614752969 : Nat.Prime 361076060177022614752969 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 3, 599, 1695250231, 14815858403]
  · decide
  · simp [certP2, certP3, certP599, certP1695250231, certP14815858403]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1582 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1582*q^2) := by
  apply repeatCertificate 1582 2 791 241127 672 1899191 5 [(2,4), (282697,1), (361076060177022614752969,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP282697, certP361076060177022614752969]
  · decide +kernel
private theorem certP4337 : Nat.Prime 4337 := by norm_num
private theorem certP25561 : Nat.Prime 25561 := by norm_num
private theorem certP81517 : Nat.Prime 81517 := by norm_num
private theorem certP173713 : Nat.Prime 173713 := by norm_num
private theorem certP751 : Nat.Prime 751 := by norm_num
private theorem certP4261 : Nat.Prime 4261 := by norm_num
private theorem certP1193081 : Nat.Prime 1193081 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 5, 7, 4261]
  · decide
  · simp [certP2, certP5, certP7, certP4261]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP160248493166689 : Nat.Prime 160248493166689 := by
  apply prime_of_lucas_residues _ 17 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 23, 751, 1193081]
  · decide
  · simp [certP2, certP3, certP23, certP751, certP1193081]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP21152801098002949 : Nat.Prime 21152801098002949 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 11, 160248493166689]
  · decide
  · simp [certP2, certP3, certP11, certP160248493166689]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1583 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1583*q^2) := by
  apply repeatCertificate 1583 1 1583 482254 1582 1583 1 [(2,4), (4337,1), (25561,1), (81517,1), (173713,1), (21152801098002949,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP4337, certP25561, certP81517, certP173713, certP21152801098002949]
  · decide +kernel
private theorem certP1013 : Nat.Prime 1013 := by norm_num
private theorem certP7349 : Nat.Prime 7349 := by norm_num
private theorem certP40697 : Nat.Prime 40697 := by norm_num
private theorem certP17944935181 : Nat.Prime 17944935181 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 7349, 40697]
  · decide
  · simp [certP2, certP3, certP5, certP7349, certP40697]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4139 : Nat.Prime 4139 := by norm_num
private theorem certP11473309 : Nat.Prime 11473309 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 7, 11, 4139]
  · decide
  · simp [certP2, certP3, certP7, certP11, certP4139]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP148831764349 : Nat.Prime 148831764349 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 23, 47, 11473309]
  · decide
  · simp [certP2, certP3, certP23, certP47, certP11473309]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1584 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1584*q^2) := by
  apply repeatCertificate 1584 2 792 241127 480 4204265472 7 [(173,1), (1013,1), (17944935181,1), (148831764349,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP173, certP1013, certP17944935181, certP148831764349]
  · decide +kernel
private theorem certP75915929 : Nat.Prime 75915929 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 11, 41, 53, 397]
  · decide
  · simp [certP2, certP11, certP41, certP53, certP397]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP265098424069 : Nat.Prime 265098424069 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 97, 75915929]
  · decide
  · simp [certP2, certP3, certP97, certP75915929]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP69379 : Nat.Prime 69379 := by norm_num
private theorem certP201476617 : Nat.Prime 201476617 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 11, 11, 69379]
  · decide
  · simp [certP2, certP3, certP11, certP69379]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP925109 : Nat.Prime 925109 := by norm_num
private theorem certP51676588741 : Nat.Prime 51676588741 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 5, 7, 7, 19, 925109]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP19, certP925109]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP791283445100409658973 : Nat.Prime 791283445100409658973 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 19, 201476617, 51676588741]
  · decide
  · simp [certP2, certP19, certP201476617, certP51676588741]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP16781439543040614404803842001690961 : Nat.Prime 16781439543040614404803842001690961 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5, 265098424069, 791283445100409658973]
  · decide
  · simp [certP2, certP5, certP265098424069, certP791283445100409658973]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1585 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1585*q^2) := by
  apply repeatCertificate 1585 1 1585 482254 1264 1585 1 [(2,4), (16781439543040614404803842001690961,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP16781439543040614404803842001690961]
  · decide +kernel
private theorem certP853 : Nat.Prime 853 := by norm_num
private theorem certP32531 : Nat.Prime 32531 := by norm_num
private theorem certP1630844093 : Nat.Prime 1630844093 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 83, 151, 32531]
  · decide
  · simp [certP2, certP83, certP151, certP32531]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP373 : Nat.Prime 373 := by norm_num
private theorem certP1772213 : Nat.Prime 1772213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 13, 173, 197]
  · decide
  · simp [certP2, certP13, certP173, certP197]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2087 : Nat.Prime 2087 := by norm_num
private theorem certP2887 : Nat.Prime 2887 := by norm_num
private theorem certP9447464993 : Nat.Prime 9447464993 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 7, 7, 2087, 2887]
  · decide
  · simp [certP2, certP7, certP2087, certP2887]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP18894929987 : Nat.Prime 18894929987 := by
  apply prime_of_lucas_residues _ 2 [2, 9447464993]
  · decide
  · simp [certP2, certP9447464993]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP199843496444481746609 : Nat.Prime 199843496444481746609 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 373, 1772213, 18894929987]
  · decide
  · simp [certP2, certP373, certP1772213, certP18894929987]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1586 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1586*q^2) := by
  apply repeatCertificate 1586 2 793 241127 720 793 1 [(2,4), (853,1), (1630844093,1), (199843496444481746609,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP853, certP1630844093, certP199843496444481746609]
  · decide +kernel
private theorem certP593 : Nat.Prime 593 := by norm_num
private theorem certP3389 : Nat.Prime 3389 := by norm_num
private theorem certP27479 : Nat.Prime 27479 := by norm_num
private theorem certP557 : Nat.Prime 557 := by norm_num
private theorem certP621043 : Nat.Prime 621043 := by norm_num
private theorem certP4151051413 : Nat.Prime 4151051413 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 557, 621043]
  · decide
  · simp [certP2, certP3, certP557, certP621043]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP31698919406574567647 : Nat.Prime 31698919406574567647 := by
  apply prime_of_lucas_residues _ 5 [2, 41, 3389, 27479, 4151051413]
  · decide
  · simp [certP2, certP41, certP3389, certP27479, certP4151051413]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1775139486768175788233 : Nat.Prime 1775139486768175788233 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 7, 31698919406574567647]
  · decide
  · simp [certP2, certP7, certP31698919406574567647]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1587 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1587*q^2) := by
  apply repeatCertificate 1587 1 1587 482254 1012 444107667 3 [(2,4), (89,1), (353,1), (593,1), (1775139486768175788233,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP89, certP353, certP593, certP1775139486768175788233]
  · decide +kernel
private theorem certP261761 : Nat.Prime 261761 := by norm_num
private theorem certP28813 : Nat.Prime 28813 := by norm_num
private theorem certP7894763 : Nat.Prime 7894763 := by
  apply prime_of_lucas_residues _ 2 [2, 137, 28813]
  · decide
  · simp [certP2, certP137, certP28813]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP24798492691717 : Nat.Prime 24798492691717 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 261761, 7894763]
  · decide
  · simp [certP2, certP3, certP261761, certP7894763]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP997 : Nat.Prime 997 := by norm_num
private theorem certP12281 : Nat.Prime 12281 := by norm_num
private theorem certP59207 : Nat.Prime 59207 := by norm_num
private theorem certP385667975461469 : Nat.Prime 385667975461469 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 7, 19, 997, 12281, 59207]
  · decide
  · simp [certP2, certP7, certP19, certP997, certP12281, certP59207]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP64792219877526793 : Nat.Prime 64792219877526793 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 7, 385667975461469]
  · decide
  · simp [certP2, certP3, certP7, certP385667975461469]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1588 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1588*q^2) := by
  apply repeatCertificate 1588 2 794 241127 792 203264 9 [(13,1), (24798492691717,1), (64792219877526793,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP13, certP24798492691717, certP64792219877526793]
  · decide +kernel
private theorem certP22157 : Nat.Prime 22157 := by norm_num
private theorem certP22013 : Nat.Prime 22013 := by norm_num
private theorem certP78630437 : Nat.Prime 78630437 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 19, 47, 22013]
  · decide
  · simp [certP2, certP19, certP47, certP22013]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP20233 : Nat.Prime 20233 := by norm_num
private theorem certP180239 : Nat.Prime 180239 := by norm_num
private theorem certP3238336810057 : Nat.Prime 3238336810057 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 37, 20233, 180239]
  · decide
  · simp [certP2, certP3, certP37, certP20233, certP180239]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3413206997800079 : Nat.Prime 3413206997800079 := by
  apply prime_of_lucas_residues _ 7 [2, 17, 31, 3238336810057]
  · decide
  · simp [certP2, certP17, certP31, certP3238336810057]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP37321195052846985501252968381 : Nat.Prime 37321195052846985501252968381 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 17, 409, 78630437, 3413206997800079]
  · decide
  · simp [certP2, certP5, certP17, certP409, certP78630437, certP3413206997800079]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1589 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1589*q^2) := by
  apply repeatCertificate 1589 1 1589 482254 1356 1589 1 [(2,4), (5,2), (22157,1), (37321195052846985501252968381,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP22157, certP37321195052846985501252968381]
  · decide +kernel
private theorem certP38329 : Nat.Prime 38329 := by norm_num
private theorem certP126485701 : Nat.Prime 126485701 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 5, 11, 38329]
  · decide
  · simp [certP2, certP3, certP5, certP11, certP38329]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP797 : Nat.Prime 797 := by norm_num
private theorem certP18056833 : Nat.Prime 18056833 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 59, 797]
  · decide
  · simp [certP2, certP3, certP59, certP797]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP11267463793 : Nat.Prime 11267463793 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 3, 13, 18056833]
  · decide
  · simp [certP2, certP3, certP13, certP18056833]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP431 : Nat.Prime 431 := by norm_num
private theorem certP3119 : Nat.Prime 3119 := by norm_num
private theorem certP4099 : Nat.Prime 4099 := by norm_num
private theorem certP66122887333 : Nat.Prime 66122887333 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 431, 3119, 4099]
  · decide
  · simp [certP2, certP3, certP431, certP3119, certP4099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP96010432407517 : Nat.Prime 96010432407517 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 11, 11, 66122887333]
  · decide
  · simp [certP2, certP3, certP11, certP66122887333]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1590 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1590*q^2) := by
  apply repeatCertificate 1590 2 795 241127 416 795 1 [(2,4), (126485701,1), (11267463793,1), (96010432407517,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP126485701, certP11267463793, certP96010432407517]
  · decide +kernel
private theorem certP105769 : Nat.Prime 105769 := by norm_num
private theorem certP983233 : Nat.Prime 983233 := by norm_num
private theorem certP5779 : Nat.Prime 5779 := by norm_num
private theorem certP1756817 : Nat.Prime 1756817 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 19, 5779]
  · decide
  · simp [certP2, certP19, certP5779]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP607 : Nat.Prime 607 := by norm_num
private theorem certP919 : Nat.Prime 919 := by norm_num
private theorem certP22391 : Nat.Prime 22391 := by norm_num
private theorem certP9617637801311 : Nat.Prime 9617637801311 := by
  apply prime_of_lucas_residues _ 14 [2, 5, 7, 11, 607, 919, 22391]
  · decide
  · simp [certP2, certP5, certP7, certP11, certP607, certP919, certP22391]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP277777302446214339710281 : Nat.Prime 277777302446214339710281 := by
  apply prime_of_lucas_residues _ 13 [2, 2, 2, 3, 5, 137, 1756817, 9617637801311]
  · decide
  · simp [certP2, certP3, certP5, certP137, certP1756817, certP9617637801311]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1591 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1591*q^2) := by
  apply repeatCertificate 1591 1 1591 482254 1512 1591 1 [(2,4), (105769,1), (983233,1), (277777302446214339710281,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP105769, certP983233, certP277777302446214339710281]
  · decide +kernel
private theorem certP109 : Nat.Prime 109 := by norm_num
private theorem certP277 : Nat.Prime 277 := by norm_num
private theorem certP7573 : Nat.Prime 7573 := by norm_num
private theorem certP104723 : Nat.Prime 104723 := by norm_num
private theorem certP512304917 : Nat.Prime 512304917 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1223, 104723]
  · decide
  · simp [certP2, certP1223, certP104723]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP84449 : Nat.Prime 84449 := by norm_num
private theorem certP38677643 : Nat.Prime 38677643 := by
  apply prime_of_lucas_residues _ 2 [2, 229, 84449]
  · decide
  · simp [certP2, certP229, certP84449]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1933882151 : Nat.Prime 1933882151 := by
  apply prime_of_lucas_residues _ 13 [2, 5, 5, 38677643]
  · decide
  · simp [certP2, certP5, certP38677643]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP15471057209 : Nat.Prime 15471057209 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 1933882151]
  · decide
  · simp [certP2, certP1933882151]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1592 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1592*q^2) := by
  apply repeatCertificate 1592 2 796 241127 792 13041664 8 [(109,1), (181,1), (277,1), (7573,1), (512304917,1), (15471057209,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP109, certP181, certP277, certP7573, certP512304917, certP15471057209]
  · decide +kernel
private theorem certP16417 : Nat.Prime 16417 := by norm_num
private theorem certP526837 : Nat.Prime 526837 := by norm_num
private theorem certP33717569 : Nat.Prime 33717569 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 526837]
  · decide
  · simp [certP2, certP526837]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2153 : Nat.Prime 2153 := by norm_num
private theorem certP6257 : Nat.Prime 6257 := by norm_num
private theorem certP1051177 : Nat.Prime 1051177 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 7, 6257]
  · decide
  · simp [certP2, certP3, certP7, certP6257]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4204709 : Nat.Prime 4204709 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 1051177]
  · decide
  · simp [certP2, certP1051177]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2969298220457 : Nat.Prime 2969298220457 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 41, 2153, 4204709]
  · decide
  · simp [certP2, certP41, certP2153, certP4204709]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1924105246856137 : Nat.Prime 1924105246856137 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 2, 3, 3, 3, 3, 2969298220457]
  · decide
  · simp [certP2, certP3, certP2969298220457]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP93421658050752718614172321 : Nat.Prime 93421658050752718614172321 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 2, 2, 3, 3, 5, 33717569, 1924105246856137]
  · decide
  · simp [certP2, certP3, certP5, certP33717569, certP1924105246856137]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1593 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1593*q^2) := by
  apply repeatCertificate 1593 1 1593 482254 1044 10451673 4 [(2,4), (16417,1), (93421658050752718614172321,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP16417, certP93421658050752718614172321]
  · decide +kernel
private theorem certP9001 : Nat.Prime 9001 := by norm_num
private theorem certP3323 : Nat.Prime 3323 := by norm_num
private theorem certP2543 : Nat.Prime 2543 := by norm_num
private theorem certP55541 : Nat.Prime 55541 := by norm_num
private theorem certP2259852209 : Nat.Prime 2259852209 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2543, 55541]
  · decide
  · simp [certP2, certP2543, certP55541]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4799 : Nat.Prime 4799 := by norm_num
private theorem certP559467421 : Nat.Prime 559467421 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 3, 5, 29, 67, 4799]
  · decide
  · simp [certP2, certP3, certP5, certP29, certP67, certP4799]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP924289164172022587938341 : Nat.Prime 924289164172022587938341 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 11, 3323, 2259852209, 559467421]
  · decide
  · simp [certP2, certP5, certP11, certP3323, certP2259852209, certP559467421]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1594 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1594*q^2) := by
  apply repeatCertificate 1594 2 797 241127 796 797 1 [(2,4), (5,1), (13,1), (17,1), (37,1), (9001,1), (924289164172022587938341,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP17, certP37, certP9001, certP924289164172022587938341]
  · decide +kernel
private theorem certP2953 : Nat.Prime 2953 := by norm_num
private theorem certP27073 : Nat.Prime 27073 := by norm_num
private theorem certP19333 : Nat.Prime 19333 := by norm_num
private theorem certP108883457 : Nat.Prime 108883457 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 19333]
  · decide
  · simp [certP2, certP11, certP19333]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1181 : Nat.Prime 1181 := by norm_num
private theorem certP8469789511 : Nat.Prime 8469789511 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 7, 13, 37, 71, 1181]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP13, certP37, certP71, certP1181]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP135516632177 : Nat.Prime 135516632177 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 8469789511]
  · decide
  · simp [certP2, certP8469789511]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1595 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1595*q^2) := by
  apply repeatCertificate 1595 1 1595 482254 1120 996875 5 [(2,4), (61,1), (269,1), (2953,1), (27073,1), (108883457,1), (135516632177,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP61, certP269, certP2953, certP27073, certP108883457, certP135516632177]
  · decide +kernel
private theorem certP829 : Nat.Prime 829 := by norm_num
private theorem certP117979 : Nat.Prime 117979 := by norm_num
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP541 : Nat.Prime 541 := by norm_num
private theorem certP1099313 : Nat.Prime 1099313 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 127, 541]
  · decide
  · simp [certP2, certP127, certP541]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1402859 : Nat.Prime 1402859 := by
  apply prime_of_lucas_residues _ 2 [2, 599, 1171]
  · decide
  · simp [certP2, certP599, certP1171]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP8123 : Nat.Prime 8123 := by norm_num
private theorem certP5084999 : Nat.Prime 5084999 := by
  apply prime_of_lucas_residues _ 17 [2, 313, 8123]
  · decide
  · simp [certP2, certP313, certP8123]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP85602439345693 : Nat.Prime 85602439345693 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 1402859, 5084999]
  · decide
  · simp [certP2, certP3, certP1402859, certP5084999]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP133227371980325524599298933 : Nat.Prime 133227371980325524599298933 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 117979, 1099313, 85602439345693]
  · decide
  · simp [certP2, certP3, certP117979, certP1099313, certP85602439345693]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1596 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1596*q^2) := by
  apply repeatCertificate 1596 2 798 241127 432 16547328 9 [(829,1), (133227371980325524599298933,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP829, certP133227371980325524599298933]
  · decide +kernel
private theorem certP4001 : Nat.Prime 4001 := by norm_num
private theorem certP179 : Nat.Prime 179 := by norm_num
private theorem certP2099 : Nat.Prime 2099 := by norm_num
private theorem certP109710533 : Nat.Prime 109710533 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 73, 179, 2099]
  · decide
  · simp [certP2, certP73, certP179, certP2099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP109962821 : Nat.Prime 109962821 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 11, 41, 73, 167]
  · decide
  · simp [certP2, certP5, certP11, certP41, certP73, certP167]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP379 : Nat.Prime 379 := by norm_num
private theorem certP42569 : Nat.Prime 42569 := by norm_num
private theorem certP32267303 : Nat.Prime 32267303 := by
  apply prime_of_lucas_residues _ 5 [2, 379, 42569]
  · decide
  · simp [certP2, certP379, certP42569]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP64534607 : Nat.Prime 64534607 := by
  apply prime_of_lucas_residues _ 5 [2, 32267303]
  · decide
  · simp [certP2, certP32267303]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1290692141 : Nat.Prime 1290692141 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 5, 64534607]
  · decide
  · simp [certP2, certP5, certP64534607]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2581384283 : Nat.Prime 2581384283 := by
  apply prime_of_lucas_residues _ 2 [2, 1290692141]
  · decide
  · simp [certP2, certP1290692141]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP54818276633789 : Nat.Prime 54818276633789 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5309, 2581384283]
  · decide
  · simp [certP2, certP5309, certP2581384283]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1597 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1597*q^2) := by
  apply repeatCertificate 1597 1 1597 482254 1596 1597 1 [(2,4), (13,1), (4001,1), (109710533,1), (109962821,1), (54818276633789,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP13, certP4001, certP109710533, certP109962821, certP54818276633789]
  · decide +kernel
private theorem certP46049 : Nat.Prime 46049 := by norm_num
private theorem certP13538407 : Nat.Prime 13538407 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 7, 7, 46049]
  · decide
  · simp [certP2, certP3, certP7, certP46049]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP607820320673 : Nat.Prime 607820320673 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 2, 23, 61, 13538407]
  · decide
  · simp [certP2, certP23, certP61, certP13538407]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP571 : Nat.Prime 571 := by norm_num
private theorem certP1871 : Nat.Prime 1871 := by norm_num
private theorem certP1858711 : Nat.Prime 1858711 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 5, 7, 53, 167]
  · decide
  · simp [certP2, certP3, certP5, certP7, certP53, certP167]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3971474336903 : Nat.Prime 3971474336903 := by
  apply prime_of_lucas_residues _ 5 [2, 571, 1871, 1858711]
  · decide
  · simp [certP2, certP571, certP1871, certP1858711]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP483963290802695065969 : Nat.Prime 483963290802695065969 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 3, 3, 29, 71, 137, 3971474336903]
  · decide
  · simp [certP2, certP3, certP29, certP71, certP137, certP3971474336903]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1598 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1598*q^2) := by
  apply repeatCertificate 1598 2 799 241127 736 799 1 [(2,4), (607820320673,1), (483963290802695065969,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP607820320673, certP483963290802695065969]
  · decide +kernel
private theorem certP1297 : Nat.Prime 1297 := by norm_num
private theorem certP1775537 : Nat.Prime 1775537 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 7, 83, 191]
  · decide
  · simp [certP2, certP7, certP83, certP191]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1571 : Nat.Prime 1571 := by norm_num
private theorem certP9151 : Nat.Prime 9151 := by norm_num
private theorem certP340893053 : Nat.Prime 340893053 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 67, 139, 9151]
  · decide
  · simp [certP2, certP67, certP139, certP9151]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP3213257917579 : Nat.Prime 3213257917579 := by
  apply prime_of_lucas_residues _ 10 [2, 3, 1571, 340893053]
  · decide
  · simp [certP2, certP3, certP1571, certP340893053]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1192131540453479317 : Nat.Prime 1192131540453479317 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 43, 719, 3213257917579]
  · decide
  · simp [certP2, certP3, certP43, certP719, certP3213257917579]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP405324723754182967781 : Nat.Prime 405324723754182967781 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 17, 1192131540453479317]
  · decide
  · simp [certP2, certP5, certP17, certP1192131540453479317]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1599 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1599*q^2) := by
  apply repeatCertificate 1599 1 1599 482254 960 129519 5 [(2,4), (109,1), (1297,1), (1775537,1), (405324723754182967781,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP2, certP109, certP1297, certP1775537, certP405324723754182967781]
  · decide +kernel
private theorem certP5039 : Nat.Prime 5039 := by norm_num
private theorem certP98939 : Nat.Prime 98939 := by norm_num
private theorem certP40960747 : Nat.Prime 40960747 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 3, 23, 98939]
  · decide
  · simp [certP2, certP3, certP23, certP98939]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP163842989 : Nat.Prime 163842989 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 40960747]
  · decide
  · simp [certP2, certP40960747]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP327685979 : Nat.Prime 327685979 := by
  apply prime_of_lucas_residues _ 2 [2, 163842989]
  · decide
  · simp [certP2, certP163842989]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1237 : Nat.Prime 1237 := by norm_num
private theorem certP173363077 : Nat.Prime 173363077 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 17, 229, 1237]
  · decide
  · simp [certP2, certP3, certP17, certP229, certP1237]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP354960893872124560041881 : Nat.Prime 354960893872124560041881 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 2, 5, 31, 5039, 327685979, 173363077]
  · decide
  · simp [certP2, certP5, certP31, certP5039, certP327685979, certP173363077]
  · decide +kernel
  · simp <;> decide +kernel
private theorem row1600 : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (1600*q^2) := by
  apply repeatCertificate 1600 2 800 241127 640 8388608000000 6 [(354960893872124560041881,1)] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simp [certP354960893872124560041881]
  · decide +kernel
theorem range1537_1600 (s : ℕ) (lo : 1537 ≤ s) (hi : s ≤ 1600) :
    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by
  interval_cases s
  · exact row1537
  · exact row1538
  · exact row1539
  · exact row1540
  · exact row1541
  · exact row1542
  · exact row1543
  · exact row1544
  · exact row1545
  · exact row1546
  · exact row1547
  · exact row1548
  · exact row1549
  · exact row1550
  · exact row1551
  · exact row1552
  · exact row1553
  · exact row1554
  · exact row1555
  · exact row1556
  · exact row1557
  · exact row1558
  · exact row1559
  · exact row1560
  · exact row1561
  · exact row1562
  · exact row1563
  · exact row1564
  · exact row1565
  · exact row1566
  · exact row1567
  · exact row1568
  · exact row1569
  · exact row1570
  · exact row1571
  · exact row1572
  · exact row1573
  · exact row1574
  · exact row1575
  · exact row1576
  · exact row1577
  · exact row1578
  · exact row1579
  · exact row1580
  · exact row1581
  · exact row1582
  · exact row1583
  · exact row1584
  · exact row1585
  · exact row1586
  · exact row1587
  · exact row1588
  · exact row1589
  · exact row1590
  · exact row1591
  · exact row1592
  · exact row1593
  · exact row1594
  · exact row1595
  · exact row1596
  · exact row1597
  · exact row1598
  · exact row1599
  · exact row1600
end TotientCounterexample.RepeatedRange_1537_1600
#print axioms TotientCounterexample.RepeatedRange_1537_1600.range1537_1600
