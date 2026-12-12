import OMAReductions.R_oeis_a396363_R1_H2_R1

namespace OMA.R_oeis_a396363_R1_H2_R1_H1_R1

open OMA.S_oeis_a396363

private theorem cop (k : ℕ) : (2^k).Coprime (3^k) :=
  ((by decide : Nat.Coprime 2 3).pow_left k).pow_right k

/-- Evaluating a binary word at this radix reads it in bases two and three
modulo the respective powers. -/
private def radix (k : ℕ) := (Nat.chineseRemainder (cop k) 2 3).val

/-- The least simultaneous residue, assembled from a low and a high digit block. -/
private def joined (k : ℕ) (a b : List ℕ) : ℕ :=
  (Nat.ofDigits (radix k) a + radix k ^ a.length * Nat.ofDigits (radix k) b) % 6^k

private theorem eval_congr {r b M : ℕ} (h : r ≡ b [MOD M]) (w : List ℕ) :
    Nat.ofDigits r w ≡ Nat.ofDigits b w [MOD M] := by
  induction w with
  | nil => exact Nat.ModEq.refl 0
  | cons d t ih =>
    simpa only [Nat.ofDigits_cons] using (Nat.ModEq.refl d).add (h.mul ih)

private theorem simultaneous (k : ℕ) (w : List ℕ) (n : ℕ) :
    n ≡ Nat.ofDigits 2 w [MOD 2^k] ∧ n ≡ Nat.ofDigits 3 w [MOD 3^k] ↔
    n % 6^k = Nat.ofDigits (radix k) w % 6^k := by
  have spec := (Nat.chineseRemainder (cop k) 2 3).property
  have h2 := eval_congr (show radix k ≡ 2 [MOD 2^k] from spec.1) w
  have h3 := eval_congr (show radix k ≡ 3 [MOD 3^k] from spec.2) w
  rw [show (6:ℕ)^k = 2^k * 3^k by rw [← mul_pow]; rfl]
  constructor
  · intro h
    exact (Nat.modEq_and_modEq_iff_modEq_mul (cop k)).mp
      ⟨h.1.trans h2.symm, h.2.trans h3.symm⟩
  · intro h
    have q := (Nat.modEq_and_modEq_iff_modEq_mul (cop k)).mpr h
    exact ⟨q.1.trans h2, q.2.trans h3⟩

private theorem suffix {base k n : ℕ} (hb : 2 ≤ base)
    (w : List ℕ) (len : w.length = k) (digits : ∀ d ∈ w, d < base)
    (size : k ≤ (Nat.digits base n).length) (h : n ≡ Nat.ofDigits base w [MOD base^k]) :
    (Nat.digits base n).take k = w := by
  apply Nat.ofDigits_inj_of_len_eq hb
  · simp [List.length_take, Nat.min_eq_left size, len]
  · intro d hd
    exact Nat.digits_lt_base hb (List.mem_of_mem_take hd)
  · exact digits
  · have small := Nat.ofDigits_lt_base_pow_length hb digits
    rw [len] at small
    change n%base^k = Nat.ofDigits base w % base^k at h
    rw [←Nat.self_mod_pow_eq_ofDigits_take k n hb]
    simpa only [Nat.mod_eq_of_lt small] using h

/-- Splitting the word gives an exact interval test for every cutoff up to
the full CRT period. Leading zero digits in either block are permitted. -/
theorem interval_iff (k B : ℕ) (hk : 0 < k) (bound : B ≤ 6^k) :
    (∃ n : ℕ, n < B ∧ SharesDigits n 2 3 k) ↔
    ∃ a b : List ℕ, a.length = k/2 ∧ b.length = k-k/2 ∧
      (∀ d ∈ a ++ b, d < 2) ∧ 3^(k-1) ≤ joined k a b ∧ joined k a b < B := by
  constructor
  · rintro ⟨n,hn,sh⟩
    let w := (Nat.digits 2 n).take k
    have wl : w.length=k := by simp [w, List.length_take, Nat.min_eq_left sh.2.2.1]
    have dig : ∀ d ∈ w, d < 2 := fun d hd => Nat.digits_lt_base (by decide) (List.mem_of_mem_take hd)
    have eqs : n%2^k=Nat.ofDigits 2 w ∧ n%3^k=Nat.ofDigits 3 w :=
      ⟨Nat.self_mod_pow_eq_ofDigits_take k n (by decide), by
        rw [Nat.self_mod_pow_eq_ofDigits_take k n (by decide : 2≤3), ←sh.2.2.2.2]⟩
    have con (b : ℕ) (h : n%b^k=Nat.ofDigits b w) : n ≡ Nat.ofDigits b w [MOD b^k] := by
      change n%b^k=Nat.ofDigits b w % b^k
      rw [←h, Nat.mod_mod]
    have e := (simultaneous k w n).mp ⟨con 2 eqs.1,con 3 eqs.2⟩
    rw [Nat.mod_eq_of_lt (hn.trans_le bound)] at e
    have j : joined k (w.take (k/2)) (w.drop (k/2)) = n := by
      rw [joined, ←Nat.ofDigits_append, List.take_append_drop, ←e]
    have sz := (OMA.R_oeis_a396363_R1_H2_R1.binary_witness_iff hk).mp sh
    refine ⟨w.take (k/2),w.drop (k/2),?_,?_,?_,j.ge.trans' sz.1, j.trans_lt hn⟩
    · simp [List.length_take, wl, Nat.div_le_self]
    · simp [wl]
    · simpa using dig
  · rintro ⟨a,b,ha,hb,digits,lo,hi⟩
    let n := joined k a b
    have len : (a++b).length=k := by simp only [List.length_append,ha,hb]; omega
    have eq : n % 6^k = Nat.ofDigits (radix k) (a++b) % 6^k := by
      simp only [n,joined,Nat.mod_mod,Nat.ofDigits_append]
    obtain ⟨h2,h3⟩ := (simultaneous k (a++b) n).mpr eq
    have length3 : k ≤ (Nat.digits 3 n).length := by
      have h := (Nat.lt_digits_length_iff (by decide : 1<3) n).mpr lo
      omega
    have length2 : k ≤ (Nat.digits 2 n).length := by
      have h := (Nat.lt_digits_length_iff (by decide : 1<2) n).mpr
        ((Nat.pow_le_pow_left (by decide : 2≤3) (k-1)).trans lo)
      omega
    have s2 := suffix (by decide : 2≤2) (a++b) len digits length2 h2
    have s3 := suffix (by decide : 2≤3) (a++b) len (fun d h => (digits d h).trans (by decide)) length3 h3
    exact ⟨n, hi, by decide, by decide, length2, length3, s2.trans s3.symm⟩

/-- The strict bound here excludes every record involving a fourth or larger base. -/
def H1 : Prop := ∀ k : ℕ, 121 ≤ k → k ≤ 135 →
  ∃ n : ℕ, n < 4^(k-1) ∧ SharesDigits n 2 3 k

/-- Existence of a sufficiently small sum of two bounded digit blocks. -/
def H2 : Prop := ∀ k : ℕ, 135 < k → ∃ a b : List ℕ,
  a.length = k/2 ∧ b.length = k-k/2 ∧ (∀ d ∈ a ++ b, d < 2) ∧
  (let r : ℕ := (Nat.chineseRemainder (((by decide : Nat.Coprime 2 3).pow_left k).pow_right k) 2 3).val
   let n := (Nat.ofDigits r a + r ^ a.length * Nat.ofDigits r b) % 6^k
   3^(k-1) ≤ n ∧ n < 4^k)

theorem main : H1 → H2 → OMA.R_oeis_a396363_R1_H2_R1.H1 := by
  intro finite tail k hk
  have pos : 0 < k := by omega
  obtain ⟨n,hn,sh⟩ : ∃ n : ℕ, n < 4^k ∧ SharesDigits n 2 3 k := by
    by_cases small : k ≤ 135
    · obtain ⟨n,h,s⟩ := finite k hk small
      exact ⟨n,h.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),s⟩
    · exact (interval_iff k (4^k) pos (Nat.pow_le_pow_left (by decide) k)).mpr (tail k (by omega))
  have spec := (OMA.R_oeis_a396363_R1_H2_R1.binary_witness_iff pos).mp sh
  exact ⟨n,spec.1,hn,spec.2⟩

end OMA.R_oeis_a396363_R1_H2_R1_H1_R1
