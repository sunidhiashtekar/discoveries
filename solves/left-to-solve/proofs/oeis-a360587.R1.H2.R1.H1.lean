import OMAReductions.R_oeis_a360587_R1_H2_R1
namespace OMA.RisingPrefix

private theorem product_mono (n : ℕ) {a b : ℕ} (h : a ≤ b) :
    (∏ i ∈ Finset.range n, (a+i)) ≤ ∏ i ∈ Finset.range n, (b+i) := by
  exact Finset.prod_le_prod' fun i _ => Nat.add_le_add_right h i

private theorem spacing (m e a : ℕ) (ha : 10^e ≤ a) :
    (∏ i ∈ Finset.range (m+1), (a+i)) + 10^(e*m) ≤
    ∏ i ∈ Finset.range (m+1), (a+1+i) := by
  rw [Finset.prod_range_succ', Finset.prod_range_succ']
  simp only [Nat.add_zero]
  have hpow : 10^(e*m) ≤ ∏ i ∈ Finset.range m, (a+(i+1)) := by
    rw [pow_mul]
    calc
      (10^e)^m = ∏ _i ∈ Finset.range m, 10^e := by simp
      _ ≤ _ := Finset.prod_le_prod' fun i _ => by omega
  have htail : (∏ i ∈ Finset.range m, (a+(i+1))) ≤
      ∏ i ∈ Finset.range m, (a+1+(i+1)) :=
    Finset.prod_le_prod' fun i _ => by omega
  nlinarith [Nat.mul_le_mul_right (a+1) htail]

private theorem digit_in_original (x m : ℕ) :
    2 ∈ Nat.digits 10 (x / 10^m) → 2 ∈ Nat.digits 10 x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    intro hx
    have hd := ih (x / 10) hx
    by_cases h : x = 0
    · subst x
      simp at hd
    · rw [Nat.digits_eq_cons_digits_div (by decide) h]
      exact List.mem_cons_of_mem _ hd

end OMA.RisingPrefix

theorem OMA.solution : OMA.R_oeis_a360587_R1_H2_R1.H1 := by
  intro n e k hn hk
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  dsimp only
  let F := fun j : ℕ => ∏ i ∈ Finset.range (m+1), (j+i)
  let D := 10^(e*m)
  change sInf {j : ℕ | 10^e ≤ j ∧ F k / D * D ≤ F j} = k ∧ _
  constructor
  · apply le_antisymm
    · exact Nat.sInf_le ⟨hk,Nat.div_mul_le_self _ _⟩
    · have nonempty : ({j : ℕ | 10^e ≤ j ∧ F k / D * D ≤ F j} : Set ℕ).Nonempty :=
        ⟨k,hk,Nat.div_mul_le_self _ _⟩
      apply le_csInf nonempty
      intro j hj
      by_contra! hlt
      have hgap : F j + D ≤ F (j+1) := OMA.RisingPrefix.spacing m e j hj.1
      have horder : F (j+1) ≤ F k := OMA.RisingPrefix.product_mono _ hlt
      have hd : 0 < D := by dsimp [D]; positivity
      have hr := Nat.mod_lt (F k) hd
      have he := Nat.mod_add_div (F k) D
      have hfloor := hj.2
      change F k / D * D ≤ F j at hfloor
      rw [Nat.mul_comm D] at he
      omega
  · exact OMA.RisingPrefix.digit_in_original _ _
