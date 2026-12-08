import OMAReductions.R_oeis_a394555_R3

open OMA.R_oeis_a394555_R3 Finset

theorem OMA.solution : OMA.R_oeis_a394555_R3.H2 := by
  intro ps
  induction ps with
  | nil =>
    intro x n _
    change _ ∈ (if 0 < x then {1} else (∅ : Finset ℕ)) ↔ _
    by_cases hx : 0 < x
    · rw [if_pos hx,mem_singleton]
      constructor
      · rintro rfl
        simp only [zero_lt_one, true_and, Nat.primeFactors_one, notMem_empty, false_implies, implies_true, and_true]
        omega
      · rintro ⟨hn,_,hall⟩
        by_contra hn1
        have prime := Nat.minFac_prime hn1
        exact List.not_mem_nil (hall n.minFac (Nat.mem_primeFactors.mpr ⟨prime,Nat.minFac_dvd n,hn.ne'⟩))
    · rw [if_neg hx]
      simp only [notMem_empty,false_iff,not_and]
      omega
  | cons p ps ih =>
    intro x n hpr
    have hp := hpr p List.mem_cons_self
    have hps : ∀ q ∈ ps, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
    dsimp only [List.foldr_cons]
    rw [mem_biUnion]
    constructor
    · rintro ⟨i,_,ht⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
      obtain ⟨hypos,hyle,hys⟩ := (ih _ _ hps).mp hy
      refine ⟨Nat.mul_pos (pow_pos hp.pos _) hypos, ?_, ?_⟩
      · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (pow_pos hp.pos i)).mp hyle
      · intro r hr
        obtain ⟨hrp,hdiv,_⟩ := Nat.mem_primeFactors.mp hr
        rcases hrp.dvd_mul.mp hdiv with h | h
        · have eq := ((Nat.dvd_prime hp).mp (hrp.dvd_of_dvd_pow h)).resolve_left hrp.ne_one
          exact List.mem_cons.mpr (Or.inl eq)
        · exact List.mem_cons_of_mem _ (hys r (Nat.mem_primeFactors.mpr ⟨hrp,h,hypos.ne'⟩))
    · rintro ⟨hn,hx,hs⟩
      let i := n.factorization p
      let y := n / p^i
      have he : p^i*y = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hypos : 0 < y := Nat.ordCompl_pos p hn.ne'
      have hpow : p^i ≤ n := Nat.le_of_dvd hn (Nat.ordProj_dvd n p)
      refine ⟨i,mem_range.mpr (by
        have := Nat.le_log_of_pow_le hp.one_lt (hpow.trans hx)
        omega),mem_image.mpr ⟨y,(ih _ _ hps).mpr ⟨hypos,?_,?_⟩,he⟩⟩
      · apply (Nat.le_div_iff_mul_le (pow_pos hp.pos i)).mpr
        simpa [Nat.mul_comm,he] using (show p^i*y ≤ x from he ▸ hx)
      · intro r hr
        have hd := Nat.primeFactors_mono (Nat.ordCompl_dvd n p) hn.ne' hr
        rcases List.mem_cons.mp (hs r hd) with heq | hy
        · subst r
          exact False.elim (Nat.not_dvd_ordCompl hp hn.ne' (Nat.dvd_of_mem_primeFactors hr))
        · exact hy
