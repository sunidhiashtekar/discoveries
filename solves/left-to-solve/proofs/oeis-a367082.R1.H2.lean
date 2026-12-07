import OMAReductions.R_oeis_a367082_R1


namespace A367082Proof

open OMA.S_oeis_a367082

abbrev exclusive (x y : ℕ) : Set ℕ := {p | p.Prime ∧ (p ∣ x ↔ ¬ p ∣ y)}
abbrev fresh (x y : ℕ) : Set ℕ := {p | p.Prime ∧ ¬ p ∣ x ∧ ¬ p ∣ y}

private theorem exclusive_bdd {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    BddAbove (exclusive x y) := by
  classical
  refine ⟨max x y, ?_⟩
  intro p hp
  change p.Prime ∧ (p ∣ x ↔ ¬ p ∣ y) at hp
  by_cases h : p ∣ y
  · exact (Nat.le_of_dvd hy h).trans (le_max_right _ _)
  · exact (Nat.le_of_dvd hx (hp.2.mpr h)).trans (le_max_left _ _)

private theorem fresh_nonempty {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (fresh x y).Nonempty := by
  obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (max x y + 1)
  exact ⟨p, hp, fun hd => by have := Nat.le_of_dvd hx hd; omega,
                fun hd => by have := Nat.le_of_dvd hy hd; omega⟩

theorem q_exclusive {x y : ℕ} (h : (exclusive x y).Nonempty) :
    q x y = sSup (exclusive x y) := by
  unfold q
  exact if_pos h

theorem q_fresh {x y : ℕ} (h : ¬ (exclusive x y).Nonempty) :
    q x y = sInf (fresh x y) := by
  unfold q
  exact if_neg h

theorem q_spec {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (q x y).Prime ∧
    ((q x y ∈ exclusive x y ∧ ∀ p ∈ exclusive x y, p ≤ q x y) ∨
      (¬ (exclusive x y).Nonempty ∧ q x y ∈ fresh x y ∧ ∀ p ∈ fresh x y, q x y ≤ p)) := by
  by_cases h : (exclusive x y).Nonempty
  · rw [q_exclusive h]
    have hm := Nat.sSup_mem h (exclusive_bdd hx hy)
    exact ⟨hm.1, Or.inl ⟨hm, fun p hp => le_csSup (exclusive_bdd hx hy) hp⟩⟩
  · rw [q_fresh h]
    have hm := Nat.sInf_mem (fresh_nonempty hx hy)
    exact ⟨hm.1, Or.inr ⟨h, hm, fun p hp => Nat.sInf_le hp⟩⟩

noncomputable abbrev driver (L : List ℕ) := q (L.getLastD 0) (L.dropLast.getLastD 0)
abbrev valid (L : List ℕ) : Set ℕ := {m | 0 < m ∧ m ∉ L ∧ driver L ∣ m}

private theorem le_foldr_max {x : ℕ} {L : List ℕ} (hx : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

theorem next_mem {L : List ℕ} (h : 0 < driver L) : next L ∈ valid L := by
  unfold next
  have hN : 0 < L.foldr max 0 + 1 := Nat.succ_pos _
  refine Nat.sInf_mem ⟨driver L * (L.foldr max 0 + 1), Nat.mul_pos h hN, ?_, dvd_mul_right _ _⟩
  intro hmem
  have := le_foldr_max hmem
  have hle := Nat.le_mul_of_pos_left (L.foldr max 0 + 1) h
  omega

theorem next_min {L : List ℕ} {m : ℕ} (hm : m ∈ valid L) : next L ≤ m :=
  Nat.sInf_le hm

theorem next_eq_driver {L : List ℕ} (h : 0 < driver L) (hn : driver L ∉ L) :
    next L = driver L := by
  apply le_antisymm (next_min ⟨h, hn, dvd_rfl⟩)
  have hx := next_mem h
  exact Nat.le_of_dvd hx.1 hx.2.2

theorem terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private theorem getLastD_mem {L : List ℕ} (h : L ≠ []) : L.getLastD 0 ∈ L := by
  simp [List.getLast?_eq_some_getLast h]

private theorem ends_mem {L : List ℕ} (hL : 2 ≤ L.length) :
    L.getLastD 0 ∈ L ∧ L.dropLast.getLastD 0 ∈ L := by
  have h : L ≠ [] := by intro hz; simp [hz] at hL
  have h' : L.dropLast ≠ [] := by
    intro hz
    have hlen := List.length_dropLast (xs := L)
    rw [hz] at hlen
    simp at hlen
    omega
  exact ⟨getLastD_mem h, List.mem_of_mem_dropLast (getLastD_mem h')⟩

theorem q_prime_of_pos {L : List ℕ} (hL : 2 ≤ L.length)
    (hpos : ∀ m ∈ L, 0 < m) : (driver L).Prime := by
  exact (q_spec (hpos _ (ends_mem hL).1) (hpos _ (ends_mem hL).2)).1

theorem terms_pos_nodup (k : ℕ) : (∀ x ∈ terms k, 0 < x) ∧ (terms k).Nodup := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    have hd := q_prime_of_pos (by simp [terms_length]) ih.1
    have hnext := next_mem hd.pos
    constructor
    · intro x hx
      simp only [terms, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact ih.1 _ hx
      · exact hnext.1
    · rw [terms, List.nodup_append']
      refine ⟨ih.2, by simp, ?_⟩
      intro x hx hx'
      have := List.mem_singleton.mp hx'
      subst x
      exact hnext.2.1 hx

theorem terms_prefix {i j : ℕ} (h : i ≤ j) : terms i <+: terms j := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j _ ih => exact ih.trans (List.prefix_append _ [_])

theorem a_at {i k : ℕ} (hi : i - 1 < (terms k).length) : a i = (terms k)[i - 1] := by
  have hi' : i - 1 < (terms i).length := by rw [terms_length]; omega
  unfold a
  rw [List.getD_eq_getElem _ _ hi']
  rcases le_total i k with hik | hki
  · exact (terms_prefix hik).getElem hi'
  · exact ((terms_prefix hki).getElem hi).symm

theorem a_pos {i : ℕ} : 0 < a i := by
  have hi : i - 1 < (terms i).length := by rw [terms_length]; omega
  rw [a_at hi]
  exact (terms_pos_nodup i).1 _ (List.getElem_mem hi)

theorem a_injective_pos : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  intro i hi j hj heq
  let k := max i j
  have hi' : i - 1 < (terms k).length := by rw [terms_length]; dsimp [k]; omega
  have hj' : j - 1 < (terms k).length := by rw [terms_length]; dsimp [k]; omega
  rw [a_at hi', a_at hj'] at heq
  have eq := (terms_pos_nodup k).2.getElem_inj_iff.mp heq
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  omega

end A367082Proof

theorem OMA.solution : OMA.R_oeis_a367082_R1.H2 := A367082Proof.a_injective_pos
