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

abbrev seen (p : ℕ) (L : List ℕ) : Prop := ∃ m ∈ L, p ∣ m

theorem prime_not_mem_of_not_seen {p : ℕ} {L : List ℕ} (h : ¬ seen p L) : p ∉ L :=
  fun hm => h ⟨p, hm, dvd_rfl⟩

theorem new_factor {L : List ℕ} {p : ℕ} (hd : (driver L).Prime) (hp : p.Prime)
    (hn : ¬ seen p L) (hpn : p ∣ next L) :
    (driver L = p ∧ next L = p) ∨ (driver L ≠ p ∧ next L = driver L * p) := by
  by_cases heq : driver L = p
  · have hnot : driver L ∉ L := heq ▸ prime_not_mem_of_not_seen hn
    exact Or.inl ⟨heq, (next_eq_driver hd.pos hnot).trans heq⟩
  · have hnext := next_mem hd.pos
    have hcop := (Nat.coprime_primes hd hp).mpr heq
    refine Or.inr ⟨heq, le_antisymm (next_min ⟨Nat.mul_pos hd.pos hp.pos, ?_, dvd_mul_right _ _⟩) ?_⟩
    · intro h
      exact hn ⟨_, h, dvd_mul_left _ _⟩
    · exact Nat.le_of_dvd hnext.1 (hcop.mul_dvd_of_dvd_of_dvd hnext.2.2 hpn)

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

private theorem seen_append (x : ℕ) : seen p (L ++ [x]) ↔ seen p L ∨ p ∣ x := by
  simp [seen, List.mem_append, or_and_right, exists_or]

private theorem seen_of_exclusive {L : List ℕ} (hL : 2 ≤ L.length)
    {p : ℕ} (hp : p ∈ exclusive (L.getLastD 0) (L.dropLast.getLastD 0)) : seen p L := by
  by_cases h : p ∣ L.dropLast.getLastD 0
  · exact ⟨_, (ends_mem hL).2, h⟩
  · exact ⟨_, (ends_mem hL).1, hp.2.mpr h⟩

private theorem seen_driver_of_ne {L : List ℕ} {p : ℕ} (hd : (driver L).Prime)
    (hp : p.Prime) (hne : driver L ≠ p) (hpn : p ∣ next L) : seen (driver L) L := by
  by_contra h
  have hn := next_eq_driver hd.pos (prime_not_mem_of_not_seen h)
  rw [hn] at hpn
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hd).mp hpn).symm

private theorem below_new_factor_seen {L : List ℕ} (hlen : 2 ≤ L.length)
    (hpos : ∀ m ∈ L, 0 < m) {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hlt : r < p)
    (hn : ¬ seen p L) (hpn : p ∣ next L) : seen r L := by
  have hspec := q_spec (hpos _ (ends_mem hlen).1) (hpos _ (ends_mem hlen).2)
  rcases new_factor hspec.1 hp hn hpn with ⟨heq, _⟩ | ⟨_, heq⟩
  · rcases hspec.2 with hex | hfresh
    · exact (hn (heq ▸ seen_of_exclusive hlen hex.1)).elim
    · by_contra h
      have hrmem : r ∈ fresh (L.getLastD 0) (L.dropLast.getLastD 0) :=
        ⟨hr, fun hd => h ⟨_, (ends_mem hlen).1, hd⟩, fun hd => h ⟨_, (ends_mem hlen).2, hd⟩⟩
      have hle := hfresh.2.2 _ hrmem
      change driver L ≤ r at hle
      omega
  · by_contra h
    have hv : driver L * r ∈ valid L := ⟨Nat.mul_pos hspec.1.pos hr.pos,
      fun hm => h ⟨_, hm, dvd_mul_left _ _⟩, dvd_mul_right _ _⟩
    have hle := next_min hv
    rw [heq] at hle
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hlt hspec.1.pos)) hle

private def Initial (L : List ℕ) : Prop :=
  ∀ {r p : ℕ}, r.Prime → p.Prime → r < p → seen p L → seen r L

private def Waiting (L : List ℕ) : Prop :=
  ∀ {p : ℕ}, p.Prime → seen p L → p ∉ L →
    p ∈ exclusive (L.getLastD 0) (L.dropLast.getLastD 0) ∧
      ∀ r, r.Prime → seen r L → r ≤ p

private theorem initial_step {L : List ℕ} (hlen : 2 ≤ L.length)
    (hpos : ∀ m ∈ L, 0 < m) (hi : Initial L) : Initial (L ++ [next L]) := by
  intro r p hr hp hlt hseen
  have hseen' := (seen_append (next L)).mp hseen
  apply (seen_append (next L)).mpr
  left
  by_cases h : seen p L
  · exact hi hr hp hlt h
  · exact below_new_factor_seen hlen hpos hp hr hlt h (hseen'.resolve_left h)

private theorem next_of_waiting {L : List ℕ} (hlen : 2 ≤ L.length)
    (hpos : ∀ m ∈ L, 0 < m) (hw : Waiting L) {p : ℕ} (hp : p.Prime)
    (hseen : seen p L) (hn : p ∉ L) : next L = p := by
  have hm := hw hp hseen hn
  have hspec := q_spec (hpos _ (ends_mem hlen).1) (hpos _ (ends_mem hlen).2)
  rcases hspec.2 with hex | hfresh
  · have hle : p ≤ driver L := hex.2 _ hm.1
    have hge := hm.2 _ hspec.1 (seen_of_exclusive hlen hex.1)
    have heq : driver L = p := le_antisymm hge hle
    exact (next_eq_driver hspec.1.pos (heq ▸ hn)).trans heq
  · exact (hfresh.1 ⟨p, hm.1⟩).elim

private theorem waiting_step {L : List ℕ} (hlen : 2 ≤ L.length)
    (hpos : ∀ m ∈ L, 0 < m) (hi : Initial L) (hw : Waiting L) : Waiting (L ++ [next L]) := by
  intro p hp hs hn
  have hd := q_prime_of_pos hlen hpos
  have hnot : p ∉ L := fun h => hn (List.mem_append_left _ h)
  have hpne : next L ≠ p := by simpa [eq_comm] using (fun h : p ∈ [next L] =>
    hn (List.mem_append_right L h))
  have hprior : ¬ seen p L := fun h => hpne (next_of_waiting hlen hpos hw hp h hnot)
  have hdiv := ((seen_append (next L)).mp hs).resolve_left hprior
  constructor
  · rw [List.getLastD_concat, List.dropLast_concat]
    have ha : ¬ p ∣ L.getLastD 0 := fun h => hprior ⟨_, (ends_mem hlen).1, h⟩
    exact ⟨hp, iff_of_true hdiv ha⟩
  · intro r hr hseen
    have hrbound : ∀ r, r.Prime → seen r L → r ≤ p := by
      intro r hr hs
      by_contra! h
      exact hprior (hi hp hr h hs)
    rcases (seen_append (next L)).mp hseen with hrseen | hrdiv
    · exact hrbound r hr hrseen
    · rcases new_factor hd hp hprior hdiv with ⟨_, heq⟩ | ⟨hne, heq⟩
      · exact (hpne heq).elim
      · rw [heq] at hrdiv
        rcases hr.dvd_mul.mp hrdiv with hrd | hrp
        · have hrd' := (Nat.prime_dvd_prime_iff_eq hr hd).mp hrd
          subst r
          exact hrbound _ hd (seen_driver_of_ne hd hp hne hdiv)
        · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hr hp).mp hrp)

private theorem terms_initial_waiting (k : ℕ) : Initial (terms k) ∧ Waiting (terms k) := by
  induction k with
  | zero =>
    have hseen : ∀ p, p.Prime → seen p (terms 0) → p = 2 := by
      intro p hp h
      obtain ⟨m, hm, hd⟩ := h
      simp [terms] at hm
      rcases hm with rfl | rfl
      · exact (hp.ne_one (Nat.dvd_one.mp hd)).elim
      · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
    refine ⟨?_, ?_⟩
    · intro r p hr hp hlt h
      rw [hseen _ hp h] at hlt
      have := hr.two_le
      omega
    · intro p hp hs hn
      exact (hn (by simp [terms, hseen _ hp hs])).elim
  | succ k ih =>
    have hlen : 2 ≤ (terms k).length := by simp [terms_length]
    exact ⟨initial_step hlen (terms_pos_nodup k).1 ih.1,
      waiting_step hlen (terms_pos_nodup k).1 ih.1 ih.2⟩

theorem smaller_prime_mem_before_next {k p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hlt : r < p) (hn : next (terms k) = p) : r ∈ terms k := by
  have hlen : 2 ≤ (terms k).length := by simp [terms_length]
  have hpos := (terms_pos_nodup k).1
  have hinv := terms_initial_waiting k
  have hs : seen r (terms k) := by
    by_cases hs : seen p (terms k)
    · exact hinv.1 hr hp hlt hs
    · exact below_new_factor_seen hlen hpos hp hr hlt hs (hn ▸ dvd_rfl)
  by_contra h
  have heq := next_of_waiting hlen hpos hinv.2 hr hs h
  omega

theorem a_after_prefix (k : ℕ) : a (k + 3) = next (terms k) := by
  have h : k + 3 - 1 < (terms (k + 1)).length := by rw [terms_length]; omega
  have ht : k + 3 - 1 = (terms k).length := by simp [terms_length]
  rw [a_at h]
  exact List.getElem_concat_length ht _

theorem appears_in_prefix {x k : ℕ} (h : x ∈ terms k) :
    ∃ i, 1 ≤ i ∧ i ≤ k + 2 ∧ a i = x := by
  obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp h
  have h' : i + 1 - 1 < (terms k).length := by simpa using hi
  refine ⟨i + 1, Nat.succ_pos _, ?_, ?_⟩
  · rw [terms_length] at hi
    omega
  · simpa using (a_at h').trans (by simpa using hix)

theorem prime_order :
    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i < j := by
  intro i j hi hj hp hq hlt
  have hj3 : 3 ≤ j := by
    by_contra! h
    interval_cases j
    · have he : a 1 = 1 := a_at (k := 0) (by decide)
      rw [he] at hq
      exact Nat.not_prime_one hq
    · have he : a 2 = 2 := a_at (k := 0) (by decide)
      rw [he] at hlt
      have := hp.two_le
      omega
  let k := j - 3
  have hjk : j = k + 3 := by dsimp [k]; omega
  have he : next (terms k) = a j := by rw [hjk, a_after_prefix]
  have hm := smaller_prime_mem_before_next hq hp hlt he
  obtain ⟨i', hi', hle, heq⟩ := appears_in_prefix hm
  have hii' := a_injective_pos hi' hi heq
  omega

theorem maps_positive : Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  intro n _
  exact a_pos

end A367082Proof

theorem OMA.solution : OMA.R_oeis_a367082_R1.H4 := A367082Proof.prime_order
