module

public import Std

@[expose] public section

/-! Preliminary lemmas for class 110 of Conjecture 2 in
Callan–Jelínek–Mansour, https://doi.org/10.37236/11603.
Positions are zero based. Each prefix is the first n values of e. -/
namespace Class110

def Avoids (bad : Nat → Nat → Nat → Prop) (e : Nat → Nat) (n : Nat) : Prop :=
  ∀ i j k, i < j → j < k → k < n → ¬ bad (e i) (e j) (e k)

def leftBad (a b c : Nat) : Prop :=
  (b < a ∧ a = c) ∨ (b < a ∧ a < c) ∨ (a = b ∧ c < a)

def rightBad (a b c : Nat) : Prop :=
  (a < c ∧ c < b) ∨ (b = c ∧ b < a) ∨ (a = c ∧ b < a)

abbrev InversionSequence (n : Nat) := (i : Fin n) → Fin (i.val + 1)

def Avoiding (bad : Nat → Nat → Nat → Prop) {n : Nat}
    (e : InversionSequence n) : Prop :=
  ∀ i j k, i < j → j < k → ¬ bad (e i).val (e j).val (e k).val

/-- The exact equality of counts in Conjecture 2(1). -/
def Conjecture : Prop :=
  ∀ n, ∃ f : {e : InversionSequence n // Avoiding leftBad e} →
    {e : InversionSequence n // Avoiding rightBad e},
    (∀ x y, f x = f y → x = y) ∧ (∀ z, ∃ x, f x = z)

-- Each earlier equal pair puts a lower bound on the next entry.
-- Each earlier descending pair puts a strict upper bound on it.
def Admissible (e : Nat → Nat) (n x : Nat) : Prop :=
  ∀ i j, i < j → j < n →
    (e i = e j → e i ≤ x) ∧ (e j < e i → x < e i)

theorem left_succ_iff (e : Nat → Nat) (n : Nat) :
    Avoids leftBad e (n + 1) ↔ Avoids leftBad e n ∧ Admissible e n (e n) := by
  constructor
  · intro h
    refine ⟨fun i j k hij hjk hk => h i j k hij hjk (by omega), ?_⟩
    intro i j hij hj
    have hn := h i j n hij hj (by omega)
    unfold leftBad at hn
    omega
  · rintro ⟨prev, nextEntry⟩ i j k hij hjk hk
    by_cases hkn : k = n
    · subst k
      have hb := nextEntry i j hij hjk
      unfold leftBad
      omega
    · exact prev i j k hij hjk (by omega)

theorem admissible_interval (e : Nat → Nat) (n x y z : Nat)
    (hx : Admissible e n x) (hz : Admissible e n z) (hxy : x ≤ y) (hyz : y ≤ z) :
    Admissible e n y := by
  intro i j hij hj
  exact ⟨fun h => Nat.le_trans ((hx i j hij hj).1 h) hxy,
         fun h => Nat.lt_of_le_of_lt hyz ((hz i j hij hj).2 h)⟩

def Seen (e : Nat → Nat) (n x : Nat) : Prop :=
  ∃ i, i < n ∧ e i = x

/-- Restrictions from pairs ending at the newly appended entry. -/
theorem admissible_succ_iff (e : Nat → Nat) (n y : Nat) :
    Admissible e (n + 1) y ↔
      Admissible e n y ∧
      (Seen e n (e n) → e n ≤ y) ∧
      (∀ a, Seen e n a → e n < a → y < a) := by
  constructor
  · intro h
    refine ⟨fun i j hij hj => h i j hij (by omega), ?_, ?_⟩
    · rintro ⟨i, hi, he⟩
      simpa only [he] using (h i n hi (by omega)).1 he
    · rintro a ⟨i, hi, rfl⟩ ha
      exact (h i n hi (by omega)).2 ha
  · rintro ⟨prev, equal, drop⟩ i j hij hj
    by_cases hjn : j = n
    · subst j
      exact ⟨fun he => he ▸ equal ⟨i, hij, he⟩,
        drop (e i) ⟨i, hij, rfl⟩⟩
    · exact prev i j hij (by omega)

theorem seen_succ_iff (e : Nat → Nat) (n a : Nat) :
    Seen e (n + 1) a ↔ Seen e n a ∨ a = e n := by
  constructor
  · rintro ⟨i, hi, he⟩
    by_cases h : i = n
    · exact Or.inr (h ▸ he).symm
    · exact Or.inl ⟨i, by omega, he⟩
  · rintro (⟨i, hi, he⟩ | rfl)
    · exact ⟨i, by omega, he⟩
    · exact ⟨n, by omega, rfl⟩

/-- A seen value below the current interval cannot constrain a later entry.
Likewise, any seen value above it is already above every legal next entry. -/
theorem restrict_seen_to_interval
    (e : Nat → Nat) (n l u x y : Nat) (hx : l ≤ x ∧ x < u)
    (hy : l ≤ y ∧ y < u) :
    (∀ a, Seen e n a → x < a → y < a) ↔
    (∀ a, Seen e n a → l ≤ a → a < u → x < a → y < a) := by
  constructor
  · intro h a ha _ _ hxa
    exact h a ha hxa
  · intro h a ha hxa
    by_cases hau : a < u
    · exact h a ha (by omega) hau hxa
    · omega

/-- The arithmetic state of a nonempty prefix before applying the current
position bound. The optional cap is a strict upper bound. -/
def Below (cap : Option Nat) (x : Nat) : Prop :=
  ∀ b, cap = some b → x < b

def Window (e : Nat → Nat) (n lo : Nat) (cap : Option Nat) : Prop :=
  Seen e n lo ∧ ∀ x, Admissible e n x ↔ lo ≤ x ∧ Below cap x

theorem initial_window (e : Nat → Nat) (h0 : e 0 = 0) :
    Window e 1 0 none := by
  refine ⟨⟨0, by omega, h0⟩, fun x => ⟨fun _ => ⟨Nat.zero_le x, by simp [Below]⟩, ?_⟩⟩
  intro _ i j hij hj
  omega

/-- To find the new strict upper bound, only values in the old window
strictly above the chosen value need to be considered. -/
def NextCap (e : Nat → Nat) (n lo x : Nat) (cap next : Option Nat) : Prop :=
  ∀ y, Below next y ↔ Below cap y ∧
    ∀ a, Seen e n a → lo ≤ a → Below cap a → x < a → y < a

private theorem below_minimum (values : List Nat) (y : Nat) :
    Below values.min? y ↔ ∀ a ∈ values, y < a := by
  cases hm : values.min? with
  | none =>
    have he : values = [] := List.min?_eq_none_iff.mp hm
    simp [Below, he]
  | some b =>
    obtain ⟨hb, least⟩ := List.min?_eq_some_iff.mp hm
    constructor
    · intro h a ha
      exact Nat.lt_of_lt_of_le (h b rfl) (least a ha)
    · intro h a ha
      have : b = a := Option.some.inj ha
      subst a
      exact h b hb

def capCandidates (e : Nat → Nat) (n lo x : Nat) (cap : Option Nat) : List Nat :=
  ((List.range n).map e).filter
    (fun a => decide (lo ≤ a ∧ x < a) && cap.elim true (fun b => decide (a < b))) ++
    cap.toList

/-- Taking the minimum of the old cap and the larger seen values computes
the exact cutting point. An empty list leaves the cap open. -/
theorem capCandidates_correct (e : Nat → Nat) (n lo x : Nat) (cap : Option Nat) :
    NextCap e n lo x cap (capCandidates e n lo x cap).min? := by
  intro y
  rw [below_minimum]
  have hmem (a : Nat) :
      a ∈ capCandidates e n lo x cap ↔
        (Seen e n a ∧ lo ≤ a ∧ Below cap a ∧ x < a) ∨ cap = some a := by
    cases cap with
    | none => simp [capCandidates, Seen, Below, and_assoc, and_comm]
    | some b =>
      simp [capCandidates, Seen, Below, and_assoc, and_comm, eq_comm (a := b)]
  simp only [hmem]
  constructor
  · intro h
    exact ⟨fun a ha => h a (.inr ha), fun a hs hl hb hx => h a (.inl ⟨hs, hl, hb, hx⟩)⟩
  · rintro ⟨hc, hs⟩ a (⟨hm, hl, hb, hx⟩ | hm)
    · exact hs a hm hl hb hx
    · exact hc a hm

/-- In the last gap, there is no new cap. -/
theorem nextCap_of_last_gap (e : Nat → Nat) (n lo x : Nat) (cap : Option Nat)
    (last : ∀ a, Seen e n a → lo ≤ a → Below cap a → a ≤ x) :
    NextCap e n lo x cap cap := by
  intro y
  refine ⟨fun hy => ⟨hy, ?_⟩, And.left⟩
  intro a ha hlo hb hx
  have := last a ha hlo hb
  omega

/-- Otherwise, the next seen value supplies the exact cap. -/
theorem nextCap_of_following_gap (e : Nat → Nat) (n lo x next : Nat) (cap : Option Nat)
    (hseen : Seen e n next) (hlo : lo ≤ next) (hcap : Below cap next) (hx : x < next)
    (first : ∀ a, Seen e n a → lo ≤ a → Below cap a → x < a → next ≤ a) :
    NextCap e n lo x cap (some next) := by
  intro y
  constructor
  · intro h
    have hy := h next rfl
    exact ⟨fun b hb => Nat.lt_trans hy (hcap b hb),
      fun a ha hl hc ha' => Nat.lt_of_lt_of_le hy (first a ha hl hc ha')⟩
  · rintro ⟨_, h⟩ a ha
    have : next = a := Option.some.inj ha
    subst a
    exact h next hseen hlo hcap hx

noncomputable def updateLo (e : Nat → Nat) (n lo : Nat) : Nat :=
  @ite Nat (Seen e n (e n)) (Classical.propDecidable _) (e n) lo

theorem extend_window
    (e : Nat → Nat) (n lo : Nat) (cap next : Option Nat)
    (window : Window e n lo cap) (legal : Admissible e n (e n))
    (upper : NextCap e n lo (e n) cap next) :
    Window e (n + 1) (updateLo e n lo) next := by
  classical
  unfold updateLo
  have hx := (window.2 _).1 legal
  have relevant (y : Nat) (hy : Below cap y) (a : Nat)
      (ha : Seen e n a) (hxa : e n < a)
      (h : ∀ a, Seen e n a → lo ≤ a → Below cap a → e n < a → y < a) :
      y < a := by
    by_cases bound : Below cap a
    · exact h a ha (by omega) bound hxa
    · cases cap with
      | none => simp [Below] at bound
      | some b =>
        have hyb := hy b rfl
        simp [Below] at bound
        omega
  refine ⟨?_, fun y => ?_⟩
  · by_cases h : Seen e n (e n)
    · exact (seen_succ_iff _ _ _).mpr (Or.inr (by simp [h]))
    · exact (seen_succ_iff _ _ _).mpr (Or.inl (by simpa [h] using window.1))
  rw [admissible_succ_iff, window.2, upper]
  constructor
  · rintro ⟨⟨hlo, hcap⟩, repeatRule, descentRule⟩
    refine ⟨?_, hcap, fun a ha _ _ hxa => descentRule a ha hxa⟩
    split
    next h => exact repeatRule h
    next => exact hlo
  · rintro ⟨hy, hcap, h⟩
    refine ⟨⟨?_, hcap⟩, ?_, fun a ha hxa => relevant y hcap a ha hxa h⟩
    · split at hy <;> omega
    · intro seen
      simpa [seen] using hy

-- Positive entries increase weakly. After the first positive entry, at most
-- one zero occurs. If it has positives on both sides, they increase strictly
-- across it.
structure RightForm (e : Nat → Nat) (n : Nat) : Prop where
  positives : ∀ i j, i < j → j < n → 0 < e i → 0 < e j → e i ≤ e j
  singleZero : ∀ i j k, i < j → j < k → k < n →
    0 < e i → e j = 0 → e k ≠ 0
  acrossZero : ∀ i j k, i < j → j < k → k < n →
    0 < e i → e j = 0 → 0 < e k → e i < e k

theorem right_iff (e : Nat → Nat) (n : Nat) (h0 : e 0 = 0) :
    Avoids rightBad e n ↔ RightForm e n := by
  constructor
  · intro h
    have positives : ∀ i j, i < j → j < n → 0 < e i → 0 < e j → e i ≤ e j := by
      intro i j hij hj hiPos hjPos
      have hi : 0 < i := by
        cases i with
        | zero => omega
        | succ => omega
      have hf := h 0 i j hi hij hj
      unfold rightBad at hf
      omega
    refine ⟨positives, ?_, ?_⟩
    · intro i j k hij hjk hk hi hj
      have hf := h i j k hij hjk hk
      unfold rightBad at hf
      omega
    · intro i j k hij hjk hk hi hj hkp
      have hp := positives i k (by omega) hk hi hkp
      have hf := h i j k hij hjk hk
      unfold rightBad at hf
      omega
  · intro h i j k hij hjk hk bad
    rcases bad with bad021 | bad100 | bad101
    · have hp := h.positives j k hjk hk
      omega
    · by_cases hj : e j = 0
      · have hz := h.singleZero i j k hij hjk hk
        omega
      · have hp := h.positives i j hij (by omega)
        omega
    · by_cases hj : e j = 0
      · have hz := h.acrossZero i j k hij hjk hk
        omega
      · have hp := h.positives i j hij (by omega)
        omega

end Class110
