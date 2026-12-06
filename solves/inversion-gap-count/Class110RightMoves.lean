module

public import Class110Cardinality

@[expose] public section

namespace Class110

def LateZero (e : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ i j, i < j ∧ j < n ∧ 0 < e i ∧ e j = 0

def PositiveLegal (e : ℕ → ℕ) (n x : ℕ) : Prop :=
  (∀ i, i < n → 0 < e i → e i ≤ x) ∧
  (∀ i j, i < j → j < n → 0 < e i → e j = 0 → e i < x)

theorem lateZero_point (e : ℕ → ℕ) (n x : ℕ) :
    LateZero (point e n x) (n + 1) ↔ LateZero e n ∨ (x = 0 ∧ ∃ i < n, 0 < e i) := by
  constructor
  · rintro ⟨i, j, hij, hj, hip, hjz⟩
    rw [point_lt e x (show i < n by omega)] at hip
    by_cases hn : j = n
    · subst j
      exact Or.inr ⟨by simpa using hjz, i, hij, hip⟩
    · exact Or.inl ⟨i, j, hij, by omega, hip, by
        rwa [point_lt e x (show j < n by omega)] at hjz⟩
  · rintro (⟨i, j, hij, hj, hp, hz⟩ | ⟨rfl, i, hi, hp⟩)
    · exact ⟨i, j, hij, by omega, by rwa [point_lt e x (by omega)], by rwa [point_lt e x hj]⟩
    · exact ⟨i, n, hi, by omega, by rwa [point_lt e 0 hi], point_same _ _ _⟩

theorem positiveLegal_point (e : ℕ → ℕ) (n x y : ℕ) :
    PositiveLegal (point e n x) (n + 1) y ↔ PositiveLegal e n y ∧
      (0 < x → x ≤ y) ∧ (x = 0 → ∀ i, i < n → 0 < e i → e i < y) := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro i hi hp
      simpa only [point_lt e x hi] using h.1 i (by omega) (by rwa [point_lt e x hi])
    · intro i j hij hj hp hz
      have hi : i < n := by omega
      simpa only [point_lt e x hi] using h.2 i j hij (by omega)
        (by rwa [point_lt e x hi]) (by rwa [point_lt e x hj])
    · simpa only [point_same] using h.1 n (by omega)
    · intro hzero i hi hp
      simpa only [point_lt e x hi] using h.2 i n hi (by omega)
        (by rwa [point_lt e x hi]) (by simpa using hzero)
  · rintro ⟨hp, newPos, newZero⟩
    constructor
    · intro i hi hj
      by_cases he : i = n
      · subst i; simpa only [point_same] using newPos (by simpa using hj)
      · have hlt : i < n := by omega
        rw [point_lt e x hlt] at hj ⊢
        exact hp.1 i hlt hj
    · intro i j hij hj hip hjz
      have hi : i < n := by omega
      rw [point_lt e x hi] at hip ⊢
      by_cases he : j = n
      · subst j
        exact newZero (by simpa using hjz) i hi hip
      · have hlt : j < n := by omega
        exact hp.2 i j hij hlt hip (by rwa [point_lt e x hlt] at hjz)

theorem rightForm_point (e : ℕ → ℕ) (n x : ℕ) (h : RightForm e n) :
    RightForm (point e n x) (n + 1) ↔
      (x = 0 → ¬ LateZero e n) ∧ (0 < x → PositiveLegal e n x) := by
  constructor
  · intro h'
    constructor
    · rintro rfl ⟨i, j, hij, hj, hp, hz⟩
      exact h'.singleZero i j n hij hj (by omega)
        (by rwa [point_lt e 0 (by omega)]) (by rwa [point_lt e 0 hj]) (point_same _ _ _)
    · intro hx
      constructor
      · intro i hi hp
        simpa only [point_lt e x hi, point_same] using h'.positives i n hi (by omega)
          (by rwa [point_lt e x hi]) (by simpa using hx)
      · intro i j hij hj hp hzero
        have hi : i < n := by omega
        simpa only [point_lt e x hi, point_same] using h'.acrossZero i j n hij hj (by omega)
          (by rwa [point_lt e x hi]) (by rwa [point_lt e x hj]) (by simpa using hx)
  · rintro ⟨zero, pos⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij hj hi' hj'
      have hi : i < n := by omega
      rw [point_lt e x hi] at hi' ⊢
      by_cases he : j = n
      · subst j; simp only [point_same] at hj' ⊢
        exact (pos hj').1 i hi hi'
      · have hlt : j < n := by omega
        rw [point_lt e x hlt] at hj' ⊢
        exact h.positives i j hij hlt hi' hj'
    · intro i j k hij hjk hk hip hjzero hkzero
      have hi : i < n := by omega
      have hj : j < n := by omega
      rw [point_lt e x hi] at hip
      rw [point_lt e x hj] at hjzero
      by_cases he : k = n
      · subst k; exact zero (by simpa using hkzero) ⟨i, j, hij, hj, hip, hjzero⟩
      · exact h.singleZero i j k hij hjk (by omega) hip hjzero
          (by rwa [point_lt e x (show k < n by omega)] at hkzero)
    · intro i j k hij hjk hk hip hjzero hkp
      have hi : i < n := by omega
      have hj : j < n := by omega
      rw [point_lt e x hi] at hip ⊢
      rw [point_lt e x hj] at hjzero
      by_cases he : k = n
      · subst k; simp only [point_same] at hkp ⊢
        exact (pos hkp).2 i j hij hj hip hjzero
      · rw [point_lt e x (show k < n by omega)] at hkp ⊢
        exact h.acrossZero i j k hij hjk (by omega) hip hjzero hkp

theorem goodPrefix_right_step (e : ℕ → ℕ) (n x : ℕ) (hn : 0 < n) (h0 : e 0 = 0)
    (h : GoodPrefix rightBad e n) :
    GoodPrefix rightBad (point e n x) (n + 1) ↔
      x ≤ n ∧ (x = 0 → ¬ LateZero e n) ∧ (0 < x → PositiveLegal e n x) := by
  have h0' : point e n x 0 = 0 := (point_lt e x hn).trans h0
  unfold GoodPrefix
  rw [right_iff _ _ h0', rightForm_point _ _ _ ((right_iff _ _ h0).mp h.1)]
  constructor
  · rintro ⟨next, hw⟩
    exact ⟨by simpa using hw n (by omega), next⟩
  · rintro ⟨hx, next⟩
    refine ⟨next, ?_⟩
    intro i hi
    by_cases he : i = n
    · subst i; simpa using hx
    · rw [point_lt e x (show i < n by omega)]
      exact h.2 i (by omega)

inductive RightCursor where
  | zeros (n : ℕ)
  | after (lo choices : ℕ) (lateZeroAvailable : Bool)

def RightCursor.branches : RightCursor → List (ℕ × RightCursor)
  | .zeros n => (0, .zeros (n + 1)) ::
      (List.range n).map (fun k => (k + 1, .after (k + 1) (n - k + 1) true))
  | .after lo g z => (if z ∧ 0 < lo then [(0, .after (lo + 1) g false)] else []) ++
      (List.range g).map (fun k => (lo + k, .after (lo + k) (g - k + 1) z))

def RightWindow (e : ℕ → ℕ) (n : ℕ) : RightCursor → Prop
  | .zeros m => m = n ∧ ∀ i, i < n → e i = 0
  | .after lo g z => 0 < lo ∧ lo + g = n + 1 ∧
      (z = true ↔ ¬ LateZero e n) ∧ (z = true → Seen e n lo) ∧
      ∀ x, 0 < x → (PositiveLegal e n x ↔ lo ≤ x)

def rightRealizes (e : ℕ → ℕ) (n : ℕ) (s : RightCursor) : Prop :=
  0 < n ∧ e 0 = 0 ∧ GoodPrefix rightBad e n ∧ RightWindow e n s

theorem right_initial : rightRealizes (fun _ => 0) 1 (.zeros 1) := by
  refine ⟨by omega, rfl, ⟨?_, by simp⟩, rfl, by simp⟩
  intro i j k hi hj hk
  omega

theorem positiveLegal_mono {e : ℕ → ℕ} {n x y : ℕ}
    (h : PositiveLegal e n x) (hxy : x ≤ y) : PositiveLegal e n y :=
  ⟨fun i hi hp => (h.1 i hi hp).trans hxy,
    fun i j hij hj hp hz => Nat.lt_of_lt_of_le (h.2 i j hij hj hp hz) hxy⟩

theorem lateZero_of_blanks {e : ℕ → ℕ} {n : ℕ} (h : ∀ i, i < n → e i = 0) :
    ¬ LateZero e n := by
  rintro ⟨i, j, hi, hj, hp, _⟩
  have := h i (by omega)
  omega

theorem positiveLegal_of_blanks {e : ℕ → ℕ} {n : ℕ} (h : ∀ i, i < n → e i = 0) (x : ℕ) :
    PositiveLegal e n x := by
  constructor
  · intro i hi hp; have := h i hi; omega
  · intro i j hi hj hp _; have := h i (by omega); omega

theorem right_values_zeros (n : ℕ) :
    ((RightCursor.zeros n).branches.map Prod.fst) = List.range (n + 1) := by
  simp only [RightCursor.branches, List.map_cons, List.map_map, Function.comp_def,
    List.range_succ_eq_map]

theorem right_values_after (lo g : ℕ) (z : Bool) :
    ((RightCursor.after lo g z).branches.map Prod.fst) =
      (if z ∧ 0 < lo then [0] else []) ++ List.range' lo g := by
  by_cases h : z ∧ 0 < lo <;>
    simp [h, RightCursor.branches, List.map_map, Function.comp_def, List.range'_eq_map_range]

theorem right_distinct (s : RightCursor) : (s.branches.map Prod.fst).Nodup := by
  cases s with
  | zeros n => rw [right_values_zeros]; exact List.nodup_range
  | after lo g z =>
    by_cases hlo : 0 < lo
    · rw [right_values_after]
      cases z <;> simp [hlo, List.nodup_range', List.mem_range'_1, Nat.not_le.mpr hlo]
    · simp [right_values_after, hlo, List.nodup_range']

theorem right_complete (e : ℕ → ℕ) (n : ℕ) (s : RightCursor) (x : ℕ)
    (h : rightRealizes e n s) :
    x ∈ s.branches.map Prod.fst ↔ GoodPrefix rightBad (point e n x) (n + 1) := by
  rw [goodPrefix_right_step _ _ _ h.1 h.2.1 h.2.2.1]
  have window := h.2.2.2
  cases s with
  | zeros m =>
    obtain ⟨rfl, hz⟩ := window
    simp [right_values_zeros, lateZero_of_blanks hz, positiveLegal_of_blanks hz]
  | after lo g z =>
    obtain ⟨hlo, hg, hz, _, hpos⟩ := window
    rw [right_values_after]
    by_cases hx : x = 0
    · subst x
      cases z <;> simp_all [List.mem_range'_1, Nat.not_le.mpr hlo]
    · have hp : 0 < x := by omega
      rw [hpos x hp]
      have hmem (v : Bool) : x ∉ (if v ∧ 0 < lo then [0] else []) := by cases v <;> simp [hlo, hx]
      simp only [List.mem_append, hmem z, false_or, List.mem_range'_1]
      simp [hx, hp]
      omega

theorem right_window_step (e : ℕ → ℕ) (n : ℕ) (s : RightCursor) (x : ℕ) (u : RightCursor)
    (window : RightWindow e n s) (hm : (x, u) ∈ s.branches) :
    RightWindow (point e n x) (n + 1) u := by
  cases s with
  | zeros m =>
    obtain ⟨rfl, blanks⟩ := window
    simp only [RightCursor.branches, List.mem_cons, List.mem_map, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
    · refine ⟨rfl, fun i hi => ?_⟩
      by_cases he : i = m
      · subst i; simp
      · rw [point_lt e 0 (show i < m by omega), blanks i (by omega)]
    · have h := List.mem_range.mp hj
      have hnp : ¬ LateZero (point e m (j + 1)) (m + 1) := by
        rw [lateZero_point]
        simp [lateZero_of_blanks blanks]
      refine ⟨by omega, by omega, by simp [hnp], fun _ => ⟨m, by omega, point_same _ _ _⟩,
        fun y _ => ?_⟩
      simp [positiveLegal_point, positiveLegal_of_blanks blanks]
  | after lo g z =>
    obtain ⟨hlo, hg, hz, hloSeen, pos⟩ := window
    simp only [RightCursor.branches, List.mem_append, List.mem_map, Prod.mk.injEq] at hm
    rcases hm with hzero | ⟨j, hj, rfl, rfl⟩
    · have ht : z = true := by cases z <;> simp_all
      subst z
      simp [hlo] at hzero
      obtain ⟨rfl, rfl⟩ := hzero
      obtain ⟨i, hi, he⟩ := hloSeen rfl
      have newLate : LateZero (point e n 0) (n + 1) :=
        (lateZero_point _ _ _).mpr (Or.inr ⟨rfl, i, hi, he.symm ▸ hlo⟩)
      refine ⟨by omega, by omega, by simp [newLate], by simp, fun y hy => ?_⟩
      rw [positiveLegal_point, pos y hy]
      simp only [Nat.lt_irrefl, false_implies, true_and, forall_const]
      constructor
      · intro h
        have hlty := h.2 i hi (he.symm ▸ hlo)
        omega
      · intro h
        refine ⟨by omega, fun k hk hp => ?_⟩
        have hbound := ((pos lo hlo).mpr (by omega)).1 k hk hp
        omega
    · have hjg := List.mem_range.mp hj
      have hp : 0 < lo + j := by omega
      have hnz : lo + j ≠ 0 := by omega
      refine ⟨hp, by omega, ?_, fun _ => ⟨n, by omega, point_same _ _ _⟩, ?_⟩
      · simpa only [lateZero_point, hnz, false_and, or_false] using hz
      · intro y hy
        rw [positiveLegal_point]
        constructor
        · exact fun h => h.2.1 hp
        · intro h
          exact ⟨positiveLegal_mono ((pos _ hp).mpr (by omega)) h,
            fun _ => h, fun he => False.elim (hnz he)⟩

def rightEncoding : Encoding RightCursor rightBad where
  branches := RightCursor.branches
  realizes := rightRealizes
  prefixGood := fun _ _ _ h => h.2.2.1
  distinct := right_distinct
  complete := right_complete
  advance e n s x u h hm :=
    ⟨by omega, (point_lt e x h.1).trans h.2.1,
      (right_complete e n s x h).mp (List.mem_map.mpr ⟨(x, u), hm, rfl⟩),
      right_window_step e n s x u h.2.2.2 hm⟩

end Class110
