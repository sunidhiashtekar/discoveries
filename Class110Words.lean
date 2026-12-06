module

public import Class110GapMoves
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace Class110

def GoodPrefix (bad : ℕ → ℕ → ℕ → Prop) (e : ℕ → ℕ) (n : ℕ) : Prop :=
  Avoids bad e n ∧ ∀ i, i < n → e i ≤ i

theorem goodPrefix_mono {bad : ℕ → ℕ → ℕ → Prop} {e : ℕ → ℕ} {m n : ℕ}
    (h : GoodPrefix bad e n) (hm : m ≤ n) : GoodPrefix bad e m :=
  ⟨fun i j k hi hj hk => h.1 i j k hi hj (by omega),
    fun i hi => h.2 i (by omega)⟩

theorem avoids_congr (bad : ℕ → ℕ → ℕ → Prop) (e f : ℕ → ℕ) (n : ℕ)
    (h : ∀ i, i < n → e i = f i) : Avoids bad e n ↔ Avoids bad f n := by
  constructor <;> intro hi i j k hij hjk hk
  · simpa only [h i (by omega), h j (by omega), h k hk] using hi i j k hij hjk hk
  · simpa only [← h i (by omega), ← h j (by omega), ← h k hk] using hi i j k hij hjk hk

theorem goodPrefix_congr (bad : ℕ → ℕ → ℕ → Prop) (e f : ℕ → ℕ) (n : ℕ)
    (h : ∀ i, i < n → e i = f i) : GoodPrefix bad e n ↔ GoodPrefix bad f n := by
  unfold GoodPrefix
  rw [avoids_congr bad e f n h]
  exact and_congr_right' ⟨fun hg i hi => h i hi ▸ hg i hi,
    fun hg i hi => (h i hi).symm ▸ hg i hi⟩

def point (e : ℕ → ℕ) (n x : ℕ) (i : ℕ) : ℕ := if i = n then x else e i

@[simp] theorem point_same (e : ℕ → ℕ) (n x : ℕ) : point e n x n = x := by simp [point]

theorem point_lt (e : ℕ → ℕ) {n i : ℕ} (x : ℕ) (hi : i < n) :
    point e n x i = e i := by simp [point, Nat.ne_of_lt hi]

theorem seen_point (e : ℕ → ℕ) (n x a : ℕ) :
    Seen (point e n x) n a ↔ Seen e n a := by
  unfold Seen
  apply exists_congr
  intro i
  exact and_congr_right (fun hi => by rw [point_lt e x hi])

theorem admissible_point (e : ℕ → ℕ) (n x a : ℕ) :
    Admissible (point e n x) n a ↔ Admissible e n a := by
  constructor <;> intro h i j hij hj
  · simpa only [point_lt e x hj, point_lt e x (Nat.lt_trans hij hj)] using h i j hij hj
  · simpa only [point_lt e x hj, point_lt e x (Nat.lt_trans hij hj)] using h i j hij hj

def fill (e : ℕ → ℕ) (n : ℕ) : List ℕ → ℕ → ℕ
  | [] => e
  | x :: xs => fill (point e n x) (n + 1) xs

theorem fill_lt (e : ℕ → ℕ) (n : ℕ) (xs : List ℕ) {i : ℕ} (hi : i < n) :
    fill e n xs i = e i := by
  induction xs generalizing e n with
  | nil => rfl
  | cons x xs ih =>
    rw [fill, ih _ _ (by omega), point_lt _ _ hi]

def GoodTail (bad : ℕ → ℕ → ℕ → Prop) (e : ℕ → ℕ) (n : ℕ) (xs : List ℕ) : Prop :=
  GoodPrefix bad (fill e n xs) (n + xs.length)

theorem goodTail_base {bad : ℕ → ℕ → ℕ → Prop} {e : ℕ → ℕ} {n : ℕ} {xs : List ℕ}
    (h : GoodTail bad e n xs) : GoodPrefix bad e n :=
  (goodPrefix_congr bad (fill e n xs) e n (fun _ => fill_lt e n xs)).mp
    (goodPrefix_mono h (by omega))

theorem goodTail_cons (bad : ℕ → ℕ → ℕ → Prop) (e : ℕ → ℕ) (n x : ℕ) (xs : List ℕ) :
    GoodTail bad e n (x :: xs) ↔ GoodTail bad (point e n x) (n + 1) xs := by
  unfold GoodTail
  rw [fill, List.length_cons]
  rw [show n + (xs.length + 1) = n + 1 + xs.length by omega]

structure GapPrefix (e : ℕ → ℕ) (n lo : ℕ) (cap : Option ℕ) (gaps : List ℕ) : Prop where
  good : GoodPrefix leftBad e n
  window : Window e n lo cap
  width : lo + span gaps = cap.getD (n + 1)
  capBound : ∀ b, cap = some b → b ≤ n + 1
  matching : Matches (Seen e n) lo gaps

theorem gapPrefix_initial : GapPrefix (fun _ => 0) 1 0 none [1] := by
  refine ⟨⟨?_, by simp⟩, initial_window _ rfl, rfl, by simp, ?_⟩
  · intro i j k hi hj hk
    omega
  · refine ⟨trivial, ⟨0, by omega, rfl⟩, ?_⟩
    intro a ha _ h
    obtain ⟨_, _, he⟩ := h
    simp [span] at ha
    simp at he
    omega

theorem gapPrefix_legal {e : ℕ → ℕ} {n lo : ℕ} {cap : Option ℕ} {gaps : List ℕ}
    (h : GapPrefix e n lo cap gaps) (x : ℕ) :
    (∃ m ∈ gapMoves lo cap gaps, m.value = x) ↔
      x ≤ n ∧ Admissible e n x := by
  rw [← List.mem_map, gapMoves_values, List.mem_range'_1, h.width, h.window.2]
  cases cap with
  | none => simp [Below]; omega
  | some b =>
    have hb := h.capBound b rfl
    simp only [Option.getD_some, Below, Option.some.injEq]
    exact ⟨fun ⟨hl, hu⟩ => ⟨by omega, hl, fun _ he => he ▸ hu⟩,
      fun ⟨_, hl, hu⟩ => ⟨hl, hu b rfl⟩⟩

theorem gapPrefix_step {e : ℕ → ℕ} {n lo : ℕ} {cap : Option ℕ} {gaps : List ℕ}
    (h : GapPrefix e n lo cap gaps) {m : GapMove} (hm : m ∈ gapMoves lo cap gaps) :
    GapPrefix (point e n m.value) (n + 1) m.lo m.cap m.gaps := by
  let e' := point e n m.value
  have en : e' n = m.value := point_same e n m.value
  have hend := h.width
  have fresh (hc : cap = none) (a : ℕ) (ha : lo + span gaps ≤ a) : ¬ Seen e n a := by
    rw [hc] at hend
    rintro ⟨i, hi, he⟩
    have hval := h.good.2 i hi
    simp at hend
    omega
  have move := legal_gap_move h.matching (fun b hb => by simpa [hb] using hend.symm) fresh hm
  have ⟨hxn, hx⟩ := (gapPrefix_legal h m.value).mp ⟨m, hm, rfl⟩
  have wx : Window e' n lo cap := by
    exact ⟨(seen_point e n m.value lo).mpr h.window.1,
      fun a => (admissible_point e n m.value a).trans (h.window.2 a)⟩
  have xp : Admissible e' n (e' n) := by
    rw [en]
    exact (admissible_point e n m.value _).mpr hx
  have seen_smaller (a : ℕ) (hseen : Seen e' n a) (hb : Below cap a) : a < lo + span gaps := by
    rw [hend]
    cases cap with
    | some b => exact hb b rfl
    | none =>
      obtain ⟨i, hi, hi'⟩ := (seen_point e n m.value a).mp hseen
      have := h.good.2 i hi
      simp only [Option.getD_none]
      omega
  have upper : NextCap e' n lo (e' n) cap m.cap := by
    rw [en]
    rcases move.cut with ⟨heq, hlast⟩ | ⟨a, heq, ha, hxa, hhi, first⟩
    · rw [heq]
      apply nextCap_of_last_gap
      intro a hs hlo hb
      exact hlast a ((seen_point e n m.value a).mp hs) hlo (seen_smaller a hs hb)
    · rw [heq]
      refine nextCap_of_following_gap _ _ _ _ _ _ ((seen_point e n m.value a).mpr ha)
        (by have := move.within.1; omega) ?_ hxa ?_
      · intro b hb
        rw [hend, hb] at hhi
        exact hhi
      · intro b hs hlo hb hxb
        exact first b ((seen_point e n m.value b).mp hs) hlo (seen_smaller b hs hb) hxb
  have hlo : m.lo = updateLo e' n lo := by
    unfold updateLo
    rw [en]
    by_cases hs : Seen e n m.value
    · rw [ite_eq_left ((seen_point e n m.value _).mpr hs)]
      exact move.lower.1 hs
    · rw [ite_eq_right (fun h => hs ((seen_point e n m.value _).mp h))]
      exact move.lower.2 hs
  refine ⟨⟨(left_succ_iff e' n).mpr ⟨(avoids_congr leftBad e e' n
    (fun i hi => (point_lt e m.value hi).symm)).mp h.good.1, xp⟩, ?_⟩,
    hlo ▸ extend_window e' n lo cap m.cap wx xp upper, ?_, ?_, ?_⟩
  · intro i hi
    by_cases h' : i = n
    · subst i; simpa using hxn
    · rw [point_lt e m.value (show i < n by omega)]
      exact h.good.2 i (by omega)
  · rw [move.width]
    cases hmcap : m.cap with
    | some a => rfl
    | none =>
      have hc : cap = none := by
        rcases move.cut with ⟨he, _⟩ | ⟨a, he, _⟩
        · exact he.symm.trans hmcap
        · rw [hmcap] at he; cases he
      simp [hc] at hend
      simp [hend]
  · intro b hb
    rcases move.cut with ⟨he, _⟩ | ⟨a, he, _, _, ha, _⟩
    · have h' := h.capBound b (he.symm.trans hb)
      omega
    · rw [hb] at he
      have he' := Option.some.inj he
      cases cap with
      | none => simp at hend; omega
      | some q =>
        have hq := h.capBound q rfl
        simp at hend; omega
  · apply (matches_congr _ _ (fun a _ _ => ?_)).mp move.matchNext
    rw [seen_succ_iff, seen_point, point_same]

theorem goodPrefix_left_step (e : ℕ → ℕ) (n x : ℕ) (h : GoodPrefix leftBad e n) :
    GoodPrefix leftBad (point e n x) (n + 1) ↔ x ≤ n ∧ Admissible e n x := by
  have admissible : Admissible (point e n x) n (point e n x n) ↔ Admissible e n x := by
    rw [point_same, admissible_point]
  constructor
  · intro hs
    exact ⟨by simpa using hs.2 n (by omega),
      admissible.mp ((left_succ_iff _ _).mp hs.1).2⟩
  · rintro ⟨hx, ha⟩
    refine ⟨(left_succ_iff _ _).mpr ⟨?_, admissible.mpr ha⟩, ?_⟩
    · exact (avoids_congr leftBad e (point e n x) n
        (fun i hi => (point_lt e x hi).symm)).mp h.1
    · intro i hi
      by_cases he : i = n
      · subst i; simpa using hx
      · rw [point_lt e x (show i < n by omega)]
        exact h.2 i (by omega)

/-- A finite labelled tree together with an exact realization by histories.
The conditions make its words a duplicate-free enumeration of the tails. -/
structure Encoding (S : Type) (bad : ℕ → ℕ → ℕ → Prop) where
  branches : S → List (ℕ × S)
  realizes : (ℕ → ℕ) → ℕ → S → Prop
  prefixGood : ∀ e n s, realizes e n s → GoodPrefix bad e n
  distinct : ∀ s, ((branches s).map Prod.fst).Nodup
  complete : ∀ e n s x, realizes e n s →
    (x ∈ (branches s).map Prod.fst ↔ GoodPrefix bad (point e n x) (n + 1))
  advance : ∀ e n s x t, realizes e n s → (x, t) ∈ branches s →
    realizes (point e n x) (n + 1) t

def walkWords {S : Type} (branches : S → List (ℕ × S)) : ℕ → S → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, s => (branches s).flatMap (fun p => (walkWords branches k p.2).map (p.1 :: ·))

def walkCount {S : Type} (branches : S → List (ℕ × S)) : ℕ → S → ℕ
  | 0, _ => 1
  | k + 1, s => ((branches s).map (fun p => walkCount branches k p.2)).sum

theorem walkWords_length {S : Type} (branches : S → List (ℕ × S)) (k : ℕ) (s : S) :
    (walkWords branches k s).length = walkCount branches k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp [walkWords, walkCount, List.length_flatMap, ih]

theorem Encoding.walkWords_nodup {S : Type} {bad : ℕ → ℕ → ℕ → Prop}
    (t : Encoding S bad) (k : ℕ) (s : S) :
    (walkWords t.branches k s).Nodup := by
  induction k generalizing s with
  | zero => simp [walkWords]
  | succ k ih =>
    simp only [walkWords]
    apply List.nodup_flatMap.mpr
    refine ⟨fun p _ => (ih p.2).map (by intro a b h; exact (List.cons.inj h).2), ?_⟩
    apply ((List.pairwise_map.mp (t.distinct s)) : (t.branches s).Pairwise
      (fun p q => p.1 ≠ q.1)).imp
    intro p q hp ys h₁ h₂
    rcases List.mem_map.mp h₁ with ⟨u, _, hu⟩
    rcases List.mem_map.mp h₂ with ⟨v, _, hv⟩
    exact hp (List.cons.inj (hu.trans hv.symm)).1

theorem Encoding.mem_walkWords {S : Type} {bad : ℕ → ℕ → ℕ → Prop}
    (t : Encoding S bad) (k : ℕ) (e : ℕ → ℕ) (n : ℕ) (s : S) (xs : List ℕ)
    (hr : t.realizes e n s) :
    xs ∈ walkWords t.branches k s ↔ xs.length = k ∧ GoodTail bad e n xs := by
  induction k generalizing e n s xs with
  | zero =>
    cases xs with
    | nil => simp [walkWords, GoodTail, fill, t.prefixGood _ _ _ hr]
    | cons x xs => simp [walkWords]
  | succ k ih =>
    cases xs with
    | nil => simp [walkWords]
    | cons x xs =>
      rw [goodTail_cons, List.length_cons, Nat.succ_inj]
      simp only [walkWords, List.mem_flatMap, List.mem_map, List.cons.injEq]
      constructor
      · rintro ⟨⟨a, u⟩, hmem, ys, hy, rfl, rfl⟩
        exact (ih _ _ _ _ (t.advance _ _ _ _ _ hr hmem)).mp hy
      · intro hx
        have has : x ∈ (t.branches s).map Prod.fst :=
          (t.complete e n s x hr).mpr (goodTail_base hx.2)
        rcases List.mem_map.mp has with ⟨⟨a, u⟩, hm, rfl⟩
        exact ⟨(a, u), hm, xs, (ih _ _ _ _ (t.advance _ _ _ _ _ hr hm)).mpr hx, rfl, rfl⟩

structure GapCursor where
  lo : ℕ
  cap : Option ℕ
  gaps : List ℕ

def GapCursor.state (s : GapCursor) : GapState := packGaps s.cap s.gaps

def GapCursor.branches (s : GapCursor) : List (ℕ × GapCursor) :=
  (gapMoves s.lo s.cap s.gaps).map (fun m => (m.value, ⟨m.lo, m.cap, m.gaps⟩))

def leftEncoding : Encoding GapCursor leftBad where
  branches := GapCursor.branches
  realizes e n s := GapPrefix e n s.lo s.cap s.gaps
  prefixGood := fun _ _ _ h => h.good
  distinct s := by
    simp only [GapCursor.branches, List.map_map, Function.comp_def, gapMoves_values]
    exact List.nodup_range'
  complete e n s x h := by
    simp only [GapCursor.branches, List.map_map, Function.comp_def]
    rw [goodPrefix_left_step _ _ _ h.good, ← gapPrefix_legal h x]
    exact List.mem_map
  advance e n s x u h hmem := by
    change (x, u) ∈ s.branches at hmem
    rcases List.mem_map.mp hmem with ⟨m, hm, he⟩
    cases he
    exact gapPrefix_step h hm

theorem gapCursor_walkCount (k : ℕ) (s : GapCursor) :
    walkCount leftEncoding.branches k s = pathCount k s.state := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [walkCount, ih, pathCount]
    simp only [leftEncoding, GapCursor.branches, GapCursor.state,
      List.map_map, Function.comp_def]
    rw [← gapMoves_states s.lo, List.map_map]
    rfl

end Class110
