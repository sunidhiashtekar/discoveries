module

public import Class110
public import Class110Counting

@[expose] public section

namespace Class110

def span : List ℕ → ℕ
  | [] => 0
  | g :: earlier => span earlier + (g + 1)

/-- Seen values in a legal interval are the first positions of its gaps.
Values outside the interval are unconstrained. -/
def Matches (seen : ℕ → Prop) (lo : ℕ) : List ℕ → Prop
  | [] => True
  | g :: earlier =>
    Matches seen lo earlier ∧ seen (lo + span earlier) ∧
      ∀ a, lo + span earlier < a → a < lo + span (g :: earlier) → ¬ seen a

theorem matches_congr {p q : ℕ → Prop} (lo : ℕ) (gaps : List ℕ)
    (h : ∀ a, lo ≤ a → a < lo + span gaps → (p a ↔ q a)) :
    Matches p lo gaps ↔ Matches q lo gaps := by
  induction gaps with
  | nil => rfl
  | cons g earlier ih =>
    have he := ih (fun a hlo ha => h a hlo (by simp [span]; omega))
    have hh := h (lo + span earlier) (by omega) (by simp [span])
    simp only [Matches]
    rw [he, hh]
    constructor <;> rintro ⟨he, hh, hf⟩
    · exact ⟨he, hh, fun a hlow hhi hq => hf a hlow hhi ((h a (by omega) hhi).mpr hq)⟩
    · exact ⟨he, hh, fun a hlow hhi hp => hf a hlow hhi ((h a (by omega) hhi).mp hp)⟩

def packGaps (cap : Option ℕ) (gaps : List ℕ) : GapState :=
  match cap, gaps with
  | none, g :: earlier => .growing earlier g
  | _, gaps => .bounded gaps

structure GapMove where
  value : ℕ
  lo : ℕ
  cap : Option ℕ
  gaps : List ℕ

def GapMove.state (m : GapMove) : GapState := packGaps m.cap m.gaps

def gapMoves (lo : ℕ) (cap : Option ℕ) : List ℕ → List GapMove
  | [] => []
  | g :: earlier =>
    let start := lo + span earlier
    let extra := if cap.isNone then 1 else 0
    gapMoves lo (some start) earlier ++
      [⟨start, start, cap, [g + extra]⟩] ++
      (List.range g).map (fun j =>
        ⟨start + (j + 1), lo, cap, (g - (j + 1) + extra) :: j :: earlier⟩)

theorem gapMoves_values (lo : ℕ) (cap : Option ℕ) (gaps : List ℕ) :
    (gapMoves lo cap gaps).map GapMove.value = List.range' lo (span gaps) := by
  induction gaps generalizing cap with
  | nil => simp [gapMoves, span]
  | cons g earlier ih =>
    simp only [gapMoves, List.map_append, List.map_cons, List.map_nil, List.map_map,
      Function.comp_def, span, ih]
    have he : (fun x => lo + span earlier + (x + 1)) =
        (fun x => lo + span earlier + 1 + x) := by funext x; omega
    rw [he]
    rw [← List.range'_eq_map_range, List.append_assoc]
    change List.range' lo (span earlier) ++
      List.range' (lo + span earlier) (g + 1) = _
    exact List.range'_append_1

theorem gapMoves_states (lo : ℕ) (cap : Option ℕ) (gaps : List ℕ) :
    (gapMoves lo cap gaps).map GapMove.state = moves (packGaps cap gaps) := by
  induction gaps generalizing cap with
  | nil => cases cap <;> rfl
  | cons g earlier ih =>
    cases cap with
    | some b => simp [gapMoves, GapMove.state, packGaps, moves, boundedMoves, ih, List.map_map,
        Function.comp_def]
    | none =>
      have h (j : ℕ) (hj : j ∈ List.range g) : g - (j + 1) + 1 = g - j := by
        have := List.mem_range.mp hj
        omega
      have hm : (List.range g).map
          (fun j => GapMove.state ⟨lo + span earlier + (j + 1), lo, none,
            (g - (j + 1) + 1) :: j :: earlier⟩) =
          (List.range g).map (fun j => GapState.growing (j :: earlier) (g - j)) := by
        apply List.map_congr_left
        intro j hj
        simp [GapMove.state, packGaps, h j hj]
      simp only [gapMoves, List.map_append, List.map_cons, List.map_nil, List.map_map,
        Function.comp_def, ih, packGaps, moves]
      exact congrArg (fun l => boundedMoves earlier ++ [.growing [] (g + 1)] ++ l) hm

/-- A cap is retained at the last gap. At an earlier gap, cut at the first
larger seen value. -/
def GapCut (seen : ℕ → Prop) (lo high x : ℕ) (cap next : Option ℕ) : Prop :=
  (next = cap ∧ ∀ a, seen a → lo ≤ a → a < high → a ≤ x) ∨
  ∃ a, next = some a ∧ seen a ∧ x < a ∧ a < high ∧
    ∀ b, seen b → lo ≤ b → b < high → x < b → a ≤ b

structure LegalGapMove (seen : ℕ → Prop) (lo high : ℕ) (cap : Option ℕ)
    (m : GapMove) : Prop where
  within : lo ≤ m.value ∧ m.value < high
  lower : (seen m.value → m.lo = m.value) ∧ (¬ seen m.value → m.lo = lo)
  cut : GapCut seen lo high m.value cap m.cap
  width : m.lo + span m.gaps = m.cap.getD (high + 1)
  matchNext : Matches (fun a => seen a ∨ a = m.value) m.lo m.gaps

theorem legal_gap_move {seen : ℕ → Prop} {lo : ℕ} {gaps : List ℕ} {cap : Option ℕ}
    (hmatches : Matches seen lo gaps)
    (hcap : ∀ b, cap = some b → b = lo + span gaps)
    (fresh : cap = none → ∀ a, lo + span gaps ≤ a → ¬ seen a)
    {m : GapMove} (hm : m ∈ gapMoves lo cap gaps) :
    LegalGapMove seen lo (lo + span gaps) cap m := by
  induction gaps generalizing cap m with
  | nil => simp [gapMoves] at hm
  | cons g earlier ih =>
    let start := lo + span earlier
    let high := lo + span (g :: earlier)
    let extra := if cap.isNone then 1 else 0
    have hhigh : high = start + g + 1 := by simp [high, start, span]; omega
    have hend : cap.getD (high + 1) = high + extra := by
      cases cap with
      | none => rfl
      | some b => simp [extra, hcap b rfl, high]
    have blank (a : ℕ) (hl : start < a) (hu : a < high + extra) : ¬ seen a := by
      by_cases ha : a < high
      · exact hmatches.2.2 a hl ha
      · cases cap with
        | none => exact fresh rfl _ (by omega)
        | some b =>
          have he : extra = 0 := rfl
          omega
    have last (x : ℕ) (hx : start ≤ x) :
        GapCut seen lo high x cap cap := by
      left
      refine ⟨rfl, fun a hs _ ha => ?_⟩
      by_contra! hax
      exact blank a (by omega) (by omega) hs
    change m ∈ gapMoves lo (some start) earlier ++
      [⟨start, start, cap, [g + extra]⟩] ++
      (List.range g).map (fun j => ⟨start + (j + 1), lo, cap,
        (g - (j + 1) + extra) :: j :: earlier⟩) at hm
    simp only [List.mem_append, List.mem_singleton, List.mem_map] at hm
    rcases hm with (he | rfl) | ⟨j, hj, rfl⟩
    · have old : LegalGapMove seen lo start (some start) m :=
        ih hmatches.1
          (fun b hb => show b = start from (Option.some.inj hb).symm)
          (by simp) he
      refine ⟨⟨old.within.1, by have := old.within.2; omega⟩, old.lower, ?_, ?_, old.matchNext⟩
      · rcases old.cut with ⟨heq, hlast⟩ | ⟨a, heq, ha, hx, hu, hfirst⟩
        · right
          refine ⟨start, heq, hmatches.2.1, old.within.2, by omega, ?_⟩
          intro b hb hl _ hv
          by_contra! hp
          have := hlast b hb hl hp
          omega
        · right
          refine ⟨a, heq, ha, hx, by omega, ?_⟩
          intro b hb hl _ hv
          by_cases hbs : b < start
          · exact hfirst b hb hl hbs hv
          · omega
      · have hn : ∃ a, m.cap = some a := by
          rcases old.cut with ⟨heq, _⟩ | ⟨a, heq, _⟩
          · exact ⟨start, heq⟩
          · exact ⟨a, heq⟩
        obtain ⟨a, ha⟩ := hn
        simpa [ha] using old.width
    · have hlo : lo ≤ start := by dsimp [start]; omega
      refine ⟨⟨hlo, by change start < high; omega⟩, ⟨fun _ => rfl, fun h => False.elim (h hmatches.2.1)⟩,
        last start (by omega), ?_, ?_⟩
      · change start + span [g + extra] = cap.getD (high + 1)
        rw [hend]
        simp [span]
        omega
      · change Matches (fun a => seen a ∨ a = start) start [g + extra]
        refine ⟨trivial, Or.inr (by simp [span]), ?_⟩
        intro a hl hu ha
        simp only [span, Nat.zero_add, Nat.add_zero] at hl hu
        rcases ha with ha | rfl
        · exact blank a hl (by omega) ha
        · omega
    · have hjg := List.mem_range.mp hj
      let x := start + (j + 1)
      have hx : ¬ seen x := blank x (by dsimp [x]; omega) (by dsimp [x]; omega)
      refine ⟨⟨by dsimp [x, start]; omega, by dsimp [x]; omega⟩,
        ⟨fun h => False.elim (hx h), fun _ => rfl⟩, last x (by dsimp [x]; omega), ?_, ?_⟩
      · change lo + span ((g - (j + 1) + extra) :: j :: earlier) = cap.getD (high + 1)
        rw [hend]
        simp only [span]
        dsimp [start] at hhigh
        omega
      · change Matches (fun a => seen a ∨ a = x) lo ((g - (j + 1) + extra) :: j :: earlier)
        have hxpos : x = lo + span (j :: earlier) := by simp [x, start, span, Nat.add_assoc]
        have he : Matches (fun a => seen a ∨ a = x) lo earlier :=
          (matches_congr lo earlier (fun a _ ha => by
            have hh : a ≠ x := by dsimp [x, start]; omega
            simp [hh])).mp hmatches.1
        refine ⟨⟨he, Or.inl hmatches.2.1, ?_⟩, Or.inr hxpos.symm, ?_⟩
        · intro a hl hu ha
          rcases ha with ha | rfl
          · exact blank a hl (by simp only [span] at hu; dsimp [start] at hhigh; omega) ha
          · omega
        · intro a hl hu ha
          rcases ha with ha | rfl
          · have ha' : start < a := by rw [← hxpos] at hl; dsimp [x] at hl; omega
            exact blank a ha' (by simp only [span] at hu; dsimp [start] at hhigh; omega) ha
          · omega

end Class110
