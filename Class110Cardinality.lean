module

public import Class110Words
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.OfFn

@[expose] public section

namespace Class110

abbrev Avoider (bad : ℕ → ℕ → ℕ → Prop) (n : ℕ) :=
  {e : InversionSequence n // Avoiding bad e}

noncomputable def avoiderCount (bad : ℕ → ℕ → ℕ → Prop) (n : ℕ) : ℕ := by
  classical
  exact Fintype.card (Avoider bad n)

theorem fill_get (e : ℕ → ℕ) (n : ℕ) (xs : List ℕ) {i : ℕ} (hi : i < xs.length) :
    fill e n xs (n + i) = xs[i] := by
  induction xs generalizing e n i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simpa only [fill, Nat.add_zero, List.getElem_cons_zero, point_same] using
        fill_lt (point e n x) (n + 1) xs (i := n) (by omega)
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      rw [fill, show n + (i + 1) = n + 1 + i by omega, ih _ _ hi']
      rfl

def wordTail {n : ℕ} (e : InversionSequence (n + 1)) : List ℕ :=
  List.ofFn (fun i : Fin n => (e i.succ).val)

@[simp] theorem wordTail_length {n : ℕ} (e : InversionSequence (n + 1)) :
    (wordTail e).length = n := by simp [wordTail]

theorem fill_wordTail {n : ℕ} (e : InversionSequence (n + 1)) (i : Fin (n + 1)) :
    fill (fun _ => 0) 1 (wordTail e) i.val = (e i).val := by
  cases i using Fin.cases with
  | zero =>
    have hh := fill_lt (fun _ => 0) 1 (wordTail e) (i := 0) (by omega)
    have hv := (e 0).isLt
    change (e 0).val < 1 at hv
    simpa only [Fin.val_zero, show (e 0).val = 0 by omega] using hh
  | succ j =>
    calc
      _ = fill (fun _ => 0) 1 (wordTail e) (1 + j.val) := by simp [Nat.add_comm]
      _ = (wordTail e)[j.val]'(by simp) := fill_get _ _ _ _
      _ = _ := by simp [wordTail]

theorem goodTail_wordTail {n : ℕ} {bad : ℕ → ℕ → ℕ → Prop}
    (e : Avoider bad (n + 1)) : GoodTail bad (fun _ => 0) 1 (wordTail e.val) := by
  unfold GoodTail
  simp only [wordTail_length]
  rw [show 1 + n = n + 1 by omega]
  refine ⟨?_, ?_⟩
  · intro i j k hij hjk hk
    have he := e.property ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, hk⟩ hij hjk
    simpa only [← fill_wordTail e.val] using he
  · intro i hi
    rw [fill_wordTail e.val ⟨i, hi⟩]
    exact Nat.le_of_lt_succ (e.val ⟨i, hi⟩).isLt

def fromTail {bad : ℕ → ℕ → ℕ → Prop} {n : ℕ} (xs : List ℕ) (hl : xs.length = n)
    (hg : GoodTail bad (fun _ => 0) 1 xs) : Avoider bad (n + 1) := by
  have h : GoodPrefix bad (fill (fun _ => 0) 1 xs) (n + 1) := by
    simpa [GoodTail, hl, Nat.add_comm] using hg
  refine ⟨fun i => ⟨fill (fun _ => 0) 1 xs i.val, Nat.lt_succ_of_le (h.2 i.val i.isLt)⟩, ?_⟩
  exact fun i j k hi hj => h.1 i.val j.val k.val hi hj k.isLt

theorem wordTail_fromTail {bad : ℕ → ℕ → ℕ → Prop} {n : ℕ} (xs : List ℕ) (hl : xs.length = n)
    (hg : GoodTail bad (fun _ => 0) 1 xs) : wordTail (fromTail xs hl hg).val = xs := by
  apply List.ext_getElem
  · simp [hl]
  · intro i hi hj
    unfold wordTail
    simp only [List.getElem_ofFn, fromTail, Fin.val_succ]
    rw [Nat.add_comm i 1, fill_get _ _ _ hj]

theorem avoiderCount_of_words {bad : ℕ → ℕ → ℕ → Prop} {n : ℕ} (words : List (List ℕ))
    (hn : words.Nodup)
    (hwords : ∀ xs, xs ∈ words ↔ xs.length = n ∧ GoodTail bad (fun _ => 0) 1 xs) :
    avoiderCount bad (n + 1) = words.length := by
  classical
  let into : Avoider bad (n + 1) → words.toFinset :=
    fun e => ⟨wordTail e.val, List.mem_toFinset.mpr
      ((hwords _).mpr ⟨wordTail_length e.val, goodTail_wordTail e⟩)⟩
  have inj : Function.Injective into := by
    intro a b he
    have htail : wordTail a.val = wordTail b.val := congrArg Subtype.val he
    apply Subtype.ext
    funext i
    apply Fin.ext
    rw [← fill_wordTail a.val i, ← fill_wordTail b.val i, htail]
  have surj : Function.Surjective into := by
    intro w
    obtain ⟨hl, hg⟩ := (hwords _).mp (List.mem_toFinset.mp w.property)
    exact ⟨fromTail w.val hl hg, Subtype.ext (wordTail_fromTail w.val hl hg)⟩
  unfold avoiderCount
  rw [Fintype.card_congr (Equiv.ofBijective into ⟨inj, surj⟩),
    Fintype.card_coe, List.toFinset_card_of_nodup hn]

theorem Encoding.count_initial {S : Type} {bad : ℕ → ℕ → ℕ → Prop}
    (t : Encoding S bad) (n : ℕ) (s : S) (hs : t.realizes (fun _ => 0) 1 s) :
    avoiderCount bad (n + 1) = walkCount t.branches n s := by
  rw [← walkWords_length]
  exact avoiderCount_of_words _ (t.walkWords_nodup _ _)
    (fun xs => t.mem_walkWords n (fun _ => 0) 1 s xs hs)

end Class110
