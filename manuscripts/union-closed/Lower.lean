import OMAStatements.S_mo_233319
import Mathlib

namespace UnionClosedLower
open Finset OMA.S_mo_233319

/-- The original poser’s powerset lower bound, restricted to its large members. -/
theorem lower_bound (c k d s : ℕ) (gap : 2^d < c) (good : Works c k s) :
    (∑ i ∈ range (d+1), (k+d).choose i) < s := by
  classical
  let U := range (k+d)
  let L := (range (d+1)).biUnion (fun i => U.powersetCard i)
  let F := L.image (fun A => U \ A)
  have memL (A : Finset ℕ) : A ∈ L ↔ A ⊆ U ∧ A.card ≤ d := by
    simp only [L,mem_biUnion,mem_range,mem_powersetCard]
    constructor
    · rintro ⟨i,hi,sub,rfl⟩
      exact ⟨sub,by omega⟩
    · rintro ⟨sub,sz⟩
      exact ⟨A.card,by omega,sub,rfl⟩
  have lc : L.card = ∑ i ∈ range (d+1), (k+d).choose i := by
    dsimp only [L]
    rw [card_biUnion]
    · simp [U]
    · intro i _ j _ hne
      apply Finset.disjoint_left.mpr
      intro A hi hj
      exact hne ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)
  have inj : Set.InjOn (fun A : Finset ℕ => U \ A) (↑L : Set (Finset ℕ)) := by
    intro A hA B hB eq
    have h := congrArg (fun X => U \ X) eq
    simpa only [Finset.sdiff_sdiff_eq_self ((memL A).mp hA).1,Finset.sdiff_sdiff_eq_self ((memL B).mp hB).1] using h
  have large (A : Finset ℕ) (hA : A ∈ F) : k ≤ A.card := by
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    obtain ⟨sub,sz⟩ := (memL _).mp hB
    rw [card_sdiff_of_subset sub]
    simp only [U,card_range]
    omega
  have cl : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F := by
    rintro _ ha _ hb
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
    obtain ⟨B,_,rfl⟩ := mem_image.mp hb
    obtain ⟨sub,sz⟩ := (memL _).mp hA
    exact mem_image.mpr ⟨A ∩ B,(memL _).mpr ⟨inter_subset_left.trans sub,(card_le_card inter_subset_left).trans sz⟩,sdiff_inter_distrib_right _ _ _⟩
  by_contra! bad
  have many : s ≤ (F.filter fun A => k ≤ A.card).card := by
    rwa [filter_true_of_mem large,show F.card = L.card from card_image_of_injOn inj,lc]
  obtain ⟨T,hT,sz,S,big,shared⟩ := good F cl many
  obtain ⟨A,hA⟩ := card_pos.mp (by have := Nat.two_pow_pos d; omega : 0 < T.card)
  have contained (B : Finset ℕ) (hb : B ∈ T) : B ⊆ U := by
    obtain ⟨C,_,rfl⟩ := mem_image.mp (hT hb)
    exact sdiff_subset
  have su := (shared A hA).trans (contained A hA)
  have code : Set.InjOn (fun B : Finset ℕ => B \ S) (↑T : Set (Finset ℕ)) := by
    intro B hb C hc eq
    have h := congrArg (fun X => X ∪ S) eq
    simpa only [sdiff_union_of_subset (shared B hb),sdiff_union_of_subset (shared C hc)] using h
  have into : T.image (fun B => B \ S) ⊆ (U \ S).powerset := by
    intro X hx
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hx
    exact mem_powerset.mpr (fun x h => mem_sdiff.mpr ⟨contained B hB (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩)
  have count := card_le_card into
  rw [card_image_of_injOn code,sz,card_powerset,card_sdiff_of_subset su] at count
  have expo : U.card-S.card ≤ d := by simp only [U,card_range]; omega
  exact (Nat.not_le_of_lt gap) (count.trans (Nat.pow_le_pow_right (by decide) expo))

end UnionClosedLower
