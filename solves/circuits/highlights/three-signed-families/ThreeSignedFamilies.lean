import Signed129023
import Signed129014
import Signed128529
namespace ThreeSignedFamilies
open PEqualNP.MetaComplexity
def entries := Signed129023.entries ++ Signed129014.entries ++ Signed128529.entries
def exact (e : Nat × Nat) :=
  let f := fun x : Fin 6 → Bool => e.1.testBit (tableIndex x)
  HasCircuitSize 6 f e.2 ∧ ∀ k, HasCircuitSize 6 f k → e.2 ≤ k

theorem profile : entries.length = 52 ∧ (entries.map Prod.fst).Nodup ∧
    (entries.filter (fun e => e.2 == 10)).length = 6 ∧
    (entries.filter (fun e => e.2 == 11)).length = 46 ∧ ∀ e ∈ entries, exact e := by
  refine ⟨rfl, by decide +kernel, rfl, rfl, ?_⟩
  intro e h
  simp only [entries,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact Signed129023.profile.2.2 e h
  · exact Signed129014.profile.2.2 e h
  · exact Signed128529.profile.2.2 e h
end ThreeSignedFamilies
#print axioms ThreeSignedFamilies.profile
