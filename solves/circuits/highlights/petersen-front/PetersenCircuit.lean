import PositiveReplay
import PetersenFront

namespace PetersenCircuit
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PetersenFront PositiveReplay
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

def circuit : Circuit := ⟨[⟨.or, [1,4]⟩, ⟨.or, [11,5]⟩, ⟨.and, [0,12]⟩, ⟨.or, [2,6]⟩, ⟨.and, [1,14]⟩, ⟨.or, [2,4]⟩, ⟨.or, [16,8]⟩, ⟨.and, [3,17]⟩, ⟨.or, [2,5]⟩, ⟨.or, [19,9]⟩, ⟨.and, [7,20]⟩, ⟨.or, [6,5]⟩, ⟨.and, [8,22]⟩, ⟨.or, [4,6]⟩, ⟨.and, [9,24]⟩, ⟨.or, [13,15]⟩, ⟨.or, [26,18]⟩, ⟨.or, [27,21]⟩, ⟨.or, [28,23]⟩, ⟨.or, [29,25]⟩], 30⟩

theorem fan : FanInTwo circuit := by simp [FanInTwo, circuit]
theorem size : circuit.size = 20 := by decide +kernel

def shape : Expr := (.disj (.disj (.disj (.disj (.disj (.conj (.pin 0) (.disj (.disj (.pin 1) (.pin 4)) (.pin 5))) (.conj (.pin 1) (.disj (.pin 2) (.pin 6)))) (.conj (.pin 3) (.disj (.disj (.pin 2) (.pin 4)) (.pin 8)))) (.conj (.pin 7) (.disj (.disj (.pin 2) (.pin 5)) (.pin 9)))) (.conj (.pin 8) (.disj (.pin 6) (.pin 5)))) (.conj (.pin 9) (.disj (.pin 4) (.pin 6))))

theorem symbolic : (circuit.gates.foldl advance (stock 11)).getD circuit.output .bot = shape := by decide +kernel

theorem correct (mode : Bool) (x : Vertex → Bool) :
    circuit.eval (List.ofFn x ++ [side mode x]) = PetersenFront.target x := by
  let xs := List.ofFn x ++ [side mode x]
  have n : xs.length = 11 := by simp [xs]
  have init := inputs xs
  rw [n] at init
  have h := simulate xs circuit.gates (stock 11) (by decide +kernel)
  rw [init] at h
  have out := map_get xs (circuit.gates.foldl advance (stock 11)) circuit.output
  rw [h,symbolic] at out
  change (circuit.gates.foldl evalGate xs).getD circuit.output false = _
  rw [out]
  change ((((((x 0 && ((x 1 || x 4) || x 5)) || (x 1 && (x 2 || x 6))) || (x 3 && ((x 2 || x 4) || x 8))) || (x 7 && ((x 2 || x 5) || x 9))) || (x 8 && (x 6 || x 5))) || (x 9 && (x 4 || x 6))) = _
  simp only [target, edges, List.any_cons, List.any_nil, Bool.or_false]
  simp only [Bool.and_or_distrib_left, Bool.and_or_distrib_right, Bool.or_assoc, Bool.and_comm, Bool.or_left_comm, Bool.or_comm]

theorem necessary (mode : Bool) (route : Vertex → Vertex) (c : Circuit)
    (h : ∀ x, c.eval (List.ofFn (x ∘ route) ++ [side mode x]) = PetersenFront.target x) :
    Function.Bijective route := by
  have s := all_inputs_needed route mode (fun pins extra => c.eval (List.ofFn pins ++ [extra])) h
  exact ⟨Finite.injective_iff_surjective.mpr s, s⟩
end PetersenCircuit
#print axioms PetersenCircuit.correct
#print axioms PetersenCircuit.necessary
