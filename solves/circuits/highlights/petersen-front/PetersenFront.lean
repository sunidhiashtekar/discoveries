import Mathlib.Data.Bool.Basic

namespace PetersenFront

theorem surjective_of_separates {I J A B : Type*} (side : (I → Bool) → A)
    (target : (I → Bool) → B) (route : J → I)
    (readout : (J → Bool) → A → B)
    (correct : ∀ x, readout (x ∘ route) (side x) = target x)
    (separates : ∀ i, ∃ x y, (∀ j, j ≠ i → x j = y j) ∧ side x = side y ∧ target x ≠ target y) :
    Function.Surjective route := by
  intro i
  by_contra omitted
  obtain ⟨x,y,agree,same,diff⟩ := separates i
  have projections : x ∘ route = y ∘ route := by
    funext j
    exact agree _ (fun h => omitted ⟨j,h⟩)
  apply diff
  rw [← correct x, ← correct y, projections, same]

abbrev Vertex := Fin 10
def edges : List (Vertex × Vertex) :=
  [(0,1),(1,2),(2,3),(3,4),(4,0),(0,5),(1,6),(2,7),(3,8),(4,9),(5,7),(7,9),(9,6),(6,8),(8,5)]
def target (x : Vertex → Bool) := edges.any fun (a,b) => x a && x b
def side (mode : Bool) (x : Vertex → Bool) := if mode then x 0 && x 1 else x 0 || x 1

/-- The singleton companion vertex below masks the omitted pin on the selected side signal. -/
def companion (mode : Bool) (i : Vertex) : Vertex :=
  if mode && i == 0 then 4 else if mode && i == 1 then 2 else
  ([1,0,1,2,0,0,1,2,3,4] : List Vertex).getD i.val 0
def low (mode : Bool) (i j : Vertex) := decide (j = companion mode i)
def high (mode : Bool) (i j : Vertex) := decide (j = i) || low mode i j

theorem witnesses : ∀ (mode : Bool) (i : Vertex),
    (∀ j, j ≠ i → low mode i j = high mode i j) ∧
    side mode (low mode i) = side mode (high mode i) ∧
    target (low mode i) ≠ target (high mode i) := by decide +kernel

theorem all_inputs_needed {J : Type*} (route : J → Vertex) (mode : Bool)
    (readout : (J → Bool) → Bool → Bool)
    (correct : ∀ x, readout (x ∘ route) (side mode x) = target x) :
    Function.Surjective route :=
  surjective_of_separates _ _ _ _ correct (fun i => ⟨_,_,witnesses mode i⟩)

end PetersenFront
#print axioms PetersenFront.witnesses
#print axioms PetersenFront.all_inputs_needed
