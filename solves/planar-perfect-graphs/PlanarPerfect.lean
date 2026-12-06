import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic

/-!
# Can a finite planar perfect graph be 5-connected?

Licheng Zhang's question (https://mathoverflow.net/q/475406) has a negative
answer as a consequence of Wen-Lian Hsu's decomposition theorem,
“Recognizing planar perfect graphs” (https://doi.org/10.1145/23005.31330).
This file checks the transitive-orientation argument used in the deduction.

Here is the deduction in full. A 5-connected plane graph has minimum degree
at least five. Every triangle is facial, since vertices on both sides would
be separated by its three vertices. Hence an edge has at most two common
neighbors. There is no K₄: in any planar drawing of a K₄ its four regions are
triangles, and any further vertex would lie behind one of them.

Hsu's decomposition cuts only at sets of at most four vertices. Consequently
a 5-connected perfect plane graph would already be a leaf. The three types
of leaves are given in section 6 and Figure 7 of Hsu's survey:
https://www.iis.sinica.edu.tw/file/entry/10391/FULLTEXT/zh/tr88016.pdf

* In a comparability graph, orient edges transitively. For a directed path
  x → y → z, each out-neighbor of y is also a neighbor of x, and each
  in-neighbor of y is also a neighbor of z. Thus the degree of y is at most
  four. With minimum degree five there is no such path. The vertices split
  into sources and sinks, so the graph is bipartite. Euler's bound for a
  simple bipartite planar graph gives 2|E| ≤ 4|V| − 8, contradicting
  2|E| ≥ 5|V|.
* For a line graph, the edges at either endpoint of a root edge form a
  clique. Since the line graph is K₄-free, each endpoint has at most two
  other incident edges. Every vertex of the line graph has degree at most four.
* In each of Hsu's graphs S₁, S₂ and S₃ the leftmost vertex has degree three.
  The additional members of the exceptional class subdivide designated edges
  of S₁ and preserve the degree of every original vertex.

The use of Hsu's theorem and the facts about plane embeddings above are
ordinary mathematical arguments. The two Lean theorems below have no axioms
specific to planar or perfect graphs.
-/

namespace PlanarPerfect

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- In a transitive orientation, the degree of the middle vertex of a directed
two-edge path is at most twice the maximum number of triangles per edge. -/
theorem middle_degree_le (R : V → V → Prop)
    (trans : ∀ {u v w}, R u v → R v w → R u w)
    (orient : ∀ u v, G.Adj u v ↔ R u v ∨ R v u)
    (k : ℕ) (bound : ∀ u v, G.Adj u v →
      (G.neighborFinset u ∩ G.neighborFinset v).card ≤ k)
    {x y z : V} (hxy : R x y) (hyz : R y z) : G.degree y ≤ 2 * k := by
  let a := G.neighborFinset y ∩ G.neighborFinset x
  let b := G.neighborFinset y ∩ G.neighborFinset z
  have ha : a.card ≤ k := bound y x ((orient y x).2 (Or.inr hxy))
  have hb : b.card ≤ k := bound y z ((orient y z).2 (Or.inl hyz))
  have cover : G.neighborFinset y ⊆ a ∪ b := by
    intro w hw
    have hyw := (G.mem_neighborFinset y w).1 hw
    rcases (orient y w).1 hyw with forward | backward
    · exact Finset.mem_union_left _ (Finset.mem_inter.2
        ⟨hw, (G.mem_neighborFinset x w).2 ((orient x w).2 (Or.inl (trans hxy forward)))⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.2
        ⟨hw, (G.mem_neighborFinset z w).2 ((orient z w).2 (Or.inr (trans backward hyz)))⟩)
  have hcard := (Finset.card_le_card cover).trans (Finset.card_union_le a b)
  rw [G.card_neighborFinset_eq_degree] at hcard
  omega

/-- A transitive orientation under these local degree bounds is bipartite.
The first color class is the set of vertices with an outgoing edge. -/
theorem bipartite_of_transitive_orientation (R : V → V → Prop)
    (trans : ∀ {u v w}, R u v → R v w → R u w)
    (orient : ∀ u v, G.Adj u v ↔ R u v ∨ R v u)
    (k : ℕ) (bound : ∀ u v, G.Adj u v →
      (G.neighborFinset u ∩ G.neighborFinset v).card ≤ k)
    (deg : ∀ v, 2 * k < G.degree v) : G.IsBipartite := by
  let s : Set V := {v | ∃ w, R v w}
  have ends {v w : V} (h : R v w) : v ∈ s ∧ w ∉ s := by
    refine ⟨⟨w, h⟩, ?_⟩
    rintro ⟨u, hu⟩
    exact (deg w).not_ge (middle_degree_le G R trans orient k bound h hu)
  refine SimpleGraph.isBipartite_iff_exists_isBipartiteWith.2
    ⟨s, sᶜ, disjoint_compl_right, ?_⟩
  intro v w hvw
  rcases (orient v w).1 hvw with h | h
  · exact Or.inl (ends h)
  · exact Or.inr (ends h).symm

end PlanarPerfect
