import OMAStatements.S_mo_330734

/-!
In a bipartite graph with degree at most two on one side, treat the vertices
of that side as edges of an auxiliary multigraph. Hall's theorem chooses a
head for each such edge with at most half the local incidences rounded up.
Color each incidence by whether it is the head. A monochromatic induced
subgraph then injects into the directed cut of its selected hubs or their
complement. The cut estimate gives strictly fewer than m edges.
-/
namespace OMA.R_mo_330734_R3
open Finset

variable {V E : Type*} [Fintype E] [DecidableEq V]
private def fibers (f : E → V) (v : V) : ℕ := (univ.filter fun e => f e = v).card
private def capacity (a b : E → V) (v : V) : ℕ := (fibers a v + fibers b v + 1) / 2

/-- Orient each edge towards a slot at one of its endpoints. Hall's condition follows
by counting the two incidences of every edge in the proposed subfamily. -/
private theorem choose_heads (a b : E → V) : ∃ h : E → V,
    (∀ e, h e = a e ∨ h e = b e) ∧ ∀ v, fibers h v ≤ capacity a b v := by
  classical
  let slots (s : Finset V) : Finset (Σ _ : V, ℕ) := s.sigma fun v => range (capacity a b v)
  let avail (e : E) := slots {a e,b e}
  have hall (s : Finset E) : s.card ≤ (s.biUnion avail).card := by
    let vs := s.image a ∪ s.image b
    have counts (f : E → V) (hf : ∀ e ∈ s, f e ∈ vs) : s.card ≤ ∑ v ∈ vs, fibers f v := by
      rw [Finset.card_eq_sum_card_fiberwise (f:=f) (t:=vs) hf]
      exact Finset.sum_le_sum (fun v _ => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ s)))
    have ha := counts a (fun e he => mem_union_left _ (mem_image_of_mem _ he))
    have hb := counts b (fun e he => mem_union_right _ (mem_image_of_mem _ he))
    have hc : (∑ v ∈ vs, fibers a v) + (∑ v ∈ vs, fibers b v) ≤ 2 * ∑ v ∈ vs, capacity a b v := by
      rw [← sum_add_distrib, mul_sum]
      exact sum_le_sum fun v _ => by dsimp [capacity]; omega
    have same : s.biUnion avail = slots vs := by
      ext ⟨v,k⟩
      simp [avail, slots, vs, mem_sigma, or_and_right, exists_or, and_or_left, eq_comm]
      grind
    rw [same]
    simp only [slots, card_sigma, card_range]
    omega
  obtain ⟨f,inj,allowed⟩ := (all_card_le_biUnion_card_iff_existsInjective' avail).mp hall
  refine ⟨fun e => (f e).1, ?_, ?_⟩
  · intro e
    have hh := (mem_sigma.mp (allowed e)).1
    simpa using hh
  · intro v
    let A := univ.filter fun e => (f e).1 = v
    have sub : A.image f ⊆ slots {v} := by
      intro t ht
      obtain ⟨e,he,rfl⟩ := mem_image.mp ht
      apply mem_sigma.mpr
      exact ⟨by simpa using (mem_filter.mp he).2, (mem_sigma.mp (allowed e)).2⟩
    have bound := card_le_card sub
    rw [card_image_of_injective A inj] at bound
    simpa [A,slots,card_sigma,fibers] using bound

private theorem cut_bound (a b h : E → V) (hh : ∀ e, h e = a e ∨ h e = b e)
    (cap : ∀ v, fibers h v ≤ capacity a b v) (s : Finset V) :
    2 * (univ.filter (fun e => h e ∈ s ∧ ¬ (a e ∈ s ∧ b e ∈ s))).card ≤ Fintype.card E + s.card := by
  classical
  have sc : (∑ v ∈ s, 2 * fibers h v) ≤ ∑ v ∈ s, (fibers a v + fibers b v + 1) := by
    apply sum_le_sum
    intro v _
    have hv := cap v
    dsimp [capacity] at hv
    omega
  rw [← mul_sum, sum_add_distrib, sum_add_distrib] at sc
  simp only [fibers, sum_card_fiberwise_eq_card_filter, sum_const, smul_eq_mul, mul_one] at sc
  have point (e : E) :
      2 * (if h e ∈ s ∧ ¬(a e ∈ s ∧ b e ∈ s) then (1 : ℕ) else 0) +
      ((if a e ∈ s then (1 : ℕ) else 0) + (if b e ∈ s then (1 : ℕ) else 0)) ≤
      1 + 2 * (if h e ∈ s then (1 : ℕ) else 0) := by
    rcases hh e with he | he <;> by_cases ha : a e ∈ s <;> by_cases hb : b e ∈ s <;> simp [he,ha,hb]
  have hs := sum_le_sum (s := (univ : Finset E)) (fun e _ => point e)
  simp only [sum_add_distrib, ← mul_sum, sum_boole, sum_const, smul_eq_mul, mul_one, card_univ] at hs
  norm_cast at hs
  omega

open OMA.S_mo_330734

variable {X : Type} [Fintype X] [DecidableEq X]

private def halfEdge {L : Finset X} (e : L) (v : ↥Lᶜ) : Sym2 X := s((e:X),(v:X))

private theorem half_inj {L : Finset X} {e f : L} {u v : ↥Lᶜ}
    (he : halfEdge e u = halfEdge f v) : e = f ∧ u = v := by
  rcases Sym2.eq_iff.mp he with hh | hh
  · exact ⟨Subtype.ext hh.1, Subtype.ext hh.2⟩
  · exact False.elim ((mem_compl.mp v.property) (hh.1 ▸ e.property))

/-- An independent set of subdividing vertices, each incident with at most two hubs.
Missing endpoints of a leaf are represented by none. -/
private def presented (G : SimpleGraph X) [DecidableRel G.Adj] (L : Finset X)
    (a b : L → Option ↥Lᶜ) : Prop :=
  (∀ e v, a e = some v → b e ≠ some v) ∧
  ∀ z, z ∈ G.edgeFinset ↔ ∃ (e : L) (v : ↥Lᶜ),
    (a e = some v ∨ b e = some v) ∧ z = halfEdge e v

private theorem color_presentation {m : ℕ} (size : Fintype.card X = 2*m-1) (hm : 1 ≤ m)
    (G : SimpleGraph X) [DecidableRel G.Adj] (L : Finset X) (a b : L → Option ↥Lᶜ)
    (shape : presented G L a b) :
    ∃ c : Sym2 X → Bool, ∀ S : Finset X, m ≤ (inducedEdges G S).card →
      ∃ z ∈ inducedEdges G S, ∃ w ∈ inducedEdges G S, c z ≠ c w := by
  classical
  obtain ⟨h,heads,cap⟩ := choose_heads a b
  let c (z : Sym2 X) := decide (∃ (e : L) (v : ↥Lᶜ), z = halfEdge e v ∧ h e = some v)
  have color (e : L) (v : ↥Lᶜ) : c (halfEdge e v) = decide (h e = some v) := by
    simp only [c, decide_eq_decide]
    constructor
    · rintro ⟨f,u,eq,hu⟩
      obtain ⟨rfl,rfl⟩ := half_inj eq
      exact hu
    · intro hv; exact ⟨e,v,rfl,hv⟩
  refine ⟨c,fun S hcard => ?_⟩
  let U : Finset (Option ↥Lᶜ) := ((univ : Finset ↥Lᶜ).filter (fun v : ↥Lᶜ => (v:X) ∈ S)).image some
  have us (v : ↥Lᶜ) : some v ∈ U ↔ (v:X) ∈ S := by simp [U]
  have un : none ∉ U := by simp [U]
  let I := inducedEdges G S
  have incidence_mem (e : L) (v : ↥Lᶜ) (he : (e:X) ∈ S) (hv : some v ∈ U)
      (adj : a e = some v ∨ b e = some v) : halfEdge e v ∈ I := by
    apply mem_filter.mpr
    refine ⟨(shape.2 _).mpr ⟨e,v,adj,rfl⟩,?_⟩
    intro x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact he
    · exact (us v).mp hv
  have unpack {z : Sym2 X} (hz : z ∈ I) :
      ∃ (e : L) (v : ↥Lᶜ), (e:X) ∈ S ∧ some v ∈ U ∧
        (a e = some v ∨ b e = some v) ∧ z = halfEdge e v := by
    obtain ⟨hg,hs⟩ := mem_filter.mp hz
    obtain ⟨e,v,adj,rfl⟩ := (shape.2 _).mp hg
    exact ⟨e,v,hs _ (Sym2.mem_mk_left _ _), (us v).mpr (hs _ (Sym2.mem_mk_right _ _)),adj,rfl⟩
  by_cases pair : ∃ e : L, (e:X) ∈ S ∧ a e ∈ U ∧ b e ∈ U
  · obtain ⟨e,he,ha,hb⟩ := pair
    cases ea : a e with
    | none => exact (un (ea ▸ ha)).elim
    | some v =>
      cases eb : b e with
      | none => exact (un (eb ▸ hb)).elim
      | some w =>
        have vw : v ≠ w := by rintro rfl; exact shape.1 e v ea eb
        refine ⟨_,incidence_mem e v he (ea ▸ ha) (Or.inl ea),_,incidence_mem e w he (eb ▸ hb) (Or.inr eb),?_⟩
        rw [color,color]
        rcases heads e with h | h <;> simp [h,ea,eb,vw,vw.symm]
  have sparse (e : L) (he : (e:X) ∈ S) : ¬(a e ∈ U ∧ b e ∈ U) :=
    fun hab => pair ⟨e,he,hab⟩
  change m ≤ I.card at hcard
  have hI : I.Nonempty := card_pos.mp (by omega)
  obtain ⟨z,hz⟩ := hI
  by_contra bad
  push Not at bad
  have mono (w : Sym2 X) (hw : w ∈ I) : c w = c z := bad w hw z hz
  obtain ⟨e0,v0,_,hv0,_,_⟩ := unpack hz
  have usd : U.card ≤ Lᶜ.card := by
    simpa [U,card_image_of_injective _ (Option.some_injective _)] using
      (card_le_card (filter_subset (fun v : ↥Lᶜ => (v:X) ∈ S) univ))
  have ucs : Uᶜ.card ≤ Lᶜ.card := by
    have hp := card_pos.mpr (show U.Nonempty from ⟨some v0,hv0⟩)
    rw [card_compl, Fintype.card_option, Fintype.card_coe]
    omega
  -- Convert each monochromatic edge to its unique subdividing vertex.
  let mid (w : Sym2 X) : L := if hw : w ∈ I then (unpack hw).choose else e0
  have info (w : Sym2 X) (hw : w ∈ I) :
      ∃ v : ↥Lᶜ, ((mid w:X) ∈ S) ∧ some v ∈ U ∧
        (a (mid w) = some v ∨ b (mid w) = some v) ∧ w = halfEdge (mid w) v := by
    simpa [mid,hw] using (unpack hw).choose_spec
  have uniq (e : L) (he : (e:X) ∈ S) (v w : ↥Lᶜ) (hv : some v ∈ U) (hw : some w ∈ U)
      (av : a e = some v ∨ b e = some v) (aw : a e = some w ∨ b e = some w) : v = w := by
    rcases av with av | av <;> rcases aw with aw | aw
    · exact Option.some.inj (av.symm.trans aw)
    · exact (sparse e he ⟨av ▸ hv, aw ▸ hw⟩).elim
    · exact (sparse e he ⟨aw ▸ hw, av ▸ hv⟩).elim
    · exact Option.some.inj (av.symm.trans aw)
  have inj : Set.InjOn mid (↑I : Set (Sym2 X)) := by
    intro i hi j hj eq
    obtain ⟨v,he,hv,av,iv⟩ := info i hi
    obtain ⟨w,_,hw,aw,jw⟩ := info j hj
    rw [← eq] at aw jw
    rw [iv,jw,uniq _ he v w hv hw av aw]
  let T := if c z then U else Uᶜ
  have boundT : T.card ≤ Lᶜ.card := by cases val : c z <;> simp [T,val,ucs,usd]
  have map_in (w : Sym2 X) (hw : w ∈ I) :
      h (mid w) ∈ T ∧ ¬(a (mid w) ∈ T ∧ b (mid w) ∈ T) := by
    obtain ⟨v,he,hv,av,wv⟩ := info w hw
    have cc := mono w hw
    rw [wv,color] at cc
    cases val : c z with
    | true =>
      have eq : h (mid w) = some v := by simpa [val] using cc
      simpa [T,val] using And.intro (eq ▸ hv : h (mid w) ∈ U) (sparse _ he)
    | false =>
      have diff : h (mid w) ≠ some v := by simpa [val] using cc
      have outside : h (mid w) ∉ U := by
        intro inside
        cases eq : h (mid w) with
        | none => exact un (eq ▸ inside)
        | some u =>
          have ends := heads (mid w)
          rw [eq] at ends
          have vu := uniq _ he v u hv (eq ▸ inside) av (ends.imp Eq.symm Eq.symm)
          exact diff (vu ▸ eq)
      simp only [T,val,Bool.false_eq_true,if_false,mem_compl,not_and,not_not]
      exact ⟨outside,fun ha => av.elim (fun aeq => (ha (aeq ▸ hv)).elim) (fun beq => beq ▸ hv)⟩
  have key : I.card ≤ (univ.filter (fun e => h e ∈ T ∧ ¬(a e ∈ T ∧ b e ∈ T))).card := card_le_card_of_injOn mid (fun w hw => mem_filter.mpr ⟨mem_univ _,map_in w hw⟩) inj
  have cut := cut_bound a b h heads cap T
  have sizes := card_add_card_compl L
  simp only [Fintype.card_coe] at cut
  change m ≤ I.card at hcard
  omega

private theorem two_options {Y : Type} [DecidableEq Y] (s : Finset Y) (hs : s.card ≤ 2) :
    ∃ a b : Option Y, (∀ v, a = some v → b ≠ some v) ∧
      ∀ v, v ∈ s ↔ a = some v ∨ b = some v := by
  by_cases hz : s.card = 0
  · obtain rfl := card_eq_zero.mp hz
    exact ⟨none,none,by simp,by simp⟩
  by_cases ho : s.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp ho
    exact ⟨some x,none,by simp,by simp [eq_comm]⟩
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp (show s.card = 2 by omega)
  exact ⟨some x,some y,by grind,by simp [eq_comm]⟩

private def crosses (G : SimpleGraph X) (L : Finset X) : Prop :=
  ∀ x y, G.Adj x y → (x ∈ L ↔ y ∉ L)

private theorem present_of_low (G : SimpleGraph X) [DecidableRel G.Adj] (L : Finset X)
    (cross : crosses G L) (low : ∀ x ∈ L, G.degree x ≤ 2) :
    ∃ a b : L → Option ↥Lᶜ, presented G L a b := by
  classical
  let N (e : L) := univ.filter (fun v : ↥Lᶜ => G.Adj (e:X) (v:X))
  have nc (e : L) : (N e).card ≤ 2 := by
    have hi : (N e).card ≤ (G.neighborFinset (e:X)).card :=
      card_le_card_of_injOn Subtype.val (fun v hv => (G.mem_neighborFinset _ _).mpr (mem_filter.mp hv).2)
        Subtype.val_injective.injOn
    exact hi.trans (low _ e.property)
  choose a b diff mem using fun e : L => two_options (N e) (nc e)
  refine ⟨a,b,diff,fun z => ⟨?_,?_⟩⟩
  · induction z using Sym2.inductionOn with | hf x y =>
      intro hz
      have adj : G.Adj x y := G.mem_edgeFinset.mp hz
      by_cases hx : x ∈ L
      · let e : L := ⟨x,hx⟩
        let v : ↥Lᶜ := ⟨y,mem_compl.mpr ((cross x y adj).mp hx)⟩
        exact ⟨e,v,(mem e v).mp (mem_filter.mpr ⟨mem_univ _,adj⟩),rfl⟩
      · let e : L := ⟨y,(cross y x adj.symm).mpr hx⟩
        let v : ↥Lᶜ := ⟨x,mem_compl.mpr hx⟩
        exact ⟨e,v,(mem e v).mp (mem_filter.mpr ⟨mem_univ _,adj.symm⟩),Sym2.eq_swap⟩
  · rintro ⟨e,v,av,rfl⟩
    exact G.mem_edgeFinset.mpr ((mem_filter.mp ((mem e v).mpr av)).2)

private def good {m : ℕ} (G : SimpleGraph (Fin (2*m-1))) [DecidableRel G.Adj] : Prop :=
  ∃ c : Sym2 (Fin (2*m-1)) → Bool, ∀ S : Finset (Fin (2*m-1)),
    m ≤ (inducedEdges G S).card →
      ∃ z ∈ inducedEdges G S, ∃ w ∈ inducedEdges G S, c z ≠ c w

/-- Bipartite graphs in which every choice of a side contains a vertex of degree at least three. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → ∀ (G : SimpleGraph (Fin (2*m-1))) [DecidableRel G.Adj],
  (∃ L, crosses G L) → (∀ L, crosses G L → ∃ x ∈ L, 3 ≤ G.degree x) → good G

/-- Graphs that have no bipartition. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → ∀ (G : SimpleGraph (Fin (2*m-1))) [DecidableRel G.Adj],
  (¬ ∃ L, crosses G L) → good G

theorem main : H1 → H2 → type_of% @OMA.S_mo_330734.main := by
  intro h1 h2 m hm G inst
  classical
  by_cases bip : ∃ L, crosses G L
  · by_cases hard : ∀ L, crosses G L → ∃ x ∈ L, 3 ≤ G.degree x
    · exact h1 m hm G bip hard
    push Not at hard
    obtain ⟨L,cross,low⟩ := hard
    obtain ⟨a,b,pres⟩ := present_of_low G L cross (fun x hx => by have := low x hx; omega)
    exact color_presentation (by simp) hm G L a b pres
  · exact h2 m hm G bip

end OMA.R_mo_330734_R3
