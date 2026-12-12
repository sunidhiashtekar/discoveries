import OMAReductions.R_oeis_a229130_R2
import Mathlib

namespace SunPath

/-- The forbidden shift map takes the same value at 0 and −1, so a shift
outside its image exists over every prime, including 2. -/
theorem good_shift (p : ℕ) (hp : p.Prime) :
    ∃ s : ℕ, ∀ x : ℕ, ¬p ∣ x^2+x+s := by
  let : Fact p.Prime := ⟨hp⟩
  let f (x : ZMod p) := -(x^2+x)
  have collision : f 0=f (-1) := by simp [f]
  have missing : ¬Function.Surjective f := by
    intro all
    have same := (Finite.injective_iff_surjective.mpr all) collision
    simp at same
  unfold Function.Surjective at missing
  push Not at missing
  obtain ⟨s,hs⟩ := missing
  refine ⟨s.val,fun x bad => hs (x : ZMod p) ?_⟩
  have hb := (ZMod.natCast_eq_zero_iff _ _).mpr bad
  push_cast at hb
  rw [ZMod.natCast_zmod_val] at hb
  dsimp [f]
  linear_combination -hb

theorem good_translation (M : ℕ) (hm : 0<M) :
    ∃ s : ℕ, s.Coprime M ∧ ∀ x : ℕ, (x^2+x+s).Coprime M := by
  classical
  let a (p : ℕ) := if hp : p.Prime then (good_shift p hp).choose else 0
  have local_good {p : ℕ} (hp : p.Prime) (x : ℕ) : ¬p ∣ x^2+x+a p := by
    simpa [a,hp] using (good_shift p hp).choose_spec x
  have prime {p : ℕ} (h : p ∈ M.primeFactors) := (Nat.mem_primeFactors.mp h).1
  let pair : Set.Pairwise (↑M.primeFactors : Set ℕ) (fun p q => Nat.Coprime p q) :=
    fun p hp q hq ne => (Nat.coprime_primes (prime hp) (prime hq)).mpr ne
  obtain ⟨s,hs⟩ := Nat.chineseRemainderOfFinset a id M.primeFactors
    (fun _ h => (prime h).ne_zero) pair
  have result (x : ℕ) : (x^2+x+s).Coprime M := by
    by_contra bad
    obtain ⟨p,hp,divides,dM⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have member := (Nat.mem_primeFactors_of_ne_zero hm.ne').mpr ⟨hp,dM⟩
    have cong : x^2+x+s ≡ x^2+x+a p [MOD p] := (hs p member).add_left _
    exact local_good hp x ((cong.dvd_iff (dvd_refl p)).mp divides)
  exact ⟨s,by simpa using result 0,result⟩

end SunPath

namespace SunPath

/-- Equal-sized consecutive residue classes admit a perfect matching when
the minimum row degree covers the maximum number of missing column entries. -/
theorem matching_of_degree {q d : ℕ} (row : Fin q → Finset (Fin q))
    (hrow : ∀ x, d ≤ (row x).card)
    (hcol : ∀ y, (Finset.univ.filter (fun x => y ∉ row x)).card ≤ d) :
    ∃ e : Equiv.Perm (Fin q), ∀ x, e x ∈ row x := by
  classical
  have hall (s : Finset (Fin q)) : s.card ≤ (s.biUnion row).card := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    by_cases h : s.card ≤ d
    · exact h.trans ((hrow x).trans (Finset.card_le_card (Finset.subset_biUnion_of_mem row hx)))
    · have all : s.biUnion row = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro y
        by_contra hy
        have sub : s ⊆ Finset.univ.filter (fun a => y ∉ row a) := by
          intro a ha
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ya =>
            hy (Finset.mem_biUnion.mpr ⟨a, ha, ya⟩)⟩
        exact h ((Finset.card_le_card sub).trans (hcol y))
      rw [all]
      exact Finset.card_le_card (Finset.subset_univ _)
  obtain ⟨f, inj, good⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' row).mp hall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), good⟩

end SunPath

namespace SunPath

open Finset

/-- Quotients distinguish the elements of a single simultaneous residue class. -/
theorem crt_fiber_bound {n M p r : ℕ} (hcop : M.Coprime p)
    (S : Finset ℕ) (bounded : ∀ x ∈ S, x ≤ n)
    (residue : ∀ x ∈ S, x ≡ r [MOD M]) (z : ZMod p) :
    (S.filter (fun (x : ℕ) => (x : ZMod p) = z)).card ≤ n/(M*p)+1 := by
  let F := S.filter (fun (x : ℕ) => (x : ZMod p) = z)
  suffices F.card ≤ (range (n/(M*p)+1)).card by simpa using this
  apply card_le_card_of_injOn (fun x => x/(M*p))
  · intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (bounded x (mem_filter.mp hx).1)))
  · intro x hx y hy eq
    obtain ⟨xs,xz⟩ := mem_filter.mp hx
    obtain ⟨ys,yz⟩ := mem_filter.mp hy
    have cong := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨(residue x xs).trans (residue y ys).symm,
        (ZMod.natCast_eq_natCast_iff x y p).mp (xz.trans yz.symm)⟩
    change x%(M*p) = y%(M*p) at cong
    change x/(M*p) = y/(M*p) at eq
    calc
      x = x%(M*p)+(M*p)*(x/(M*p)) := (Nat.mod_add_div ..).symm
      _ = y%(M*p)+(M*p)*(y/(M*p)) := by rw [cong,eq]
      _ = y := Nat.mod_add_div ..

theorem outgoing_prime_bound {n M p r : ℕ} (hcop : M.Coprime p)
    (S : Finset ℕ) (bounded : ∀ x ∈ S, x ≤ n)
    (residue : ∀ x ∈ S, x ≡ r [MOD M]) (a : ℕ) :
    (S.filter (fun x => p ∣ a^2+x)).card ≤ n/(M*p)+1 := by
  apply (card_le_card ?_).trans
    (crt_fiber_bound hcop S bounded residue (-(a : ZMod p)^2))
  intro x hx
  obtain ⟨xs, bad⟩ := mem_filter.mp hx
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr bad
  push_cast at hz
  exact mem_filter.mpr ⟨xs,by linear_combination hz⟩

theorem incoming_prime_bound {n M p r : ℕ} (hp : p.Prime) (hcop : M.Coprime p)
    (S : Finset ℕ) (bounded : ∀ x ∈ S, x ≤ n)
    (residue : ∀ x ∈ S, x ≡ r [MOD M]) (a : ℕ) :
    (S.filter (fun x => p ∣ x^2+a)).card ≤ 2*(n/(M*p)+1) := by
  let : Fact p.Prime := ⟨hp⟩
  let bad := S.filter (fun x => p ∣ x^2+a)
  change bad.card ≤ _
  rcases bad.eq_empty_or_nonempty with h | ⟨b,hb⟩
  · simp [h]
  have zero_of_mem {x : ℕ} (hx : x ∈ bad) : (x : ZMod p)^2 + a = 0 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr (mem_filter.mp hx).2
    push_cast at hz
    exact hz
  let F (z : ZMod p) := S.filter (fun (x : ℕ) => (x : ZMod p) = z)
  have sub : bad ⊆ F b ∪ F (- (b : ZMod p)) := by
    intro x hx
    have prod : ((x : ZMod p)-b)*(x+b)=0 := by
      linear_combination zero_of_mem hx - zero_of_mem hb
    rcases mul_eq_zero.mp prod with same | opp
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hx).1,sub_eq_zero.mp same⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hx).1,eq_neg_of_add_eq_zero_left opp⟩)
  have left := crt_fiber_bound hcop S bounded residue (b : ZMod p)
  have right := crt_fiber_bound hcop S bounded residue (-(b : ZMod p))
  have total := (card_le_card sub).trans (card_union_le ..)
  change (F b).card ≤ _ at left
  change (F (- (b : ZMod p))).card ≤ _ at right
  omega

end SunPath

namespace SunPath

def edge (n x y : ℕ) := (x^2+y).Coprime (n-1) ∧ (x^2+y).Coprime (n+1)

theorem closing_edge (n : ℕ) (hn : 0<n) : edge n n 0 := by
  have hm : n.Coprime (n-1) := by
    cases n with
    | zero => omega
    | succ n => simp
  have hp : n.Coprime (n+1) := by simp
  simpa [edge] using And.intro (hm.pow_left 2) (hp.pow_left 2)

theorem of_chain {n : ℕ} (hn : 0<n) (l : List (Fin (n+1))) (len : l.length=n+1)
    (all : ∀ x, x ∈ l) (start : l[0]'(by omega)=0)
    (stop : l[n]'(by omega)=Fin.last n)
    (good : l.IsChain (fun x y => edge n x.val y.val)) :
    ∃ f : Equiv.Perm (Fin (n+1)), f 0=0 ∧ f (Fin.last n)=Fin.last n ∧
      ∀ i, edge n (f i).val (f (i+1)).val := by
  let f (i : Fin (n+1)) := l[i.val]'(by have := i.isLt; omega)
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨i,hi,hy⟩ := List.mem_iff_getElem.mp (all y)
    exact ⟨⟨i,by omega⟩,hy⟩
  let e := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp surj)
  refine ⟨e,start,stop,fun i => ?_⟩
  by_cases last : i.val=n
  · have val : i = Fin.last n := Fin.ext last
    subst i
    have wrap : Fin.last n + 1 = 0 := by simp
    rw [wrap]
    rw [show e (Fin.last n) = Fin.last n from stop, show e 0 = 0 from start]
    exact closing_edge n hn
  · have neq : i.val+1 < n+1 := by have := i.isLt; omega
    have eq : (i+1).val = i.val+1 := Fin.val_add_one_of_lt' neq
    change edge n (l[i.val]'_).val (l[(i+1).val]'_).val
    simpa only [eq] using (List.isChain_iff_getElem.mp good i.val (by omega))

end SunPath

namespace SunPath

open Finset

local instance decEdgeEdgeBudget (n x y : ℕ) : Decidable (edge n x y) :=
  inferInstanceAs (Decidable ((x^2+y).Coprime (n-1) ∧ (x^2+y).Coprime (n+1)))

/-- Any failed edge already certified modulo M has an omitted prime witness. -/
theorem missing_prime_of_bad_edge {n M x y : ℕ} (hn : 2 ≤ n)
    (localGood : (x^2+y).Coprime M) (bad : ¬ edge n x y) :
    ∃ p ∈ ((n-1)*(n+1)).primeFactors.filter (fun p => ¬p ∣ M), p ∣ x^2+y := by
  have hc : ¬ (x^2+y).Coprime ((n-1)*(n+1)) := by
    simpa [edge,Nat.coprime_mul_iff_right] using bad
  obtain ⟨p,hp,div,all⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have nonzero : (n-1)*(n+1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  refine ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,all,nonzero⟩,?_⟩,div⟩
  exact fun dm => Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,div,dm⟩ localGood

theorem bad_outgoing_bound {n M r : ℕ} (hn : 2 ≤ n)
    (S : Finset ℕ) (bounded : ∀ x ∈ S, x ≤ n)
    (residue : ∀ x ∈ S, x ≡ r [MOD M]) (a : ℕ)
    (localGood : ∀ x ∈ S, (a^2+x).Coprime M) :
    (S.filter (fun x => ¬ edge n a x)).card ≤
      ∑ p ∈ ((n-1)*(n+1)).primeFactors.filter (fun p => ¬p ∣ M), (n/(M*p)+1) := by
  classical
  let T := ((n-1)*(n+1)).primeFactors.filter (fun p => ¬p ∣ M)
  let B (p : ℕ) := S.filter (fun x => p ∣ a^2+x)
  have sub : S.filter (fun x => ¬ edge n a x) ⊆ T.biUnion B := by
    intro x hx
    obtain ⟨mem,bad⟩ := mem_filter.mp hx
    obtain ⟨p,hp,div⟩ := missing_prime_of_bad_edge hn (localGood x mem) bad
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem,div⟩⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  apply sum_le_sum
  intro p hp
  obtain ⟨mem,no⟩ := mem_filter.mp hp
  exact outgoing_prime_bound (((Nat.mem_primeFactors.mp mem).1.coprime_iff_not_dvd.mpr no).symm)
    S bounded residue a

theorem bad_incoming_bound {n M r : ℕ} (hn : 2 ≤ n)
    (S : Finset ℕ) (bounded : ∀ x ∈ S, x ≤ n)
    (residue : ∀ x ∈ S, x ≡ r [MOD M]) (a : ℕ)
    (localGood : ∀ x ∈ S, (x^2+a).Coprime M) :
    (S.filter (fun x => ¬ edge n x a)).card ≤
      2 * ∑ p ∈ ((n-1)*(n+1)).primeFactors.filter (fun p => ¬p ∣ M), (n/(M*p)+1) := by
  classical
  let T := ((n-1)*(n+1)).primeFactors.filter (fun p => ¬p ∣ M)
  let B (p : ℕ) := S.filter (fun x => p ∣ x^2+a)
  have sub : S.filter (fun x => ¬ edge n x a) ⊆ T.biUnion B := by
    intro x hx
    obtain ⟨mem,bad⟩ := mem_filter.mp hx
    obtain ⟨p,hp,div⟩ := missing_prime_of_bad_edge hn (localGood x mem) bad
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem,div⟩⟩
  rw [Finset.mul_sum]
  apply ((card_le_card sub).trans card_biUnion_le).trans
  apply sum_le_sum
  intro p hp
  obtain ⟨mem,no⟩ := mem_filter.mp hp
  have prime := (Nat.mem_primeFactors.mp mem).1
  exact incoming_prime_bound prime (prime.coprime_iff_not_dvd.mpr no).symm S bounded residue a

/-- Substituting representatives in the smaller path keeps all primes dividing M good. -/
theorem template_edge_modulus {m n M x y a b : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (same : m ≡ n [MOD M]) (div : M ∣ (n-1)*(n+1))
    (good : edge m a b) (hx : x ≡ a [MOD M]) (hy : y ≡ b [MOD M]) :
    (x^2+y).Coprime M := by
  have minus : m-1 ≡ n-1 [MOD M] :=
    Nat.ModEq.add_right_cancel' 1 (by simpa [Nat.sub_add_cancel hm,Nat.sub_add_cancel hn] using same)
  have mul := minus.mul (same.add_right 1)
  have prior := (mul.dvd_iff (dvd_refl M)).mpr div
  have health : (a^2+b).Coprime ((m-1)*(m+1)) := Nat.coprime_mul_iff_right.mpr good
  change Nat.gcd _ _ = 1
  rw [((hx.pow 2).add hy).gcd_eq]
  exact health.of_dvd_right prior

/-- Each link in the cyclic order of residue classes inherits the good shift. -/
theorem translated_edge_modulus {M s x y : ℕ} (good : ∀ a : ℕ, (a^2+a+s).Coprime M)
    (shift : y ≡ x+s [MOD M]) : (x^2+y).Coprime M := by
  change Nat.gcd _ _ = 1
  rw [(shift.add_left (x^2)).gcd_eq, ← Nat.add_assoc]
  exact good x

end SunPath

namespace SunPath

open Finset

def residueClass (n M r : ℕ) : Finset ℕ :=
  (range (n+1)).filter (fun x => x ≡ r [MOD M])

theorem residueClass_card {M : ℕ} (pos : 0<M) (n r : ℕ) :
    (residueClass n M r).card =
    (n+1)/M + if r%M < (n+1)%M then 1 else 0 := by
  rw [residueClass, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ pos]

/-- Extending by q full periods adds q available labels in every residue class. -/
theorem residueClass_card_extend {M m n : ℕ} (pos : 0<M) (le : m≤n)
    (same : m ≡ n [MOD M]) (r : ℕ) :
    (residueClass n M r).card = (residueClass m M r).card + (n-m)/M := by
  let q := (n-m)/M
  have div : M ∣ n-m := (Nat.modEq_iff_dvd' le).mp same
  have eq : n+1 = (m+1)+M*q := by
    dsimp [q]
    rw [Nat.mul_div_cancel' div]
    omega
  rw [residueClass_card pos,residueClass_card pos,eq,Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ pos]
  omega

/-- The template consumes at most four labels of any residue. -/
theorem template_class_bound {M m : ℕ} (pos : 0<M) (small : m < 4*M) (r : ℕ) :
    (residueClass m M r).card ≤ 4 := by
  have sub : residueClass m M r ⊆ (range (4*M)).filter (fun x => x ≡ r [MOD M]) := by
    intro x hx
    obtain ⟨inside,res⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp inside; omega),res⟩
  apply (card_le_card sub).trans
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ pos]
  simp [pos]

end SunPath

namespace SunPath

open Finset

local instance decEdgeTail (n x y : ℕ) : Decidable (edge n x y) :=
  inferInstanceAs (Decidable ((x^2+y).Coprime (n-1) ∧ (x^2+y).Coprime (n+1)))

def edgeBudget (n M : ℕ) :=
  ∑ p ∈ ((n-1)*(n+1)).primeFactors.filter (fun p => ¬p ∣ M), (n/(M*p)+1)

/-- Choose the next label backwards along the template, retaining 0 for the prefix. -/
theorem prepend_choice {n m M a b y : ℕ} (hn : 2≤n) (hm : 1≤ m) (le : m≤n)
    (pos : 0<M) (same : m ≡ n [MOD M]) (div : M ∣ (n-1)*(n+1))
    (room : 3*edgeBudget n M+6 < (n-m)/M)
    (ab : edge m a b) (yb : y ≡ b [MOD M]) (used : Finset ℕ)
    (few : (used.filter (fun x => x ≡ a [MOD M])).card ≤ 4) :
    ∃ x, x≤n ∧ x ≡ a [MOD M] ∧ x≠0 ∧ x ∉ used ∧ edge n x y := by
  classical
  let S := residueClass n M a
  have bound {x} (h : x ∈ S) : x≤n := by
    have k := mem_range.mp (mem_filter.mp h).1
    omega
  have res {x} (h : x ∈ S) : x ≡ a [MOD M] := (mem_filter.mp h).2
  let B := S.filter (fun x => ¬edge n x y)
  have bcard : B.card ≤ 2*edgeBudget n M :=
    bad_incoming_bound hn S (fun _ => bound) (fun _ => res) y
      (fun _ h => template_edge_modulus hm (by omega) same div ab (res h) yb)
  let U := used.filter (fun x => x ≡ a [MOD M])
  have total := residueClass_card_extend pos le same a
  have notAll : ¬ S ⊆ insert 0 (U ∪ B) := by
    intro sub
    have h := (card_le_card sub).trans (card_insert_le ..)
    have h' := card_union_le U B
    change U.card ≤ 4 at few
    change S.card = _ at total
    omega
  obtain ⟨x,hx,ok⟩ := not_subset.mp notAll
  have nz : x ≠ 0 := fun h => ok (mem_insert.mpr (Or.inl h))
  have fresh : x ∉ used := fun hu => ok (mem_insert_of_mem
    (mem_union_left _ (mem_filter.mpr ⟨hu,res hx⟩)))
  refine ⟨x,bound hx,res hx,nz,fresh,?_⟩
  by_contra bad
  exact ok (mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hx,bad⟩)))

end SunPath

namespace SunPath

open Finset

local instance decEdgeLayerMatching (n x y : ℕ) : Decidable (edge n x y) :=
  inferInstanceAs (Decidable ((x^2+y).Coprime (n-1) ∧ (x^2+y).Coprime (n+1)))

/-- Counting failures along any injective enumeration is bounded by the count on its class. -/
theorem indexed_filter_bound {q : ℕ} (f : Fin q → ℕ) (inj : Function.Injective f)
    (S : Finset ℕ) (inside : ∀ i, f i ∈ S) (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter (fun i => P (f i))).card ≤ (S.filter P).card := by
  apply card_le_card_of_injOn f _ inj.injOn
  exact fun i hi => mem_filter.mpr ⟨inside i,(mem_filter.mp hi).2⟩

theorem indexed_outgoing_bound {q n M r : ℕ} (hn : 2≤n)
    (f : Fin q → ℕ) (inj : Function.Injective f) (bounded : ∀ i, f i≤n)
    (res : ∀ i, f i ≡ r [MOD M]) (a : ℕ) (localGood : ∀ i, (a^2+f i).Coprime M) :
    (univ.filter (fun i => ¬edge n a (f i))).card ≤ edgeBudget n M := by
  let S := univ.image f
  apply (indexed_filter_bound f inj S (fun i => mem_image.mpr ⟨i,mem_univ _,rfl⟩) (fun x => ¬edge n a x)).trans
  apply bad_outgoing_bound (r:=r) hn
  · rintro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact bounded i
  · rintro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact res i
  · rintro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact localGood i

theorem indexed_incoming_bound {q n M r : ℕ} (hn : 2≤n)
    (f : Fin q → ℕ) (inj : Function.Injective f) (bounded : ∀ i, f i≤n)
    (res : ∀ i, f i ≡ r [MOD M]) (a : ℕ) (localGood : ∀ i, (f i^2+a).Coprime M) :
    (univ.filter (fun i => ¬edge n (f i) a)).card ≤ 2*edgeBudget n M := by
  let S := univ.image f
  apply (indexed_filter_bound f inj S (fun i => mem_image.mpr ⟨i,mem_univ _,rfl⟩) (fun x => ¬edge n x a)).trans
  apply bad_incoming_bound (r:=r) hn
  · rintro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact bounded i
  · rintro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact res i
  · rintro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact localGood i

/-- Match arbitrary enumerations of successive classes in the good translation. -/
theorem indexed_edge_matching {q n M r s : ℕ} (hn : 2≤n) (room : 3*edgeBudget n M ≤ q)
    (shift : ∀ a, (a^2+a+s).Coprime M)
    (f g : Fin q → ℕ) (fi : Function.Injective f) (gi : Function.Injective g)
    (fb : ∀ i, f i≤n) (gb : ∀ i, g i≤n)
    (fr : ∀ i, f i ≡ r [MOD M]) (gr : ∀ i, g i ≡ r+s [MOD M]) :
    ∃ e : Equiv.Perm (Fin q), ∀ i, edge n (f i) (g (e i)) := by
  classical
  let row (i : Fin q) := univ.filter (fun j => edge n (f i) (g j))
  have localGood (i j) : ((f i)^2+g j).Coprime M :=
    translated_edge_modulus shift ((gr j).trans ((fr i).add_right s).symm)
  have low (i) : 2*edgeBudget n M ≤ (row i).card := by
    have bad := indexed_outgoing_bound hn g gi gb gr (f i) (localGood i)
    have partition := card_filter_add_card_filter_not (s:=univ) (p:=fun j => edge n (f i) (g j))
    simp only [card_univ,Fintype.card_fin] at partition
    change (row i).card + _ = q at partition
    omega
  have high (j) : (univ.filter (fun i => j ∉ row i)).card ≤ 2*edgeBudget n M := by
    simpa [row] using indexed_incoming_bound hn f fi fb fr (g j) (fun i => localGood i j)
  obtain ⟨e,he⟩ := matching_of_degree row low high
  exact ⟨e,fun i => (mem_filter.mp (he i)).2⟩

end SunPath

namespace SunPath

def word (M : ℕ) (xs : List ℕ) := xs.map (· % M)

def occurrences (r : ℕ) (w : List ℕ) := w.countP (fun x => decide (x=r))

theorem card_in_class {M r : ℕ} {xs : List ℕ} (nd : xs.Nodup) :
    (xs.toFinset.filter (fun x => x ≡ r [MOD M])).card = occurrences (r%M) (word M xs) := by
  rw [nd.card_eq_countP,occurrences,word,List.countP_map]
  rfl

/-- The backward greedy construction assigns every template slot, with n fixed at
the last slot, 0 held in reserve, and all internal edges valid at the larger index. -/
theorem assign_tail {n m M : ℕ} (hn : 2≤n) (hm : 1≤ m) (le : m≤n)
    (pos : 0<M) (same : m ≡ n [MOD M]) (div : M ∣ (n-1)*(n+1))
    (room : 3*edgeBudget n M+6 < (n-m)/M)
    (a : ℕ) (rest : List ℕ) (stop : (a::rest).getLast? = some m)
    (chain : (a::rest).IsChain (edge m))
    (few : ∀ r, occurrences r (word M (a::rest)) ≤ 4) :
    ∃ y ys, word M (y::ys) = word M (a::rest) ∧ (y::ys).Nodup ∧
      (∀ x ∈ y::ys, x ≠ 0 ∧ x ≤ n) ∧ (y::ys).getLast? = some n ∧
      (y::ys).IsChain (edge n) := by
  induction rest generalizing a with
  | nil =>
    have e : a=m := by simpa using stop
    subst a
    refine ⟨n,[],?_,by simp,?_,by simp,by simp⟩
    · simpa [word] using (show n%M = m%M from same.symm)
    · simpa using And.intro (by omega : n ≠ 0) (Nat.le_refl n)
  | cons b bs ih =>
    have restFew (r) : occurrences r (word M (b::bs)) ≤ 4 := by
      have h := few r
      simp only [word,List.map_cons,occurrences,List.countP_cons] at h ⊢
      omega
    obtain ⟨y,ys,colors,nd,bounds,last,good⟩ := ih b (by simpa using stop)
      (List.isChain_cons_cons.mp chain).2 restFew
    have yb : y ≡ b [MOD M] := (List.cons.inj colors).1
    have count : ((y::ys).toFinset.filter (fun x => x ≡ a [MOD M])).card ≤ 4 := by
      rw [card_in_class nd,colors]
      exact restFew _
    obtain ⟨x,xn,xa,x0,fresh,xy⟩ := prepend_choice hn hm le pos same div room
      (List.isChain_cons_cons.mp chain).1 yb _ count
    refine ⟨x,y::ys,?_,List.nodup_cons.mpr ⟨fun h => fresh (List.mem_toFinset.mpr h),nd⟩,
      ?_,by simpa using last,List.isChain_cons_cons.mpr ⟨xy,good⟩⟩
    · exact congrArg₂ List.cons xa colors
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | h
      · exact ⟨x0,xn⟩
      · exact bounds z h

end SunPath

namespace SunPath

open Finset

theorem word_counts_of_permutation {m M : ℕ} (w : List ℕ) (nd : w.Nodup)
    (full : w.toFinset = range (m+1)) (r : ℕ) :
    occurrences (r%M) (word M w) = (residueClass m M r).card := by
  rw [← card_in_class nd,full]
  rfl

theorem small_template_counts {m M : ℕ} (pos : 0<M) (small : m<4*M)
    (w : List ℕ) (nd : w.Nodup) (full : w.toFinset = range (m+1)) (r : ℕ) :
    occurrences r (word M w) ≤ 4 := by
  by_cases bound : r<M
  · simpa [Nat.mod_eq_of_lt bound] using
      (word_counts_of_permutation w nd full r).le.trans (template_class_bound pos small r)
  · have zero : ∀ z ∈ word M w, ¬(decide (z=r) = true) := by
      intro z hz eq
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      exact bound ((of_decide_eq_true eq) ▸ Nat.mod_lt x pos)
    have eq : occurrences r (word M w) = 0 := List.countP_eq_zero.mpr zero
    omega

/-- After realizing the tail, each class has exactly q unassigned labels. -/
theorem remaining_class_card {m n M : ℕ} (pos : 0<M) (le : m≤n)
    (same : m ≡ n [MOD M]) (old tail : List ℕ) (orig : old.Nodup)
    (full : old.toFinset = range (m+1)) (nd : tail.Nodup)
    (bounded : ∀ x ∈ tail, x≤n) (colors : word M tail = word M old) (r : ℕ) :
    (residueClass n M r \ tail.toFinset).card = (n-m)/M := by
  let U := tail.toFinset.filter (fun x => x ≡ r [MOD M])
  have used : U.card = (residueClass m M r).card := by
    rw [show U.card = occurrences (r%M) (word M tail) from card_in_class nd,
      colors,word_counts_of_permutation old orig full]
  have sub : U ⊆ residueClass n M r := by
    intro x hx
    obtain ⟨hm,hr⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bounded x (List.mem_toFinset.mp hm))),hr⟩
  have eq : residueClass n M r \ tail.toFinset = residueClass n M r \ U := by
    ext x
    simp only [mem_sdiff,residueClass,mem_filter,U]
    tauto
  rw [eq,card_sdiff_of_subset sub,used,residueClass_card_extend pos le same r]
  exact Nat.add_sub_cancel_left _ _

end SunPath

namespace SunPath

open Finset

/-- q disjoint chains can be followed through any number of successive residue
classes. At each position their labels enumerate precisely that unused class. -/
theorem chain_layers {q n M s : ℕ} (hn : 2≤n) (room : 3*edgeBudget n M ≤ q)
    (shift : ∀ a, (a^2+a+s).Coprime M) (U : ℕ → Finset ℕ)
    (size : ∀ j, (U j).card=q) (bounds : ∀ j x, x ∈ U j → x≤n)
    (res : ∀ j x, x ∈ U j → x ≡ j*s [MOD M]) :
    ∃ c : ℕ → Fin q → ℕ, (∀ j, Function.Injective (c j)) ∧
      (∀ j x, x ∈ U j ↔ ∃ i, c j i=x) ∧ ∀ j i, edge n (c j i) (c (j+1) i) := by
  classical
  let e (j : ℕ) := (Finset.equivFinOfCardEq (size j)).symm
  let f (j : ℕ) (i : Fin q) : ℕ := (e j i).val
  have fi (j) : Function.Injective (f j) := fun _ _ h => (e j).injective (Subtype.ext h)
  have bound (j i) : f j i ≤ n := bounds j _ (e j i).property
  have modEq (j i) : f j i ≡ j*s [MOD M] := res j _ (e j i).property
  have matched (j : ℕ) : ∃ k : Equiv.Perm (Fin q), ∀ i, edge n (f j i) (f (j+1) (k i)) := by
    apply indexed_edge_matching hn room shift _ _ (fi j) (fi (j+1)) (bound j) (bound (j+1)) (modEq j)
    intro i
    simpa [Nat.add_mul] using modEq (j+1) i
  choose next good using matched
  let routes : ℕ → Equiv.Perm (Fin q) := Nat.rec (Equiv.refl _) (fun j prev => prev.trans (next j))
  refine ⟨fun j i => f j (routes j i),fun j => (fi j).comp (routes j).injective,?_,?_⟩
  · intro j x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := (e j).surjective ⟨x,hx⟩
      refine ⟨(routes j).symm i,?_⟩
      simp [f,hi]
    · rintro ⟨i,rfl⟩
      exact (e j (routes j i)).property
  · intro j i
    exact good j (routes j i)

end SunPath

namespace SunPath

structure CycleList {V : Type*} (R : V → V → Prop) (w : List V) : Prop where
  nodup : w.Nodup
  chain : w.IsChain R
  closes : ∀ x ∈ w.getLast?, ∀ y ∈ w.head?, R x y

/-- Retain the arc from position a+j to a and insert the full external path.
The old arc omits j−1 vertices, so length strictly increases for j≤P.length. -/
theorem splice_cycle {V : Type*} {R : V → V → Prop} {L j : ℕ}
    (f : ZMod L ↪ V) (step : ∀ i, R (f i) (f (i+1)))
    (a : ZMod L) (hj : 0<j) (short : j≤L)
    (P : List V) (nd : P.Nodup) (path : P.IsChain R)
    (outside : ∀ i, f i ∉ P) (enough : j≤P.length)
    (enters : ∀ u ∈ P.head?, R (f a) u)
    (exits : ∀ v ∈ P.getLast?, R v (f (a+j))) :
    ∃ w, CycleList R w ∧ L < w.length := by
  let b := a+(j : ZMod L)
  let k := L-j+1
  let g (i : Fin k) := f (b+(i.val : ZMod L))
  let arc := List.ofFn g
  have len : arc.length=k := List.length_ofFn
  have pos : 0<k := by dsimp [k]; omega
  have cap : k≤L := by dsimp [k]; omega
  have ane : arc ≠ [] := fun eq => by simp [eq] at len
  have pne : P ≠ [] := fun eq => by simp [eq] at enough; omega
  have simple : arc.Nodup := by
    apply List.nodup_ofFn_ofInjective
    intro i h eq
    have castEq := add_left_cancel (f.injective eq)
    apply Fin.ext
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp castEq).eq_of_lt_of_lt
      (i.isLt.trans_le cap) (h.isLt.trans_le cap)
  have linear : arc.IsChain R := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    simp only [arc,List.getElem_ofFn,g,Nat.cast_add,Nat.cast_one]
    simpa only [add_assoc] using step (b+(i : ZMod L))
  have head : arc.head? = some (f b) := by
    rw [List.head?_eq_some_head ane,List.head_ofFn]
    simp [g]
  have last : arc.getLast? = some (f a) := by
    rw [List.getLast?_eq_some_getLast ane,List.getLast_ofFn]
    have back : j+(k-1)=L := by dsimp [k]; omega
    simp only [g,b]
    congr 2
    rw [add_assoc,← Nat.cast_add,back,ZMod.natCast_self,add_zero]
  have dis : arc.Disjoint P := by
    intro v hv mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact outside _ mem
  refine ⟨arc++P,⟨simple.append nd dis,linear.append path ?_,?_⟩,?_⟩
  · simpa [last] using enters
  · simpa [List.getLast?_append,List.head?_append,List.getLast?_eq_some_getLast pne,head]
      using (show ∀ x ∈ P.getLast?, ∀ y ∈ arc.head?, R x y by simpa [head,b] using exits)
  · rw [List.length_append,len]
    dsimp [k]
    omega

end SunPath

namespace SunPath

open Finset

/-- A longest simple path inside U cannot be extended at either end inside U. -/
theorem maximal_path {V : Type*} [DecidableEq V] (R : V → V → Prop)
    (U : Finset V) (nonempty : U.Nonempty) :
    ∃ P : List V, P ≠ [] ∧ P.Nodup ∧ P.IsChain R ∧ P.toFinset ⊆ U ∧
      (∀ x ∈ U, ∀ u ∈ P.head?, R x u → x ∈ P) ∧
      (∀ x ∈ U, ∀ v ∈ P.getLast?, R v x → x ∈ P) := by
  classical
  let ok (P : List V) := P.Nodup ∧ P.IsChain R ∧ P.toFinset ⊆ U
  let sizes (k : ℕ) := ∃ P, ok P ∧ P.length=k
  obtain ⟨a,ha⟩ := nonempty
  have single : ok [a] := ⟨by simp,by simp,by simpa using ha⟩
  have one : sizes 1 := ⟨[a],single,rfl⟩
  have le : 1 ≤ U.card := card_pos.mpr ⟨a,ha⟩
  obtain ⟨P,hp,len⟩ := Nat.findGreatest_spec (P:=sizes) le one
  have largest (l : List V) (h : ok l) : l.length ≤ P.length := by
    rw [len]
    apply Nat.le_findGreatest (P:=sizes) _ ⟨l,h,rfl⟩
    rw [← List.toFinset_card_of_nodup h.1]
    exact card_le_card h.2.2
  have pos : 1≤P.length := largest [a] single
  refine ⟨P,fun eq => by simp [eq] at pos,hp.1,hp.2.1,hp.2.2,?_,?_⟩
  · intro x hx u hu edge
    by_contra missing
    have bound := largest (x::P)
      ⟨List.nodup_cons.mpr ⟨missing,hp.1⟩,hp.2.1.cons (by
        intro y hy
        have eq : u=y := Option.mem_unique hu hy
        simpa [←eq] using edge),by simpa only [List.toFinset_cons] using insert_subset hx hp.2.2⟩
    simp at bound
  · intro x hx v hv edge
    by_contra missing
    have bound := largest (P++[x])
      ⟨List.nodup_append'.mpr ⟨hp.1,by simp,by simpa [List.disjoint_singleton] using missing⟩,
       hp.2.1.append (List.IsChain.singleton x) (by
         intro y hy z hz
         have eq : v=y := Option.mem_unique hv hy
         have zx : z=x := by simpa [eq_comm] using hz
         simpa only [←eq,zx] using edge),by
         intro z hz
         rcases List.mem_append.mp (List.mem_toFinset.mp hz) with h | h
         · exact hp.2.2 (List.mem_toFinset.mpr h)
         · simpa [List.mem_singleton.mp h] using hx⟩
    simp at bound

end SunPath

namespace SunPath

open Finset

theorem long_cycle_of_outdegree {q d : ℕ} (hq : d<q) (R : Fin q → Fin q → Prop)
    [DecidableRel R] (bad : ∀ v, (univ.filter (fun y => ¬ R v y)).card ≤ d) :
    ∃ C : List (Fin q), CycleList R C ∧ q-d≤C.length := by
  classical
  obtain ⟨P,pne,nd,linear,_,_,closed⟩ := maximal_path R univ
    ⟨(⟨0,by omega⟩ : Fin q),mem_univ _⟩
  let v := P.getLast pne
  let S := univ.filter (R v)
  have card : q-d ≤ S.card := by
    have b := bad v
    have total := card_filter_add_card_filter_not (s:=univ) (p:=R v)
    simp only [card_univ,Fintype.card_fin] at total
    change S.card + _ = q at total
    omega
  let test (x : Fin q) := decide (¬R v x)
  let pre := P.takeWhile test
  let C := P.dropWhile test
  have split : pre++C=P := List.takeWhile_append_dropWhile
  have sub : S ⊆ C.toFinset := by
    intro x hx
    have edge := (mem_filter.mp hx).2
    have mem := closed x (mem_univ _) v (List.getLast_mem_getLast? pne) edge
    rw [←split,List.mem_append] at mem
    apply List.mem_toFinset.mpr
    apply mem.resolve_left
    intro h
    have no : test x = true := List.mem_takeWhile_imp h
    exact (of_decide_eq_true no : ¬R v x) edge
  have lower := card.trans ((card_le_card sub).trans (List.toFinset_card_le C))
  have cne : C ≠ [] := fun h => by simp [h] at lower; omega
  have cnd : C.Nodup := (List.nodup_append'.mp (split.symm ▸ nd)).2.1
  have path : C.IsChain R := (show (pre++C).IsChain R from split.symm ▸ linear).right_of_append
  have last : C.getLast? = some v := by
    have h := List.getLast?_eq_some_getLast pne
    change P.getLast? = some v at h
    rw [←split,List.getLast?_append,List.getLast?_eq_some_getLast cne] at h
    simpa [List.getLast?_eq_some_getLast cne] using h
  have first : R v (C.head cne) :=
    of_not_not (of_decide_eq_false (List.head_dropWhile_not test cne))
  refine ⟨C,⟨cnd,path,?_⟩,lower⟩
  simpa [last,List.head?_eq_some_head cne] using first

theorem longest_cycle {q d : ℕ} (hq : d<q) (R : Fin q → Fin q → Prop)
    [DecidableRel R] (bad : ∀ v, (univ.filter (fun y => ¬ R v y)).card ≤ d) :
    ∃ C : List (Fin q), CycleList R C ∧ q-d≤C.length ∧
      ∀ w, CycleList R w → w.length≤C.length := by
  classical
  obtain ⟨c,hc,lo⟩ := long_cycle_of_outdegree hq R bad
  let possible (k : ℕ) := ∃ w, CycleList R w ∧ w.length=k
  have bound {w : List (Fin q)} (h : CycleList R w) : w.length≤q := by
    rw [← List.toFinset_card_of_nodup h.nodup]
    simpa using card_le_card (subset_univ w.toFinset)
  obtain ⟨C,good,len⟩ := Nat.findGreatest_spec (P:=possible) (bound hc) ⟨c,hc,rfl⟩
  have maxed (w) (h : CycleList R w) : w.length ≤ C.length := by
    rw [len]
    exact Nat.le_findGreatest (P:=possible) (bound h) ⟨w,h,rfl⟩
  exact ⟨C,good,lo.trans (maxed c hc),maxed⟩

end SunPath

namespace SunPath

theorem cycle_positions {V : Type*} {R : V → V → Prop} (w : List V)
    (cycle : CycleList R w) (ne : w ≠ []) :
    ∃ f : ZMod w.length ↪ V, (∀ i, R (f i) (f (i+1))) ∧
      ∀ v, v ∈ w ↔ ∃ i, f i=v := by
  let L := w.length
  have positive : 0<L := List.length_pos_iff.mpr ne
  let : NeZero L := ⟨positive.ne'⟩
  let f (i : ZMod L) := w[i.val]'(ZMod.val_lt i)
  have inj : Function.Injective f := by
    intro i j h
    exact ZMod.val_injective L ((cycle.nodup.getElem_inj_iff).mp h)
  refine ⟨⟨f,inj⟩,?_,?_⟩
  · intro i
    change R (f i) (f (i+1))
    have h : (i+1).val=(i.val+1)%L := by
      have eq : i+1 = ((i.val+1 : ℕ) : ZMod L) := by simp
      rw [eq,ZMod.val_natCast]
    by_cases inside : i.val+1<L
    · have index := h.trans (Nat.mod_eq_of_lt inside)
      simpa only [f,index] using List.isChain_iff_getElem.mp cycle.chain i.val inside
    · have lim := ZMod.val_lt i
      have endeq : i.val+1=L := by omega
      have index : (i+1).val=0 := by rw [h,endeq,Nat.mod_self]
      have endidx : i.val=w.length-1 := by change i.val = L-1; omega
      have wrap := cycle.closes _ (List.getLast_mem_getLast? ne) _ (List.head_mem_head? ne)
      simpa only [f,index,endidx,List.getLast_eq_getElem,List.head_eq_getElem] using wrap
  · intro v
    constructor
    · intro hv
      obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hv
      refine ⟨k,?_⟩
      change f (k : ZMod L) = w[k]
      simp only [f,ZMod.val_natCast_of_lt hk]
    · rintro ⟨i,rfl⟩
      exact List.getElem_mem ..

end SunPath

namespace SunPath

open Finset

/-- A nonempty proper set of positions on a circle gains a position
when its immediate clockwise successors are included. -/
theorem next_outside {q : ℕ} [NeZero q] (A : Finset (ZMod q))
    (nonempty : A.Nonempty) (proper : A ≠ univ) : ∃ x∈A, x+1 ∉ A := by
  by_contra! closed
  obtain ⟨x,hx⟩ := nonempty
  have steps (j : ℕ) : x+(j : ZMod q) ∈ A := by
    induction j with
    | zero => simpa using hx
    | succ j ih => simpa [add_assoc] using closed _ ih
  apply proper
  apply eq_univ_of_forall
  intro y
  simpa using steps (y-x).val

/-- The positions reached in at most k forward steps along the cycle. -/
def window {q : ℕ} (A : Finset (ZMod q)) : ℕ → Finset (ZMod q)
  | 0 => A
  | k+1 => let B := window A k; B ∪ B.image (·+1)

theorem mem_window {q : ℕ} (A : Finset (ZMod q)) (k : ℕ) (y : ZMod q) :
    y ∈ window A k ↔ ∃ x∈A, ∃ j : ℕ, j≤k ∧ y=x+j := by
  induction k generalizing y with
  | zero =>
    simp [window]
  | succ k ih =>
    rw [window,mem_union]
    constructor
    · rintro (stay | step)
      · obtain ⟨x,hx,j,hj,eq⟩ := (ih _).mp stay
        exact ⟨x,hx,j,by omega,eq⟩
      · obtain ⟨prev,mem,rfl⟩ := mem_image.mp step
        obtain ⟨x,hx,j,hj,eq⟩ := (ih _).mp mem
        exact ⟨x,hx,j+1,by omega,by simp [eq,add_assoc]⟩
    · rintro ⟨x,hx,j,hj,rfl⟩
      rcases j with _ | j
      · exact Or.inl ((ih _).mpr ⟨x,hx,0,by omega,rfl⟩)
      · right
        refine mem_image.mpr ⟨x+j,(ih _).mpr ⟨x,hx,j,by omega,rfl⟩,?_⟩
        simp [add_assoc]

theorem window_card {q : ℕ} [NeZero q] (A : Finset (ZMod q)) (nonempty : A.Nonempty) (k : ℕ) :
    min q (A.card+k) ≤ (window A k).card := by
  induction k with
  | zero =>
    simp [window]
  | succ k ih =>
    let B := window A k
    have ne : B.Nonempty := by
      obtain ⟨x,hx⟩ := nonempty
      exact ⟨x,(mem_window A k x).mpr ⟨x,hx,0,by omega,by simp⟩⟩
    by_cases full : B=univ
    · change _ ≤ (B ∪ B.image (·+1)).card
      simp [full, ZMod.card]
    · obtain ⟨x,hx,no⟩ := next_outside B ne full
      have sub : B ⊂ B ∪ B.image (·+1) := by
        apply ssubset_iff_subset_ne.mpr
        refine ⟨subset_union_left,fun eq => no ?_⟩
        rw [eq]
        exact mem_union_right _ (mem_image.mpr ⟨x,hx,rfl⟩)
      have more := card_lt_card sub
      change min q (A.card+k) ≤ B.card at ih
      change min q (A.card+(k+1)) ≤ (B ∪ B.image (·+1)).card
      omega

end SunPath

namespace SunPath

open Finset

private theorem endpoint_cover {q L : ℕ} [NeZero L] (f : ZMod L ↪ Fin q) (P : List (Fin q))
    (good : Fin q → Prop) [DecidablePred good] (capture : ∀ x, good x → x ∈ P ∨ ∃ i, f i=x) :
    q ≤ P.length + (univ.filter (fun i => good (f i))).card +
      (univ.filter (fun x => ¬good x)).card := by
  classical
  let A := univ.filter (fun i => good (f i))
  let B := univ.filter (fun x => ¬good x)
  have sub : (univ : Finset (Fin q)) ⊆ (P.toFinset ∪ A.image f) ∪ B := by
    intro x _
    by_cases yes : good x
    · rcases capture x yes with inside | ⟨i,rfl⟩
      · exact mem_union_left _ (mem_union_left _ (List.mem_toFinset.mpr inside))
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,yes⟩,rfl⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,yes⟩)
  have total := (card_le_card sub).trans (card_union_le ..)
  have bound := card_union_le P.toFinset (A.image f)
  have labels := @List.toFinset_card_le _ _ P
  have same := card_image_of_injective A f.injective
  simp only [card_univ,Fintype.card_fin] at total
  change q ≤ P.length + A.card + B.card
  omega

/-- The elementary short-splice proof yields a Hamilton cycle under the
asymmetric degree bounds delivered by the number-theoretic lift. -/
theorem dense_cycle {q d : ℕ} (room : 3*d+6<q) (R : Fin q → Fin q → Prop)
    [DecidableRel R] (outBad : ∀ x, (univ.filter (fun y => ¬R x y)).card ≤ d)
    (inBad : ∀ y, (univ.filter (fun x => ¬R x y)).card ≤ 2*d) :
    ∃ C : List (Fin q), CycleList R C ∧ C.length=q := by
  classical
  obtain ⟨C,hc,lo,maximal⟩ := longest_cycle (by omega : d<q) R outBad
  let L := C.length
  have csize : C.toFinset.card=L := List.toFinset_card_of_nodup hc.nodup
  have cap : L≤q := by simpa [←csize] using card_le_card (subset_univ C.toFinset)
  refine ⟨C,hc,?_⟩
  by_contra bad
  have gap : L<q := by change L≠q at bad; omega
  have long : q-d≤L := lo
  have pos : 0<L := by omega
  let : NeZero L := ⟨pos.ne'⟩
  obtain ⟨f,step,inside⟩ := cycle_positions C hc (List.length_pos_iff.mp pos)
  let U := univ \ C.toFinset
  have us : U.card=q-L := by simp [U,card_sdiff_of_subset,csize]
  obtain ⟨P,pne,nd,path,sub,left,right⟩ := maximal_path R U
    (card_pos.mp (by rw [us]; omega))
  have plen : 0<P.length := List.length_pos_iff.mpr pne
  have short : P.length ≤ q-L := by
    simpa [List.toFinset_card_of_nodup nd,us] using card_le_card sub
  let u := P.head pne
  let v := P.getLast pne
  have uh : u ∈ P.head? := List.head_mem_head? pne
  have vh : v ∈ P.getLast? := List.getLast_mem_getLast? pne
  let A : Finset (ZMod L) := univ.filter (fun i => R (f i) u)
  let B : Finset (ZMod L) := univ.filter (fun i => R v (f i))
  have ac := endpoint_cover f P (fun x => R x u) (by
    intro x hx
    by_cases mem : x ∈ C
    · exact Or.inr ((inside x).mp mem)
    · exact Or.inl (left x (by simpa [U] using mem) u uh hx))
  have bc := endpoint_cover f P (fun x => R v x) (by
    intro x hx
    by_cases mem : x ∈ C
    · exact Or.inr ((inside x).mp mem)
    · exact Or.inl (right x (by simpa [U] using mem) v vh hx))
  change q ≤ P.length + A.card + _ at ac
  change q ≤ P.length + B.card + _ at bc
  have ib := inBad u
  have ob := outBad v
  have apos : 0<A.card := by omega
  have bpos : 0<B.card := by omega
  have outside (i) : f i ∉ P := by
    intro mem
    have cx := (inside _).mpr ⟨i,rfl⟩
    exact (mem_sdiff.mp (sub (List.mem_toFinset.mpr mem))).2 (List.mem_toFinset.mpr cx)
  let A1 := A.image (·+1)
  have acard : A1.card=A.card := card_image_of_injective _ (add_left_injective 1)
  let W := window A1 (P.length-1)
  have lower := window_card A1 (card_pos.mp (acard ▸ apos)) (P.length-1)
  change min L (A1.card+(P.length-1)) ≤ W.card at lower
  have dis : Disjoint W B := by
    apply Finset.disjoint_left.mpr
    intro y wy bymem
    obtain ⟨z,za,j,bound,h⟩ := (mem_window ..).mp wy
    obtain ⟨a,aa,rfl⟩ := mem_image.mp za
    have eq : y = a+((j+1 : ℕ) : ZMod L) := by rw [h]; push_cast; abel
    have enter : R (f a) u := (mem_filter.mp aa).2
    have exit : R v (f (a+((j+1 : ℕ) : ZMod L))) := eq ▸ (mem_filter.mp bymem).2
    obtain ⟨w,cycle,better⟩ := splice_cycle f step a (by omega : 0<j+1)
      (by omega : j+1≤L) P nd path outside (by omega)
      (fun x hx => Option.mem_unique uh hx ▸ enter)
      (fun x hx => Option.mem_unique vh hx ▸ exit)
    exact (Nat.not_lt_of_ge (maximal w cycle)) better
  have space : W.card+B.card ≤ L := by
    rw [← card_union_of_disjoint dis]
    simpa [ZMod.card] using card_le_card (subset_univ (W ∪ B))
  omega

end SunPath

namespace SunPath

theorem read_cycle_at {q : ℕ} [NeZero q] (R : Fin q → Fin q → Prop) (C : List (Fin q))
    (cyc : CycleList R C) (full : C.length=q) (origin : Fin q) :
    ∃ order : Equiv.Perm (Fin q), order 0=origin ∧ ∀ i, R (order i) (order (i+1)) := by
  have cne : C ≠ [] := by
    intro h
    exact NeZero.ne q (by simpa [h] using full.symm)
  have coordinates := cycle_positions C cyc cne
  rw [full] at coordinates
  obtain ⟨f,step,_⟩ := coordinates
  let raw (i : Fin q) := f (ZMod.finEquiv q i)
  have inj : Function.Injective raw := f.injective.comp (ZMod.finEquiv q).injective
  obtain ⟨start,hstart⟩ := Finite.surjective_of_injective inj origin
  let order (i : Fin q) := raw (start+i)
  have oi : Function.Injective order := inj.comp (add_right_injective start)
  refine ⟨Equiv.ofBijective order (Finite.injective_iff_bijective.mp oi),?_,?_⟩
  · change raw (start+0)=origin
    simpa using hstart
  · intro i
    change R (raw (start+i)) (raw (start+(i+1)))
    simpa [raw,map_add,add_assoc] using step (ZMod.finEquiv q (start+i))

end SunPath

namespace SunPath

theorem read_blocks {I V : Type*} {R : V → V → Prop} {M : ℕ}
    (block : I → List V) (first last : I → V)
    (size : ∀ i, (block i).length=M)
    (head : ∀ i, (block i).head?=some (first i))
    (stop : ∀ i, (block i).getLast?=some (last i))
    (internal : ∀ i, (block i).IsChain R)
    (ids : List I) (steps : ids.IsChain (fun i j => R (last i) (first j))) :
    let w := ids.flatMap block
    w.length=ids.length*M ∧ w.head?=ids.head?.map first ∧
      w.getLast?=ids.getLast?.map last ∧ w.IsChain R := by
  induction ids with
  | nil => simp
  | cons i more ih =>
    obtain ⟨len,start,finish,ok⟩ := ih (List.isChain_cons.mp steps).2
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.head?_append,
      List.head?_cons,List.getLast?_append,Option.map_some,head,stop,len,Nat.succ_mul,start,finish,size]
    refine ⟨by omega,rfl,?_,(internal i).append ok ?_⟩
    · cases more <;> simp [List.getLast?_cons]
    · intro a ha b hb
      have eq : a=last i := by simpa [stop,eq_comm] using ha
      rw [start] at hb
      cases h : more.head? with
      | none => simp [h] at hb
      | some j =>
        have eb : first j=b := by simpa [h] using hb
        exact eq ▸ eb ▸ (List.isChain_cons.mp steps).1 j h

end SunPath

namespace SunPath

open Finset

def entrance (t : ℕ) (x : ℕ) := if x=0 then t else x

theorem entrance_injective {q : ℕ} (g : Fin q → ℕ) (gi : Function.Injective g)
    (t : ℕ) (unused : ∀ i, g i ≠ t) : Function.Injective (fun i => entrance t (g i)) := by
  intro i j eq
  by_cases a : g i=0 <;> by_cases b : g j=0
  · exact gi (a.trans b.symm)
  · exact False.elim (unused j (by simpa [entrance,a,b,eq_comm] using eq))
  · exact False.elim (unused i (by simpa [entrance,a,b] using eq))
  · exact gi (by simpa [entrance,a,b] using eq)

def chainArc {q : ℕ} (n t : ℕ) (first last : Fin q → ℕ) (i j : Fin q) :=
  edge n (last i) (entrance t (first j))

instance {q : ℕ} (n t : ℕ) (first last : Fin q → ℕ) : DecidableRel (chainArc n t first last) :=
  fun i j => inferInstanceAs (Decidable
    (((last i)^2+entrance t (first j)).Coprime (n-1) ∧
     ((last i)^2+entrance t (first j)).Coprime (n+1)))

/-- The modified entry labels keep the same degree estimates when linking the last class to zero. -/
theorem boundary_degrees {q n M s t : ℕ} (hn : 2≤n) (pos : 0<M)
    (shift : ∀ a, (a^2+a+s).Coprime M)
    (first last : Fin q → ℕ) (fi : Function.Injective first) (li : Function.Injective last)
    (fb : ∀ i, first i≤n) (lb : ∀ i, last i≤n)
    (fr : ∀ i, first i ≡ 0 [MOD M]) (lr : ∀ i, last i ≡ (M-1)*s [MOD M])
    (tb : t≤n) (tr : t ≡ 0 [MOD M]) (unused : ∀ i, first i ≠ t) :
    (∀ i, (univ.filter (fun j => ¬chainArc n t first last i j)).card ≤ edgeBudget n M) ∧
    (∀ j, (univ.filter (fun i => ¬chainArc n t first last i j)).card ≤ 2*edgeBudget n M) := by
  let entry (i : Fin q) := entrance t (first i)
  have eb (i) : entry i ≤ n := by by_cases h : first i=0 <;> simp_all [entry,entrance]
  have er (i) : entry i ≡ 0 [MOD M] := by
    by_cases h : first i=0 <;> simp [entry,entrance,h,tr,fr]
  have wrap : (M-1)*s+s ≡ 0 [MOD M] := by
    have eq : (M-1)*s+s=M*s := by rw [← Nat.succ_mul,show (M-1).succ=M by omega]
    rw [eq]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right M s)
  have cg (i j) : ((last i)^2+entry j).Coprime M :=
    translated_edge_modulus shift ((er j).trans (((lr i).add_right s).trans wrap).symm)
  exact ⟨fun i => indexed_outgoing_bound hn entry (entrance_injective first fi t unused) eb er
    (last i) (cg i),fun j => indexed_incoming_bound hn last li lb lr (entry j) (fun i => cg i j)⟩

end SunPath

namespace SunPath

/-- Read the chains in Hamilton order, starting at the chain with label zero.
The final outgoing arc goes to the first tail label t by construction. -/
theorem read_chains {n M q t : ℕ} [NeZero q] (pos : 0<M)
    (c : ℕ → Fin q → ℕ) (fi : Function.Injective (c 0))
    (step : ∀ j i, edge n (c j i) (c (j+1) i))
    (order : Equiv.Perm (Fin q)) (start : c 0 (order 0)=0)
    (arcs : ∀ i, chainArc n t (c 0) (c (M-1)) (order i) (order (i+1))) :
    ∃ front : List ℕ, front.length=q*M ∧ front.head?=some 0 ∧
      front.IsChain (edge n) ∧ (∀ x ∈ front.getLast?, edge n x t) ∧
      ∀ x, x ∈ front ↔ ∃ j<M, ∃ i, c j i=x := by
  let block (i : Fin q) := List.ofFn (fun j : Fin M => c j.val i)
  have size (i) : (block i).length=M := List.length_ofFn
  have bne (i) : block i ≠ [] := fun h => by have q := size i; simp [h] at q; omega
  have head (i) : (block i).head?=some (c 0 i) := by
    rw [List.head?_eq_some_head (bne i),List.head_ofFn]
  have stop (i) : (block i).getLast?=some (c (M-1) i) := by
    rw [List.getLast?_eq_some_getLast (bne i),List.getLast_ofFn]
  have internal (i) : (block i).IsChain (edge n) := by
    apply List.isChain_iff_getElem.mpr
    intro j _
    simpa only [block,List.getElem_ofFn] using step j i
  let ids := List.ofFn order
  have ilen : ids.length=q := List.length_ofFn
  have qpos : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  have ine : ids ≠ [] := fun h => by have k := ilen; simp [h] at k; omega
  let lastId : Fin q := ⟨q-1,by omega⟩
  have plus : lastId+1=0 := by
    apply Fin.ext
    change (q-1+1%q)%q=0
    rw [Nat.add_mod_mod]
    have e : q-1+1=q := by omega
    rw [e,Nat.mod_self]
  have chain : ids.IsChain (fun i j => edge n (c (M-1) i) (c 0 j)) := by
    apply List.isChain_iff_getElem.mpr
    intro j h
    have hj : j+1<q := by simpa [ilen] using h
    let i : Fin q := ⟨j,by omega⟩
    let k : Fin q := ⟨j+1,hj⟩
    have ik : i+1=k := Fin.ext (Fin.val_add_one_of_lt' hj)
    have nz : c 0 (order k) ≠ 0 := by
      intro bad
      have e := order.injective (fi (bad.trans start.symm))
      have h := congrArg Fin.val e
      simp [k] at h
    have yes := arcs i
    simp only [chainArc,ik,entrance,if_neg nz] at yes
    simpa only [ids,List.getElem_ofFn] using yes
  obtain ⟨len,first,last,good⟩ := read_blocks block (c 0) (c (M-1)) size head stop internal ids chain
  have ih : ids.head?=some (order 0) := by rw [List.head?_eq_some_head ine,List.head_ofFn]; rfl
  have il : ids.getLast?=some (order lastId) := by rw [List.getLast?_eq_some_getLast ine,List.getLast_ofFn]
  refine ⟨ids.flatMap block,by simpa [ilen] using len,by simpa [ih,start] using first,good,?_,?_⟩
  · intro x hx
    have e : c (M-1) (order lastId)=x := by simpa [last,il] using hx
    have h := arcs lastId
    simpa [chainArc,plus,start,entrance,e] using h
  · intro x
    simp only [List.mem_flatMap,ids,List.mem_ofFn,block]
    constructor
    · rintro ⟨i,_,j,h⟩
      exact ⟨j.val,j.isLt,i,h⟩
    · rintro ⟨j,hj,i,eq⟩
      exact ⟨i,order.surjective i,⟨j,hj⟩,eq⟩

end SunPath

namespace SunPath

def hasPath (n : ℕ) := ∃ f : Equiv.Perm (Fin (n+1)),
  f 0=0 ∧ f (Fin.last n)=Fin.last n ∧ ∀ i, edge n (f i).val (f (i+1)).val

theorem of_number_path {n : ℕ} (hn : 0<n) (l : List ℕ) (len : l.length=n+1)
    (covers : ∀ x≤n, x ∈ l) (bounded : ∀ x ∈ l, x≤n)
    (start : l.head?=some 0) (stop : l.getLast?=some n) (chain : l.IsChain (edge n)) :
    hasPath n := by
  let conv := Fin.ofNat (n+1)
  have val {x} (hx : x ∈ l) : (conv x).val=x := Nat.mod_eq_of_lt (Nat.lt_succ_of_le (bounded x hx))
  have ne : l ≠ [] := fun h => by simp [h] at len
  have head : l[0]'(by omega)=0 := by
    simpa [List.head?_eq_some_head ne,List.head_eq_getElem] using start
  have last : l[n]'(by omega)=n := by
    simpa [List.getLast?_eq_some_getLast ne,List.getLast_eq_getElem,len] using stop
  have length : (l.map conv).length=n+1 := by simpa using len
  apply of_chain hn (l.map conv) length
  · intro x
    exact List.mem_map.mpr ⟨x.val,covers _ (by have := x.isLt; omega),Fin.ofNat_val_eq_self x⟩
  · apply Fin.ext
    simp only [List.getElem_map,head,conv,Fin.val_ofNat,Nat.zero_mod,Fin.val_zero]
  · apply Fin.ext
    simp only [List.getElem_map,last,conv,Fin.val_ofNat,Nat.mod_eq_of_lt (Nat.lt_succ_self n),Fin.val_last]
  · apply List.isChain_iff_getElem.mpr
    intro i hi
    have hi' : i+1<l.length := by simpa using hi
    simpa only [List.getElem_map,val (List.getElem_mem ..)] using List.isChain_iff_getElem.mp chain i hi'

theorem template_of_path {m : ℕ} (solution : hasPath m) :
    ∃ w : List ℕ, w.Nodup ∧ w.toFinset=Finset.range (m+1) ∧ w.length=m+1 ∧
      w.head?=some 0 ∧ w.getLast?=some m ∧ w.IsChain (edge m) := by
  obtain ⟨f,first,last,good⟩ := solution
  let g (i : Fin (m+1)) := (f i).val
  let w := List.ofFn g
  have len : w.length=m+1 := List.length_ofFn
  have ne : w ≠ [] := fun h => by simp [h] at len
  refine ⟨w,List.nodup_ofFn_ofInjective (Fin.val_injective.comp f.injective),?_,len,?_,?_,?_⟩
  · ext x
    simp only [List.mem_toFinset,List.mem_ofFn,Finset.mem_range,w]
    constructor
    · rintro ⟨i,rfl⟩
      exact (f i).isLt
    · intro hx
      exact ⟨f.symm ⟨x,hx⟩,by simp [g]⟩
  · rw [List.head?_eq_some_head ne,List.head_ofFn]
    simpa [g] using congrArg (fun i : Fin (m+1) => some i.val) first
  · rw [List.getLast?_eq_some_getLast ne,List.getLast_ofFn]
    simpa [g,Fin.last] using congrArg (fun i : Fin (m+1) => some i.val) last
  · apply List.isChain_iff_getElem.mpr
    intro i h
    have h' : i+1 < m+1 := by simpa [len] using h
    let z : Fin (m+1) := ⟨i,by omega⟩
    have eq : z+1 = ⟨i+1,h'⟩ := Fin.ext (Fin.val_add_one_of_lt' h')
    simpa only [w,List.getElem_ofFn,g,eq,z] using good z

end SunPath

namespace SunPath

open Finset

theorem multiple_class {M s : ℕ} (pos : 0<M) (cop : s.Coprime M) (x : ℕ) :
    ∃ j<M, x ≡ j*s [MOD M] := by
  let : NeZero M := ⟨pos.ne'⟩
  let u := ZMod.unitOfCoprime s cop
  let z : ZMod M := (x : ZMod M) * (↑u⁻¹ : ZMod M)
  refine ⟨z.val,ZMod.val_lt _,(ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  rw [Nat.cast_mul,ZMod.natCast_zmod_val,←ZMod.coe_unitOfCoprime s cop]
  change (x : ZMod M) = ((x : ZMod M) * (↑u⁻¹ : ZMod M)) * ↑u
  simp [mul_assoc]

theorem lift_path {n m M : ℕ} (hm : 1≤ m) (lt : m<n) (pos : 0<M)
    (div : M ∣ (n-1)*(n+1)) (same : m ≡ n [MOD M]) (small : m<4*M)
    (room : 3*edgeBudget n M+6<(n-m)/M) (prev : hasPath m) : hasPath n := by
  classical
  let q := (n-m)/M
  have hn : 2≤n := by omega
  have qp : 0<q := by change 0<(n-m)/M; omega
  let : NeZero q := ⟨qp.ne'⟩
  obtain ⟨orig,ond,full,olen,oh,ol,oldchain⟩ := template_of_path prev
  cases orig with
  | nil => simp at oh
  | cons a bs =>
    have a0 : a=0 := by simpa using oh
    subst a
    obtain ⟨t,ts,colors,nd,valid,stop,path⟩ := assign_tail hn hm lt.le pos same div room 0 bs
      ol oldchain (small_template_counts pos small _ ond full)
    let tail := t::ts
    have tl : tail.length=m+1 := by
      have e := congrArg List.length colors
      simpa [word,tail,←olen] using e
    have tr : t ≡ 0 [MOD M] := (List.cons.inj colors).1
    have tb : t≤n := (valid _ List.mem_cons_self).2
    obtain ⟨s,sc,shift⟩ := good_translation M pos
    let U (j : ℕ) := residueClass n M (j*s) \ tail.toFinset
    have count (j) : (U j).card=q :=
      remaining_class_card pos lt.le same _ tail ond full nd (fun x hx => (valid _ hx).2) colors _
    have bound {j x} (h : x ∈ U j) : x≤n :=
      Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (mem_sdiff.mp h).1).1)
    have res {j x} (h : x ∈ U j) : x ≡ j*s [MOD M] := (mem_filter.mp (mem_sdiff.mp h).1).2
    obtain ⟨c,inj,cover,steps⟩ := chain_layers hn (by dsimp [q]; omega) shift U count
      (fun _ _ => bound) (fun _ _ => res)
    have mem (j i) : c j i ∈ U j := (cover _ _).mpr ⟨i,rfl⟩
    have unused (i) : c 0 i ≠ t := fun eq => (mem_sdiff.mp (mem 0 i)).2
      (List.mem_toFinset.mpr (eq ▸ List.mem_cons_self))
    have zero : 0 ∈ U 0 := by
      apply mem_sdiff.mpr
      refine ⟨by simpa [residueClass] using (Nat.ModEq.rfl : 0 ≡ 0 [MOD M]),?_⟩
      exact fun h => (valid 0 (List.mem_toFinset.mp h)).1 rfl
    obtain ⟨origin,h0⟩ := (cover 0 0).mp zero
    let R := chainArc n t (c 0) (c (M-1))
    have degrees := boundary_degrees hn pos shift (c 0) (c (M-1)) (inj _) (inj _)
      (fun i => bound (mem _ i)) (fun i => bound (mem _ i))
      (fun i => by simpa using res (mem 0 i)) (fun i => res (mem _ i)) tb tr unused
    obtain ⟨cycle,good,all⟩ := dense_cycle (q:=q) room R degrees.1 degrees.2
    obtain ⟨order,start,arcs⟩ := read_cycle_at R cycle good all origin
    obtain ⟨front,len,beginning,connected,attach,contents⟩ :=
      read_chains pos c (inj 0) steps order (start ▸ h0) arcs
    have delta : M*q=n-m := Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' lt.le).mp same)
    apply of_number_path (by omega) (front++tail)
    · rw [List.length_append,len,tl,Nat.mul_comm q M,delta]
      omega
    · intro x hx
      by_cases h : x ∈ tail
      · exact List.mem_append_right _ h
      obtain ⟨j,hj,modEq⟩ := multiple_class pos sc x
      have inU : x ∈ U j := mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hx),modEq⟩,fun z => h (List.mem_toFinset.mp z)⟩
      exact List.mem_append_left _ ((contents _).mpr ⟨j,hj,(cover _ _).mp inU⟩)
    · intro x hx
      rcases List.mem_append.mp hx with pre | post
      · obtain ⟨j,_,i,rfl⟩ := (contents x).mp pre
        exact bound (mem j i)
      · exact (valid x post).2
    · simp [List.head?_append,beginning]
    · simp [List.getLast?_append,show tail.getLast?=some n from stop]
    · exact connected.append path (by simpa [tail] using attach)

end SunPath
theorem OMA.solution : OMA.R_oeis_a229130_R2.H4 := by
  intro n m M h prev
  obtain ⟨em,lt,pos,_,div,same,small,room⟩ := h
  exact SunPath.lift_path em.1 lt pos div same small room prev
