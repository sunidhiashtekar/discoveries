import OMAReductions.R_oeis_a382261_R1

/-! The expansion step from one explicit exceptional-parent bound. -/

namespace GoldenExpansion
open OMA.S_oeis_a382261 Set Finset Filter Real
open scoped BigOperators

noncomputable section

/-- Restrict to the two candidate child bands, then enforce strict upper nesting. -/
def children (X : ℝ) (p : ℕ) : Finset ℕ := by
  classical
  exact (Nat.primesLE ⌊16 * X ^ phi⌋₊).filter fun q =>
    X ^ phi ≤ (q : ℝ) ∧ (p : ℝ)^phi ≤ q ∧ (q : ℝ)+1 < ((p : ℝ)+1)^phi

theorem child_mem {X : ℝ} (hX : 0 ≤ X) {p q : ℕ} (hq : q ∈ children X p) :
    Nat.Prime q ∧ X^phi ≤ q ∧ (q:ℝ) ≤ 16*X^phi ∧
      (p:ℝ)^phi ≤ q ∧ (q:ℝ)+1 < ((p:ℝ)+1)^phi := by
  classical
  obtain ⟨hp,hb,hlo,hhi⟩ := mem_filter.mp hq
  obtain ⟨hqmax,hprime⟩ := Nat.mem_primesLE.mp hp
  exact ⟨hprime,hb,(Nat.le_floor_iff (by positivity)).mp hqmax,hlo,hhi⟩

private theorem children_disjoint (X : ℝ) (hX : 0 ≤ X) {a b : ℕ} (hab : a < b) :
    Disjoint (children X a) (children X b) := by
  apply Finset.disjoint_left.mpr
  intro q hqa hqb
  have ha := (child_mem hX hqa).2.2.2.2
  have hb := (child_mem hX hqb).2.2.2.1
  have hbase : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
  have hpow := Real.rpow_le_rpow (show 0 ≤ (a:ℝ)+1 by positivity) hbase
    (show 0 ≤ phi from Real.goldenRatio_pos.le)
  linarith

/-- A specialization of the bound on disjoint prime-poor intervals. -/
def FewPoor : Prop := ∀ᶠ X : ℝ in atTop, ∀ s : Finset ℕ,
  (∀ p ∈ s, Nat.Prime p ∧ X ≤ p ∧ (p:ℝ) ≤ 4*X) →
  (↑(s.filter (fun p => ((children X p).card : ℝ) < X^(3/5 : ℝ))).card : ℝ) ≤ X^(17/20 : ℝ)

private theorem scales {X : ℝ} (hX : 1 ≤ X) (hg : 16 ≤ X^(1/32 : ℝ)) :
    2*X^(17/20 : ℝ) ≤ X^(9/10 : ℝ) ∧
    4*(4*X^phi)^(9/10 : ℝ) ≤ X^(9/10 : ℝ)*X^(3/5 : ℝ) := by
  have hx : 0 < X := by linarith
  have hc : phi < 13/8 := by
    unfold phi
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  constructor
  · calc
      2*X^(17/20 : ℝ) ≤ X^(1/32 : ℝ)*X^(17/20 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = X^((1/32:ℝ)+17/20) := (Real.rpow_add hx _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  · rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
    have h4 : (4 : ℝ)^(9/10 : ℝ) ≤ 4 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
        (by norm_num : (9/10:ℝ) ≤ 1)
    calc
      _ ≤ X^(1/32 : ℝ)*X^(phi*(9/10 : ℝ)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := (Real.rpow_add hx _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX (by linarith)

theorem expand (h : FewPoor) : OMA.R_oeis_a382261_R1.H2 := by
  classical
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h.and ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/32)).eventually (eventually_ge_atTop (16:ℝ)))))
  refine ⟨T, ?_⟩
  intro X hX s hs
  obtain ⟨hbad,hX1,hgrow⟩ := hT X hX
  have hXpos : 0 < X := by linarith
  let Y := X^phi
  have hY : X ≤ Y := by
    have hc : 1 ≤ phi := Real.one_lt_goldenRatio.le
    simpa [Y] using Real.rpow_le_rpow_of_exponent_le hX1 hc
  have hYpos : 0 < Y := hXpos.trans_le hY
  let bad := s.filter (fun p => ((children X p).card : ℝ) < X^(3/5 : ℝ))
  let good := s \ bad
  have hbadcard : (bad.card : ℝ) ≤ X^(17/20 : ℝ) := hbad s hs.2.2
  have hsumNat := Finset.card_sdiff_add_card_eq_card (filter_subset _ s :
    bad ⊆ s)
  have hsum : (good.card : ℝ) + bad.card = s.card := by exact_mod_cast hsumNat
  obtain ⟨hsmall,hlarge⟩ := scales hX1 hgrow
  have hgood : X^(9/10 : ℝ) ≤ 2*(good.card:ℝ) := by linarith only [hs.2.1,hsum,hsmall,hbadcard]
  let all := good.biUnion (children X)
  have hu : all.card = ∑ p ∈ good, (children X p).card := by
    apply card_biUnion
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with hij|hji
    · exact children_disjoint X hXpos.le hij
    · exact (children_disjoint X hXpos.le hji).symm
  have mass : (good.card:ℝ)*X^(3/5 : ℝ) ≤ (all.card:ℝ) := by
    rw [hu, Nat.cast_sum]
    calc
      _ = ∑ _p ∈ good, X^(3/5 : ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro p hp
        have hg := mem_sdiff.mp hp
        exact le_of_not_gt (fun hlt => hg.2 (mem_filter.mpr ⟨hg.1,hlt⟩))
  have htotal : 2*(4*Y)^(9/10 : ℝ) ≤ (all.card:ℝ) := by
    nlinarith only [hlarge, mass, mul_le_mul_of_nonneg_right hgood (Real.rpow_nonneg hXpos.le (3/5:ℝ))]
  let lo := all.filter (fun q : ℕ => (q:ℝ) ≤ 4*Y)
  let hi := all \ lo
  have hsplitNat := card_sdiff_add_card_eq_card (filter_subset _ all : lo ⊆ all)
  have hsplit : (hi.card:ℝ) + lo.card = all.card := by exact_mod_cast hsplitNat
  have hparts {q : ℕ} (hq : q ∈ all) : Nat.Prime q ∧ Y ≤ q ∧ (q:ℝ) ≤ 16*Y ∧
      ∃ p ∈ s, (p:ℝ)^phi ≤ q ∧ (q:ℝ)+1 < ((p:ℝ)+1)^phi := by
    obtain ⟨p,hp,hpq⟩ := mem_biUnion.mp hq
    obtain ⟨hp',hlo,hhi,hedge⟩ := child_mem hXpos.le hpq
    exact ⟨hp',hlo,hhi,p,(mem_sdiff.mp hp).1,hedge⟩
  by_cases hlo : (4*Y)^(9/10 : ℝ) ≤ (lo.card:ℝ)
  · have hmass := (Real.rpow_le_rpow hYpos.le (show Y ≤ 4*Y by linarith)
        (by norm_num : (0:ℝ) ≤ 9/10)).trans hlo
    refine ⟨Y,hY,lo,⟨Finset.card_pos.mp ?_,hmass,?_⟩,?_⟩
    · exact_mod_cast (lt_of_lt_of_le (Real.rpow_pos_of_pos hYpos _) hmass)
    · intro q hq
      obtain ⟨hq,hupper⟩ := mem_filter.mp hq
      exact ⟨(hparts hq).1,(hparts hq).2.1,hupper⟩
    · intro q hq
      exact (hparts (mem_filter.mp hq).1).2.2.2
  · have hmass : (4*Y)^(9/10 : ℝ) ≤ (hi.card:ℝ) := by linarith
    refine ⟨4*Y,by linarith,hi,⟨Finset.card_pos.mp ?_,hmass,?_⟩,?_⟩
    · exact_mod_cast (lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity : 0 < 4*Y) _) hmass)
    · intro q hq
      obtain ⟨hq,hnot⟩ := mem_sdiff.mp hq
      have hlow : 4*Y ≤ (q:ℝ) := le_of_not_ge fun hl => hnot (mem_filter.mpr ⟨hq,hl⟩)
      exact ⟨(hparts hq).1,hlow,by linarith [(hparts hq).2.2.1]⟩
    · intro q hq
      exact (hparts (mem_sdiff.mp hq).1).2.2.2

/-- Integer start of the short interval dedicated to a parent. -/
def start (p : ℕ) : ℕ := ⌈(p:ℝ)^phi⌉₊

def shortEnd (m : ℕ) : ℝ := (m:ℝ)+(m:ℝ)^(3/8:ℝ)

def sample (m : ℕ) : Finset ℕ :=
  (Nat.primesLE ⌊shortEnd m⌋₊).filter (fun q : ℕ => m < q)

/-- The fixed-parameter consequence of Matomäki (2010), Lemma 10.
Use its 3/8 length, ε=1/100, four dyadic blocks, and absorb constants
and up to three boundary intervals in Y^(13/25). The prime-poor threshold
Y^(149/400) is smaller than the paper's constant times m^(3/8)/log m. -/
def Exceptional : Prop := ∀ᶠ Y : ℝ in atTop, ∀ u : Finset ℕ,
  (∀ m ∈ u, Y ≤ m ∧ shortEnd m ≤ 16*Y ∧ ((sample m).card:ℝ) < Y^(149/400:ℝ)) →
  (∀ a ∈ u, ∀ b ∈ u, a < b → shortEnd a < b) →
  (u.card:ℝ) ≤ Y^(13/25:ℝ)

private theorem phi_range : 1615/1000 < phi ∧ phi < 13/8 := by
  unfold phi
  constructor <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]

private theorem power_gap {p : ℝ} (hp : 0 < p) :
    p^phi + phi * p^(phi-1) ≤ (p+1)^phi := by
  have hb := one_add_mul_self_le_rpow_one_add (s := 1/p) (by have := one_div_pos.mpr hp; linarith : -(1:ℝ) ≤ 1/p)
    Real.one_lt_goldenRatio.le
  change 1 + phi * (1/p) ≤ (1+1/p)^phi at hb
  have hm := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hp.le phi)
  rw [← Real.mul_rpow hp.le (by positivity), show p*(1+1/p) = p+1 by field_simp] at hm
  rw [Real.rpow_sub_one hp.ne']
  linarith only [hm, show p^phi*(1+phi*(1/p)) = p^phi+phi*(p^phi/p) by ring]

private theorem eventually_room : ∀ᶠ p : ℝ in atTop,
    (↑⌈p^phi⌉₊:ℝ) + (↑⌈p^phi⌉₊:ℝ)^(3/8:ℝ) + 1 < (p+1)^phi := by
  let e := phi - 1 - phi*(3/8 : ℝ)
  have he : 0 < e := by dsimp [e]; linarith [phi_range.1]
  filter_upwards [eventually_ge_atTop (1:ℝ), (tendsto_rpow_atTop he).eventually
    (eventually_ge_atTop (8:ℝ))] with p hp hbig
  have hpos : 0 < p := by linarith
  have hpow := Real.one_le_rpow hp Real.goldenRatio_pos.le
  change 1 ≤ p^phi at hpow
  have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg hpos.le phi)
  have ha : (↑⌈p^phi⌉₊:ℝ) ≤ 2*p^phi := by linarith
  have h := Real.rpow_le_rpow (Nat.cast_nonneg _) ha (by norm_num : (0:ℝ) ≤ 3/8)
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hpos.le] at h
  have htwo : (2:ℝ)^(3/8:ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (3/8:ℝ) ≤ 1)
  have hu := Real.one_le_rpow hp (show 0 ≤ phi*(3/8:ℝ) by have := phi_range.1; linarith)
  have heq : p^e * p^(phi*(3/8:ℝ)) = p^(phi-1) := by rw [← Real.rpow_add hpos]; congr 1; dsimp [e]; ring
  have hgap := power_gap hpos
  have hscale := mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hpos.le (phi*(3/8:ℝ)))
  rw [heq] at hscale
  nlinarith only [hgap,h,hceil,hscale,hu,
    mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hpos.le (phi*(3/8:ℝ))),
    mul_le_mul_of_nonneg_right (show 1 ≤ phi from Real.one_lt_goldenRatio.le)
      (Real.rpow_nonneg hpos.le (phi-1))]

private theorem band_top {X : ℝ} (hx : 1 ≤ X) {p : ℕ} (hp : (p:ℝ) ≤ 4*X) :
    ((p:ℝ)+1)^phi ≤ 16 * X^phi := by
  have h5 : (5:ℝ)^phi ≤ 16 := by
    apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg (by norm_num) _) (by norm_num)
      (by norm_num : (0:ℝ) < 3)).mp
    rw [← Real.rpow_mul (by norm_num)]
    calc
      _ ≤ (5:ℝ)^(5:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [phi_range.2])
      _ ≤ _ := by norm_num
  have hb := Real.rpow_le_rpow (show 0 ≤ (p:ℝ)+1 by positivity)
    (show (p:ℝ)+1 ≤ 5*X by linarith) (show 0 ≤ phi from Real.goldenRatio_pos.le)
  rw [Real.mul_rpow (by norm_num) (by linarith)] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg (by linarith) _))

theorem fewPoor_of_exceptional (he : Exceptional) : FewPoor := by
  classical
  obtain ⟨P,hP⟩ := eventually_atTop.1 eventually_room
  filter_upwards [eventually_ge_atTop P, eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (show 0 < phi from Real.goldenRatio_pos)).eventually he] with X hPX hX hE
  intro s hs
  let Y := X^phi
  have hx : 0 < X := by linarith
  let bad := s.filter (fun p : ℕ => ((children X p).card:ℝ) < X^(3/5:ℝ))
  have room (p : ℕ) (hp : p ∈ s) : shortEnd (start p) + 1 < ((p:ℝ)+1)^phi :=
    hP p (hPX.trans (hs p hp).2.1)
  have lower (p : ℕ) (hp : p ∈ s) : Y ≤ (start p:ℝ) :=
    (Real.rpow_le_rpow hx.le (hs p hp).2.1 (show 0 ≤ phi from Real.goldenRatio_pos.le)).trans (Nat.le_ceil _)
  have ord {a b : ℕ} (ha : a ∈ s) (hab : a < b) : shortEnd (start a) < start b := by
    have hbase : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
    have hpow := Real.rpow_le_rpow (by positivity) hbase (show 0 ≤ phi from Real.goldenRatio_pos.le)
    exact (by linarith [room a ha] : shortEnd (start a) < ((a:ℝ)+1)^phi) |>.trans_le (hpow.trans (Nat.le_ceil _))
  have selfle (a : ℕ) : (a:ℝ) ≤ shortEnd a := by dsimp [shortEnd]; exact le_add_of_nonneg_right (by positivity)
  have hinj : Set.InjOn start (↑bad : Set ℕ) := by
    intro a ha b hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hh := ord (mem_filter.mp ha).1 hlt
      rw [hab] at hh
      exact hh.not_ge (selfle _)
    · have hh := ord (mem_filter.mp hb).1 hgt
      rw [hab] at hh
      exact hh.not_ge (selfle _)
  have hbound := hE (bad.image start) (by
    intro m hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    obtain ⟨hps,hbad⟩ := mem_filter.mp hp
    have htop := (by linarith [room p hps] : shortEnd (start p) ≤ ((p:ℝ)+1)^phi).trans
      (band_top hX (hs p hps).2.2)
    have hsub : sample (start p) ⊆ children X p := by
      intro q hq
      obtain ⟨hq',hmq⟩ := mem_filter.mp hq
      obtain ⟨hfloor,hprime⟩ := Nat.mem_primesLE.mp hq'
      have hnonneg := (Nat.cast_nonneg (start p) : (0:ℝ) ≤ ↑(start p)).trans (selfle _)
      have hqend := (Nat.le_floor_iff hnonneg).mp hfloor
      have hmq' : (start p:ℝ) ≤ q := by exact_mod_cast hmq.le
      apply mem_filter.mpr
      refine ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (by positivity)).mpr (hqend.trans htop),hprime⟩,
        (lower p hps).trans hmq', (Nat.le_ceil _).trans hmq', ?_⟩
      linarith [room p hps]
    refine ⟨lower p hps,htop,lt_of_le_of_lt (by exact_mod_cast Finset.card_le_card hsub) (hbad.trans_le ?_)⟩
    rw [← Real.rpow_mul hx.le]
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith [phi_range.1])) (by
    intro a ha b hb hab
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    have hpq : p < q := by
      by_contra! hle
      have h := Nat.ceil_mono (Real.rpow_le_rpow (Nat.cast_nonneg q) (show (q:ℝ) ≤ (p:ℝ) by exact_mod_cast hle)
        (show 0 ≤ phi from Real.goldenRatio_pos.le))
      exact hab.not_ge h
    exact ord (mem_filter.mp hp).1 hpq)
  rw [card_image_iff.mpr hinj] at hbound
  refine hbound.trans ?_
  rw [← Real.rpow_mul hx.le]
  exact Real.rpow_le_rpow_of_exponent_le hX (by linarith [phi_range.2])

/-- Lemma 10 of K. Matomäki, *Prime-representing functions*, p. 313,
at γ=3/8 and ε=1/100. Each integer interval is counted using the primes
strictly above its left endpoint, exactly as in the difference of π values. -/
def Matomaki10 : Prop := ∃ c > (0:ℝ), ∃ D > (0:ℝ), ∀ᶠ Z : ℝ in atTop,
  ∀ u : Finset ℕ,
  (∀ m ∈ u, Z ≤ m ∧ shortEnd m ≤ 2*Z ∧
    ((sample m).card:ℝ) ≤ c * (m:ℝ)^(3/8:ℝ) / Real.log m) →
  (∀ a ∈ u, ∀ b ∈ u, a < b → shortEnd a < b) →
  (u.card:ℝ) ≤ D*Z^(51/100:ℝ)

private def bandBound (u : Finset ℕ) (a b M : ℝ) : Prop :=
  ∀ t ⊆ u, (∀ p ∈ t, a ≤ (p:ℝ) ∧ shortEnd p ≤ b) → (t.card:ℝ) ≤ M

private theorem split_bound {u : Finset ℕ} {a b d M N : ℝ}
    (hsep : ∀ i ∈ u, ∀ j ∈ u, i < j → shortEnd i < j)
    (left : bandBound u a b M) (right : bandBound u b d N) :
    bandBound u a d (M+N+1) := by
  classical
  intro t ht htd
  let lo := t.filter fun p : ℕ => (p:ℝ) < b
  let hi := t \ lo
  have hlot : lo ⊆ t := filter_subset _ _
  have hhit : hi ⊆ t := sdiff_subset
  have hR := right hi (hhit.trans ht) (by
    intro p hp
    obtain ⟨hpt,hpnot⟩ := mem_sdiff.mp hp
    exact ⟨le_of_not_gt (fun hlt => hpnot (mem_filter.mpr ⟨hpt,hlt⟩)),(htd p hpt).2⟩)
  have hL : (lo.card:ℝ) ≤ M+1 := by
    by_cases hne : lo.Nonempty
    · let m := lo.max' hne
      have hm : m ∈ lo := max'_mem lo hne
      have hmax := (mem_filter.mp hm).2
      have hpad := left (lo.erase m) ((erase_subset _ _).trans (hlot.trans ht)) (by
        intro p hp
        obtain ⟨hnep,hpl⟩ := mem_erase.mp hp
        have hpm : p < m := lt_of_le_of_ne (le_max' _ _ hpl) hnep
        exact ⟨(htd p (hlot hpl)).1, ((hsep p (ht (hlot hpl)) m (ht (hlot hm)) hpm).trans hmax).le⟩)
      have heq : ((lo.erase m).card:ℝ)+1 = lo.card := by exact_mod_cast card_erase_add_one hm
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp only [Finset.card_empty,Nat.cast_zero]
      have hn := left ∅ (Finset.empty_subset _) (by simp)
      simp only [Finset.card_empty,Nat.cast_zero] at hn
      linarith
  have heq : (hi.card:ℝ)+lo.card = t.card := by exact_mod_cast card_sdiff_add_card_eq_card hlot
  linarith

theorem exceptional_of_matomaki (h : Matomaki10) : Exceptional := by
  classical
  obtain ⟨c,hc,D,hD,h⟩ := h
  obtain ⟨T,hT⟩ := eventually_atTop.1 h
  obtain ⟨P,hP⟩ := eventually_atTop.1 ((isLittleO_log_rpow_atTop (r := (1/400:ℝ))
    (by norm_num)).bound hc)
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop P, eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100)).eventually
      (eventually_ge_atTop (64*D+3))] with Y hYT hYP hY hbig
  intro u hu hsep
  have hy : 0 < Y := by linarith
  let B := 16*D*Y^(51/100:ℝ)
  have half (Z : ℝ) (hz : Y ≤ Z) (hz' : Z ≤ 16*Y) : bandBound u Z (2*Z) B := by
    intro t ht htz
    have hcount := hT Z (hYT.trans hz) t (by
      intro m hm
      obtain ⟨hmin,_,hpoor⟩ := hu m (ht hm)
      have hm1 : 1 < (m:ℝ) := by linarith
      have hlog := Real.log_pos hm1
      have hslow := hP m (hYP.trans hmin)
      simp only [Real.norm_eq_abs, abs_of_pos hlog,
        abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hm1) _)] at hslow
      have heq : (m:ℝ)^(149/400:ℝ)*(m:ℝ)^(1/400:ℝ) = (m:ℝ)^(3/8:ℝ) := by
        rw [← Real.rpow_add (zero_lt_one.trans hm1)]; norm_num
      have hcalc : (m:ℝ)^(149/400:ℝ) ≤ c*(m:ℝ)^(3/8:ℝ)/log m := by
        apply (le_div_iff₀ hlog).mpr
        calc
          _ ≤ (m:ℝ)^(149/400:ℝ)*(c*(m:ℝ)^(1/400:ℝ)) :=
            mul_le_mul_of_nonneg_left hslow (by positivity)
          _ = _ := by rw [← heq]; ring
      exact ⟨(htz m hm).1,(htz m hm).2,hpoor.le.trans
        ((Real.rpow_le_rpow hy.le hmin (by norm_num)).trans hcalc)⟩) (by
      intro i hi j hj hij
      exact hsep i (ht hi) j (ht hj) hij)
    have hfactor : (16:ℝ)^(51/100:ℝ) ≤ 16 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤16)
        (by norm_num : (51/100:ℝ) ≤ 1)
    refine hcount.trans ?_
    dsimp [B]
    calc
      _ ≤ D*(16*Y)^(51/100:ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hy.le.trans hz) hz' (by norm_num)) hD.le
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num) hy.le]
        nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfactor hD.le)
          (Real.rpow_nonneg hy.le (51/100:ℝ))]
  have h1 := half Y le_rfl (by linarith)
  have h2 := half (2*Y) (by linarith) (by linarith)
  have h3 := half (4*Y) (by linarith) (by linarith)
  have h4 := half (8*Y) (by linarith) (by linarith)
  rw [show 2*(2*Y) = 4*Y by ring] at h2
  rw [show 2*(4*Y) = 8*Y by ring] at h3
  rw [show 2*(8*Y) = 16*Y by ring] at h4
  have htotal := split_bound hsep (split_bound hsep h1 h2) (split_bound hsep h3 h4) u
    (by rfl) (fun m hm => ⟨(hu m hm).1,(hu m hm).2.1⟩)
  have hscale : Y^(1/100:ℝ)*Y^(51/100:ℝ) = Y^(13/25:ℝ) := by
    rw [← Real.rpow_add hy]; norm_num
  dsimp [B] at htotal
  have hlarge := mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hy.le (51/100:ℝ))
  rw [hscale] at hlarge
  linarith [Real.one_le_rpow (by linarith : 1 ≤ Y) (by norm_num : (0:ℝ) ≤ 51/100)]

/-- The expansion input of the accepted reduction follows from a single
fixed-parameter instance of the published dyadic estimate. -/
theorem expansion_of_matomaki (h : Matomaki10) : OMA.R_oeis_a382261_R1.H2 :=
  expand (fewPoor_of_exceptional (exceptional_of_matomaki h))

end
end GoldenExpansion
