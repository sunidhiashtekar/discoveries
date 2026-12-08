import OMAStatements.S_oeis_a257843

/-!
For a fixed first denominator a, set u = 4a − 89 and v = 89a.
The remaining two denominators satisfy (ub − v)c = vb. Since c > b,
we need only inspect b ≤ 2v/u. The certificate checks the exact quotient
for each possible a and b, obtaining the two requested extremal triples.
-/

namespace EgyptianExtrema
open OMA.S_oeis_a257843

set_option maxRecDepth 10000 in
private theorem checkPairs :
    ∀ a : Fin 67, ∀ b : Fin (2 * (89 * a.val) / (4 * a.val - 89) + 1),
      let v := 89 * a.val
      let t := (4 * a.val - 89) * b.val - v
      let c := v * b.val / t
      23 ≤ a.val → a.val < b.val → 0 < t → v * b.val % t = 0 → b.val < c →
      LexLE 23 690 61410 a.val b.val c ∧ c ≤ 108936 := by
  unfold LexLE
  decide +kernel

private theorem bounds {a b c : ℕ} (s : Sol 89 a b c) :
    LexLE 23 690 61410 a b c ∧ c ≤ 108936 := by
  obtain ⟨ha, hab, hbc, h⟩ := s
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have id : 4*a*b*c = 89*(b*c+a*c+a*b) := by
    have ha' : (a : ℚ) ≠ 0 := by positivity
    have hb' : (b : ℚ) ≠ 0 := by positivity
    have hc' : (c : ℚ) ≠ 0 := by positivity
    field_simp at h
    rw [add_mul] at h
    exact_mod_cast h
  have hlow : 89 < 4*a := by
    by_contra! hh
    have hle := Nat.mul_le_mul_right c (Nat.mul_le_mul_right b hh)
    nlinarith [Nat.mul_pos ha hb]
  have hhigh : a < 67 := by
    by_contra! hh
    have hle := Nat.mul_le_mul_right c (Nat.mul_le_mul_right b (show 268 ≤ 4*a by omega))
    have h₁ := Nat.mul_le_mul_right c hab.le
    have h₂ := Nat.mul_le_mul_left b (show a ≤ c by omega)
    nlinarith [Nat.mul_pos hb hc]
  let u := 4*a-89
  let v := 89*a
  have hu : 0 < u := by dsimp [u]; omega
  have huv : u + 89 = 4*a := by dsimp [u]; omega
  have eq : u*b*c = v*c+v*b := by
    dsimp [v]
    nlinarith [congrArg (fun x : ℕ => x*b*c) huv]
  have hgt : v < u*b := by
    by_contra! hh
    have hle := Nat.mul_le_mul_right c hh
    have hv : 0 < v := by dsimp [v]; omega
    nlinarith [Nat.mul_pos hv hb]
  let t := u*b-v
  have ht : 0 < t := by dsimp [t]; omega
  have htv : t+v=u*b := by dsimp [t]; omega
  have prod : t*c = v*b := by nlinarith [congrArg (fun x : ℕ => x*c) htv]
  have hv : 0 < v := by dsimp [v]; omega
  have hlt : t < v := by
    by_contra! hh
    have hle := Nat.mul_le_mul_right c hh
    have hlt := Nat.mul_lt_mul_of_pos_left hbc hv
    omega
  have hbound : b ≤ 2*v/u := (Nat.le_div_iff_mul_le hu).mpr (by nlinarith only [htv,hlt])
  have hrem : v*b % t = 0 := Nat.mod_eq_zero_of_dvd ⟨c,prod.symm⟩
  have hquot : v*b/t=c := by rw [← prod, Nat.mul_div_cancel_left _ ht]
  have result := checkPairs ⟨a,hhigh⟩ ⟨b,by change b < 2*v/u+1; omega⟩
  change 23 ≤ a → a < b → 0 < t → v*b%t = 0 → b < v*b/t →
    LexLE 23 690 61410 a b (v*b/t) ∧ v*b/t ≤ 108936 at result
  rw [hquot] at result
  exact result (by omega) hab ht hrem hbc

end EgyptianExtrema

open OMA.S_oeis_a257843

theorem OMA.solution : type_of% @OMA.S_oeis_a257843.main := by
  have first : Sol 89 23 690 61410 := by norm_num [Sol]
  have last : Sol 89 24 306 108936 := by norm_num [Sol]
  have least : ∀ a b c, Sol 89 a b c → LexLE 23 690 61410 a b c :=
    fun _ _ _ h => (EgyptianExtrema.bounds h).1
  have greatest : ∀ a b c, Sol 89 a b c → c ≤ 108936 :=
    fun _ _ _ h => (EgyptianExtrema.bounds h).2
  exact ⟨⟨first,least⟩,⟨last,greatest⟩,23,690,61410,24,306,108936,
    ⟨first,least⟩,⟨last,greatest⟩,by decide⟩
