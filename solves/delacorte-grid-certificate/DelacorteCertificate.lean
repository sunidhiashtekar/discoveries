import OMAStatements.S_oeis_a261176

/-! A smaller score for one grid refutes the conjectured table. Labels may be
specified by an array in row-major order. The inverse array indexes cells by
label, allowing injectivity to be checked in linear time. -/

namespace DelacorteCertificate
open OMA.S_oeis_a261176

def layout (n : ℕ) (grid : Array ℕ) (p : Fin n × Fin n) : ℕ :=
  grid[n * p.1.val + p.2.val]?.getD 0

theorem upperOfLayout {n : ℕ} (hn : 1 ≤ n)
    (grid inverse : Array ℕ)
    (hlabels : ∀ p, 1 ≤ layout n grid p ∧ layout n grid p ≤ n^2)
    (hinv : ∀ p : Fin n × Fin n,
      inverse[layout n grid p - 1]?.getD 0 = n * p.1.val + p.2.val) :
    a n ≤ cost n (layout n grid) := by
  have hi : Function.Injective (layout n grid) := by
    intro p q he
    have hpq := (hinv p).symm.trans ((congrArg (fun v : ℕ => inverse[v-1]?.getD 0) he).trans (hinv q))
    have hm := congrArg (· % n) hpq
    have hd := congrArg (· / n) hpq
    simp [Nat.mod_eq_of_lt p.2.isLt, Nat.mod_eq_of_lt q.2.isLt] at hm
    simp [Nat.mul_add_div (Nat.zero_lt_of_lt hn), Nat.div_eq_of_lt p.2.isLt, Nat.div_eq_of_lt q.2.isLt] at hd
    exact Prod.ext (Fin.ext hd) (Fin.ext hm)
  exact Nat.sInf_le (s := {c | ∃ f : Fin n × Fin n → ℕ, Function.Injective f ∧
    (∀ p, 1 ≤ f p ∧ f p ≤ n ^ 2) ∧ c = cost n f}) ⟨_, hi, hlabels, rfl⟩

theorem refuteOfScore {n : ℕ} (hn : 1 ≤ n) (hb : n ≤ 23)
    (grid inverse : Array ℕ)
    (hlabels : ∀ p, 1 ≤ layout n grid p ∧ layout n grid p ≤ n^2)
    (hinv : ∀ p : Fin n × Fin n,
      inverse[layout n grid p - 1]?.getD 0 = n * p.1.val + p.2.val)
    (hcost : cost n (layout n grid) < data.getD (n - 1) 0) :
    ¬ (type_of% @OMA.S_oeis_a261176.main) := by
  intro h
  exact (h n hn hb).not_lt ((upperOfLayout hn grid inverse hlabels hinv).trans_lt hcost)

/- The 11 × 11 grid from Al Zimmermann's Delacorte contest final report.
   https://web.archive.org/web/20160120122220/http://azspcs.com/Contest/DelacorteNumbers/FinalReport
   The table in the original conjecture gives the smaller value 429467. -/
private def archiveGrid : Array ℕ :=
  #[71, 1, 37, 111, 3, 9, 38, 57, 19, 103, 83,
    97, 31, 74, 93, 27, 81, 114, 76, 95, 69, 23,
    61, 62, 39, 117, 6, 54, 18, 45, 92, 46, 115,
    13, 87, 78, 65, 36, 108, 90, 30, 15, 75, 5,
    29, 26, 52, 12, 24, 72, 120, 60, 99, 50, 25,
    58, 116, 104, 32, 96, 48, 40, 20, 100, 10, 33,
    94, 91, 8, 64, 84, 63, 80, 105, 66, 110, 55,
    47, 2, 4, 16, 112, 42, 70, 88, 44, 22, 11,
    43, 86, 82, 28, 56, 21, 102, 35, 51, 85, 121,
    107, 41, 106, 118, 14, 98, 68, 34, 77, 67, 79,
    89, 113, 53, 59, 7, 49, 119, 17, 109, 73, 101]

private def archiveInverse : Array ℕ :=
  #[1, 78, 4, 79, 43, 26, 114, 68, 5, 64, 87,
    47, 33, 103, 41, 80, 117, 28, 8, 62, 93, 86,
    21, 48, 54, 45, 15, 91, 44, 40, 12, 58, 65,
    106, 95, 37, 2, 6, 24, 61, 100, 82, 88, 85,
    29, 31, 77, 60, 115, 53, 96, 46, 112, 27, 76,
    92, 7, 55, 113, 51, 22, 23, 71, 69, 36, 74,
    108, 105, 20, 83, 0, 49, 119, 13, 42, 18, 107,
    35, 109, 72, 16, 90, 10, 70, 97, 89, 34, 84,
    110, 39, 67, 30, 14, 66, 19, 59, 11, 104, 52,
    63, 120, 94, 9, 57, 73, 101, 99, 38, 118, 75,
    3, 81, 111, 17, 32, 56, 25, 102, 116, 50, 98]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem archiveScore : cost 11 (layout 11 archiveGrid) = 429647 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem archiveUpper : a 11 ≤ 429647 := by
  rw [← archiveScore]
  exact upperOfLayout (by decide) archiveGrid archiveInverse (by decide +kernel) (by decide +kernel)

end DelacorteCertificate
