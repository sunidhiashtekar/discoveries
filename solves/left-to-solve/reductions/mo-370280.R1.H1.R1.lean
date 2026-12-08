import OMAReductions.R_mo_370280_R1

/-!
For a split prime factor q of a squarefree candidate, specialize the target
at both roots of c in F_q. A passing odd Chebyshev index exchanges 1+s and 1-s.
This forces two quadratic residues and agreement of every return to the trace 1.
The restrictions do not require knowing the candidate's complementary factor.
-/

namespace OMA.R_mo_370280_R1_H1_R1

open Polynomial OMA.S_mo_370280

def H1 : Prop :=
  ∀ (q n : ℕ) (c : ℤ) (s : ZMod q), s*s = (c : ZMod q) → Odd n →
    (chebyshevValue c n).re ≡ 1 [ZMOD q] → (chebyshevValue c n).im ≡ -1 [ZMOD q] →
    IsSquare (-(c : ZMod q)) ∧ IsSquare (4-(c : ZMod q)) ∧
    ∀ k : ℕ, (Chebyshev.T (ZMod q) k).eval (1+s) = 1 ↔
      (Chebyshev.T (ZMod q) k).eval (1-s) = 1

def H2 : Prop :=
  ∀ n : ℕ, Odd n → Squarefree n → ¬IsSquare n → ¬n.Prime →
    let c : ℤ := leastNonResidue n
    (∀ q : ℕ, q.Prime → q ∣ n → ∀ s : ZMod q, s*s = (c : ZMod q) →
      IsSquare (-(c : ZMod q)) ∧ IsSquare (4-(c : ZMod q)) ∧
      ∀ k : ℕ, (Chebyshev.T (ZMod q) k).eval (1+s) = 1 ↔
        (Chebyshev.T (ZMod q) k).eval (1-s) = 1) →
    ¬ ((chebyshevValue c n).re ≡ 1 [ZMOD n] ∧ (chebyshevValue c n).im ≡ -1 [ZMOD n])

theorem main : H1 → H2 → OMA.R_mo_370280_R1.H1 := by
  intro h1 h2 n hn hsf hns hc hpass
  have ht := (ChebyshevPrimeTest.squarefree_test hn hsf).mpr hpass
  apply h2 n hn hsf hns hc _ ht
  intro q hq hd s hs
  have hcast : (q : ℤ) ∣ (n : ℤ) := by exact_mod_cast hd
  exact h1 q n _ s hs hn (ht.1.of_dvd hcast) (ht.2.of_dvd hcast)

end OMA.R_mo_370280_R1_H1_R1
