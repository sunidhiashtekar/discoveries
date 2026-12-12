import OMAReductions.R_mo_370280_R1_H1_R1

namespace ChebyshevSplit

open Polynomial OMA.S_mo_370280

private theorem adjacent (R : Type*) [CommRing R] (k : ℕ) :
    (Chebyshev.T R ((k:ℤ)+1))^2 + (Chebyshev.T R k)^2
      - 2*X*Chebyshev.T R ((k:ℤ)+1)*Chebyshev.T R k = 1-X^2 := by
  induction k with
  | zero => simp; ring
  | succ k ih =>
    push_cast
    rw [show (k:ℤ)+1+1 = k+2 by ring,Chebyshev.T_add_two]
    linear_combination ih

private theorem odd_squares (R : Type*) [CommRing R] (k : ℕ) :
    (Chebyshev.T R ((k:ℤ)+1) - Chebyshev.T R k)^2 =
        (X-1)*(Chebyshev.T R (2*(k:ℤ)+1)-1) ∧
    (Chebyshev.T R ((k:ℤ)+1) + Chebyshev.T R k)^2 =
        (X+1)*(Chebyshev.T R (2*(k:ℤ)+1)+1) := by
  have h := Chebyshev.T_mul_T R ((k:ℤ)+1) k
  rw [show (k:ℤ)+1+k = 2*k+1 by ring,show (k:ℤ)+1-k=1 by ring,Chebyshev.T_one] at h
  constructor
  · linear_combination adjacent R k + (X-1)*h
  · linear_combination adjacent R k + (X+1)*h

private theorem specialization (q n : ℕ) (c : ℤ) (s : ZMod q) (hs : s*s = (c : ZMod q))
    (hr : (chebyshevValue c n).re ≡ 1 [ZMOD q]) (hi : (chebyshevValue c n).im ≡ -1 [ZMOD q]) :
    (Chebyshev.T (ZMod q) n).eval (1+s) = 1-s := by
  let f : ℤ√c →+* ZMod q := Zsqrtd.lift ⟨s,hs⟩
  have evalInteger : chebyshevValue c n = (Chebyshev.T (ℤ√c) n).eval (⟨1,1⟩ : ℤ√c) := by
    rw [chebyshevValue, aeval_def, ← eval_map, Chebyshev.map_T]
  have harg : f (⟨1,1⟩ : ℤ√c) = 1+s := by change (1:ℤ)+(1:ℤ)*s = _; simp
  have heval : f (chebyshevValue c n) = (Chebyshev.T (ZMod q) n).eval (1+s) := by
    rw [evalInteger,← eval_map_apply,Chebyshev.map_T,harg]
  rw [← heval]
  change ((chebyshevValue c n).re : ZMod q) + ((chebyshevValue c n).im : ZMod q)*s = _
  rw [(ZMod.intCast_eq_intCast_iff _ 1 q).mpr hr,(ZMod.intCast_eq_intCast_iff _ (-1) q).mpr hi]
  push_cast
  ring

private theorem commutes (R : Type*) [CommRing R] (x : R) (m n : ℕ) :
    (Chebyshev.T R m).eval ((Chebyshev.T R n).eval x) =
      (Chebyshev.T R n).eval ((Chebyshev.T R m).eval x) := by
  rw [← eval_comp,← Chebyshev.T_mul,mul_comm,Chebyshev.T_mul,eval_comp]

end ChebyshevSplit

open Polynomial OMA.S_mo_370280 in
theorem OMA.solution : OMA.R_mo_370280_R1_H1_R1.H1 := by
  intro q n c s hs hn hr hi
  have hx := ChebyshevSplit.specialization q n c s hs hr hi
  have hy := ChebyshevSplit.specialization q n c (-s) (by simpa using hs) hr hi
  simp only [sub_neg_eq_add,← sub_eq_add_neg] at hy
  obtain ⟨k,rfl⟩ := hn
  have h := ChebyshevSplit.odd_squares (ZMod q) k
  have hcast : ((2*k+1 : ℕ) : ℤ) = 2*(k:ℤ)+1 := by push_cast; ring
  rw [hcast] at hx hy
  have hm := congrArg (Polynomial.eval (1+s)) h.1
  have hp := congrArg (Polynomial.eval (1+s)) h.2
  simp only [eval_pow,eval_sub,eval_add,eval_mul,eval_one,eval_X,hx] at hm hp
  refine ⟨?_,?_,?_⟩
  · rw [isSquare_iff_exists_sq]
    exact ⟨_,by rw [hm,← hs]; ring⟩
  · rw [isSquare_iff_exists_sq]
    exact ⟨_,by rw [hp,← hs]; ring⟩
  · intro m
    have hf (x y : ZMod q) (he : (Chebyshev.T (ZMod q) (2*(k:ℤ)+1)).eval x = y)
        (h : (Chebyshev.T (ZMod q) m).eval x = 1) : (Chebyshev.T (ZMod q) m).eval y = 1 := by
      rw [← he,← hcast,ChebyshevSplit.commutes,h,Chebyshev.T_eval_one]
    exact ⟨hf _ _ hx,hf _ _ hy⟩
