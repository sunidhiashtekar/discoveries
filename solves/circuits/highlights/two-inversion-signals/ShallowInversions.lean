import MonotoneCompletion
namespace ShallowInversions
open MonotoneCompletion

abbrev Row := Fin 64
abbrev Pair := Row × Row
def base : List Nat := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]
def neg (a : Nat) := a ^^^ 18446744073709551615
def choices (ws : List Nat) : List Nat :=
  ws ++ ws.flatMap (fun a => ws.flatMap (fun b => [a &&& b, a ||| b]))
def firsts := (choices base).map neg
def seconds (a : Nat) := (choices (base ++ [a, neg a])).map neg

def features (a b : Nat) (p : Row) : Fin 6 ⊕ Bool → Bool
  | .inl i => p.val.testBit i.val
  | .inr false => a.testBit p.val
  | .inr true => b.testBit p.val

def witness (t a b : Nat) (pq : Pair) : Bool :=
  let p := pq.1.val
  let q := pq.2.val
  decide (p &&& q = p) && t.testBit p && !(t.testBit q) &&
    (!(a.testBit p) || a.testBit q) && (!(b.testBit p) || b.testBit q)

def check (t : Nat) (pairs : List Pair) : Bool :=
  firsts.all (fun a => (seconds a).all (fun b => pairs.any (witness t a b)))

theorem exclude {t a b : Nat} {pairs : List Pair} (v : check t pairs = true)
    (ha : a ∈ firsts) (hb : b ∈ seconds a) :
    ¬ ∃ g : (Fin 6 ⊕ Bool → Bool) → Bool, (∀ x y, below x y → g x = true → g y = true) ∧
      ∀ p : Row, g (features a b p) = t.testBit p.val := by
  intro model
  have necessary := (exists_iff (features a b) (fun p : Row => t.testBit p.val)).mp model
  obtain ⟨⟨p,q⟩, _, hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp v a ha) b hb)
  simp only [witness, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true] at hit
  obtain ⟨⟨⟨⟨hsub, hp⟩, hq⟩, hA⟩, hB⟩ := hit
  obtain ⟨i, lo, hi⟩ := necessary p q hp hq
  cases i with
  | inl j =>
    change p.val.testBit j.val = true at lo
    change q.val.testBit j.val = false at hi
    have e := congrArg (fun u : Nat => u.testBit j.val) hsub
    simp [Nat.testBit_and,lo,hi] at e
  | inr bit =>
    cases bit <;> simp only [features] at lo hi
    · simp [lo,hi] at hA
    · simp [lo,hi] at hB

def rows127441 : List Pair := [(2,18),(23,55),(49,57)]
theorem checked127441 : check 1241680679074852076 rows127441 = true := by decide +kernel
#print axioms checked127441

def rows127679 : List Pair := [(1,5),(2,3),(28,30)]
theorem checked127679 : check 13298435416962957319 rows127679 = true := by decide +kernel
#print axioms checked127679

def rows128108 : List Pair := [(7,15),(21,23),(32,33)]
theorem checked128108 : check 4554616783274785408 rows128108 = true := by decide +kernel
#print axioms checked128108
end ShallowInversions
#print axioms ShallowInversions.exclude
