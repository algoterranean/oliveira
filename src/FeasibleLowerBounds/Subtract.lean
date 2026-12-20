module
public import FeasibleLowerBounds.ComplementProof

/-! Comparison and truncated subtraction via the carry out of an addition with the complement. The width of x + y suffices even when both inputs are zero. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Word
variable {m n k : ℕ}

namespace Digits
set_option linter.unusedSectionVars false
variable {R : Type} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
  [CanonicallyOrderedAdd R] [_root_.Sub R] [OrderedSub R]

namespace Recursion
variable {B : Base R} (J : Model B)

namespace Term
def adjusted (x y : Term n) := add x (add (flip y (add x y)) one)
def carry (x y : Term n) := shr (adjusted x y) (len (add x y))
def branch (a b c d : Term n) := select (carry b a) d c c
def sub (x y : Term n) :=
  let z := add x y
  let low := flip (flip (adjusted x y) z) z
  select (carry x y) .zero low low
end Term

namespace Model
def adjusted (x y : R) := x + (J.rev y (x + y) + 1)
def carry (x y : R) := B.shr (J.adjusted x y) (B.len (x+y))

theorem balance (x y : R) : J.adjusted x y + y = x + scale B (x+y) := by
  rw [adjusted,add_assoc,J.low (lt_of_le_of_lt le_add_self (J.small (x+y)))]

theorem underflow {x y} (h : x < y) : J.carry x y = 0 := by
  apply J.zero_of_lt
  apply (add_lt_add_iff_right y).mp
  rw [J.balance,add_comm (scale B (x+y))]
  exact add_lt_add_left h _

theorem overflow {x y} (h : y ≤ x) : J.carry x y = 1 := by
  apply J.one_of_range
  · apply (add_le_add_iff_right y).mp
    rw [J.balance,add_comm (scale B (x+y))]
    exact add_le_add_left h _
  · apply lt_of_le_of_lt (le_self_add (b := y))
    rw [J.balance]
    exact add_lt_add_left (lt_of_le_of_lt le_self_add (J.small (x+y))) _

theorem difference {x y} (h : y ≤ x) :
    J.rev (J.rev (J.adjusted x y) (x+y)) (x+y) = x - y := by
  have he := J.recover (J.adjusted x y) (x+y)
  rw [show B.shr _ _ = 1 from J.overflow h,one_mul] at he
  apply add_right_cancel (b := y)
  rw [tsub_add_cancel_of_le h]
  apply add_right_cancel (b := scale B (x+y))
  rw [add_right_comm,he,J.balance]

theorem adjusted_eval (x y : Term n) (v : Vec R n) :
    J.run (.adjusted x y) v = J.adjusted (J.run x v) (J.run y v) := by
  rw [Term.adjusted,J.add,J.add,J.one,J.flip_eval,J.add]
  rfl

theorem carry_eval (x y : Term n) (v : Vec R n) :
    J.run (.carry x y) v = J.carry (J.run x v) (J.run y v) := by
  rw [Term.carry,J.shr,J.adjusted_eval,J.len,J.add]
  rfl

theorem cases_one (a b c : R) : J.run Term.cases (push 1 ![a,b,c]) = c := by
  simpa using J.cases_odd 0 a b c

theorem branch (a b c d : Term n) (v : Vec R n) :
    J.run (.branch a b c d) v = if J.run a v ≤ J.run b v then J.run c v else J.run d v := by
  rw [Term.branch,J.select_eval,J.carry_eval]
  split
  · next h => rw [J.overflow h,J.cases_one]
  · next h => rw [J.underflow (lt_of_not_ge h),J.cases_zero]

theorem sub (x y : Term n) (v : Vec R n) :
    J.run (.sub x y) v = J.run x v - J.run y v := by
  simp only [Term.sub,J.select_eval,J.carry_eval,J.zero,J.flip_eval,J.adjusted_eval,J.add]
  rcases lt_or_ge (J.run x v) (J.run y v) with h|h
  · rw [J.underflow h,J.cases_zero,tsub_eq_zero_of_le h.le]
  · rw [J.overflow h,J.cases_one,J.difference h]

end Model

end Recursion

end Digits

end Word

end Internal
end FeasibleLowerBounds
