module
public import FeasibleLowerBounds.RecursionBase
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Fin

/-! A three-way numerical choice term and the recurrence for the complement of the low bits. No subtraction or comparison symbols are used. -/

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
def scale (x : Term n) : Term n := .smash x .one
def cases : Term 4 :=
  .limited (.arg 0) (.arg 3) (.arg 4) (.add (.add (.arg 1) (.arg 2)) (.arg 3))
def select (x a b c : Term n) : Term n := .comp cases ![x,a,b,c]
def update : Term 3 :=
  let z := shr (.arg 2) (.len (.arg 0))
  let d := scale (.arg 0)
  .add (.arg 1) (select z d d .zero)
def reverse : Term 2 := .limited .zero update update (.scale (.arg 0))
def flip (x b : Term n) := comp reverse ![b,x]
end Term

namespace Model

theorem select_eval (x a b c : Term n) (v : Vec R n) :
    J.run (.select x a b c) v =
      J.run Term.cases (push (J.run x v) ![J.run a v,J.run b v,J.run c v]) := by
  rw [Term.select,J.comp]
  apply congrArg (J.run _)
  funext i
  fin_cases i <;> rfl

theorem cases_zero (a b c : R) : J.run Term.cases (push 0 ![a,b,c]) = a := by
  unfold Term.cases
  rw [J.start,J.arg]
  · rfl
  · simp only [J.arg,J.add]
    change a ≤ a + b + c
    exact le_self_add.trans le_self_add

theorem cases_even {x : R} (hx : x ≠ 0) (a b c : R) :
    J.run Term.cases (push (2*x) ![a,b,c]) = b := by
  unfold Term.cases
  rw [J.even _ _ _ _ x _ hx,J.arg]
  · rfl
  · simp only [J.arg,J.add]
    change b ≤ a + b + c
    exact le_add_self.trans le_self_add

theorem cases_odd (x a b c : R) :
    J.run Term.cases (push (2*x+1) ![a,b,c]) = c := by
  unfold Term.cases
  rw [J.odd,J.arg]
  · rfl
  · simp only [J.arg,J.add]
    change c ≤ a + b + c
    exact le_add_self

def invBit (q d : R) := J.run Term.cases (push q ![d,d,0])

theorem inv_even (q d : R) : J.invBit (2*q) d = d := by
  by_cases h : q = 0
  · rw [h,mul_zero,invBit,J.cases_zero]
  · exact J.cases_even h _ _ _

theorem inv_odd (q d : R) : J.invBit (2*q+1) d = 0 := J.cases_odd q _ _ _

theorem inv_le (q d : R) : J.invBit q d ≤ d := by
  rcases B.cases q with e|e
  · rw [e,J.inv_even]
  · rw [e,J.inv_odd]
    exact zero_le

def rev (x b : R) := J.run Term.reverse (push b ![x])

theorem flip_eval (x b : Term n) (v : Vec R n) :
    J.run (.flip x b) v = J.rev (J.run x v) (J.run b v) := by
  rw [Term.flip,J.comp,rev]
  apply congrArg (J.run _)
  funext i
  fin_cases i <;> rfl

theorem rev_zero (x : R) : J.rev x 0 = 0 := by
  rw [rev,Term.reverse,J.start,J.zero]
  rw [J.zero]
  exact zero_le

theorem rev_le (x b : R) : J.rev x b ≤ scale B b := by
  apply le_trans (J.bound .zero Term.update Term.update (.scale (.arg 0)) (push b ![x]))
  rw [Term.scale,J.smash,J.one,J.arg]
  exact le_rfl

theorem step_value (x y z : R) : J.run Term.update (push y (push z ![x])) =
    z + J.invBit (B.shr x (B.len y)) (scale B y) := by
  simp only [Term.update,J.add,J.arg,J.select_eval,J.shr,J.len,Term.scale,J.smash,
    J.one,J.zero]
  rfl

theorem rev_step (x : R) {b} (hb : b ≠ 0) : J.rev x b =
    J.rev x (half B b) + J.invBit (B.shr x (B.len (half B b))) (scale B (half B b)) := by
  rw [rev,Term.reverse,J.step _ _ _ b _ hb,J.step_value]
  · rfl
  · rw [J.step_value,Term.scale,J.smash,J.one,J.arg]
    change J.rev x (half B b) + _ ≤ scale B b
    rw [B.scale_step hb,two_mul]
    exact add_le_add (J.rev_le _ _) (J.inv_le _ _)

end Model

end Recursion

end Digits

end Word

end Internal
end FeasibleLowerBounds
