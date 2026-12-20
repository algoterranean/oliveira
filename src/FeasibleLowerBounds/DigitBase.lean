module
public import FeasibleLowerBounds.WordStandard
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Algebra.Order.Sub.Basic
public import Mathlib.Tactic.Ring

/-! Arithmetic hypotheses for the binary interpretation. The shift, length and smash equations follow Jeřábek, Definition 2.1. The order and semiring structure and truncated subtraction are explicit here. -/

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

/-- Numeric operations on a possibly nonstandard discretely ordered semiring. -/
structure Base (R : Type) [CommSemiring R] [LinearOrder R] where
  len : R → R
  shr : R → R → R
  smash : R → R → R
  succ : ∀ {x y : R}, x < y ↔ x + 1 ≤ y
  first : ∀ x, shr x 0 = x
  digit : ∀ x i, shr x i = 2 * shr x (i+1) ∨ shr x i = 2 * shr x (i+1) + 1
  empty : len 0 = 0
  more : ∀ {x}, x ≠ 0 → len x = len (shr x 1) + 1
  start : smash 0 1 = 1
  double : ∀ {x}, x ≠ 0 → smash x 1 = 2 * smash (shr x 1) 1
  product : ∀ x {y}, y ≠ 0 → smash x y = smash x 1 * smash x (shr y 1)

variable (B : Base R)
def half (x : R) := B.shr x 1
def scale (x : R) := B.smash x 1
def odd (x i : R) := B.shr x i = 2 * B.shr x (i+1) + 1

/-- Codes for unary terms with parameters. Used to guard every application of induction.
The only subtraction allowed here is predecessor. -/
inductive Basic : (R → R) → Prop where
  | arg : Basic id
  | param (c : R) : Basic (fun _ => c)
  | add {f g} : Basic f → Basic g → Basic (fun x => f x + g x)
  | mul {f g} : Basic f → Basic g → Basic (fun x => f x * g x)
  | pred {f} : Basic f → Basic (fun x => f x - 1)
  | len {f} : Basic f → Basic (fun x => B.len (f x))
  | shr {f g} : Basic f → Basic g → Basic (fun x => B.shr (f x) (g x))
  | smash {f g} : Basic f → Basic g → Basic (fun x => B.smash (f x) (g x))

inductive Formula : (R → Prop) → Prop where
  | eq {f g} : Basic B f → Basic B g → Formula (fun x => f x = g x)
  | lt {f g} : Basic B f → Basic B g → Formula (fun x => f x < g x)
  | le {f g} : Basic B f → Basic B g → Formula (fun x => f x ≤ g x)
  | conj {p q} : Formula p → Formula q → Formula (fun x => p x ∧ q x)
  | imp {p q} : Formula p → Formula q → Formula (fun x => p x → q x)
  | neg {p} : Formula p → Formula (fun x => ¬ p x)

def Induction : Prop :=
  ∀ {p : R → Prop}, Formula B p → p 0 →
    (∀ x, x ≠ 0 → p (half B x) → p x) → ∀ x, p x

theorem Basic.scale {f : R → R} (h : Basic B f) :
    Basic B (fun x => Digits.scale B (f x)) := h.smash (.param 1)

theorem Basic.half {f : R → R} (h : Basic B f) :
    Basic B (fun x => Digits.half B (f x)) := h.shr (.param 1)

include B
theorem Base.discrete {x y : R} : x < y + 1 ↔ x ≤ y := by
  rw [B.succ,add_le_add_iff_right]

theorem Base.one_le {x : R} : 1 ≤ x ↔ 0 < x := by
  rw [B.succ,zero_add]

theorem Base.cases (x : R) : x = 2 * half B x ∨ x = 2 * half B x + 1 := by
  simpa [half,B.first] using B.digit x 0


/-- Build a derivation in the small formula grammar. Failure to express a predicate
as an open formula leaves a goal. -/
macro "binary_formula" : tactic => `(tactic|
  repeat' first
    | apply Formula.conj
    | apply Formula.neg
    | apply Formula.imp
    | apply Formula.eq
    | apply Formula.lt
    | apply Formula.le
    | apply Basic.arg
    | apply Basic.param
    | apply Basic.add
    | apply Basic.mul
    | apply Basic.pred
    | apply Basic.len
    | apply Basic.shr
    | apply Basic.smash)

end Digits

end Word

end Internal
end FeasibleLowerBounds
