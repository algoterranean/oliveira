module
public import FeasibleLowerBounds.RecursionResult

/-! Starting arithmetic for the one-sorted proof. This is the six-axiom open-induction base in Jeřábek, Appendix A. No order, semiring or cancellation properties are imposed on the operations. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Word
variable {m n k : ℕ}

namespace Bootstrap
set_option linter.unusedSectionVars false
variable {R : Type} [Zero R] [Add R] [Mul R] [LE R]

inductive Polynomial (s : R → R) : (R → R) → Prop where
  | arg : Polynomial s id
  | param (x : R) : Polynomial s (fun _ => x)
  | succ {f} : Polynomial s f → Polynomial s (fun x => s (f x))
  | add {f g} : Polynomial s f → Polynomial s g → Polynomial s (fun x => f x + g x)
  | mul {f g} : Polynomial s f → Polynomial s g → Polynomial s (fun x => f x * g x)

inductive Open (s : R → R) : (R → Prop) → Prop where
  | eq {f g} : Polynomial s f → Polynomial s g → Open s (fun x => f x = g x)
  | le {f g} : Polynomial s f → Polynomial s g → Open s (fun x => f x ≤ g x)
  | disj {p q} : Open s p → Open s q → Open s (fun x => p x ∨ q x)
  | imp {p q} : Open s p → Open s q → Open s (fun x => p x → q x)

structure Elementary (R : Type) [Zero R] [Add R] [Mul R] [LE R] where
  s : R → R
  az : ∀ x : R, x + 0 = x
  asucc : ∀ x y : R, x + s y = s (x+y)
  mz : ∀ x : R, x * 0 = 0
  msucc : ∀ x y : R, x * s y = x*y + x
  oz : ∀ x : R, 0 ≤ x
  osucc : ∀ x y : R, s x ≤ y ↔ x ≤ y ∧ x ≠ y
  ind : ∀ {p : R → Prop}, Open s p → p 0 → (∀ x, p x → p (s x)) → ∀ x, p x

macro "open_arith" : tactic => `(tactic|
  repeat' first
    | apply Open.disj
    | apply Open.imp
    | apply Open.eq
    | apply Open.le
    | apply Polynomial.arg
    | apply Polynomial.param
    | apply Polynomial.succ
    | apply Polynomial.add
    | apply Polynomial.mul)

variable (D : Elementary R)
namespace Elementary
include D

theorem no_back (x : R) : ¬ D.s x ≤ x := fun h => ((D.osucc x x).mp h).2 rfl

theorem nonzero (x : R) : D.s x ≠ 0 :=
  fun h => D.no_back x (h.symm ▸ D.oz x)

theorem between (y z : R) : ∀ x, x ≤ y → x ≤ z ∨ z ≤ y := by
  refine D.ind (p := fun x => x ≤ y → x ≤ z ∨ z ≤ y) (by open_arith) ?_ ?_
  · exact fun _ => .inl (D.oz z)
  · intro x ih hs
    have h := ((D.osucc x y).mp hs).1
    rcases ih h with hx|hz
    · by_cases he : x = z
      · exact .inr (he ▸ h)
      · exact .inl ((D.osucc _ _).mpr ⟨hx,he⟩)
    · exact .inr hz

theorem refl : ∀ x : R, x ≤ x := by
  refine D.ind (p := fun x => x ≤ x) (by open_arith) (D.oz 0) ?_
  intro x ih
  have h := (D.between x (D.s x) x ih).resolve_right (D.no_back x)
  exact (D.osucc _ _).mpr ⟨h,fun e => D.no_back x (by rw [← e]; exact ih)⟩

theorem total (x y : R) : x ≤ y ∨ y ≤ x := D.between x y x (D.refl x)

theorem injective {x y : R} (h : D.s x = D.s y) : x = y := by
  by_contra hn
  rcases D.total x y with hxy|hyx
  · exact D.no_back y (h ▸ (D.osucc _ _).mpr ⟨hxy,hn⟩)
  · exact D.no_back x (h.symm ▸ (D.osucc _ _).mpr ⟨hyx,Ne.symm hn⟩)

end Elementary

end Bootstrap

end Word

end Internal
end FeasibleLowerBounds
