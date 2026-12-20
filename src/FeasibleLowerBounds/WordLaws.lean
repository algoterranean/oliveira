module
public import FeasibleLowerBounds.WordCode

/-! Word-level assumptions for the translation. Arithmetic acts on unary markers. Recursion and induction run on binary notation. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Word
variable {m n k : ℕ}

namespace Ops
variable (A : Ops.{0})
def tag (x : A.W) := A.mark x = x
def next (x : A.W) := A.add x A.one
abbrev Index := {x : A.W // A.tag x}
end Ops

/-- These are explicit obligations on a one-carrier interpretation of the word primitives.
No comprehension, minimization, first-difference or VPV induction axioms occur here. -/
structure Laws (A : Ops.{0}) : Prop where
  marked : ∀ x, A.tag (A.mark x)
  empty : A.tag A.zero
  unit : A.tag A.one
  plus : ∀ {x y}, A.tag x → A.tag y → A.tag (A.add x y)
  times : ∀ {x y}, A.tag x → A.tag y → A.tag (A.mul x y)
  prior : ∀ {x}, A.tag x → A.tag (A.drop x)
  drop_zero : A.drop A.zero = A.zero
  grow : ∀ {x}, A.tag x → A.next x ≠ A.zero
  undo : ∀ {x}, A.tag x → A.drop (A.next x) = x
  restore : ∀ {x}, A.tag x → x ≠ A.zero → A.next (A.drop x) = x
  add_zero : ∀ {x}, A.tag x → A.add x A.zero = x
  add_next : ∀ {x y}, A.tag x → A.tag y → A.add x (A.next y) = A.next (A.add x y)
  mul_zero : ∀ {x}, A.tag x → A.mul x A.zero = A.zero
  mul_next : ∀ {x y}, A.tag x → A.tag y → A.mul x (A.next y) = A.add (A.mul x y) x
  antisymm : ∀ {x y}, A.tag x → A.tag y → A.le x y → A.le y x → x = y
  inflation : ∀ {x y}, A.tag x → A.tag y → A.le x (A.add x y)
  bottom : ∀ {x}, A.tag x → A.le A.zero x
  total : ∀ {x y}, A.tag x → A.tag y → A.le x y ∨ A.le y x
  before : ∀ {x y}, A.tag x → A.tag y → (A.le x y ↔ A.lt x (A.next y))
  below : ∀ X {i}, A.tag i → A.bit X i → A.lt i (A.mark X)
  top : ∀ X {i}, A.tag i → A.next i = A.mark X → A.bit X i
  ext : ∀ X Y, A.mark X = A.mark Y →
    (∀ i, A.tag i → A.lt i (A.mark X) → (A.bit X i ↔ A.bit Y i)) → X = Y
  clip_bit : ∀ {b i}, A.tag b → A.tag i → ∀ X, A.bit (A.clip b X) i ↔ A.lt i b ∧ A.bit X i
  clip_eq : ∀ {b X}, A.tag b → A.le (A.mark X) b → A.clip b X = X
  put_bit : ∀ {i j}, A.tag i → A.tag j → ∀ X p, A.bit (A.put i X p) j ↔
    (A.lt j i ∧ A.bit X j) ∨ (j = i ∧ p)
  base : ∀ {n} (g : Expr n) (h : Expr (n+2)) (t : Expr (n+1)) ρ,
    A.loop g h t A.zero ρ = g.eval A ρ
  step : ∀ {n} (g : Expr n) (h : Expr (n+2)) (t : Expr (n+1)) x ρ, x ≠ A.zero →
    let i := A.mark (A.drop x)
    A.loop g h t x ρ = A.clip (t.eval A (push i ρ))
      (h.eval A (push i (push (A.loop g h t (A.drop x) ρ) ρ)))
  notation_ind : ∀ {n} (p : Test (n+1)) (ρ : Vec A.W n),
    p.holds A (push A.zero ρ) →
    (∀ x, x ≠ A.zero → p.holds A (push (A.drop x) ρ) → p.holds A (push x ρ)) →
    ∀ x, p.holds A (push x ρ)

namespace Laws
variable {A : Ops.{0}} (L : Laws A)

include L
theorem next {x} (hx : A.tag x) : A.tag (A.next x) := L.plus hx L.unit

theorem refl {x} (hx : A.tag x) : A.le x x := (L.total hx hx).elim id id

theorem lt_zero {x} (hx : A.tag x) : ¬ A.lt x A.zero :=
  fun h => h.2 (L.antisymm hx L.empty h.1 (L.bottom hx))

theorem lt_next {x} (hx : A.tag x) : A.lt x (A.next x) := (L.before hx hx).mp (L.refl hx)

theorem iteration (g : Expr n) (h : Expr (n+2)) (t : Expr (n+1)) {x} (hx : A.tag x)
    (ρ : Vec A.W n) :
    A.loop g h t (A.next x) ρ = A.clip (t.eval A (push x ρ))
      (h.eval A (push x (push (A.loop g h t x ρ) ρ))) := by
  have he := L.step g h t _ ρ (L.grow hx)
  dsimp only at he
  rw [L.undo hx,show A.mark x = x from hx] at he
  exact he

/-- This rule accepts only tests in the word language. -/
theorem on_markers (p : Test (n+1)) (ρ : Vec A.W n)
    (hb : p.holds A (push A.zero ρ))
    (hs : ∀ x, A.tag x → p.holds A (push x ρ) → p.holds A (push (A.next x) ρ)) :
    ∀ x, A.tag x → p.holds A (push x ρ) := by
  let ok : Test (n+1) := .imp (.eq (.mark (.var 0)) (.var 0)) p
  have h (x : A.W) : ok.holds A (push x ρ) ↔ (A.tag x → p.holds A (push x ρ)) := Iff.rfl
  intro x
  apply (h x).mp
  refine L.notation_ind ok ρ ((h _).mpr fun _ => hb) ?_ x
  intro i hi ih
  apply (h _).mpr
  intro hm
  have hh := hs _ (L.prior hm) ((h _).mp ih (L.prior hm))
  rwa [L.restore hm hi] at hh

end Laws

end Word

end Internal
end FeasibleLowerBounds
