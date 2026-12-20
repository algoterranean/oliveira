module
public import FeasibleLowerBounds.Completeness
public import Mathlib.Data.Fin.Tuple.Basic

/-! One-sorted word programs. Every argument, index, recursion parameter and result is a word. Only the arity remains in the syntax. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Word
variable {m n k : ℕ}

mutual
inductive Expr : ℕ → Type
  | var {n : ℕ} : Fin n → Expr n
  | zero {n : ℕ} : Expr n
  | one {n : ℕ} : Expr n
  | mark {n : ℕ} : Expr n → Expr n
  | drop {n : ℕ} : Expr n → Expr n
  | add {n : ℕ} : Expr n → Expr n → Expr n
  | mul {n : ℕ} : Expr n → Expr n → Expr n
  | clip {n : ℕ} : Expr n → Expr n → Expr n
  | put {n : ℕ} : Expr n → Expr n → Test n → Expr n
  | cond {n : ℕ} : Test n → Expr n → Expr n → Expr n
  | subst {m n : ℕ} : Expr m → (Fin m → Expr n) → Expr n
  | loop {m n : ℕ} : Expr m → Expr (m+2) → Expr (m+1) → Expr n → (Fin m → Expr n) → Expr n

inductive Test : ℕ → Type
  | eq {n : ℕ} : Expr n → Expr n → Test n
  | le {n : ℕ} : Expr n → Expr n → Test n
  | bit {n : ℕ} : Expr n → Expr n → Test n
  | not {n : ℕ} : Test n → Test n
  | and {n : ℕ} : Test n → Test n → Test n
  | or {n : ℕ} : Test n → Test n → Test n
  | imp {n : ℕ} : Test n → Test n → Test n
  | subst {m n : ℕ} : Test m → (Fin m → Expr n) → Test n
end

abbrev Vec (W : Type u) (n : ℕ) := Fin n → W

def push {W : Type u} (x : W) (ρ : Vec W n) : Vec W (n+1) := Fin.cons x ρ

structure Ops where
  W : Type u
  zero : W
  one : W
  mark : W → W
  drop : W → W
  add : W → W → W
  mul : W → W → W
  le : W → W → Prop
  bit : W → W → Prop
  clip : W → W → W
  put : W → W → Prop → W
  loop : {n : ℕ} → Expr n → Expr (n+2) → Expr (n+1) → W → Vec W n → W

variable (A : Ops.{0})

noncomputable section
open Classical
mutual
def Expr.eval : {n : ℕ} → Expr n → Vec A.W n → A.W
  | _, .var i, ρ => ρ i
  | _, .zero, _ => A.zero
  | _, .one, _ => A.one
  | _, .mark x, ρ => A.mark (x.eval ρ)
  | _, .drop x, ρ => A.drop (x.eval ρ)
  | _, .add x y, ρ => A.add (x.eval ρ) (y.eval ρ)
  | _, .mul x y, ρ => A.mul (x.eval ρ) (y.eval ρ)
  | _, .clip x y, ρ => A.clip (x.eval ρ) (y.eval ρ)
  | _, .put x y p, ρ => A.put (x.eval ρ) (y.eval ρ) (p.holds ρ)
  | _, .cond p x y, ρ => if p.holds ρ then x.eval ρ else y.eval ρ
  | _, .subst f σ, ρ => f.eval (fun i => (σ i).eval ρ)
  | _, .loop g h t x σ, ρ => A.loop g h t (x.eval ρ) (fun i => (σ i).eval ρ)
def Test.holds : {n : ℕ} → Test n → Vec A.W n → Prop
  | _, .eq x y, ρ => x.eval ρ = y.eval ρ
  | _, .le x y, ρ => A.le (x.eval ρ) (y.eval ρ)
  | _, .bit x y, ρ => A.bit (x.eval ρ) (y.eval ρ)
  | _, .not p, ρ => ¬p.holds ρ
  | _, .and p q, ρ => p.holds ρ ∧ q.holds ρ
  | _, .or p q, ρ => p.holds ρ ∨ q.holds ρ
  | _, .imp p q, ρ => p.holds ρ → q.holds ρ
  | _, .subst p σ, ρ => p.holds (fun i => (σ i).eval ρ)
end
end

def Test.lt (x y : Expr n) := Test.and (.le x y) (.not (.eq x y))
def Ops.lt (x y : A.W) := A.le x y ∧ x ≠ y
def Test.iff (p q : Test n) := Test.and (.imp p q) (.imp q p)
theorem Test.iff_spec (p q : Test n) (ρ : Vec A.W n) :
    (p.iff q).holds A ρ ↔ (p.holds A ρ ↔ q.holds A ρ) :=
  ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

def idArgs : Fin n → Expr n := Expr.var
def ups : Fin n → Expr (n+1) := fun i => .var i.succ
theorem eval_id (ρ : Vec A.W n) : (fun i => (idArgs i).eval A ρ) = ρ := rfl
theorem eval_ups (x : A.W) (ρ : Vec A.W n) :
    (fun i => (ups i).eval A (push x ρ)) = ρ := by
  funext i
  simp [ups,Expr.eval,push]

end Word

end Internal
end FeasibleLowerBounds
