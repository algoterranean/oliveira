module
public import FeasibleLowerBounds.Instances

/-! Form a one-sorted quotient from an arbitrary truth assignment satisfying the ground instances. No ambient arithmetic structure is used. -/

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
open Digits
open Digits.Recursion (statement polynomial circuit)

namespace Calculus

structure Diagram where
  v : F → Prop
  law : ∀ {p}, Law p → holds v p

namespace Diagram
noncomputable section
open Tree
variable (A : Diagram)

def setoid : Setoid Tree where
  r x y := A.v (.eq x y)
  iseqv := {
    refl := fun x => A.law (.refl x)
    symm := fun {x y} => A.law (.symm x y)
    trans := fun {x y z} => A.law (.trans x y z) }

abbrev Carrier := Quotient A.setoid
def q (x : Tree) : A.Carrier := Quotient.mk A.setoid x
theorem eq (x y : Tree) : A.v (.eq x y) ↔ A.q x = A.q y :=
  ⟨fun h => Quotient.sound (s := A.setoid) h,fun h => Quotient.exact h⟩
theorem out (a : A.Carrier) : A.q a.out = a := Quotient.out_eq a

instance : Zero A.Carrier := ⟨A.q .zero⟩
instance : Add A.Carrier := ⟨fun x y => A.q (.add x.out y.out)⟩
instance : Mul A.Carrier := ⟨fun x y => A.q (.mul x.out y.out)⟩
instance : LE A.Carrier := ⟨fun x y => A.v (.le x.out y.out)⟩
def s (x : A.Carrier) := A.q (.succ x.out)
def size (x : A.Carrier) := A.q (.len x.out)
def shift (x y : A.Carrier) := A.q (.shr x.out y.out)
def power (x y : A.Carrier) := A.q (.smash x.out y.out)
def run (t : T n) (v : Vec A.Carrier n) := A.q (.app t (fun i => (v i).out))
def env (v : Vec Tree n) : Vec A.Carrier n := fun i => A.q (v i)

theorem rep (x : Tree) : A.v (.eq x (A.q x).out) :=
  (A.eq _ _).mpr (A.out _).symm

theorem le (x y : Tree) : A.v (.le x y) ↔ A.q x ≤ A.q y := by
  constructor
  · exact A.law (.le _ _ _ _) (A.rep x) (A.rep y)
  · exact A.law (.le _ _ _ _) (A.law (.symm _ _) (A.rep x)) (A.law (.symm _ _) (A.rep y))

theorem zero : A.q .zero = 0 := rfl
theorem succ (x : Tree) : A.q (.succ x) = A.s (A.q x) :=
  (A.eq _ _).mp (A.law (.cs _ _) (A.rep x))
theorem len (x : Tree) : A.q (.len x) = A.size (A.q x) :=
  (A.eq _ _).mp (A.law (.cl _ _) (A.rep x))
theorem add (x y : Tree) : A.q (.add x y) = A.q x + A.q y :=
  (A.eq _ _).mp (A.law (.cadd _ _ _ _) (A.rep x) (A.rep y))
theorem mul (x y : Tree) : A.q (.mul x y) = A.q x * A.q y :=
  (A.eq _ _).mp (A.law (.cmul _ _ _ _) (A.rep x) (A.rep y))
theorem shr (x y : Tree) : A.q (.shr x y) = A.shift (A.q x) (A.q y) :=
  (A.eq _ _).mp (A.law (.cshr _ _ _ _) (A.rep x) (A.rep y))
theorem smash (x y : Tree) : A.q (.smash x y) = A.power (A.q x) (A.q y) :=
  (A.eq _ _).mp (A.law (.csmash _ _ _ _) (A.rep x) (A.rep y))

theorem same_of {v w : Vec Tree n} (h : ∀ i, A.q (v i) = A.q (w i)) :
    holds A.v (same v w) := by
  induction n with
  | zero => exact A.law (.refl _)
  | succ n ih =>
    rw [same,holds]
    exact ⟨(A.eq _ _).mpr (h 0),ih (fun i => h i.succ)⟩

theorem app (a : T n) (v : Vec Tree n) : A.q (.app a v) = A.run a (A.env v) := by
  apply (A.eq _ _).mp
  apply A.law (.capp a v _)
  exact A.same_of (fun i => (A.out (A.q (v i))).symm)

theorem push_env (x : Tree) (v : Vec Tree n) : A.env (push x v) = push (A.q x) (A.env v) := by
  funext i
  cases i using Fin.cases <;> simp [env,push]

def reps (v : Vec A.Carrier n) : Vec Tree n := fun i => (v i).out
theorem env_reps (v : Vec A.Carrier n) : A.env (A.reps v) = v :=
  funext fun i => A.out (v i)

end
end Diagram

end Calculus

end Bootstrap

end Word

end Internal
end FeasibleLowerBounds
