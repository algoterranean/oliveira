module
public import FeasibleLowerBounds.Elementary

/-! Derive the commutative semiring laws by induction on open equations in the basic arithmetic language. -/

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
variable (D : Elementary R)
namespace Elementary
include D

theorem assoc (x y : R) : ∀ z, x+y+z = x+(y+z) := by
  refine D.ind (p := fun z => x+y+z = x+(y+z)) (by open_arith) ?_ ?_
  · rw [D.az,D.az]
  · intro z ih
    rw [D.asucc,D.asucc,D.asucc,ih]

theorem za : ∀ x : R, 0 + x = x := by
  refine D.ind (p := fun x => 0+x=x) (by open_arith) (D.az 0) ?_
  intro x ih
  rw [D.asucc,ih]

theorem sa (x : R) : ∀ y, D.s x + y = D.s (x+y) := by
  refine D.ind (p := fun y => D.s x + y = D.s (x+y)) (by open_arith) ?_ ?_
  · rw [D.az,D.az]
  · intro y ih
    rw [D.asucc,D.asucc,ih]

theorem comm (x : R) : ∀ y, x+y=y+x := by
  refine D.ind (p := fun y => x+y=y+x) (by open_arith) ?_ ?_
  · rw [D.az,D.za]
  · intro y ih
    rw [D.sa,D.asucc,ih]

theorem dist (x y : R) : ∀ z, x*(y+z) = x*y + x*z := by
  refine D.ind (p := fun z => x*(y+z) = x*y + x*z) (by open_arith) ?_ ?_
  · rw [D.az,D.mz,D.az]
  · intro z ih
    rw [D.asucc,D.msucc,D.msucc,ih,D.assoc]

theorem ma (x y : R) : ∀ z, x*y*z = x*(y*z) := by
  refine D.ind (p := fun z => x*y*z = x*(y*z)) (by open_arith) ?_ ?_
  · rw [D.mz,D.mz,D.mz]
  · intro z ih
    rw [D.msucc,D.msucc,D.dist,ih]

theorem zm : ∀ x : R, 0*x=0 := by
  refine D.ind (p := fun x => 0*x=0) (by open_arith) (D.mz 0) ?_
  intro x ih
  rw [D.msucc,D.az,ih]

theorem sm (x : R) : ∀ y, D.s x * y = x*y + y := by
  refine D.ind (p := fun y => D.s x * y = x*y + y) (by open_arith) ?_ ?_
  · rw [D.mz,D.mz,D.az]
  · intro y ih
    rw [D.msucc,D.msucc,ih,D.asucc,D.asucc,D.assoc,D.assoc,D.comm y x]

theorem mc (x : R) : ∀ y, x*y = y*x := by
  refine D.ind (p := fun y => x*y = y*x) (by open_arith) ?_ ?_
  · rw [D.mz,D.zm]
  · intro y ih
    rw [D.msucc,D.sm,ih]

theorem mul_one (x : R) : x * D.s 0 = x := by rw [D.msucc,D.mz,D.za]
theorem one_mul (x : R) : D.s 0 * x = x := by rw [D.sm,D.zm,D.za]
theorem plus_one (x : R) : x + D.s 0 = D.s x := by rw [D.asucc,D.az]

@[instance_reducible] def semiring : CommSemiring R where
  zero := 0
  one := D.s 0
  add := (· + ·)
  mul := (· * ·)
  nsmul := nsmulRec
  add_assoc := D.assoc
  zero_add := D.za
  add_zero := D.az
  add_comm := D.comm
  mul_assoc := D.ma
  mul_one := D.mul_one
  one_mul := D.one_mul
  zero_mul := D.zm
  mul_zero := D.mz
  mul_comm := D.mc
  left_distrib := D.dist
  right_distrib x y z := by
    change (x+y)*z = x*z + y*z
    rw [D.mc,D.dist,D.mc z x,D.mc z y]

end Elementary

end Bootstrap

end Word

end Internal
end FeasibleLowerBounds
