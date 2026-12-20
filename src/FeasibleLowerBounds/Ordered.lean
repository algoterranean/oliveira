module
public import FeasibleLowerBounds.Discrete

/-! Package the derived laws for the numerical interpreter. Difference is a metatheoretic operation on the carrier. It is absent from the recursion language. -/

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

theorem canonical : CanonicallyOrderedAdd R where
  exists_add_of_le := D.diff
  le_add_self x y := by rw [D.comm]; exact D.extend x y
  le_self_add := D.extend

theorem comparison (x y : R) : (x ≤ y ∧ ¬ y ≤ x) ↔ (x ≤ y ∧ x ≠ y) := by
  constructor
  · exact fun h => ⟨h.1,fun e => h.2 (by rw [e]; exact D.refl y)⟩
  · exact fun h => ⟨h.1,fun g => h.2 (D.antisymm h.1 g)⟩

theorem discrete (x y : R) : (x ≤ y ∧ ¬ y ≤ x) ↔ x + D.s 0 ≤ y := by
  rw [D.comparison,D.plus_one,D.osucc]

theorem strict : letI := D.semiring; letI := D.order; IsStrictOrderedRing R := by
  let _ := D.semiring
  let _ := D.order
  refine {
    add_le_add_left := fun x y h z => (D.translate x y z).mpr h
    le_of_add_le_add_left := ?_
    zero_le_one := D.oz _
    exists_pair_ne := ⟨D.s 0,0,D.nonzero 0⟩
    mul_lt_mul_of_pos_left := ?_
    mul_lt_mul_of_pos_right := ?_ }
  · intro x y z h
    rw [D.comm x y,D.comm x z] at h
    exact (D.translate _ _ _).mp h
  · intro x hx y z hy
    have hx' := (D.comparison 0 x).mp hx
    have hy' := (D.comparison y z).mp hy
    exact (D.comparison _ _).mpr (D.mul_strict (Ne.symm hx'.2) hy'.1 hy'.2)
  · intro x hx y z hy
    rw [D.mc y x,D.mc z x]
    have hx' := (D.comparison 0 x).mp hx
    have hy' := (D.comparison y z).mp hy
    exact (D.comparison _ _).mpr (D.mul_strict (Ne.symm hx'.2) hy'.1 hy'.2)

open Classical in
@[instance_reducible] noncomputable def difference : _root_.Sub R where
  sub x y := if h : y ≤ x then Classical.choose (D.diff h) else 0

theorem ordered : letI := D.difference; OrderedSub R := by
  let _ := D.difference
  constructor
  intro x y z
  classical
  change (if h : y ≤ x then Classical.choose (D.diff h) else 0) ≤ z ↔ x ≤ z + y
  split
  · next h =>
      have he := Classical.choose_spec (D.diff h)
      conv_rhs => rw [he,D.comm y]
      exact (D.translate _ _ _).symm
  · next h =>
      exact iff_of_true (D.oz z)
        (D.trans ((D.total y x).resolve_left h) (by rw [D.comm]; exact D.extend y z))

theorem two : letI := D.semiring; (2 : R) = D.s (D.s 0) := by
  let _ := D.semiring
  rw [← one_add_one_eq_two]
  exact D.plus_one _

end Elementary

end Bootstrap

end Word

end Internal
end FeasibleLowerBounds
