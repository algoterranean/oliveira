module
public import FeasibleLowerBounds.Complement

/-! Complement identities by induction on atomic formulas. In the identity, the quotient term accounts for bits above the chosen width. -/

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

namespace Model

theorem atom {p : R → Prop} (a b : Term (n+1)) (v : Vec R n) (E : R → R → Prop)
    (he : E = Eq ∨ E = (· ≤ ·)) (h : ∀ x, E (J.run a (push x v)) (J.run b (push x v)) ↔ p x)
    (h0 : p 0) (hs : ∀ x, x ≠ 0 → p (half B x) → p x) : ∀ x, p x :=
  fun x => (h x).mp (J.pind a b v E he ((h 0).mpr h0)
    (fun y hy ih => (h y).mpr (hs y hy ((h _).mp ih))) x)

include J in
theorem small : ∀ x, x < scale B x := by
  refine J.atom (p := fun x => x < scale B x) (.add (.arg 0) .one)
    (.scale (.arg 0)) (n := 0) Fin.elim0 (· ≤ ·) (.inr rfl) ?_ ?_ ?_
  · intro x
    rw [J.add,J.one,Term.scale,J.smash,J.one,J.arg]
    exact B.succ.symm
  · rw [B.scale_zero]
    exact zero_lt_one
  · intro x hx ih
    have h := B.gap ih
    rw [B.scale_step hx]
    rcases B.cases x with he|he
    · exact lt_of_le_of_lt (he.le.trans le_self_add) h
    · exact he.le.trans_lt h

theorem rev_lt (x : R) : ∀ b, J.rev x b < scale B b := by
  refine J.atom (p := fun b => J.rev x b < scale B b) (.add .reverse .one)
    (.scale (.arg 0)) ![x] (· ≤ ·) (.inr rfl) ?_ ?_ ?_
  · intro b
    rw [J.add,J.one,Term.scale,J.smash,J.one,J.arg]
    exact B.succ.symm
  · rw [J.rev_zero,B.scale_zero]
    exact zero_lt_one
  · intro b hb ih
    rw [J.rev_step x hb,B.scale_step hb,two_mul]
    exact add_lt_add_of_lt_of_le ih (J.inv_le _ _)

/-- If p is the scale and q is the shifted input, then
    complement + 1 + x = (q + 1) * p. -/
theorem identity (x : R) : ∀ b, J.rev x b + 1 + x = (B.shr x (B.len b) + 1) * scale B b := by
  refine J.atom (p := fun b => J.rev x b + 1 + x = (B.shr x (B.len b) + 1) * scale B b)
    (.add (.add .reverse .one) (.arg 1))
    (.mul (.add (.shr (.arg 1) (.len (.arg 0))) .one) (.scale (.arg 0)))
    ![x] Eq (.inl rfl) ?_ ?_ ?_
  · intro b
    simp only [J.add,J.arg,J.one,J.mul,J.shr,J.len,Term.scale,J.smash]
    rfl
  · rw [J.rev_zero,B.empty,B.first,B.scale_zero,mul_one,zero_add,add_comm]
  · intro b hb ih
    rw [J.rev_step x hb,B.scale_step hb,B.more hb,← half]
    rw [add_right_comm _ (J.invBit _ _),add_right_comm _ (J.invBit _ _),ih]
    rcases B.digit x (B.len (half B b)) with he|he
    · rw [he,J.inv_even]
      ring
    · rw [he,J.inv_odd]
      ring

include J
theorem bounds (x b : R) :
    B.shr x (B.len b) * scale B b ≤ x ∧ x < (B.shr x (B.len b) + 1) * scale B b := by
  have he := J.identity x b
  have hl := B.succ.mp (J.rev_lt x b)
  constructor
  · apply le_of_add_le_add_left (a := scale B b)
    rw [add_comm (scale B b),← add_one_mul,← he]
    exact add_le_add_left hl _
  · rw [← he,add_comm _ x]
    exact lt_add_of_pos_right _ (lt_of_le_of_lt zero_le (lt_add_one _))


theorem zero_of_lt {x b} (h : x < scale B b) : B.shr x (B.len b) = 0 := by
  have hi := lt_of_mul_lt_mul_right (show B.shr x (B.len b) * scale B b < 1 * scale B b by
    rw [one_mul]
    exact (J.bounds x b).1.trans_lt h) zero_le
  rw [← zero_add (1 : R),B.discrete] at hi
  exact le_antisymm hi zero_le

theorem one_of_range {x b} (l : scale B b ≤ x) (h : x < scale B b + scale B b) :
    B.shr x (B.len b) = 1 := by
  obtain ⟨hl,hu⟩ := J.bounds x b
  apply le_antisymm
  · rw [← B.discrete]
    apply lt_of_mul_lt_mul_right _ (zero_le : 0 ≤ scale B b)
    rw [add_one_mul,one_mul]
    exact hl.trans_lt h
  · rw [← B.discrete]
    apply lt_of_mul_lt_mul_right _ (zero_le : 0 ≤ scale B b)
    rw [one_mul]
    exact l.trans_lt hu

theorem low {x b} (h : x < scale B b) : J.rev x b + 1 + x = scale B b := by
  rw [J.identity,J.zero_of_lt h,zero_add,one_mul]

theorem recover (x b : R) : J.rev (J.rev x b) b + B.shr x (B.len b) * scale B b = x := by
  have he := J.low (J.rev_lt x b)
  rw [add_right_comm,add_assoc] at he
  apply add_left_cancel (a := J.rev x b + 1)
  rw [J.identity,← add_assoc,add_comm (J.rev x b + 1),he,add_one_mul,add_comm]

end Model

end Recursion

end Digits

end Word

end Internal
end FeasibleLowerBounds
