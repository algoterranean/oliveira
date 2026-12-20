module
public import FeasibleLowerBounds.TermFeasible

/-! Polynomial-time truth values for open atoms and Boolean connectives. -/

@[expose] public section

namespace FeasibleLowerBounds.TermTime
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2 Turing.MultiTapeTM Cslib.Encoding
open ComputableInPolyTime
noncomputable section
open scoped Classical

variable {Γ Δ : List Sort2} {α β : Type} {enc : α ↪ List Bool} {enc' : β ↪ List Bool}

namespace Test
variable {P Q : α → Prop}

theorem iff_of (h : Test enc P) (e : ∀ x, P x ↔ Q x) : Test enc Q := by
  rw [← funext fun x => propext (e x)]
  exact h

theorem of_bool {f : α → Bool} (h : ComputableInPolyTime f enc encBool)
    (e : ∀ x, P x ↔ f x = true) : Test enc P := by
  apply h.of_enc_eq
  intro x
  rw [Bool.eq_iff_iff.mpr ((decide_eq_true_eq (p := P x) |>.to_iff).trans (e x))]

theorem neg (h : Test enc P) : Test enc (fun x => ¬P x) :=
  of_bool (bool_not.comp h) (by simp)

theorem conj (hp : Test enc P) (hq : Test enc Q) : Test enc (fun x => P x ∧ Q x) :=
  of_bool (bool_and.comp (hp.prod hq)) (by simp)

theorem disj (hp : Test enc P) (hq : Test enc Q) : Test enc (fun x => P x ∨ Q x) :=
  of_bool (bool_or.comp (hp.prod hq)) (by simp)

theorem imp (hp : Test enc P) (hq : Test enc Q) : Test enc (fun x => P x → Q x) :=
  (hp.neg.disj hq).iff_of (fun _ => or_iff_not_imp_left.trans (by simp))

theorem iff (hp : Test enc P) (hq : Test enc Q) : Test enc (fun x => P x ↔ Q x) :=
  ((hp.imp hq).conj (hq.imp hp)).iff_of (fun _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩)

variable {x y : α → ℕ}
theorem bit (hx : Word enc x) (hy : Small enc y) :
    Test enc (fun a => (x a).testBit (y a) = true) :=
  of_bool (binary_testBit hx hy) (fun _ => Iff.rfl)

theorem le (hx : Small enc x) (hy : Small enc y) : Test enc (fun a => x a ≤ y a) :=
  of_bool (unary_le.comp (hx.prod hy)) (by simp)

theorem ble (hx : Word enc x) (hy : Word enc y) : Test enc (fun a => x a ≤ y a) :=
  of_bool (binary_le' hx hy) (by simp)

theorem numEq (hx : Small enc x) (hy : Small enc y) : Test enc (fun a => x a = y a) :=
  ((le hx hy).conj (le hy hx)).iff_of (fun _ => le_antisymm_iff.symm)

theorem strEq (hx : Word enc x) (hy : Word enc y) : Test enc (fun a => x a = y a) :=
  ((ble hx hy).conj (ble hy hx)).iff_of (fun _ => le_antisymm_iff.symm)

end Test

end
end FeasibleLowerBounds.TermTime
