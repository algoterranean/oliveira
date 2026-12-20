module
public import FeasibleLowerBounds.Shift

/-! Arithmetic on canonical markers. A numeric value d is represented by a word of d ones. No unrestricted power function occurs. -/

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
variable (B : Base R)


def mark (x : R) := scale B x - 1
def plus (x y : R) := scale B x * scale B y - 1
def times (x y : R) := B.smash x y - 1
def next (x : R) := plus B x 1

include B
theorem Base.pred_double {a : R} (ha : 0 < a) :
    2 * a - 1 ≠ 0 ∧ half B (2 * a - 1) = a - 1 := by
  have he : 2 * a - 1 = 2 * (a - 1) + 1 := by
    apply add_right_cancel (b := (1 : R))
    rw [tsub_add_cancel_of_le (B.one_le.mpr (mul_pos zero_lt_two ha)),add_assoc,
      one_add_one_eq_two, ← mul_add_one,tsub_add_cancel_of_le (B.one_le.mpr ha)]
  exact ⟨he ▸ (lt_of_le_of_lt zero_le (lt_add_one _)).ne',B.half_eq (.inr he)⟩

@[simp] theorem Base.mark_zero : mark B 0 = 0 := by simp [mark]
@[simp] theorem Base.mark_one : mark B 1 = 1 := by
  rw [mark,B.scale_one,← one_add_one_eq_two,add_tsub_cancel_right]

variable {B} (I : Induction B)
include I
theorem Induction.stretch {a : R} (ha : 0 < a) : ∀ y,
    B.len (a * scale B y - 1) = B.len (a-1) + B.len y ∧
    scale B (a * scale B y - 1) = scale B (a-1) * scale B y := by
  refine I (p := fun y =>
    B.len (a * scale B y - 1) = B.len (a-1) + B.len y ∧
    scale B (a * scale B y - 1) = scale B (a-1) * scale B y)
    (by binary_formula) ?_ ?_
  · simp [B.empty]
  · intro y hy ih
    rw [B.scale_step hy,mul_left_comm a]
    obtain ⟨hn,he⟩ := B.pred_double (mul_pos ha (I.scale_pos (half B y)))
    rw [B.more hn,← half,he,B.scale_step hn,he,ih.1,ih.2,B.more hy,← half,
      add_assoc,mul_left_comm (2 : R) (scale B (a-1))]
    exact ⟨rfl,rfl⟩

@[simp] theorem Induction.len_mark (x : R) : B.len (mark B x) = B.len x := by
  simpa [B.empty,mark] using (I.stretch zero_lt_one x).1

@[simp] theorem Induction.scale_mark (x : R) : scale B (mark B x) = scale B x :=
  I.scale_eq (I.len_mark x)

theorem Induction.mark_eq {x y} (h : B.len x = B.len y) : mark B x = mark B y := by
  rw [mark,mark,I.scale_eq h]

@[simp] theorem Induction.len_plus (x y : R) : B.len (plus B x y) = B.len x + B.len y := by
  change B.len (scale B x * scale B y - 1) = _
  rw [(I.stretch (I.scale_pos x) y).1,← mark,I.len_mark]

@[simp] theorem Induction.scale_plus (x y : R) : scale B (plus B x y) = scale B x * scale B y := by
  change scale B (scale B x * scale B y - 1) = _
  rw [(I.stretch (I.scale_pos x) y).2,← mark,I.scale_mark]


theorem Induction.smash_spec (x : R) : ∀ y,
    B.len (times B x y) = B.len x * B.len y ∧ scale B (times B x y) = B.smash x y ∧
    0 < B.smash x y := by
  refine I (p := fun y => B.len (times B x y) = B.len x * B.len y ∧
    scale B (times B x y) = B.smash x y ∧ 0 < B.smash x y) (by binary_formula) ?_ ?_
  · simp [times,I.right_zero,B.empty]
  · intro y hy ih
    have hp : B.smash x y = B.smash x (half B y) * scale B x :=
      (B.product x hy).trans (mul_comm _ _)
    have he := I.stretch ih.2.2 x
    change B.len (B.smash x y - 1) = _ ∧ scale B (B.smash x y - 1) = _ ∧ _
    rw [hp,he.1,he.2,← times,ih.1,ih.2.1,B.more hy,← half,mul_add_one]
    exact ⟨rfl,rfl,mul_pos ih.2.2 (I.scale_pos x)⟩

theorem Induction.len_times (x y : R) : B.len (times B x y) = B.len x * B.len y :=
  (I.smash_spec x y).1

theorem Induction.mark_times (x y : R) : mark B (times B x y) = times B x y := by
  rw [mark,(I.smash_spec x y).2.1]
  rfl

theorem Induction.mark_plus (x y : R) : mark B (plus B x y) = plus B x y := by
  rw [mark,I.scale_plus]
  rfl

theorem Induction.mark_half (x : R) : half B (mark B x) = mark B (half B x) := by
  by_cases h : x = 0
  · simp [h]
  rw [mark,B.scale_step h]
  exact (B.pred_double (I.scale_pos _)).2

theorem Induction.next_step (x : R) :
    next B x ≠ 0 ∧ half B (next B x) = mark B x := by
  rw [next,plus,B.scale_one,mul_comm]
  exact B.pred_double (I.scale_pos x)

theorem Induction.len_next (x : R) : B.len (next B x) = B.len x + 1 := by
  rw [next,I.len_plus,B.len_one]

theorem Induction.restore {x : R} (h : x ≠ 0) : next B (half B x) = mark B x := by
  rw [next,plus,B.scale_one,mark,B.scale_step h,mul_comm]

end Digits

end Word

end Internal
end FeasibleLowerBounds
