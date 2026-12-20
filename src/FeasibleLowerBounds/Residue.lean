module
public import FeasibleLowerBounds.Marker

/-! A truncation is a numeric remainder. The carry and divisibility proofs establish exactly which bits survive it. -/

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


def clip (b x : R) := x - B.shr x (B.len b) * scale B b
def bit (x i : R) := odd B x (B.len i)

noncomputable def put (i x : R) (p : Prop) : R :=
  open Classical in if p then clip B i x + scale B i else clip B i x

include B
theorem Base.parity (x d : R) : half B (x + 2 * d) = half B x + d := by
  apply B.half_eq
  rcases B.cases x with he|he
  · left
    rw [mul_add]
    exact congrArg (· + 2*d) he
  · right
    rw [mul_add,add_right_comm]
    exact congrArg (· + 2*d) he

variable {B} (I : Induction B)
include I
theorem Induction.decompose (x i : R) :
    clip B i x + B.shr x (B.len i) * scale B i = x :=
  tsub_add_cancel_of_le (I.bounds x i).1

theorem Induction.clip_lt (i x : R) : clip B i x < scale B i := by
  apply (add_lt_add_iff_right (B.shr x (B.len i) * scale B i)).mp
  rw [I.decompose,add_comm (scale B i),← add_one_mul]
  exact (I.bounds x i).2

theorem Induction.clip_eq {x i} (h : B.len x ≤ B.len i) : clip B i x = x := by
  rw [clip,(I.zero_iff x i).mpr h,zero_mul,tsub_zero]

theorem Induction.carry (x i d : R) :
    B.shr (x + d * scale B i) (B.len i) = B.shr x (B.len i) + d := by
  apply I.unique
  · rw [add_mul]
    exact add_le_add_left (I.bounds x i).1 _
  · rw [add_right_comm,add_mul]
    exact add_lt_add_left (I.bounds x i).2 _

theorem Induction.factor (i : R) : ∀ b, B.len i ≤ B.len b →
    B.shr (scale B b) (B.len i) * scale B i = scale B b := by
  refine I (p := fun b => B.len i ≤ B.len b →
    B.shr (scale B b) (B.len i) * scale B i = scale B b)
    (by binary_formula) ?_ ?_
  · intro h
    rw [B.empty] at h
    rw [le_antisymm h zero_le, B.first, I.scale_eq (show B.len i = B.len 0 by
      rw [B.empty]; exact le_antisymm h zero_le),B.scale_zero,mul_one]
  · intro b hb ih h
    rcases h.eq_or_lt with he|hl
    · rw [← I.scale_eq he]
      have hc := I.carry 0 i 1
      rw [zero_add,one_mul,(I.zero_iff 0 i).mpr (by rw [B.empty]; exact zero_le),zero_add] at hc
      rw [hc,one_mul]
    rw [B.more hb,← half] at hl
    have he := ih (B.discrete.mp hl)
    let d := 2 * B.shr (scale B (half B b)) (B.len i)
    have hd : scale B b = d * scale B i := by
      unfold d
      rw [B.scale_step hb,mul_assoc,he]
    have hc := I.carry 0 i d
    rw [zero_add,(I.zero_iff 0 i).mpr (by rw [B.empty]; exact zero_le),zero_add] at hc
    rw [hd,hc]


theorem Induction.bit_carry {i b} (h : B.len i < B.len b) (x d : R) :
    bit B (x + d * scale B b) i ↔ bit B x i := by
  have hn : b ≠ 0 := fun e => by rw [e,B.empty] at h; exact h.not_ge zero_le
  rw [B.more hn,← half,B.discrete] at h
  let a := d * B.shr (scale B (half B b)) (B.len i)
  have he : d * scale B b = 2 * a * scale B i := by
    unfold a
    rw [B.scale_step hn,mul_left_comm d, mul_assoc (2 : R),mul_assoc d,I.factor i _ h]
  unfold bit odd
  rw [he,B.shift_step,B.shift_step,I.carry,B.parity,mul_add,add_right_comm _ (2*a),
    add_left_inj]

theorem Induction.clip_bit (b x i : R) : bit B (clip B b x) i ↔ B.len i < B.len b ∧ bit B x i := by
  by_cases h : B.len i < B.len b
  · have he := I.bit_carry h (clip B b x) (B.shr x (B.len b))
    rw [I.decompose] at he
    exact ⟨fun hb => ⟨h,he.mpr hb⟩,fun hh => he.mp hh.2⟩
  · exact ⟨fun hb => (h ((I.below hb).trans_le ((I.lt_scale _ _).mp
      (I.clip_lt b x)))).elim,fun hh => (h hh.1).elim⟩

theorem Induction.put_bit (i x j : R) (p : Prop) :
    bit B (put B i x p) j ↔ (B.len j < B.len i ∧ bit B x j) ∨ (B.len j = B.len i ∧ p) := by
  classical
  by_cases hp : p
  · simp only [put,hp,↓reduceIte]
    rcases lt_trichotomy (B.len j) (B.len i) with h|h|h
    · have he := I.bit_carry h (clip B i x) 1
      rw [one_mul] at he
      rw [he,I.clip_bit]
      exact or_iff_left (fun he => h.ne he.1) |>.symm
    · have he := I.carry (clip B i x) i 1
      rw [one_mul,(I.zero_iff _ _).mpr ((I.lt_scale _ _).mp (I.clip_lt i x)),zero_add] at he
      have ht : bit B (clip B i x + scale B i) j := by
        unfold bit odd
        rw [h,B.shift_step,he,B.half_one,mul_zero,zero_add]
      exact iff_of_true ht (.inr ⟨h,trivial⟩)
    · have hn : clip B i x + scale B i < scale B (next B i) := by
        rw [next,I.scale_plus,B.scale_one,mul_two]
        exact add_lt_add_left (I.clip_lt i x) _
      have hl := (I.lt_scale _ _).mp hn
      rw [I.len_next] at hl
      exact iff_of_false (fun hb => (I.below hb).not_ge (hl.trans (B.succ.mp h)))
        (fun h' => h'.elim (fun e => h.not_ge e.1.le) (fun e => h.ne e.1.symm))
  · simp [put,hp,I.clip_bit]


/-- If two words differ, equal low bits would propagate inequality through every
right shift, including a shift that sends both words to zero. The induction
predicate compares two terms and contains no quantifier over bits. -/
theorem Induction.ext {x y} (he : B.len x = B.len y)
    (hb : ∀ i, B.len i < B.len x → (bit B x i ↔ bit B y i)) : x = y := by
  by_contra hn
  have h : ∀ b, B.shr x (B.len b) ≠ B.shr y (B.len b) := by
    refine I (p := fun b => B.shr x (B.len b) ≠ B.shr y (B.len b))
      (by binary_formula) ?_ ?_
    · simpa [B.empty,B.first] using hn
    · intro b hne ih ht
      rw [B.more hne,← half] at ht
      let i := half B b
      have hl : B.len i < B.len x := by
        by_contra! h
        exact ih (((I.zero_iff x i).mpr h).trans
          ((I.zero_iff y i).mpr (he.ge.trans h)).symm)
      have eq := hb i hl
      apply ih
      by_cases h : bit B x i
      · exact h.trans ((congrArg (fun z => 2*z+1) ht).trans (eq.mp h).symm)
      · exact ((B.digit x (B.len i)).resolve_right h).trans
          ((congrArg (2*·) ht).trans
            ((B.digit y (B.len i)).resolve_right (fun e => h (eq.mpr e))).symm)
  exact h x (((I.zero_iff x x).mpr le_rfl).trans ((I.zero_iff y x).mpr he.ge).symm)

end Digits

end Word

end Internal
end FeasibleLowerBounds
