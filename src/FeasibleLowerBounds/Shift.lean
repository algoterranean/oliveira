module
public import FeasibleLowerBounds.DigitBase

/-! The size and quotient bounds for right shifts. No assumption of standardness or exponentiation on the carrier. -/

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


include B
theorem Base.gap {a b : R} (h : a < b) : 2 * a + 1 < 2 * b := by
  have hd := mul_le_mul_of_nonneg_left (B.succ.mp h) (zero_le : (0 : R) ≤ 2)
  rw [mul_add,mul_one,show (2 : R) = 1 + 1 from one_add_one_eq_two.symm, ← add_assoc,one_add_one_eq_two] at hd
  exact lt_of_lt_of_le (lt_add_one _) hd

theorem Base.half_eq {x q : R} (h : x = 2 * q ∨ x = 2 * q + 1) : half B x = q := by
  have limits {y} (hy : x = 2 * y ∨ x = 2 * y + 1) :
      2 * y ≤ x ∧ x ≤ 2 * y + 1 := by
    rcases hy with e|e <;> rw [e] <;> exact ⟨by first | exact le_rfl | exact le_self_add,
      by first | exact le_rfl | exact le_self_add⟩
  have hb := limits (B.cases x)
  have hq := limits h
  rcases lt_trichotomy (half B x) q with hl|he|hg
  · exact False.elim ((B.gap hl).not_ge (hq.1.trans hb.2))
  · exact he
  · exact False.elim ((B.gap hg).not_ge (hb.1.trans hq.2))

@[simp] theorem Base.half_zero : half B 0 = 0 :=
  B.half_eq (.inl (mul_zero _).symm)

@[simp] theorem Base.half_one : half B 1 = 0 := B.half_eq (.inr (by simp))

@[simp] theorem Base.len_one : B.len 1 = 1 := by
  rw [B.more one_ne_zero,← half,B.half_one,B.empty,zero_add]

@[simp] theorem Base.scale_zero : scale B 0 = 1 := B.start

theorem Base.scale_step {x} (h : x ≠ 0) : scale B x = 2 * scale B (half B x) := B.double h

@[simp] theorem Base.scale_one : scale B 1 = 2 := by
  rw [B.scale_step one_ne_zero,B.half_one,B.scale_zero,mul_one]

theorem Base.shift_step (x i : R) : B.shr x (i+1) = half B (B.shr x i) :=
  (B.half_eq (B.digit x i)).symm

variable {B} (I : Induction B)
include I
theorem Induction.scale_pos : ∀ x, 0 < scale B x := by
  refine I (p := fun x => 0 < scale B x) (by binary_formula) ?_ ?_
  · simp
  · intro x hx ih
    rw [B.scale_step hx]
    exact mul_pos zero_lt_two ih

@[simp] theorem Induction.right_zero (x) : B.smash x 0 = 1 := by
  have h := B.product x one_ne_zero
  rw [← half,B.half_one] at h
  exact mul_left_cancel₀ (I.scale_pos x).ne' (h.symm.trans (mul_one _).symm)


/-- Shifting by the length of a word divides by its scale. -/
theorem Induction.bounds (x : R) : ∀ b,
    B.shr x (B.len b) * scale B b ≤ x ∧ x < (B.shr x (B.len b) + 1) * scale B b := by
  refine I (p := fun b => B.shr x (B.len b) * scale B b ≤ x ∧
    x < (B.shr x (B.len b) + 1) * scale B b) (by binary_formula) ?_ ?_
  · simp [B.empty,B.first]
  · intro b hb ih
    rw [B.more hb,← half,B.scale_step hb]
    let j := B.len (half B b)
    have lo : 2 * B.shr x (j+1) ≤ B.shr x j := by
      rcases B.digit x j with e|e <;> rw [e]
      · exact le_self_add
    have hi : B.shr x j + 1 ≤ 2 * (B.shr x (j+1) + 1) := by
      rw [mul_add,mul_one,show (2 : R) = 1 + 1 from one_add_one_eq_two.symm,← add_assoc,
        one_add_one_eq_two]
      rcases B.digit x j with e|e <;> rw [e]
      · exact le_self_add
    constructor
    · rw [← mul_assoc,mul_comm _ (2 : R)]
      exact (mul_le_mul_of_nonneg_right lo zero_le).trans ih.1
    · rw [← mul_assoc,mul_comm _ (2 : R)]
      exact ih.2.trans_le (mul_le_mul_of_nonneg_right hi zero_le)

theorem Induction.size (x : R) : ∀ b,
    (B.shr x (B.len b) = 0 → B.len x ≤ B.len b) ∧
    (B.shr x (B.len b) ≠ 0 → B.len x = B.len (B.shr x (B.len b)) + B.len b) := by
  refine I (p := fun b =>
    (B.shr x (B.len b) = 0 → B.len x ≤ B.len b) ∧
    (B.shr x (B.len b) ≠ 0 → B.len x = B.len (B.shr x (B.len b)) + B.len b))
    (by binary_formula) ?_ ?_
  · simp [B.empty,B.first]
    intro hx
    rw [hx,B.empty]
  · intro b hb ih
    rw [B.more hb,← half,B.shift_step]
    by_cases h : B.shr x (B.len (half B b)) = 0
    · rw [h,B.half_zero]
      exact ⟨fun _ => (ih.1 h).trans le_self_add,fun hn => (hn rfl).elim⟩
    · rw [ih.2 h,B.more h,← half,add_right_comm,add_assoc]
      exact ⟨fun e => by rw [e,B.empty,zero_add],fun _ => rfl⟩


theorem Induction.zero_iff (x b : R) : B.shr x (B.len b) = 0 ↔ B.len x ≤ B.len b := by
  refine ⟨(I.size x b).1,fun he => ?_⟩
  by_contra hn
  rw [(I.size x b).2 hn,B.more hn] at he
  have hc := le_of_add_le_add_right (he.trans (zero_add _).symm.le)
  exact (lt_of_le_of_lt zero_le (lt_add_one _)).not_ge hc

theorem Induction.lt_scale (x b : R) : x < scale B b ↔ B.len x ≤ B.len b := by
  rw [← I.zero_iff]
  obtain ⟨hl,hu⟩ := I.bounds x b
  constructor
  · intro h
    by_contra hn
    have he := mul_le_mul_of_nonneg_right (B.one_le.mpr (lt_of_le_of_ne zero_le (Ne.symm hn)))
      (zero_le : 0 ≤ scale B b)
    rw [one_mul] at he
    exact h.not_ge (he.trans hl)
  · intro e
    rwa [e,zero_add,one_mul] at hu

theorem Induction.scale_mono {a b} (h : B.len a ≤ B.len b) : scale B a ≤ scale B b := by
  by_contra! hc
  have h' := (I.lt_scale _ _).mp hc
  exact ((I.lt_scale _ b).mpr (h'.trans h)).false

theorem Induction.scale_eq {a b} (h : B.len a = B.len b) : scale B a = scale B b :=
  le_antisymm (I.scale_mono h.le) (I.scale_mono h.ge)

theorem Induction.unique {x b q : R} (hl : q * scale B b ≤ x)
    (hu : x < (q+1) * scale B b) : B.shr x (B.len b) = q := by
  obtain ⟨h1,h2⟩ := I.bounds x b
  apply le_antisymm
  · exact B.discrete.mp (lt_of_mul_lt_mul_right (h1.trans_lt hu) zero_le)
  · exact B.discrete.mp (lt_of_mul_lt_mul_right (hl.trans_lt h2) zero_le)

theorem Induction.top {x i} (h : B.len x = B.len i + 1) : odd B x (B.len i) := by
  have hn : B.shr x (B.len i) ≠ 0 := fun he =>
    (lt_add_one _).not_ge (h ▸ (I.zero_iff _ _).mp he)
  rcases B.digit x (B.len i) with he|he
  · rw [← h,(I.zero_iff x x).mpr le_rfl,mul_zero] at he
    exact (hn he).elim
  · exact he

theorem Induction.below {x i} (h : odd B x (B.len i)) : B.len i < B.len x := by
  by_contra! he
  unfold odd at h
  rw [(I.zero_iff x i).mpr he] at h
  exact (lt_of_le_of_lt zero_le (lt_add_one _)).ne h

end Digits

end Word

end Internal
end FeasibleLowerBounds
