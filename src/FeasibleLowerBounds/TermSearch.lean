module
public import FeasibleLowerBounds.TermBoolean

/-! Bounded minimization and finite string comprehension via polynomial range enumeration, search and little-endian packing. -/

@[expose] public section

namespace FeasibleLowerBounds.TermTime
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2 Turing.MultiTapeTM Cslib.Encoding
open ComputableInPolyTime
noncomputable section
open scoped Classical

variable {Γ Δ : List Sort2} {α β : Type} {enc : α ↪ List Bool} {enc' : β ↪ List Bool}

theorem first {n a : ℕ} {p : ℕ → Prop} (hl : a ≤ n)
    (hs : a < n → p a) (hm : ∀ i, i < a → ¬p i) :
    (List.range n).findIdx (fun i => decide (p i)) = a := by
  rcases hl.eq_or_lt with rfl | h
  · simpa using (List.findIdx_eq_length (p := fun i => decide (p i)) (xs := List.range a)).mpr
      (fun i hi => decide_eq_false (hm i (by simpa using hi)))
  rw [List.findIdx_eq (by simpa using h)]
  exact ⟨by simp [hs h],fun j hj => by simp [hm j hj]⟩

theorem search {n a : α → ℕ} (p : α → ℕ → Prop) (hn : Small enc n)
    (hp : Test (encProd enc encUnary) (fun x => p x.1 x.2))
    (hl : ∀ x, a x ≤ n x) (hs : ∀ x, a x < n x → p x (a x))
    (hm : ∀ x i, i < a x → ¬p x i) : Small enc a := by
  have h := hn.unary_range'.findIdxWithInput (pred := fun x i => decide (p x i)) hp
  exact h.of_enc_eq (fun x => congrArg encUnary (first (p := p x) (hl x) (hs x) (hm x)).symm)

theorem encode_bit (n : ℕ) (f : ℕ → Bool) (i : ℕ) :
    (ofBits ((List.range n).map f)).testBit i = true ↔ i < n ∧ f i = true := by
  induction n generalizing f i with
  | zero => simp [ofBits]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map]
    change (Nat.bit (f 0) (ofBits _)).testBit i = true ↔ _
    cases i with
    | zero => simp
    | succ i => simp [Nat.testBit_bit_succ,ih]

theorem tabulate {n a : α → ℕ} (p : α → ℕ → Prop) (hn : Small enc n)
    (hp : Test (encProd enc encUnary) (fun x => p x.1 x.2))
    (he : ∀ x i, (a x).testBit i = true ↔ i < n x ∧ p x i) : Word enc a := by
  have h := bitsToNat.comp (listToBits.comp (hn.unary_range'.mapWithInput
    (f := fun x i => decide (p x i)) hp))
  apply h.of_enc_eq
  intro x
  apply congrArg encNat
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,he,encode_bit,decide_eq_true_eq]

theorem std_lt (x y : ℕ) : Std.lt x y ↔ x < y :=
  ⟨fun h => Nat.lt_of_le_of_ne h.1 h.2,fun h => ⟨h.le,h.ne⟩⟩

theorem different {x y : α → ℕ} (hx : Word enc x) (hy : Word enc y) :
    Small enc (fun a => Std.fSE (x a) (y a)) := by
  have h := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  apply search (fun a j => ¬((x a).testBit j = true ↔ (y a).testBit j = true))
    (binary_size.comp hx) (((Test.bit (hx.comp h) i).iff (Test.bit (hy.comp h) i)).neg)
  · exact fun a => Std.fSE_le _ _
  · exact fun a h => Std.fSE_diff _ _ ((std_lt ..).mpr h)
  exact fun a j hj => not_not.mpr (Std.fSE_minimal _ _ j ((std_lt ..).mpr hj))

end
end FeasibleLowerBounds.TermTime
