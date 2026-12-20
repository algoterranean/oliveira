module
public import FeasibleLowerBounds.TermDepth

/-! The ordinary wire values solve the first-order gate equations. Uniqueness identifies the designated bit of any certified trace. -/

@[expose] public section

namespace FeasibleLowerBounds.TermTime
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2 Turing.MultiTapeTM Cslib.Encoding
open ComputableInPolyTime
noncomputable section
open scoped Classical

variable {Γ Δ : List Sort2} {α β : Type} {enc : α ↪ List Bool} {enc' : β ↪ List Bool}

namespace Bridge
open FeasibleLowerBounds.Internal.Restriction
open FeasibleLowerBounds.Internal.Word.BinaryWord (unary usize)
open FeasibleLowerBounds.Parity (DAG Gate)
open FeasibleLowerBounds.Internal
variable (C : DAG) (n : ℕ)
local notation "s" => C.limit n
local notation "D" => Ordered.matrix
local notation "ρ" => Raw.data n (pack C n)
local notation "T" => Prod.fst (Prod.snd (pack C n))
local notation "K" => Prod.fst (Prod.snd (Prod.snd (pack C n)))
local notation "A" => Prod.fst (Prod.snd (Prod.snd (Prod.snd (pack C n))))

def values (y : ℕ) := mask s (fun i => C.wire n y.testBit i = true)

theorem value (y : ℕ) {i : ℕ} (hi : i < s) :
    Std.bit (values C n y) i ↔ C.wire n y.testBit i = true := member _ hi

theorem gate (hc : C.Ordered n) (y : ℕ) {i : ℕ} (hi : i < s) (hb : n+2 ≤ i)
    (hn : ¬Std.bit K i) :
    (C.gate (i-(n+2))).eval (C.wire n y.testBit) = true ↔
      Ordered.gateValue Std D ρ i (Std.bit (values C n y)) := by
  have earlier {j : ℕ} (h : j ∈ (C.gate (i-(n+2))).inputs) :=
    Nat.lt_trans (DAG.earlier hc hb hi h) hi
  unfold Ordered.gateValue
  erw [size]
  cases e : C.gate (i-(n+2)) with
  | neg j => exact False.elim (hn ((neg C n hi).mpr ⟨hb,by simp [e,isNot]⟩))
  | all S =>
    have ha := (conj C n hi).mpr (by simp [e,isAnd])
    erw [Parity.all_spec,ite_eq_left ha]
    constructor
    · intro h j hj he
      have hl := (std_lt ..).mp hj
      exact (value C n y hl).mpr (h j (by simpa only [e,Gate.inputs] using (edge C n hi hl).mp he))
    · intro h j hj
      have hm : j ∈ (C.gate (i-(n+2))).inputs := by rw [e]; exact hj
      have hl := earlier hm
      exact (value C n y hl).mp (h j ((std_lt ..).mpr hl) ((edge C n hi hl).mpr hm))
  | any S =>
    have ha : ¬Std.bit A i := by rw [conj C n hi,e]; exact id
    erw [Parity.any_spec,ite_eq_right ha]
    constructor
    · rintro ⟨j,hj,h⟩
      have hm : j ∈ (C.gate (i-(n+2))).inputs := by rw [e]; exact hj
      have hl := earlier hm
      exact ⟨j,(std_lt ..).mpr hl,(edge C n hi hl).mpr hm,(value C n y hl).mpr h⟩
    · rintro ⟨j,hj,he,h⟩
      have hl := (std_lt ..).mp hj
      exact ⟨j,by simpa only [e,Gate.inputs] using (edge C n hi hl).mp he,(value C n y hl).mp h⟩

theorem evaluates (hc : C.Ordered n) (y : ℕ) :
    Ordered.evaluates Std D ρ y (values C n y) := by
  unfold Ordered.evaluates
  erw [size,base]
  intro (i : ℕ) hi
  have hl := (std_lt ..).mp hi
  erw [value C n y hl,DAG.wire_spec hc hl]
  refine ⟨?_,?_,?_⟩
  · intro hb
    rw [ite_eq_left (Nat.lt_of_not_le hb),DAG.source]
    unfold Ordered.source
    erw [width,std_lt]
    change (if i < n then y.testBit i else decide (i = n+1)) = true ↔
      (i < n ∧ y.testBit i = true) ∨ i = n+1
    by_cases h : i < n
    · simp [h,show i ≠ n+1 by omega]
    simp [h]
  · intro hb hn
    have h := ((neg C n hl).mp hn).2
    rw [ite_eq_right (Nat.not_lt.mpr hb)]
    cases e : C.gate (i-(n+2)) with
    | neg j =>
      have hj := Nat.lt_trans (not_earlier C n hc hb hl e) hl
      erw [pointer C n hl hj e,value C n y hj,Parity.neg_spec]
      simp
    | _ => simp [e,isNot] at h
  · intro hb hn
    rw [ite_eq_right (Nat.not_lt.mpr hb)]
    exact gate C n hc y hl hb hn

theorem agrees (hc : C.Ordered n) {y Y : ℕ} (hy : Ordered.evaluates Std D ρ y Y) :
    Std.bit Y C.output ↔ C.eval n y.testBit = true := by
  have h := Ordered.unique Std D ρ (ordered C n hc) hy (evaluates C n hc y)
  exact (h C.output (by erw [size]; exact (std_lt ..).mpr hc.1)).trans (value C n y hc.1)

end Bridge

end
end FeasibleLowerBounds.TermTime
