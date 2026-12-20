module
public import FeasibleLowerBounds.TermMatrix

/-! The original inductive AND/OR-depth predicate implies the tests in the first-order premise, even with arbitrary NOT chains. -/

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

theorem base : Std.add ((Ordered.width D).eval interp ρ) (Internal.Small.num Std 2) = n+2 := by
  erw [width,literal]
  rfl

theorem size : Std.add (Std.add ((Ordered.width D).eval interp ρ) (Internal.Small.num Std 2))
    ((Ordered.gates D).eval interp ρ) = s := by
  erw [base,gates]
  rfl

theorem not_earlier (hc : C.Ordered n) {i j : ℕ} (hb : n+2 ≤ i) (hi : i < s)
    (e : C.gate (i-(n+2)) = .neg j) : j < i :=
  DAG.earlier hc hb hi (by simp [e,Gate.inputs])

theorem ordered (hc : C.Ordered n) : Ordered.ordered Std D ρ := by
  unfold Ordered.ordered
  erw [size,base]
  intro (i : ℕ) hi
  have hl := (std_lt ..).mp hi
  constructor
  · intro hn
    obtain ⟨hb,h⟩ := (neg C n hl).mp hn
    cases e : C.gate (i-(n+2)) with
    | neg j =>
      have hj := not_earlier C n hc hb hl e
      erw [pointer C n hl (Nat.lt_trans hj hl) e]
      refine ⟨hb,(std_lt ..).mpr hj,?_⟩
      intro (k : ℕ) hk
      erw [edge C n hl ((std_lt ..).mp hk),e]
      exact Finset.mem_singleton
    | _ => simp [e,isNot] at h
  · intro hb j hj h
    exact (std_lt ..).mpr (DAG.earlier hc hb hl ((edge C n hl ((std_lt ..).mp hj)).mp h))

theorem depth (hc : C.Ordered n) {d i : ℕ} (h : C.Depth n d i) (hi : i < s) :
    Ordered.depth Std D ρ d i := by
  have ho := ordered C n hc
  induction h with
  | input h =>
    apply Ordered.depth_input Std D ρ ho _
    · erw [size]; exact (std_lt ..).mpr hi
    erw [base]; exact Nat.not_le.mpr h
  | @neg d i j hb e _ ih =>
    have hj := Nat.lt_trans (not_earlier C n hc hb hi e) hi
    have hn := (neg C n hi).mpr ⟨hb,by simp [e,isNot]⟩
    apply (Ordered.depth_not Std D ρ ho (i := i) (by erw [size]; exact (std_lt ..).mpr hi) hn d).mpr
    erw [size,pointer C n hi hj e]
    exact ih hj
  | @logic d i hb e _ ih =>
    have hn : ¬Std.bit K i := by
      intro hh
      have h := ((neg C n hi).mp hh).2
      cases hg : C.gate (i-(n+2)) with
      | neg j => exact e j hg
      | _ => simp [hg,isNot] at h
    apply (Ordered.depth_logic Std D ρ (i := i) (by erw [size]; exact (std_lt ..).mpr hi)
      (by erw [base]; exact hb) hn d).mpr
    unfold Ordered.below
    erw [size]
    intro j hj h
    have hl := (std_lt ..).mp hj
    exact ih j ((edge C n hi hl).mp h) hl

theorem ac {d : ℕ} (h : C.AC n d) : Ordered.ac Std D ρ d := by
  refine ⟨ordered C n h.1,?_⟩
  erw [size]
  intro i hi
  have h' := (std_lt ..).mp hi
  exact depth C n h.1 (h.2 i h') h'

end Bridge

end
end FeasibleLowerBounds.TermTime
