module
public import FeasibleLowerBounds.OrderedRefuter
public import FeasibleLowerBounds.Constructor
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryNormalization

/-! Polynomial-time environments for VPV. Number arguments are unary and finite strings are little-endian binary naturals. -/

@[expose] public section

namespace FeasibleLowerBounds.TermTime
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2 Turing.MultiTapeTM Cslib.Encoding
open ComputableInPolyTime
noncomputable section
open scoped Classical

variable {Γ Δ : List Sort2} {α β : Type} {enc : α ↪ List Bool} {enc' : β ↪ List Bool}

abbrev Std := standardVPVModel
abbrev interp := Std.toLFPInterp
abbrev Data (Γ : List Sort2) := Env ℕ ℕ Γ
abbrev Small (enc : α ↪ List Bool) (f : α → ℕ) := ComputableInPolyTime f enc encUnary
abbrev Word (enc : α ↪ List Bool) (f : α → ℕ) := ComputableInPolyTime f enc encNat
def Test (enc : α ↪ List Bool) (p : α → Prop) :=
  ComputableInPolyTime (fun x => decide (p x)) enc encBool

structure Feasible (enc : α ↪ List Bool) (ρ : α → Data Γ) : Prop where
  nums : ∀ i : ScopedVar Γ .num, Small enc (fun x => ρ x i)
  strs : ∀ i : ScopedVar Γ .str, Word enc (fun x => ρ x i)

namespace Feasible
variable {ρ : α → Data Γ}

theorem comp (h : Feasible enc ρ) {f : β → α} (hf : ComputableInPolyTime f enc' enc) :
    Feasible enc' (fun x => ρ (f x)) :=
  ⟨fun i => (h.nums i).comp hf,fun i => (h.strs i).comp hf⟩

theorem consN (h : Feasible enc ρ) {n : α → ℕ} (hn : Small enc n) :
    Feasible enc (Γ := .num :: Γ) (fun x => ScopedEnv.cons (n x) (ρ x)) := by
  constructor
  · intro i
    cases i with
    | here => exact hn
    | there i => exact h.nums i
  intro i
  cases i with
  | there i => exact h.strs i

theorem consS (h : Feasible enc ρ) {n : α → ℕ} (hn : Word enc n) :
    Feasible enc (Γ := .str :: Γ) (fun x => ScopedEnv.cons (n x) (ρ x)) := by
  constructor
  · intro i
    cases i with
    | there i => exact h.nums i
  intro i
  cases i with
  | here => exact hn
  | there i => exact h.strs i

theorem l2 (h : Feasible enc ρ) (t : L2NumTerm Γ) :
    Small enc (fun x => t.eval interp (ρ x)) := by
  induction t with
  | var i => exact h.nums i
  | zero => exact .const 0
  | one => exact .const 1
  | add _ _ ha hb => exact unary_add.comp (ha.prod hb)
  | mul _ _ ha hb => exact unary_mul.comp (ha.prod hb)
  | len i => exact binary_size.comp (h.strs i)

end Feasible

theorem mono (t : L2NumTerm (.num :: Γ)) (ρ : Data Γ) {i j : ℕ} (h : i ≤ j) :
    Nat.le (t.eval interp (ScopedEnv.cons i ρ)) (t.eval interp (ScopedEnv.cons j ρ)) := by
  induction t with
  | var v => cases v with
    | here => exact h
    | there => exact Nat.le_refl _
  | zero | one => exact Nat.le_refl _
  | add _ _ ha hb => exact Nat.add_le_add ha hb
  | mul _ _ ha hb => exact Nat.mul_le_mul ha hb
  | len v => cases v with
    | there => exact Nat.le_refl _

end
end FeasibleLowerBounds.TermTime
