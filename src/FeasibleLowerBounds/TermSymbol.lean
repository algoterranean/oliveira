module
public import FeasibleLowerBounds.TermAgreement

/-! The machine computes exactly the named arithmetic output in the standard model. This identification is independent of the proof of disagreement. -/

@[expose] public section

namespace FeasibleLowerBounds.TermTime.Agreement
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open FeasibleLowerBounds.Internal FeasibleLowerBounds.Internal.Word FeasibleLowerBounds.Internal.Word.Bootstrap
open FeasibleLowerBounds.Internal.Restriction
open BinaryWord (unary usize)
noncomputable section
variable {Γ Δ : List Sort2}
local notation "E" => B.toLFPInterp

open Jerabek Jerabek.Standard
open Turing.MultiTapeTM Cslib.Encoding

def supply (ρ : Data Ordered.Six) : Context B Ordered.Six :=
  ScopedEnv.cons (ρ .here) (ScopedEnv.cons (ρ (.there .here))
    (ScopedEnv.cons (ρ (.there (.there .here))) (ScopedEnv.cons (ρ (.there (.there (.there .here))))
      (ScopedEnv.cons (ρ (.there (.there (.there (.there .here)))))
        (ScopedEnv.cons (ρ (.there (.there (.there (.there (.there .here)))))) ScopedEnv.empty)))))

theorem paired (ρ : Data Ordered.Six) : Paired (supply ρ) ρ := by
  constructor <;> intro i
  · repeat' cases ‹ScopedVar _ _›
  repeat' first | exact rfl | cases ‹ScopedVar _ _›

def vector (ρ : Data Ordered.Six) : Vec ℕ 6 := Erase.pack Ordinary.model.words (supply ρ)

theorem symbol (t : LFPStrTerm Ordered.Six) (ρ : Data Ordered.Six) :
    op (M := ℕ) (Named.name t) (vector ρ) = t.eval interp ρ := by
  rw [Named.name,naming]
  exact (Standard.run_eq (Named.program t) (vector ρ)).trans
    ((Named.eval_program Ordinary.model t (supply ρ)).trans (string t (paired ρ)))

theorem symbolFP (t : LFPStrTerm Ordered.Six) :
    ComputableInPolyTime (fun x => op (M := ℕ) (Named.name t) (vector (Raw.read x)))
      Raw.input encNat := by
  simp only [symbol]
  exact TermTime.string t Raw.feasible

variable (d ℓ a : ℕ) (invert : Bool)
def assignment (x : Raw.Input) := op (M := ℕ) (Named.refuter d ℓ a invert) (vector (Raw.read x))
def trace (x : Raw.Input) := op (M := ℕ) (Named.log d ℓ a invert) (vector (Raw.read x))

theorem pairFP : ComputableInPolyTime (fun x => (assignment d ℓ a invert x,trace d ℓ a invert x))
    Raw.input (encProd encNat encNat) :=
  (symbolFP (Raw.term d ℓ a invert)).prod (symbolFP (Named.trace d ℓ a invert))

theorem padded (x : Raw.Input) :
    Raw.refute d ℓ a invert x = Raw.pad x.1.length (assignment d ℓ a invert x) := by
  rw [assignment,Named.refuter,symbol]; rfl

theorem accepted {N b : ℕ} (h : Named.Result d ℓ a invert N b)
    {x : Raw.Input} (hv : Raw.valid d ℓ N x) :
    ofBits (Raw.guarded d ℓ a invert N x) = assignment d ℓ a invert x ∧
    (Named.check a invert).Realize interp
      (Named.extend Std (Raw.read x) (assignment d ℓ a invert x) (trace d ℓ a invert x)) := by
  obtain ⟨_,he⟩ := h.binary.accepted x hv
  rw [assignment,trace,Named.refuter,Named.log,symbol,symbol]
  refine ⟨he,?_⟩
  exact (Named.expanded d ℓ a invert Std (Raw.read x) N).mp
    (h.binary.models Std (Raw.read x)) hv.2.2

end
end FeasibleLowerBounds.TermTime.Agreement
