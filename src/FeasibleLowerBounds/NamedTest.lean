module
public import FeasibleLowerBounds.TermEndToEnd

/-! Separate the witness and trace from the verifier. These two words are arbitrary inputs of the verifier. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction.Named
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open FeasibleLowerBounds.TermTime.Raw (term premise)
open Word Word.Bootstrap Word.Digits
open FirstOrder FirstOrder.Language
open Word.Bootstrap.Jerabek
open FeasibleLowerBounds.FirstOrderProof (Proves)

abbrev Eight := Sort2.str :: Sort2.str :: Ordered.Six
def shift (i : ScopedVar Ordered.Six .str) : LFPStrTerm Eight :=
  .svar (.there (.there i))

def circuit : Ordered Eight :=
  ⟨.len (shift .here),.len (shift (.there .here)),shift (.there (.there .here)),
    shift (.there (.there (.there .here))),shift (.there (.there (.there (.there .here))))⟩
def index : LFPNumTerm Eight := .len (shift (.there (.there (.there (.there (.there .here))))))
def solution : LFPStrTerm Eight := .svar .here
def history : LFPStrTerm Eight := .svar (.there .here)

def check (a : ℕ) (invert : Bool) : OpenFormula Eight :=
  let target := (circuit.network.task index 0 0).target a invert solution
  .and (.leNum (.len solution) circuit.width)
    (.and (circuit.equations solution history)
      (.not (Flip.eqv (.bit history index) target)))

variable (d ℓ a : ℕ) (invert : Bool)
def trace := Ordered.matrix.trace d (term d ℓ a invert)

variable (B : VPVModel.{0}) (η : Context B Ordered.Six)
local notation "E" => B.toLFPInterp
local notation "w" => Ordered.matrix.width.eval E η
local notation "i" => Ordered.output.eval E η

def extend (x y : B.Str) : Context B Eight := ScopedEnv.cons x (ScopedEnv.cons y η)

theorem check_iff (x y : B.Str) :
    (check a invert).Realize E (extend B η x y) ↔
      B.le (B.len x) w ∧ Ordered.evaluates B Ordered.matrix η x y ∧
        ¬(B.bit y i ↔ if invert then ¬Flip.divisible B w (Count.total B x w) a
          else Flip.divisible B w (Count.total B x w) a) := by
  simp only [check,OpenFormula.Realize,LFPNumTerm.eval,Ordered.equations_iff,
    Flip.eqv_iff,Flip.Task.target_iff]
  rfl

theorem expanded (N : ℕ) :
    (Ordered.matrix.statement Ordered.output d ℓ a invert N).Realize E η ↔
      ((premise d ℓ N).Realize E η →
        (check a invert).Realize E (extend B η ((term d ℓ a invert).eval E η)
          ((trace d ℓ a invert).eval E η))) := by
  rw [check_iff]
  have hc := Ordered.conclusion_iff B Ordered.matrix Ordered.output d ℓ a invert η
  exact ⟨fun h hp => hc.mp (h hp.1 hp.2.1 hp.2.2),
    fun h h₁ h₂ h₃ => hc.mpr (h ⟨h₁,h₂,h₃⟩)⟩

end FeasibleLowerBounds.Internal.Restriction.Named
