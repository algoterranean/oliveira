module
public import FeasibleLowerBounds.NamedTest

/-! Give each output its own six-place function symbol in Jeřábek’s signature. Apply an independent eight-place test to the two outputs and the input words. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction.Named
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open FeasibleLowerBounds.TermTime.Raw (term premise)
open Word Word.Bootstrap Word.Digits
open FirstOrder FirstOrder.Language
open Word.Bootstrap.Jerabek
open FeasibleLowerBounds.FirstOrderProof (Proves)

def program {Γ : List Sort2} (t : LFPStrTerm Γ) : T Γ.length :=
  Recursion.lower (value (Erase.str t))

theorem eval_program {Γ : List Sort2} {R : Type} [Zero R] [Add R] [Mul R] [LE R]
    (P : Presentation R) (t : LFPStrTerm Γ) (η : Context P.internal Γ) :
    P.run (program t) (Erase.pack P.words η) = t.eval P.internal.toLFPInterp η := by
  let _ := P.semiring
  let _ := P.order
  let _ := P.strict
  let _ := P.canonical
  let _ := P.difference
  let _ := P.ordered
  exact (P.model.interp.value_spec (Erase.str t) _).trans (Erase.str_spec P.laws η t)

def name (t : LFPStrTerm Ordered.Six) : Symbol 6 := .name (compile (program t))
def call (t : LFPStrTerm Ordered.Six) : Body 6 := .app (name t) vars
def test (p : OpenFormula Ordered.Six) : Pred 6 := .eq (compile (compileTest p)) .one

variable (d ℓ a : ℕ) (invert : Bool) (N : ℕ)

def refuter := name (term d ℓ a invert)
def log := name (trace d ℓ a invert)
def arguments : Vec (Body 6) 8 :=
  push (call (term d ℓ a invert)) (push (call (trace d ℓ a invert)) vars)

def passes : Pred 6 :=
  .eq (.app (.name (compile (compileTest (check a invert)))) (arguments d ℓ a invert)) .one

def claim : L.Sentence := close (.imp (test (premise d ℓ N)) (passes d ℓ a invert))

theorem isUniversal : (claim d ℓ a invert N).IsUniversal := by
  apply universal_close (p := (Pred.imp (test (premise d ℓ N)) (passes d ℓ a invert)).render free)
  exact (BoundedFormula.IsQF.imp (BoundedFormula.IsAtomic.equal _ _).isQF
    (BoundedFormula.IsAtomic.equal _ _).isQF).isUniversal

variable (A : Type) [L.Structure A] [A ⊨ Fragment]
local notation "P" => reduct A
local notation "B" => Presentation.internal (reduct A)
variable (η : Context (reduct A).internal Ordered.Six)
noncomputable def inputs : Vec A 6 := Erase.pack (reduct A).words η
local notation "v" => inputs A η

theorem named (t : LFPStrTerm Ordered.Six) :
    op (M := A) (name t) v = t.eval (B).toLFPInterp η := by
  rw [name,naming]
  exact eval_program (reduct A) t η

theorem args :
    (fun j => Body.eval (M := A) v (arguments d ℓ a invert j)) =
      Erase.pack (P).words (extend B η (op (M := A) (refuter d ℓ a invert) v) (op (M := A) (log d ℓ a invert) v)) := by
  unfold arguments push
  rw [map_push,map_push]
  rfl


theorem test_iff (p : OpenFormula Ordered.Six) :
    (test p).holds v ↔ p.Realize (B).toLFPInterp η := by
  rw [test,Pred.holds,Body.one,Body.at_succ,Body.at_zero]
  exact eval_test P p η

theorem passes_iff :
    (passes d ℓ a invert).holds v ↔
      (check a invert).Realize (B).toLFPInterp (extend B η
        (op (M := A) (refuter d ℓ a invert) v) (op (M := A) (log d ℓ a invert) v)) := by
  rw [passes,Pred.holds,app_eval,naming,Body.one,Body.at_succ,Body.at_zero]
  erw [args d ℓ a invert A η]
  exact eval_test P (check a invert) (extend B η
    (op (M := A) (refuter d ℓ a invert) v) (op (M := A) (log d ℓ a invert) v))

theorem corresponds :
    (Pred.imp (test (premise d ℓ N)) (passes d ℓ a invert)).holds v ↔
      (Ordered.matrix.statement Ordered.output d ℓ a invert N).Realize (B).toLFPInterp η := by
  rw [Pred.holds,test_iff,passes_iff,refuter,log,named,named,expanded]

theorem equivalent :
    A ⊨ claim d ℓ a invert N ↔
      A ⊨ sentence (Ordered.matrix.statement Ordered.output d ℓ a invert N) := by
  rw [claim,close_iff,Restriction.readback A _ (by simp [Ordered.Six])]
  constructor
  · exact fun h ρ => (corresponds d ℓ a invert N A ρ).mp (h _)
  intro h u
  obtain ⟨ρ,rfl⟩ := Erase.strings (P).words (Γ := Ordered.Six) (by simp [Ordered.Six]) u
  exact (corresponds d ℓ a invert N A ρ).mpr (h ρ)

end FeasibleLowerBounds.Internal.Restriction.Named
