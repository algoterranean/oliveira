module
public import FeasibleLowerBounds.WideSize

/-! A seven-word circuit interface and the independent existential error matrix. All internal descriptions have representatives, including descriptions in nonstandard models. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Oliveira
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open Word Word.Bootstrap Word.Bootstrap.Jerabek
open FirstOrder FirstOrder.Language
open FeasibleLowerBounds.FirstOrderProof (Proves)
open Restriction
variable {Γ : List Sort2}

namespace Wide
open Link
variable {M : VPVModel.{0}}

open Estimate Descent
abbrev Params := [Sort2.str,.str,.str,.str,.str,.str,.str]
def width : LFPNumTerm Params := .len (.svar .here)
def gates : LFPNumTerm Params := .len (.svar (.there .here))
def slots : LFPNumTerm Params := .len (.svar (.there (.there .here)))
def flags : LFPStrTerm Params := .svar (.there (.there (.there .here)))
def refs : LFPStrTerm Params := .svar (.there (.there (.there (.there .here))))
def enable : LFPStrTerm Params := .svar (.there (.there (.there (.there (.there .here)))))
def pairs : LFPStrTerm Params := .svar (.there (.there (.there (.there (.there (.there .here))))))

def subst : Sub Fields Params :=
  Sub.pushN gates (Sub.pushN slots (Sub.pushS flags (Sub.pushS refs
    (Sub.pushS enable (Sub.pushS pairs Sub.empty)))))

def cast (σ : Sub Fields Γ) : Description Γ :=
  ⟨σ.natT expansion.H,σ.strT expansion.tag,σ.strT expansion.L,σ.strT expansion.R,
    σ.strT expansion.leftOn,σ.strT expansion.leftSet,σ.strT expansion.rightOn,σ.strT expansion.rightSet⟩

def premise (ℓ N : ℕ) : OpenFormula Params :=
  .and (.leNum (literal N) width) (.and (.leNum gates (powTerm width ℓ))
    (.and (.leNum slots (.add (.add (.mul width width) gates) (literal 2)))
      ((cast subst).valid width)))

def shift : Sub Params (.str :: Params) := Sub.lift (fun i => .there i)
def check (k : ℕ) : OpenFormula (.str :: Params) :=
  let n := shift.natT width
  let σ : Sub Fields (.str :: Params) := ⟨fun i => shift.natT (subst.num i),
    fun i => shift.strT (subst.str i)⟩
  let G := LFPStrTerm.svar (Γ := .str :: Params) .here
  .and (Graph.simpleTest n G) (.not (Flip.eqv ((cast σ).yes n G) (Graph.test k n G)))

def sentence (ℓ k N : ℕ) := lower (premise ℓ N) (check k)

variable (M : VPVModel.{0})
local notation "E" => M.toLFPInterp
theorem cast_iff (σ : Sub Fields Γ) (ρ : Context M Γ) (D : Circuit M)
    (h : σ.Matches E ρ (data D)) : (cast σ).read M ρ = expand D := by
  simp only [Description.read,cast,h.evalN,h.evalS]
  rfl

variable (η : Context M Params)
def read : Circuit M :=
  ⟨gates.eval E η,slots.eval E η,flags.eval E η,refs.eval E η,⟨enable.eval E η,pairs.eval E η⟩⟩
local notation "w" => LFPNumTerm.eval E width η
local notation "D" => read M η

theorem matches_data : subst.Matches E η (data D) :=
  ((((((Sub.empty_match M η).pushS pairs).pushS enable).pushS refs).pushS flags).pushN slots).pushN gates

theorem premise_iff (ℓ N : ℕ) :
    (premise ℓ N).Realize E η ↔ M.le (Small.num M N) w ∧ admissible D w ℓ := by
  simp only [premise,OpenFormula.Realize,literal_spec,powTerm_spec,LFPNumTerm.eval,
    Description.valid_spec,cast_iff M subst η D (matches_data M η),legal]
  rfl

theorem check_iff (k : ℕ) (G : M.Str) :
    (check k).Realize E (ScopedEnv.cons G η) ↔
      Graph.simple M w G ∧ ¬(accepts D w G ↔ Graph.has M w G k) := by
  let σ : Sub Fields (.str :: Params) :=
    ⟨fun i => shift.natT (subst.num i),fun i => shift.strT (subst.str i)⟩
  have e : shift.Matches E (ScopedEnv.cons G η) η := ⟨fun _ => rfl,fun _ => rfl⟩
  have h : σ.Matches E (ScopedEnv.cons G η) (data D) :=
    ⟨fun i => (e.evalN _).trans ((matches_data M η).n i),
      fun i => (e.evalS _).trans ((matches_data M η).s i)⟩
  simp only [check,OpenFormula.Realize,Graph.simpleTest_iff,Flip.eqv_iff,Description.yes_spec,
    Graph.test_spec,e.evalN]
  erw [cast_iff M σ _ D h,correct]
  rfl

def supply (n : M.Num) (C : Circuit M) : Context M Params :=
  ScopedEnv.cons (Count.allOnes M n) (ScopedEnv.cons (Count.allOnes M C.last)
    (ScopedEnv.cons (Count.allOnes M C.endSlot) (ScopedEnv.cons C.flags
      (ScopedEnv.cons C.refs (ScopedEnv.cons C.sources.mask (Count.on M C.sources.entries))))))

theorem width_supply (n : M.Num) (C : Circuit M) : width.eval E (supply M n C) = n :=
  Partial.length_ones M (.var .here) (num1 M n)

theorem read_supply (n : M.Num) (C : Circuit M) : read M (supply M n C) = C := by
  have g : gates.eval E (supply M n C) = C.last :=
    Partial.length_ones M (.var .here) (num1 M C.last)
  have h : slots.eval E (supply M n C) = C.endSlot :=
    Partial.length_ones M (.var .here) (num1 M C.endSlot)
  rw [read,g,h]
  rfl

end Wide

end FeasibleLowerBounds.Internal.Oliveira
