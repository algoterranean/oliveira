module
public import FeasibleLowerBounds.SignedBundle

/-! Fill retained coordinates from an arbitrary bit string, freeze the rest, and evaluate both literal signs. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Fill
open Project Incidence
def test : OpenFormula [.num,.num,.str,.str,.str] :=
  let i := LFPNumTerm.var (Γ := [.num,.num,.str,.str,.str]) .here
  let kept := OpenFormula.bit (.svar (.there (.there .here))) i
  .and (.imp kept (.bit (.svar (.there (.there (.there (.there .here))))) i))
    (.imp (.not kept) (.eqNum (Palette.colorTerm (literal 2)
      (.svar (.there (.there (.there .here)))) i) .one))

def literalTest : OpenFormula [.num,.num,.str] :=
  let a := LFPNumTerm.var (Γ := [.num,.num,.str]) .here
  let L := LFPNumTerm.var (Γ := [.num,.num,.str]) (.there .here)
  Flip.eqv (.bit (.svar (.there (.there .here))) (Digit.divTerm L (literal 2) a))
    (.eqNum (Digit.remTerm L (literal 2) a) .one)

def term (W : LFPNumTerm Γ) (R Y Z : LFPStrTerm Γ) :=
  LFPStrTerm.compStr (.var .here) test (.consNum W (.consStr R (.consStr Y (.consStr Z .nil))))

def literals (W : LFPNumTerm Γ) (X : LFPStrTerm Γ) :=
  LFPStrTerm.compStr (.var .here) literalTest (.consNum (laneTerm W) (.consStr X .nil))

variable (w : M.Num) (R Y Z : M.Str)
local notation "L" => lanes M w

def bits := M.compStrVal (.var .here) test
  (ScopedEnv.cons w (ScopedEnv.cons R (ScopedEnv.cons Y (Count.on M Z))))

def truth (X : M.Str) := M.compStrVal (.var .here) literalTest (ScopedEnv.cons L (Count.on M X))

theorem bits_iff (i : M.Num) : M.bit (bits M w R Y Z) i ↔ M.lt i w ∧
    (M.bit R i → M.bit Z i) ∧ (¬M.bit R i → Palette.color M (num M 2) Y i = M.one) := by
  simp only [bits,M.compStr_bit,test,OpenFormula.Realize,Palette.color_spec,literal_spec]
  rfl

theorem retained {i : M.Num} (hi : M.lt i w) (hr : M.bit R i) :
    M.bit (bits M w R Y Z) i ↔ M.bit Z i := by simp [bits_iff,hi,hr]

theorem frozen {i : M.Num} (hi : M.lt i w) (hr : ¬M.bit R i) :
    M.bit (bits M w R Y Z) i ↔ Palette.color M (num M 2) Y i = M.one := by
  simp [bits_iff,hi,hr]

theorem truth_iff (X : M.Str) (a : M.Num) : M.bit (truth M w X) a ↔
    M.lt a L ∧ (M.bit X (varOf M L a) ↔ sign M w a = M.one) := by
  simp only [truth,M.compStr_bit,literalTest,Flip.eqv_iff,OpenFormula.Realize,
    Digit.div_spec,Digit.rem_spec,literal_spec]
  rfl

theorem extendsOn : CleanSigned.extendsOn M w R Y (truth M w (bits M w R Y Z)) := by
  intro a ha hr he
  rw [truth_iff,frozen M w R Y Z (Project.range M w ha).1 hr,he]
  exact ⟨ha,Iff.rfl⟩

local notation "E" => M.toLFPInterp
theorem term_spec (W : LFPNumTerm Γ) (A B C : LFPStrTerm Γ) (ρ : Context M Γ) :
    (term W A B C).eval E ρ = bits M (W.eval E ρ) (A.eval E ρ) (B.eval E ρ) (C.eval E ρ) := rfl

theorem literals_spec (W : LFPNumTerm Γ) (A : LFPStrTerm Γ) (ρ : Context M Γ) :
    (literals W A).eval E ρ = truth M (W.eval E ρ) (A.eval E ρ) := by
  simp only [literals,LFPStrTerm.eval,TermEnv.eval,laneTerm,LFPNumTerm.eval,literal_spec]
  rfl

end Fill


end FeasibleLowerBounds.Internal.Restriction
