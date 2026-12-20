module
public import FeasibleLowerBounds.OrderedCheck

/-! An open Boolean verifier for the original gate equations, independent of the signed-network evaluator. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Ordered
open Weighted.Data (shift shift_matches)
open Link Network
variable (C : Ordered Γ)

def inputTest (Z : LFPStrTerm Γ) : OpenFormula (.num :: Γ) :=
  let n := shift.natT C.width
  .or (.and (.leNum (.add wire .one) n) (.bit (shift.strT Z) wire)) (.eqNum wire (.add n .one))

def logicTest (Y : LFPStrTerm Γ) : OpenFormula (.num :: Γ) :=
  let a := OpenFormula.bit (shift.strT C.conj) wire
  let child := OpenFormula.bit (twice.strT Y) v
  let n := shift.natT C.size
  .and (.imp a (every n (.imp C.edgeAt child)))
    (.imp (.not a) (Matrix.someBelow n (.and C.edgeAt child)))

def equations (Z Y : LFPStrTerm Γ) : OpenFormula Γ :=
  let x := OpenFormula.bit (shift.strT Y) wire
  let hn := OpenFormula.bit (shift.strT C.neg) wire
  let child := Chain.pointer (shift.natT C.size) (shift.strT C.edges) wire
  every C.size (.and (.imp (.not C.isGate) (Flip.eqv x (C.inputTest Z)))
    (.and (.imp C.isGate (.imp hn (Flip.eqv x (.not (.bit (shift.strT Y) child)))))
      (.imp C.isGate (.imp (.not hn) (Flip.eqv x (C.logicTest Y))))))

variable (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "w" => C.width.eval E ρ
local notation "g" => C.gates.eval E ρ
local notation "b" => M.add w (num M 2)
local notation "s" => M.add b g
local notation "T" => C.edges.eval E ρ
local notation "K" => C.neg.eval E ρ
local notation "A" => C.conj.eval E ρ
local notation "U" => Chain.atRow M s K T
local notation "D" => network C

local notation "η" => fun i => (ScopedEnv.cons i ρ : Context M (Sort2.num :: Γ))

theorem input_iff (Z : LFPStrTerm Γ) (i : M.Num) :
    (C.inputTest Z).Realize E (η i) ↔ C.source M ρ i (Z.eval E ρ) := by
  simp only [inputTest,OpenFormula.Realize,LFPNumTerm.eval,(shift_matches M ρ i).evalN,
    (shift_matches M ρ i).evalS,succ_le]
  rfl

theorem logic_iff (Y : LFPStrTerm Γ) (i : M.Num) :
    (C.logicTest Y).Realize E (η i) ↔ C.gateValue M ρ i (M.bit (Y.eval E ρ)) := by
  simp only [logicTest,OpenFormula.Realize,every_iff,Matrix.someBelow_iff,edgeAt_iff,
    (shift_matches M ρ i).evalN,(shift_matches M ρ i).evalS,size_spec,
    (twice_spec M ρ i _).evalS]
  change ((M.bit A i → ∀ j, M.lt j s → M.bit T (coord M s i j) → M.bit (Y.eval E ρ) j) ∧
    (¬ M.bit A i → ∃ j, M.lt j s ∧ M.bit T (coord M s i j) ∧ M.bit (Y.eval E ρ) j)) ↔ _
  by_cases h : M.bit A i <;> simp [gateValue,h]

theorem equations_iff (Z Y : LFPStrTerm Γ) :
    (C.equations Z Y).Realize E ρ ↔ C.evaluates M ρ (Z.eval E ρ) (Y.eval E ρ) := by
  rw [equations,every_iff,size_spec]
  refine forall_congr' fun i => imp_congr Iff.rfl ?_
  simp only [OpenFormula.Realize,Flip.eqv_iff,gate_iff,input_iff,logic_iff,Chain.pointer_spec,
    (shift_matches M ρ i).evalN,(shift_matches M ρ i).evalS,size_spec]
  rfl

end Ordered


end FeasibleLowerBounds.Internal.Restriction
