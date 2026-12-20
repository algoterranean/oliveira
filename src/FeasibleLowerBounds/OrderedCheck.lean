module
public import FeasibleLowerBounds.OrderedUnique

/-! Open order and depth tests for the original matrix. Each NOT row names exactly one earlier wire. The recursive depth test uses the computed NOT scan. -/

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

def every (W : LFPNumTerm Γ) (p : OpenFormula (.num :: Γ)) :=
  OpenFormula.not (Matrix.someBelow W (.not p))

theorem every_iff (W : LFPNumTerm Γ) (p : OpenFormula (.num :: Γ)) (ρ : Context M Γ) :
    (every W p).Realize M.toLFPInterp ρ ↔ ∀ i, M.lt i (W.eval M.toLFPInterp ρ) →
      p.Realize M.toLFPInterp (ScopedEnv.cons i ρ) := by
  simp only [every,OpenFormula.Realize,Matrix.someBelow_iff,not_exists,not_and,not_not]

def wire := LFPNumTerm.var (Γ := .num :: Γ) .here
def u := LFPNumTerm.var (Γ := .num :: .num :: Γ) (.there .here)
def v := LFPNumTerm.var (Γ := .num :: .num :: Γ) .here
def childSub : Sub (.num :: Γ) (.num :: .num :: Γ) := twice.pushN v
def isGate : OpenFormula (.num :: Γ) := .leNum (shift.natT C.base) wire
def edgeAt : OpenFormula (.num :: .num :: Γ) :=
  .bit (twice.strT C.edges) (.add (.mul u (twice.natT C.size)) v)

def orderedAt : OpenFormula (.num :: Γ) :=
  let n := shift.natT C.size
  let a := Chain.pointer n (shift.strT C.edges) wire
  .and (.imp (.bit (shift.strT C.neg) wire)
      (.and C.isGate (.and (.leNum (.add a .one) wire)
        (every n (Flip.eqv C.edgeAt (.eqNum v (shift.natT a)))))))
    (.imp C.isGate (every n (.imp C.edgeAt (.leNum (.add v .one) u))))

def belowTest (p : OpenFormula (.num :: Γ)) :=
  every (shift.natT C.size) (.imp C.edgeAt (childSub.propT p))

def throughTest (p : OpenFormula (.num :: Γ)) :=
  let r := rowTerm (twice.strT C.chains) (.add (twice.natT C.size) .one) u
  every (shift.natT C.size) (.imp (.bit r v)
    (.and (.not (.bit (twice.strT C.neg) v)) (childSub.propT p)))

def depthTest : ℕ → OpenFormula (.num :: Γ)
  | 0 => C.throughTest (.not C.isGate)
  | d+1 => C.throughTest (.imp C.isGate (C.belowTest (depthTest d)))

def check (d : ℕ) : OpenFormula Γ :=
  .and (every C.size C.orderedAt) (every C.size (C.depthTest d))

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

theorem child_match (i j : M.Num) :
    childSub.Matches E (ScopedEnv.cons j (η i)) (η j) :=
  (twice_spec M ρ i j).pushN v

theorem edgeAt_iff (i j : M.Num) : C.edgeAt.Realize E (ScopedEnv.cons j (η i)) ↔
    M.bit T (coord M s i j) := by
  simp only [edgeAt,OpenFormula.Realize,LFPNumTerm.eval,(twice_spec M ρ i j).evalN,
    (twice_spec M ρ i j).evalS,size_spec]
  rfl

theorem gate_iff (i : M.Num) : C.isGate.Realize E (η i) ↔ M.le b i := by
  rw [isGate,OpenFormula.Realize,(shift_matches M ρ i).evalN,base_spec]; rfl

theorem ordered_iff : (every C.size C.orderedAt).Realize E ρ ↔ C.ordered M ρ := by
  rw [every_iff,size_spec]
  refine forall_congr' fun i => imp_congr Iff.rfl ?_
  simp only [orderedAt,OpenFormula.Realize,every_iff,Flip.eqv_iff,edgeAt_iff,gate_iff,
    LFPNumTerm.eval,(shift_matches M (η i) _).evalN,Chain.pointer_spec,
    (shift_matches M ρ i).evalN,(shift_matches M ρ i).evalS,size_spec,succ_le]
  rfl

theorem below_iff (p : OpenFormula (.num :: Γ)) (i : M.Num) :
    (C.belowTest p).Realize E (η i) ↔ C.below M ρ i (fun j => p.Realize E (η j)) := by
  simp only [belowTest,every_iff,OpenFormula.Realize,edgeAt_iff,(shift_matches M ρ i).evalN,
    size_spec,(child_match M ρ i _).realize]
  rfl

theorem through_iff (p : OpenFormula (.num :: Γ)) (i : M.Num) :
    (C.throughTest p).Realize E (η i) ↔ C.through M ρ i (fun j => p.Realize E (η j)) := by
  simp only [throughTest,every_iff,OpenFormula.Realize,(shift_matches M ρ i).evalN,
    size_spec,(child_match M ρ i _).realize,rowTerm_spec,LFPNumTerm.eval,
    (twice_spec M ρ i _).evalN,(twice_spec M ρ i _).evalS,chains,Chain.term_spec]
  rfl

theorem depth_iff (d : ℕ) (i : M.Num) : (C.depthTest d).Realize E (η i) ↔ C.depth M ρ d i := by
  induction d generalizing i with
  | zero =>
    rw [depthTest,through_iff,depth]
    simp only [through,OpenFormula.Realize,gate_iff]
  | succ d ih =>
    rw [depthTest,through_iff,depth]
    simp only [through,OpenFormula.Realize,gate_iff,below_iff,below,ih]

theorem check_iff (d : ℕ) : (C.check d).Realize E ρ ↔ C.ac M ρ d := by
  rw [check,OpenFormula.Realize,ordered_iff,every_iff,size_spec]
  exact and_congr Iff.rfl (forall_congr' fun i => imp_congr Iff.rfl (depth_iff M C ρ d i))

end Ordered


end FeasibleLowerBounds.Internal.Restriction
