module
public import FeasibleLowerBounds.NegationRows

/-! Convert ordered AND/OR/NOT rows to a signed network. Sources are held fixed and a whole NOT chain is read with one signed row. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

structure Ordered (Γ : List Sort2) where
  width : LFPNumTerm Γ
  gates : LFPNumTerm Γ
  edges : LFPStrTerm Γ
  neg : LFPStrTerm Γ
  conj : LFPStrTerm Γ

namespace Ordered
open Weighted.Data (shift shift_matches)
open Link Network
variable (C : Ordered Γ)

def base := LFPNumTerm.add C.width (literal 2)
def size := LFPNumTerm.add C.base C.gates
def chains := Chain.term C.size C.neg C.edges C.size

def grid (W : LFPNumTerm Γ) (p : OpenFormula (.num :: .num :: Γ)) :=
  Tabulate.term (Mark.term (shift.natT W) p) W W

theorem grid_iff (W : LFPNumTerm Γ) (p : OpenFormula (.num :: .num :: Γ)) (ρ : Context M Γ)
    {i j : M.Num} (hi : M.lt i (W.eval M.toLFPInterp ρ)) (hj : M.lt j (W.eval M.toLFPInterp ρ)) :
    M.bit ((grid W p).eval M.toLFPInterp ρ) (coord M (W.eval M.toLFPInterp ρ) i j) ↔
      p.Realize M.toLFPInterp (ScopedEnv.cons j (ScopedEnv.cons i ρ)) := by
  rw [grid,Tabulate.term_spec]
  refine ((entry M _ _ _ _).trans (and_iff_right hj)).symm.trans ?_
  rw [Tabulate.atRow _ M _ _ _ hi,
    Mark.spec,Mark.bit,(shift_matches M ρ i).evalN,and_iff_right hj]
  rw [Mark.spec,(shift_matches M ρ i).evalN]
  exact M.compStr_len_le _ _ _

def twice : Sub Γ (.num :: .num :: Γ) := Sub.lift (fun v => .there (.there v))
def fromRow (σ : Sub Γ (.num :: .num :: Γ)) :=
  let i := LFPNumTerm.var (Γ := .num :: .num :: Γ) (.there .here)
  let j := LFPNumTerm.var (Γ := .num :: .num :: Γ) .here
  let n := σ.natT C.size
  let gate := OpenFormula.leNum (σ.natT C.base) i
  let inv := OpenFormula.bit (σ.strT C.neg) i
  let ref := rowTerm (σ.strT C.chains) (.add n .one) i
  let edge := OpenFormula.bit (σ.strT C.edges) (.add (.mul i n) j)
  OpenFormula.and (.imp (.not gate) (.eqNum i j))
    (.imp gate (.and (.imp inv (.bit ref j)) (.imp (.not inv) edge)))

def incoming : OpenFormula (.num :: .num :: Γ) :=
  let σ := twice (Γ := Γ)
  let i := LFPNumTerm.var (Γ := .num :: .num :: Γ) (.there .here)
  .and (.leNum (σ.natT C.base) i)
    (.and (.not (.bit (σ.strT C.neg) i)) (.bit (σ.strT C.conj) i))

def outgoing : OpenFormula (.num :: Γ) :=
  let σ := shift (Γ := Γ)
  let i := LFPNumTerm.var (Γ := .num :: Γ) .here
  let n := σ.natT C.size
  let inv := OpenFormula.bit (σ.strT C.neg) i
  let ref := rowTerm (σ.strT C.chains) (.add n .one) i
  .and (.leNum (σ.natT C.base) i)
    (.and (.imp inv (.bit ref n)) (.imp (.not inv) (.bit (σ.strT C.conj) i)))

def network : Network Γ :=
  ⟨C.width,C.size,grid C.size (C.fromRow twice),grid C.size C.incoming,Mark.term C.size C.outgoing⟩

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

theorem base_spec : C.base.eval E ρ = b := by simp only [base,LFPNumTerm.eval,literal_spec]
theorem size_spec : C.size.eval E ρ = s := by rw [size,LFPNumTerm.eval,base_spec]

theorem twice_spec (i j : M.Num) : (twice (Γ := Γ)).Matches E (ScopedEnv.cons j (ScopedEnv.cons i ρ)) ρ :=
  ⟨fun _ => rfl,fun _ => rfl⟩

theorem edge_iff {i j : M.Num} (hi : M.lt i s) (hj : M.lt j s) :
    M.bit (Network.edge D |>.eval E ρ) (coord M s i j) ↔
      (¬ M.le b i → i = j) ∧ (M.le b i → (M.bit K i → M.bit (U i) j) ∧
        (¬ M.bit K i → M.bit T (coord M s i j))) := by
  have e := twice_spec M ρ i j
  have h := grid_iff M C.size (C.fromRow twice) ρ (i := i) (j := j)
    (by rw [size_spec]; exact hi) (by rw [size_spec]; exact hj)
  rw [size_spec] at h
  refine h.trans ?_
  simp only [fromRow,OpenFormula.Realize,rowTerm_spec,LFPNumTerm.eval,e.evalN,e.evalS,base_spec,
    chains,Chain.term_spec,size_spec]
  rfl

theorem incoming_iff {i j : M.Num} (hi : M.lt i s) (hj : M.lt j s) :
    M.bit (Network.negIn D |>.eval E ρ) (coord M s i j) ↔ M.le b i ∧ ¬M.bit K i ∧ M.bit A i := by
  have e := twice_spec M ρ i j
  have h := grid_iff M C.size C.incoming ρ (i := i) (j := j)
    (by rw [size_spec]; exact hi) (by rw [size_spec]; exact hj)
  rw [size_spec] at h
  refine h.trans ?_
  simp only [incoming,OpenFormula.Realize,e.evalN,e.evalS,base_spec]
  rfl

theorem outgoing_iff {i : M.Num} (hi : M.lt i s) :
    M.bit (Network.negOut D |>.eval E ρ) i ↔ M.le b i ∧
      (M.bit K i → M.bit (U i) s) ∧ (¬M.bit K i → M.bit A i) := by
  have e := shift_matches M ρ i
  simp only [network,Mark.spec,Mark.bit,size_spec,and_iff_right hi,outgoing,OpenFormula.Realize,
    rowTerm_spec,LFPNumTerm.eval,e.evalS,e.evalN,base_spec,chains,Chain.term_spec]
  rfl

end Ordered


end FeasibleLowerBounds.Internal.Restriction
