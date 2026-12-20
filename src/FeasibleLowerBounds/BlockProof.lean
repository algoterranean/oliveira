module
public import FeasibleLowerBounds.BlockLoop

/-! Lemma 2.4 in the one-sorted theory. The number of supports, block size and support width bound are all inputs. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Sparse
open Weighted.Data

def result (t : ℕ) : OpenFormula Stage :=
  let σ := Weighted.Data.shift (Γ := Stage)
  let n := σ.natT length
  let S := Link.rowTerm (σ.strT table) n (.var .here)
  let small := OpenFormula.leNum (.add (card n S (σ.strT saved)) .one) (literal t)
  .and (.eqNum (Count.term saved length) base)
    (.and inPast (.and once (.not (Matrix.someBelow height (.not small)))))

theorem result_iff (n b N : M.Num) (A T : M.Str) (t : ℕ) (Y : M.Str) :
    (result t).Realize M.toLFPInterp (stage M n b N A T b Y) ↔ SparseSet M n b N A T t Y := by
  simp only [result,OpenFormula.Realize,LFPNumTerm.eval,Count.term_spec,literal_spec,
    inPast,once,Matrix.someBelow_iff,not_exists,not_and,not_not,succ_le]
  rfl

structure Input (Γ : List Sort2) where
  n : LFPNumTerm Γ
  b : LFPNumTerm Γ
  N : LFPNumTerm Γ
  B : LFPNumTerm Γ
  A : LFPStrTerm Γ
  T : LFPStrTerm Γ

namespace Input
variable (p : Input Γ) (t : ℕ)

def output := (loop t).state p.b (params p.n p.b p.N p.A p.T)

def premise : OpenFormula Γ :=
  let σ := Weighted.Data.shift (Γ := Γ)
  let w := σ.natT p.n
  let S := Link.rowTerm (σ.strT p.T) w (.var .here)
  let wide := OpenFormula.not (.leNum (Count.term S w) (σ.natT p.B))
  .and (.leNum .one p.b)
    (.and (.leNum (.mul p.b p.b) (Count.term p.A p.n))
      (.and (.not (Matrix.someBelow p.N wide))
        (.leNum (.add (.mul p.N (powTerm p.B t)) .one) (powTerm p.b t))))

def claim : OpenFormula Γ :=
  .imp (p.premise t) ((args p.n p.b p.N p.b p.A p.T (p.output t)).propT (result t))

variable (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "n" => p.n.eval E ρ
local notation "b" => p.b.eval E ρ
local notation "N" => p.N.eval E ρ
local notation "B" => p.B.eval E ρ
local notation "A" => p.A.eval E ρ
local notation "T" => p.T.eval E ρ

theorem env : (params p.n p.b p.N p.A p.T).Matches E ρ (data M n b N A T) :=
  (((((Sub.empty_match M ρ).pushS p.T).pushS p.A).pushN p.N).pushN p.b).pushN p.n

theorem output_eval : (p.output t).eval E ρ = run M n b N A T t := by
  rw [output,Loop.state,LFPStrTerm.eval,(env M p ρ).tuple]
  rfl

theorem premise_iff : (p.premise t).Realize E ρ ↔
    M.le M.one b ∧ M.le (M.mul b b) (Count.total M A n) ∧ GoodTable M n N B T ∧
      M.lt (M.mul N (pow M B t)) (pow M b t) := by
  simp only [premise,OpenFormula.Realize,LFPNumTerm.eval,Count.term_spec,Link.rowTerm_spec,
    Matrix.someBelow_iff,not_exists,not_and,not_not,powTerm_spec,succ_le,
    (shift_matches M ρ _).evalS,(shift_matches M ρ _).evalN]
  rfl

theorem valid : (p.claim t).Realize E ρ := by
  intro h
  obtain ⟨hb,ha,ht,hs⟩ := (premise_iff M p t ρ).mp h
  apply ((((env M p ρ).pushS (p.output t)).pushN p.b).realize (result t)).mpr
  apply (result_iff M n b N A T t _).mpr
  rw [output_eval]
  exact select M hb ha ht hs

open Word.Bootstrap.Jerabek
open FeasibleLowerBounds.FirstOrderProof (Proves)

theorem proof (hΓ : ∀ s ∈ Γ, s = Sort2.str) : Proves PV₁ (sentence (p.claim t)) :=
  (lift_proof hΓ (Ground.complete (fun Z η => valid Z p t η))).mono fragment_subset

end Input

abbrev Markers := [Sort2.str,.str,.str,.str,.str,.str]
def instanceTerm : Input Markers :=
  ⟨.len (.svar .here),.len (.svar (.there .here)),.len (.svar (.there (.there .here))),
    .len (.svar (.there (.there (.there .here)))),
    .svar (.there (.there (.there (.there .here)))),
    .svar (.there (.there (.there (.there (.there .here)))))⟩

theorem proof (t : ℕ) : FirstOrderProof.Proves Word.Bootstrap.Jerabek.PV₁
    (sentence (instanceTerm.claim t)) := instanceTerm.proof t (by simp [Markers])

end Sparse


end FeasibleLowerBounds.Internal.Restriction
