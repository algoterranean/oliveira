module
public import FeasibleLowerBounds.SignedCompletion

/-! Open input and output tests for the joint restriction. Each equality evaluates a source table and the last state on the same literal mask. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace History
open SignedReduce Layer
variable (W N : LFPNumTerm Γ) (X V : LFPStrTerm Γ) (q t : ℕ) (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "w" => W.eval E ρ
local notation "m" => N.eval E ρ
local notation "T" => X.eval E ρ

def test : OpenFormula Γ :=
  (input W N X q t).propT (.and (check q).toOpen (.and (.leNum (.len table) (.mul height n))
    (consistentRows n height table)))

def same : OpenFormula Γ :=
  (((input W N X q t).pushS V).pushN N).propT (Value.same q)

theorem test_iff : (test W N X q t).Realize E ρ ↔ valid M w m T q := by
  rw [test,(input_spec M q t W N X ρ).realize,OpenFormula.Realize,M.realize_toOpen,
    check_iff,OpenFormula.Realize]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact rows_iff M _ _ _ _ rfl

theorem same_iff : (same W N X V q t).Realize E ρ ↔ agree M w m T q t (V.eval E ρ) := by
  rw [same,(((input_spec M q t W N X ρ).pushS V).pushN N).realize]
  exact Value.same_iff M _ _ _ _ _ _ q m

end History

namespace Bundle
open Weighted.Data (shift shift_matches)
variable (J : Tables Γ) (W G H B : LFPNumTerm Γ) (A V : LFPStrTerm Γ) (q t : ℕ)

def good : OpenFormula Γ :=
  .not (Matrix.someBelow G (.not (.and (.leNum J.height (shift.natT H))
    (History.test (shift.natT W) J.height J.table q t))))

def allEqual : OpenFormula Γ :=
  .not (Matrix.someBelow G (.not
    (History.same (shift.natT W) J.height J.table (shift.strT V) q t)))

def selected : OpenFormula Γ :=
  (Sparse.args W B (.mul G H) B A (supports J W G H q t) (retained J W G H B A q t)).propT
    (Sparse.result (q+1))

variable (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "w" => W.eval E ρ
local notation "g" => G.eval E ρ
local notation "h" => H.eval E ρ
local notation "b" => B.eval E ρ
local notation "X" => A.eval E ρ
local notation "U" => LFPStrTerm.eval E (supports J W G H q t) ρ
local notation "R" => LFPStrTerm.eval E (retained J W G H B A q t) ρ

theorem good_iff : (good J W G H q t).Realize E ρ ↔ valid M J W G H q ρ := by
  rw [good,OpenFormula.Realize,Matrix.someBelow_iff]
  simp only [not_exists,not_and]
  simp only [OpenFormula.Realize,not_not,History.test_iff,(shift_matches M ρ _).evalN]
  rfl

theorem equal_iff : (allEqual J W G V q t).Realize E ρ ↔
    ∀ i, M.lt i g → History.agree M w (J.height.eval E (ScopedEnv.cons i ρ))
      (J.table.eval E (ScopedEnv.cons i ρ)) q t (V.eval E ρ) := by
  simp only [allEqual,OpenFormula.Realize,Matrix.someBelow_iff,not_exists,not_and,not_not,
    History.same_iff,(shift_matches M ρ _).evalN,(shift_matches M ρ _).evalS]

theorem selected_iff : (selected J W G H B A q t).Realize E ρ ↔
    Sparse.SparseSet M w b (M.mul g h) X U (q+1) R := by
  have e := (((((((Sub.empty_match M ρ).pushS (supports J W G H q t)).pushS A).pushN
    (.mul G H)).pushN B).pushN W).pushS (retained J W G H B A q t)).pushN B
  rw [selected,Sparse.args,Sparse.params,e.realize]
  exact Sparse.result_iff M _ _ _ _ _ _ _

end Bundle


end FeasibleLowerBounds.Internal.Restriction
