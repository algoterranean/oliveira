module
public import FeasibleLowerBounds.SignedRestriction

/-! Read the actual state at each compression index. A successful batch makes every final DNF agree with its source. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace History
open SignedReduce CleanSigned Project Layer Layers Reduce

def valid (w N : M.Num) (T : M.Str) (q : ℕ) :=
  regular M T (lanes M w) N q ∧ M.le (M.len T) (M.mul N (lanes M w)) ∧ coherent M w N T

def step (q : ℕ) : Request Layer.Args :=
  ⟨.not (Layers.clean (layers q)),height,table,pick core (layers q),pick SignedReduce.petals (layers q)⟩

def input (W H : LFPNumTerm Γ) (A : LFPStrTerm Γ) (q t : ℕ) :=
  inputs q A (laneTerm W) H (Batch.demand W q t)

def request (W H : LFPNumTerm Γ) (A : LFPStrTerm Γ) (q t : ℕ) (I : LFPNumTerm Γ) :=
  let σ := ((input W H A q t).pushS (Partial.ones .zero)).pushN I
  (step q).subst ((Value.atStep q).after σ)

variable (w N : M.Num) (T : M.Str) (q t : ℕ)
local notation "L" => lanes M w
local notation "r" => M.mul (num M 2) (num M q)
local notation "P" => Batch.need M w q t
local notation "st" => SignedReduce.state M T L N r P q
local notation "S" => Reduce.rows M L N
local notation "H" => Reduce.h M L N
local notation "E" => M.toLFPInterp

def slot (i : M.Num) : Slot M :=
  ⟨¬done M L N r P q (st i),H (st i),S (st i),U M (S (st i)) L (H (st i)) r P q,
    D M (S (st i)) L (H (st i)) r P q⟩

theorem input_spec (W B : LFPNumTerm Γ) (A : LFPStrTerm Γ) (ρ : Context M Γ) :
    (input W B A q t).Matches E ρ (data M (A.eval E ρ) (lanes M (W.eval E ρ)) (B.eval E ρ)
      r (Batch.need M (W.eval E ρ) q t)) := by
  have h := (((((Sub.empty_match M ρ).pushS A).pushN (Batch.demand W q t)).pushN
    (.mul (literal 2) (literal q))).pushN B).pushN (laneTerm W)
  simp only [laneTerm,LFPNumTerm.eval,literal_spec,Batch.demand_eval] at h
  exact h

theorem request_spec (W B : LFPNumTerm Γ) (A : LFPStrTerm Γ) (I : LFPNumTerm Γ) (ρ : Context M Γ) :
    (request W B A q t I).read M ρ =
      slot M (W.eval E ρ) (B.eval E ρ) (A.eval E ρ) q t (I.eval E ρ) := by
  have h := ((input_spec M q t W B A ρ).pushS (Partial.ones .zero)).pushN I
  have he := (Value.atStep_spec M (A.eval E ρ) _ (lanes M (W.eval E ρ)) (B.eval E ρ)
    r (Batch.need M (W.eval E ρ) q t) q (I.eval E ρ)).after M h
  rw [request,Request.subst_spec M _ _ he]
  rfl

theorem slot_valid (hq : 1 ≤ q) (h : valid M w N T q) (i : M.Num) :
    (slot M w N T q t i).valid w (num M q) P := by
  intro hd
  have hp := Batch.large M w q t hq
  have hv := invariant M T L N r P q rfl hp h.1 h.2.1 i
  have hc := all_consistent M T w N r P q rfl hp h.1 h.2.1 h.2.2 i
  obtain ⟨j,hj,_,hg⟩ := extract M (S (st i)) L (H (st i)) r P q rfl hv.2.2.1.1 hd
  exact ⟨hc,j,hj,hg⟩

def agree (V : M.Str) :=
  Value.dnf M L (H (st N)) (S (st N)) V ↔ Value.dnf M L N T V

theorem exact (hq : 1 ≤ q) (h : valid M w N T q) (V : M.Str)
    (hh : ∀ i, M.lt i N → (slot M w N T q t i).success w V) : agree M w N T q t V := by
  apply (Value.same_iff M T V L N r P q N).mp
  apply Value.exact_chain M T V L N r P q rfl (Batch.large M w q t hq) h.1 h.2.1
  exact fun i hi => (Value.condition_iff M T V L N r P q i).mpr (hh _ hi)

end History


end FeasibleLowerBounds.Internal.Restriction
