module
public import FeasibleLowerBounds.Demands

/-! Terms exposing the j-th petal of a gate at an arbitrary compression time. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Demands
open Layer Layers Reduce

variable (M : VPVModel.{u}) (q : ℕ) (W R p N : LFPNumTerm Γ)
  (T S : LFPStrTerm Γ) (i j : LFPNumTerm Γ) (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "P" => LFPNumTerm.add p R
local notation "w" => W.eval E ρ
local notation "r" => R.eval E ρ
local notation "u₀" => p.eval E ρ
local notation "n₀" => N.eval E ρ
local notation "A" => T.eval E ρ
local notation "k" => i.eval E ρ

def atTime := (prog q).state i (Bank.layer W N R P T)

theorem atTime_spec : (atTime q W R p N T i).eval E ρ =
    state M A w n₀ r (M.add u₀ r) q k := by
  have hl := Bank.layer_spec M W N R P T ρ
  rw [atTime,Loop.state,LFPStrTerm.eval,hl.tuple]
  rfl

def contextAt : Sub Layer.Args Γ :=
  let X := atTime q W R p N T i
  let B := LFPNumTerm.mul N W
  Bank.layer W (Register.readTerm B N X) R P (Register.getTerm B X)

local notation "X₀" => state M A w n₀ r (M.add u₀ r) q k
theorem context_spec : (contextAt q W R p N T i).Matches E ρ
    (data M (Reduce.rows M w n₀ X₀) w (Reduce.h M w n₀ X₀) r (M.add u₀ r)) := by
  let X := atTime q W R p N T i
  let B := LFPNumTerm.mul N W
  have h₀ := Bank.layer_spec M W (Register.readTerm B N X) R P (Register.getTerm B X) ρ
  rw [Register.read_spec,Register.get_spec,atTime_spec] at h₀
  exact h₀

def live : OpenFormula Γ :=
  .and (.leNum (.add i .one) N) (.not ((contextAt q W R p N T i).propT (clean (layers q))))

theorem live_spec : (live q W R p N T i).Realize E ρ ↔ active M w r u₀ q A n₀ k := by
  have h₀ := context_spec M q W R p N T i ρ
  exact and_congr (succ_le M) (not_congr (h₀.realize _))

def cutTerm :=
  let σ := contextAt q W R p N T i
  let H := σ.natT height
  let X := σ.strT table
  let U := σ.strT (pick core (layers q))
  let D := σ.strT (pick petals (layers q))
  let J := Count.selectTerm (Clean.term W H X U D S) H j
  Count.diffTerm W (Link.rowTerm X W J) U

def term :=
  Branch.cond (live q W R p N T i) (cutTerm q W R p N T S i j) (Partial.ones .zero)

theorem term_spec : (term q W R p N T S i j).eval E ρ =
    supports M w r u₀ q A n₀ (S.eval E ρ) k (j.eval E ρ) := by
  have h₀ := context_spec M q W R p N T i ρ
  have h₁ := live_spec M q W R p N T i ρ
  rw [term,supports]
  split
  next h =>
    rw [Branch.cond_yes M _ _ _ _ (h₁.mpr h),cutTerm,Count.diff_spec,Link.rowTerm_spec,
      Count.select_spec,Clean.term_spec]
    simp only [h₀.evalS,h₀.evalN]
    rfl
  next h => exact (Branch.cond_no M _ _ _ _ (mt h₁.mp h)).trans (Layer.empty_eval M ρ)

end Demands


namespace Description
variable (J : Description Γ) (W C R p : LFPNumTerm Γ) (q : ℕ)
  (g i j : LFPNumTerm Γ)
local notation "P" => LFPNumTerm.add p R

def gateSupport (d : Bool) :=
  let X := J.sweep W C R P q
  let A := Wire.portTerm J.H (GateScan.stride W C) J.L (J.first W C) X g
  let B := Wire.portTerm J.H (GateScan.stride W C) J.R (J.second W C) X g
  let σ := Combine.source W C R P A B
  Demands.term q W R p (σ.natT (Raw.op d).height) (σ.strT (Raw.op d).packed)
    (J.reserved W C R P q) i j

def supports :=
  Branch.cond (.bit J.tag g) (J.gateSupport W C R p q g i j true)
    (J.gateSupport W C R p q g i j false)

variable (M : VPVModel.{u}) (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "D" => J.read M ρ
local notation "w" => W.eval E ρ
local notation "m" => C.eval E ρ
local notation "r" => R.eval E ρ
local notation "z" => p.eval E ρ
local notation "H" => M.add z r
local notation "a" => g.eval E ρ

theorem gate_spec (d : Bool) :
    let X := (D).first w m
    let Y := (D).second w m
    let A := GateScan.lhs M w m r H q (D).D X Y a
    let B := GateScan.rhs M w m r H q (D).D X Y a
    (J.gateSupport W C R p q g i j d).eval E ρ =
      Demands.supports M w r z q (Combine.raw M w m r H d A B)
        (Combine.size M w m r H d A B) ((D).reservedSet w m r H q) (i.eval E ρ) (j.eval E ρ) := by
  let X := J.sweep W C R P q
  let A := Wire.portTerm J.H (GateScan.stride W C) J.L (J.first W C) X g
  let B := Wire.portTerm J.H (GateScan.stride W C) J.R (J.second W C) X g
  have hs := Combine.source_spec M W C R P A B ρ
  dsimp only
  rw [gateSupport,Demands.term_spec,hs.evalN,hs.evalS,reserved_spec]
  unfold A B X
  rw [Wire.port_spec,Wire.port_spec,sweep_spec]
  rfl

theorem supports_spec : (J.supports W C R p q g i j).eval E ρ =
    (D).supports w m r z q a (i.eval E ρ) (j.eval E ρ) := by
  rw [supports,Board.supports]
  by_cases hh : M.bit (D).D.tag a
  · rw [Branch.cond_yes M (.bit J.tag g) ρ _ _ hh,(D).D.op_and _ hh]
    exact J.gate_spec W C R p q g i j M ρ true
  rw [Branch.cond_no M (.bit J.tag g) ρ _ _ hh,(D).D.op_or _ hh]
  exact J.gate_spec W C R p q g i j M ρ false

end Description

end Internal
end FeasibleLowerBounds
