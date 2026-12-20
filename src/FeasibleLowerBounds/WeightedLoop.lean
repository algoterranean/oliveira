module
public import FeasibleLowerBounds.WeightedScan

/-! A compositional proof rule for a sequence of weighted decisions. A stage carries a bounded string, a score test and an explicit update. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Weighted

abbrev Stage (Γ : List Sort2) := Sort2.num :: .str :: Γ

structure Plan (Γ : List Sort2) where
  init : LFPStrTerm Γ
  update : LFPStrTerm (.num :: Stage Γ)
  choice : Data (Stage Γ)
  cap : L2NumTerm (.num :: Γ)
  steps : LFPNumTerm Γ
  inv : OpenFormula (Stage Γ)
  input : OpenFormula Γ
  success : OpenFormula (.str :: Γ)

namespace Plan
variable (p : Plan Γ)
local notation "E" => M.toLFPInterp

def loop : Loop Γ where
  init := p.init
  cap := p.cap
  step := (Sub.pushN p.choice.pick Data.same).strT p.update

def output := p.loop.state p.steps Data.same
def goal : OpenFormula Γ := .imp p.input ((Sub.pushS p.output Data.same).propT p.success)

variable (ρ : Context M Γ)
def env (i : M.Num) (y : M.Str) : Context M (Stage Γ) :=
  ScopedEnv.cons i (ScopedEnv.cons y ρ)

def updated (i : M.Num) (y : M.Str) (j : M.Num) :=
  p.update.eval E (ScopedEnv.cons j (env M ρ i y))

def I (i : M.Num) (y : M.Str) := p.inv.Realize E (env M ρ i y)

def onTrace : OpenFormula (.num :: Γ) :=
  let σ := Data.shift (Γ := Γ)
  (Sub.pushN (.var .here) (Sub.pushS (p.loop.state (.var .here) σ) σ)).propT p.inv

theorem trace_iff (i : M.Num) : p.onTrace.Realize E (ScopedEnv.cons i ρ) ↔
    p.I M ρ i (p.loop.value M ρ i) := by
  let σ := Data.shift (Γ := Γ)
  have hm := Data.shift_matches M ρ i
  have h := ((hm.pushS (p.loop.state (.var .here) σ)).pushN (.var .here)).realize p.inv
  simp only [Loop.state,LFPStrTerm.eval,σ,hm.tuple] at h
  exact h

structure Verified : Prop where
  init_ok : p.I M ρ M.zero (p.init.eval E ρ)
  scores : ∀ i, M.lt i (p.steps.eval E ρ) → ∀ y, p.I M ρ i y →
    p.choice.premise.Realize E (env M ρ i y)
  step_ok : ∀ i, M.lt i (p.steps.eval E ρ) → ∀ y, p.I M ρ i y →
    ∀ j, M.lt j (p.choice.n.eval E (env M ρ i y)) →
    M.lt (Partial.val M p.choice.score (env M ρ i y) j) (p.choice.D.eval E (env M ρ i y)) →
    M.le (M.len (p.updated M ρ i y j)) (p.loop.width M ρ i) ∧
    p.I M ρ (M.add i M.one) (p.updated M ρ i y j)
  terminal : ∀ y, p.I M ρ (p.steps.eval E ρ) y →
    p.success.Realize E (ScopedEnv.cons y ρ)

theorem run (h : p.Verified M ρ) :
    p.success.Realize E (ScopedEnv.cons (p.output.eval E ρ) ρ) := by
  have he : p.output.eval E ρ = p.loop.value M ρ (p.steps.eval E ρ) := by
    simp only [output,Loop.state,LFPStrTerm.eval,(Data.id_matches M ρ).tuple]
    rfl
  rw [he]
  apply h.terminal
  apply (trace_iff M p ρ _).mp
  apply upto M p.onTrace ρ
  · rw [trace_iff,Loop.base]
    exact h.init_ok
  intro i hi ih
  let y := p.loop.value M ρ i
  let η := env M ρ i y
  have hI := (trace_iff M p ρ i).mp ih
  have hs := h.scores i hi y hI
  obtain ⟨hj,hd⟩ := (p.choice.result_iff M η).mp (p.choice.choose M η hs)
  obtain ⟨hw,hk⟩ := h.step_ok i hi y hI _ hj hd
  have hu : p.loop.update M ρ i y = p.updated M ρ i y (p.choice.pick.eval E η) :=
    ((Data.id_matches M η).pushN p.choice.pick).evalS p.update
  rw [trace_iff,Loop.transition M p.loop ρ i (hu.symm ▸ hw),hu]
  exact hk

open Word.Bootstrap.Jerabek
open FeasibleLowerBounds.FirstOrderProof (Proves)

/-- A proof-producing criterion. Applications have to verify the four local
obligations in every VPV model. The scan and the choice are supplied here. -/
theorem derive (p : Plan Γ) (hΓ : ∀ s ∈ Γ, s = Sort2.str)
    (h : ∀ (M : VPVModel.{0}) (ρ : Context M Γ),
      p.input.Realize M.toLFPInterp ρ → p.Verified M ρ) :
    Proves PV₁ (sentence p.goal) := by
  apply FirstOrderProof.Proves.mono _ fragment_subset
  apply lift_proof hΓ
  apply Ground.complete
  intro A η ha
  exact ((Data.id_matches A η).pushS p.output).realize p.success |>.mpr (p.run A η (h A η ha))

end Plan
end Weighted

end FeasibleLowerBounds.Internal.Restriction
