module
public import FeasibleLowerBounds.SignedSelection

/-! Universal PV₁ proof of the signed greedy loop, including the explicit choice term and its postcondition. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace SignedPetals
open Link Petal Weighted.Data

structure Problem (Γ : List Sort2) where
  table : LFPStrTerm Γ
  core : LFPStrTerm Γ
  cols : LFPNumTerm Γ
  rows : LFPNumTerm Γ
  size : LFPNumTerm Γ
  rank : LFPNumTerm Γ
  bound : LFPNumTerm Γ
  goal : LFPNumTerm Γ

namespace Problem

variable (p : Problem Γ)

def atCol : OpenFormula (.num :: Γ) :=
  let v := LFPNumTerm.var .here
  let T := shift.strT p.table
  let N := shift.natT p.rows
  let w := shift.natT p.cols
  let K := shift.strT p.core
  let ext := Flip.put w K v
  let hit := flagTerm T N w (shift.natT p.size) ext
  .imp (.not (.bit K v)) (.leNum (Count.term hit N) (shift.natT p.bound))

def premise : OpenFormula Γ :=
  let F := flagTerm p.table p.rows p.cols p.size p.core
  let cap := LFPNumTerm.mul p.bound (.mul (literal 2) (.mul p.rank p.goal))
  .and (.leNum p.size p.rank)
    (.and (.leNum (.add (Count.term p.core p.cols) .one) p.size)
      (.and (.not (Matrix.someBelow p.cols (.not p.atCol)))
        (.leNum (.add cap .one) (Count.term F p.rows))))

def output := greedyTerm p.table p.core p.cols p.rows p.size p.goal

def empty : Sub [] Γ := ⟨fun i => (nomatch i),fun i => (nomatch i)⟩

def result : OpenFormula Γ :=
  let σ := (((((empty.pushS p.core).pushS p.table).pushN p.size).pushN p.rows).pushN p.cols)
  ((σ.pushS p.output).pushN p.goal).propT inv.toOpen

def claim := OpenFormula.imp p.premise p.result

variable (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "T" => p.table.eval E ρ
local notation "K" => p.core.eval E ρ
local notation "w" => p.cols.eval E ρ
local notation "N" => p.rows.eval E ρ
local notation "t" => p.size.eval E ρ
local notation "r" => p.rank.eval E ρ
local notation "B" => p.bound.eval E ρ
local notation "P" => p.goal.eval E ρ

theorem col_iff (v : M.Num) : p.atCol.Realize E (ScopedEnv.cons v ρ) ↔
    (¬M.bit K v → M.le (Link.count M T N w t (extend M K w v)) B) := by
  have h := shift_matches M ρ v
  have he : (Flip.put (shift.natT p.cols) (shift.strT p.core) (.var .here)).eval E
      (ScopedEnv.cons v ρ) = extend M K w v := by
    change extend M _ _ v = _
    rw [h.evalS,h.evalN]
  simp only [atCol,OpenFormula.Realize,Count.term_spec,flagTerm_spec,he,h.evalS,h.evalN]
  rfl

theorem premise_iff : p.premise.Realize E ρ ↔
    M.le t r ∧ M.lt (Count.total M K w) t ∧ maximal M T K w N t B ∧
    M.lt (M.mul B (M.mul (num M 2) (M.mul r P))) (Link.count M T N w t K) := by
  simp only [premise,OpenFormula.Realize,LFPNumTerm.eval,Count.term_spec,flagTerm_spec,
    literal_spec,succ_le,Matrix.someBelow_iff,col_iff,not_exists,not_and,not_not]
  rfl

theorem result_iff : p.result.Realize E ρ ↔ good M T K w N t P (p.output.eval E ρ) := by
  have h : empty.Matches E ρ ScopedEnv.empty := ⟨fun i => (nomatch i),fun i => (nomatch i)⟩
  have h' := (((((((h.pushS p.core).pushS p.table).pushN p.size).pushN p.rows).pushN p.cols
    ).pushS p.output).pushN p.goal).realize inv.toOpen
  rw [M.realize_toOpen] at h'
  exact h'.trans (good_iff M T K w N t P _)

theorem valid : p.claim.Realize E ρ := by
  intro h
  obtain ⟨ht,hg,hm,hv⟩ := (premise_iff M p ρ).mp h
  exact (result_iff M p ρ).mpr (greedy M T K w N t B r P ht hg hm hv)

open Word.Bootstrap.Jerabek
open FeasibleLowerBounds.FirstOrderProof (Proves)

theorem proof (hΓ : ∀ s ∈ Γ, s = Sort2.str) : Proves PV₁ (sentence p.claim) :=
  (lift_proof hΓ (Ground.complete (fun A η => valid A p η))).mono fragment_subset

end Problem
end SignedPetals

end FeasibleLowerBounds.Internal.Restriction
