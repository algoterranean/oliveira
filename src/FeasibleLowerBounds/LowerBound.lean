module
public import FeasibleLowerBounds.Estimate

/-! An open-formula version of the deterministic refuter theorem for every two-sorted VPV model. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Estimate
open Small Descent
variable (W : LFPNumTerm Γ) (q : ℕ)
def literal (q : ℕ) : LFPNumTerm Γ := Layer.plus .zero q
def blockTerm (W : LFPNumTerm Γ) (k : ℕ) := Digit.divTerm (.add W .one) (literal k) W
def lengthTerm := LFPNumTerm.mul (Binary.term W) (literal ((q^q)*(2*(q+1))))
def widthTerm := LFPNumTerm.mul (literal q) (.add (lengthTerm W q) (literal q))
def registersTerm := LFPNumTerm.mul (literal (q+1)) (powTerm (widthTerm W q) q)
def ceilingTerm := powTerm (.mul W (.add .one .one)) ((q^q)*((q^q)*(2*(q+1))))

def smallTest (H : LFPNumTerm Γ) : OpenFormula Γ :=
  .leNum (.add (.mul (.mul (literal (constant q)) H) (powTerm (Binary.term W) (q+1))) .one)
    (powTerm W (q+1))

variable (M : VPVModel.{u}) (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "w" => W.eval E ρ

theorem literal_spec : (literal q).eval E ρ = num M q := Layer.plus_spec _ _ _ _
theorem block_eval (k : ℕ) : (blockTerm W k).eval E ρ = block M w k := by
  rw [blockTerm,Digit.div_spec,literal_spec]
  rfl
theorem length_eval : (lengthTerm W q).eval E ρ = length M w q := by
  rw [lengthTerm,LFPNumTerm.eval,Binary.term_spec,literal_spec]; rfl
theorem width_eval : (widthTerm W q).eval E ρ = width M w q := by
  rw [widthTerm,LFPNumTerm.eval,LFPNumTerm.eval,length_eval,literal_spec]; rfl
theorem registers_eval : (registersTerm W q).eval E ρ = registers M w q := by
  rw [registersTerm,LFPNumTerm.eval,literal_spec,powTerm_spec,width_eval]; rfl
theorem ceiling_eval : (ceilingTerm W q).eval E ρ = ceiling M w q := by
  rw [ceilingTerm,powTerm_spec]; rfl
theorem small_iff (H : LFPNumTerm Γ) : (smallTest W q H).Realize E ρ ↔ small M w (H.eval E ρ) q := by
  simp only [smallTest,OpenFormula.Realize,LFPNumTerm.eval,literal_spec,powTerm_spec,Binary.term_spec]
  exact succ_le M

end Estimate

namespace Description
open Estimate
variable (J : Description Γ) (W : LFPNumTerm Γ) (q : ℕ)

def selector := J.refute W (registersTerm W q) (literal q) (lengthTerm W q) q
  (blockTerm W (q+1)) (ceilingTerm W q)

def mismatch (G : LFPStrTerm Γ) : OpenFormula Γ :=
  let a := J.yes W G
  let b := Graph.test (q+1) W G
  .not (.and (.imp a b) (.imp b a))

def claim : OpenFormula Γ :=
  .imp (.and (.leNum (literal (threshold q)) W) (.and (J.valid W) (smallTest W q J.H)))
    (J.mismatch W q (J.selector W q))

variable (M : VPVModel.{u}) (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "w" => W.eval E ρ

theorem mismatch_iff (G : LFPStrTerm Γ) : (J.mismatch W q G).Realize E ρ ↔
    ¬ ((J.yes W G).Realize E ρ ↔ (Graph.test (q+1) W G).Realize E ρ) :=
  not_congr ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

theorem lower_bound (hq : 2 ≤ q)
    (hw : M.le (Small.num M (threshold q)) w) (hv : (J.valid W).Realize E ρ)
    (hs : small M w (J.H.eval E ρ) q) :
    let G := J.selector W q
    Graph.simple M w (G.eval E ρ) ∧
      ¬ ((J.yes W G).Realize E ρ ↔ (Graph.test (q+1) W G).Realize E ρ) := by
  apply J.sound W (registersTerm W q) (literal q) (lengthTerm W q) q
    (blockTerm W (q+1)) (ceilingTerm W q) M ρ _ hv
  rw [registers_eval,literal_spec,length_eval,block_eval,ceiling_eval]
  exact derive M hq hw hs

theorem claim_valid (hq : 2 ≤ q) : (J.claim W q).Realize E ρ := by
  intro h
  apply (J.mismatch_iff W q M ρ _).mpr
  have ht : M.le ((literal (Γ := Γ) (threshold q)).eval E ρ) w := h.1
  rw [literal_spec] at ht
  exact (J.lower_bound W q M ρ hq ht h.2.1 ((small_iff W q M ρ _).mp h.2.2)).2

end Description

end Internal
end FeasibleLowerBounds
