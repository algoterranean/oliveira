module
public import FeasibleLowerBounds.SignedMenu

/-! First-order PV₁ proof of simultaneous binary choices for polynomially many signed requests. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace PolarScan

def sizeTerm (W : LFPNumTerm Γ) (q t : ℕ) : LFPNumTerm Γ :=
  .mul (Binary.term W) (literal (2^q*t))

def spaceTerm (W : LFPNumTerm Γ) (q t : ℕ) :=
  powTerm (.mul W (literal 2)) (2^q*(2^q*t))

def assignment (W N : LFPNumTerm Γ) (A : LFPStrTerm Γ) (q t : ℕ) :=
  term q W (literal 2) (sizeTerm W q t) N (spaceTerm W q t) A

def claim (W N : LFPNumTerm Γ) (A : LFPStrTerm Γ) (q t : ℕ) : OpenFormula Γ :=
  let k := sizeTerm W q t
  .imp (.and (.leNum .one W) (.and (.leNum N (powTerm W t)) (menu W k N A q)))
    (complete W k N A (assignment W N A q t))

variable (W N : LFPNumTerm Γ) (A : LFPStrTerm Γ) {q t : ℕ} (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "w" => W.eval E ρ
local notation "n" => N.eval E ρ
local notation "T" => A.eval E ρ

theorem size_spec (q t : ℕ) : (sizeTerm W q t).eval E ρ = Binary.count M w (2^q) t := by
  simp only [sizeTerm,LFPNumTerm.eval,Binary.term_spec,literal_spec,Binary.count]

theorem assignment_spec (q t : ℕ) : (assignment W N A q t).eval E ρ =
    run M w (num M 2) (Binary.count M w (2^q) t) n (Binary.space M w (2^q) t) q T := by
  rw [assignment,term_spec,size_spec,literal_spec,spaceTerm,powTerm_spec,LFPNumTerm.eval,
    literal_spec,← Binary.two_eq]
  rfl

theorem correct (hq : 1 ≤ q) (ht : 0 < t) : (claim W N A q t).Realize E ρ := by
  simp only [claim,OpenFormula.Realize,LFPNumTerm.eval,powTerm_spec,menu_iff,complete_iff,
    assignment_spec,size_spec]
  rintro ⟨hw,hn,hT⟩
  exact (binary M w n q T hq ht hw hn hT).2

open Word.Bootstrap.Jerabek
open FeasibleLowerBounds.FirstOrderProof (Proves)

theorem prove (hΓ : ∀ s ∈ Γ, s = Sort2.str) (hq : 1 ≤ q) (ht : 0 < t) :
    Proves PV₁ (sentence (claim W N A q t)) :=
  (lift_proof hΓ (Ground.complete (fun B η => correct B W N A η hq ht))).mono fragment_subset

abbrev Markers := [Sort2.str,.str,.str]
def formula (q t : ℕ) : OpenFormula Markers :=
  claim (.len (.svar .here)) (.len (.svar (.there .here))) (.svar (.there (.there .here))) q t

theorem proof (hq : 1 ≤ q) (ht : 0 < t) : Proves PV₁ (sentence (formula q t)) :=
  prove _ _ _ (by simp [Markers]) hq ht

end PolarScan


end FeasibleLowerBounds.Internal.Restriction
