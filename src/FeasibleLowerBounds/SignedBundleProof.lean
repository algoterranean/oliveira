module
public import FeasibleLowerBounds.SignedTests

/-! One first-order PV₁ derivation for simultaneous signed compression under a shared restriction. Neither selector reads the completion. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Bundle
open Weighted.Data (shift)
variable (J : Tables Γ) (W G H B : LFPNumTerm Γ) (A Z : LFPStrTerm Γ) (q t : ℕ)

def assignment := Fill.term W (retained J W G H B A q t) (colors J W G H B A q t) Z

def premise : OpenFormula Γ :=
  let n := LFPNumTerm.mul G H
  let D := LFPNumTerm.mul (literal q) (Batch.demand W q t)
  .and (.leNum .one B) (.and (.leNum (.mul B B) (Count.term A W))
    (.and (.leNum n (powTerm W t)) (.and (good J W G H q t)
      (.leNum (.add (.mul n (powTerm D (q+1))) .one) (powTerm B (q+1))))))

def claim : OpenFormula Γ :=
  let V := Fill.literals W (assignment J W G H B A Z q t)
  .imp (premise J W G H B A q t) (.and (selected J W G H B A q t) (allEqual J W G V q t))

section
variable (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "w" => W.eval E ρ
local notation "n" => M.mul (G.eval E ρ) (H.eval E ρ)
local notation "b" => B.eval E ρ
local notation "X" => A.eval E ρ
local notation "k" => Batch.need M w q t

theorem premise_iff : (premise J W G H B A q t).Realize E ρ ↔
    M.le M.one b ∧ M.le (M.mul b b) (Count.total M X w) ∧ M.le n (pow M w t) ∧
    valid M J W G H q ρ ∧
    M.lt (M.mul n (pow M (M.mul (num M q) k) (q+1))) (pow M b (q+1)) := by
  simp only [premise,OpenFormula.Realize,LFPNumTerm.eval,Count.term_spec,powTerm_spec,
    literal_spec,Batch.demand_eval,good_iff,succ_le]

theorem correct (hq : 1 ≤ q) (ht : 0 < t) : (claim J W G H B A Z q t).Realize E ρ := by
  intro h
  obtain ⟨hb,ha,hn,hv,hs⟩ := (premise_iff M J W G H B A q t ρ).mp h
  obtain ⟨hr,_,he⟩ := simultaneous M J W G H B A q t ρ hq ht hb ha hn hv hs
  refine ⟨(selected_iff M J W G H B A q t ρ).mpr hr,(equal_iff M J W G _ q t ρ).mpr ?_⟩
  rw [Fill.literals_spec,assignment,Fill.term_spec]
  exact he _ (Fill.extendsOn M _ _ _ _)

end

open Word.Bootstrap.Jerabek
open FeasibleLowerBounds.FirstOrderProof (Proves)

theorem derive (hΓ : ∀ s ∈ Γ, s = Sort2.str) (hq : 1 ≤ q) (ht : 0 < t) :
    Proves PV₁ (sentence (claim J W G H B A Z q t)) :=
  (lift_proof hΓ (Ground.complete (fun D η => correct D J W G H B A Z q t η hq ht))).mono fragment_subset

/-- The i-th block contains H rows of 2W bits, with unused suffix zero.
The popcount of its H-bit height marker is the number of rows actually used. -/
def packed (W H : LFPNumTerm Γ) (L T : LFPStrTerm Γ) : Tables Γ :=
  let h := shift.natT H
  let w := shift.natT W
  ⟨Count.term (Link.rowTerm (shift.strT L) h (.var .here)) h,
    Link.rowTerm (shift.strT T) (.mul h (Project.laneTerm w)) (.var .here)⟩

abbrev Markers := [Sort2.str,.str,.str,.str,.str,.str,.str,.str]

def formula (q t : ℕ) : OpenFormula Markers :=
  let w := LFPNumTerm.len (Γ := Markers) (.svar .here)
  let g := LFPNumTerm.len (Γ := Markers) (.svar (.there .here))
  let h := LFPNumTerm.len (Γ := Markers) (.svar (.there (.there .here)))
  let b := LFPNumTerm.len (Γ := Markers) (.svar (.there (.there (.there .here))))
  let a := LFPStrTerm.svar (Γ := Markers) (.there (.there (.there (.there .here))))
  let l := LFPStrTerm.svar (Γ := Markers) (.there (.there (.there (.there (.there .here)))))
  let x := LFPStrTerm.svar (Γ := Markers) (.there (.there (.there (.there (.there (.there .here))))))
  let z := LFPStrTerm.svar (Γ := Markers) (.there (.there (.there (.there (.there (.there (.there .here)))))))
  claim (packed w h l x) w g h b a z q t

theorem proof (hq : 1 ≤ q) (ht : 0 < t) : Proves PV₁ (sentence (formula q t)) :=
  derive _ _ _ _ _ _ _ q t (by simp [Markers]) hq ht

end Bundle


end FeasibleLowerBounds.Internal.Restriction
