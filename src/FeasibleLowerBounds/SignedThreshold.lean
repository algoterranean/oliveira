module
public import FeasibleLowerBounds.SignedSchedule

/-! First-order parity and modular refuters for a designated bounded-width signed DNF. One standard threshold discharges the numerical hypotheses. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Schedule
open Bundle
variable (J : Tables Γ) (W G I : LFPNumTerm Γ) (d ℓ a : ℕ) (invert : Bool)
local notation "r" => rank d ℓ
local notation "k" => exponent ℓ+1
local notation "H" => height W G r
local notation "A" => Partial.ones W
local notation "B" => iterTerm W 1

def task := SignedOutput.task J W G H B A I r k

def formula (N : ℕ) : OpenFormula Γ :=
  let p := task J W G I d ℓ
  .imp (.leNum (literal N) W) (.imp (.leNum G (powTerm W ℓ))
    (.imp (.and (.leNum (.add I .one) G) (good J W G H r k))
      (p.error a invert (p.answer a invert (a-1)))))

local notation "E" => M.toLFPInterp
theorem layer (j : ℕ) (X : LFPStrTerm Γ) (ρ : Context M Γ)
    (hr : Ready M (W.eval E ρ) (G.eval E ρ) (iter M (W.eval E ρ) (j+1)) d ℓ a)
    (ha : Count.total M (X.eval E ρ) (W.eval E ρ) = iter M (W.eval E ρ) j)
    (hv : (good J W G H r k).Realize E ρ) :
    (Joint.premise J W G H (iterTerm W (j+1)) X r k).Realize E ρ := by
  apply (Joint.premise_iff M _ _ _ _ _ _ _ _ _).mpr
  refine ⟨by rw [iter_eval]; exact hr.1,?_,?_,(good_iff M _ _ _ _ _ _ _).mp hv,?_⟩
  · rw [iter_eval,ha,iter]; exact (sqrt_spec M _).1
  · rw [height_spec]; exact hr.2.2.1
  · rw [height_spec,iter_eval]; exact hr.2.2.2

theorem correct (N : ℕ) (ρ : Context M Γ) (hd : 1 ≤ d) (hm : 2 ≤ a)
    (hN : ∀ w s, M.le (num M N) w → M.le s (pow M w ℓ) →
      ∀ j, j ≤ d → Ready M w s (iter M w j) d ℓ a) :
    (formula J W G I d ℓ a invert N).Realize E ρ := by
  intro hw hg hv
  rw [OpenFormula.Realize,literal_spec] at hw
  rw [OpenFormula.Realize,powTerm_spec] at hg
  have hr := hN _ _ hw hg 1 hd
  have he := layer M J W G d ℓ a 0 A ρ hr (by
    rw [History.ones_eval,Count.full M _ _ (Count.all_bits M _)]; rfl) hv.2
  apply SignedOutput.correct M J W G H B A I r k a invert ρ
    (cut_spec d ℓ).1 (Nat.succ_pos _) hm he
  refine ⟨hv.1,?_⟩
  simp only [OpenFormula.Realize,LFPNumTerm.eval,literal_spec,iter_eval]
  exact hr.2.1

open Word.Bootstrap.Jerabek
open FeasibleLowerBounds.FirstOrderProof (Proves)

theorem derive (hΓ : ∀ s ∈ Γ, s = Sort2.str) (hd : 1 ≤ d) (hm : 2 ≤ a) :
    ∃ N : ℕ, Proves PV₁ (sentence (formula J W G I d ℓ a invert N)) := by
  obtain ⟨N,hN⟩ := uniform_ready.{0} d ℓ a
  exact ⟨N,(lift_proof hΓ (Ground.complete
    (fun D ξ => correct D J W G I d ℓ a invert N ξ hd hm (hN D)))).mono fragment_subset⟩

abbrev Five := [Sort2.str,.str,.str,.str,.str]

def packedClaim (d ℓ a : ℕ) (invert : Bool) (N : ℕ) : OpenFormula Five :=
  let w := LFPNumTerm.len (Γ := Five) (.svar .here)
  let s := LFPNumTerm.len (Γ := Five) (.svar (.there .here))
  let l := LFPStrTerm.svar (Γ := Five) (.there (.there .here))
  let x := LFPStrTerm.svar (Γ := Five) (.there (.there (.there .here)))
  let i := LFPNumTerm.len (Γ := Five) (.svar (.there (.there (.there (.there .here)))))
  formula (packed w (height w s (rank d ℓ)) l x) w s i d ℓ a invert N

theorem proof (hd : 1 ≤ d) (hm : 2 ≤ a) :
    ∃ N : ℕ, Proves PV₁ (sentence (packedClaim d ℓ a invert N)) :=
  derive _ _ _ _ d ℓ a invert (by simp [Five]) hd hm

theorem parity (hd : 1 ≤ d) :
    ∃ N : ℕ, Proves PV₁ (sentence (packedClaim d ℓ 2 true N)) :=
  proof d ℓ 2 true hd (by decide)

theorem modular (hd : 1 ≤ d) (hm : 2 ≤ a) :
    ∃ N : ℕ, Proves PV₁ (sentence (packedClaim d ℓ a false N)) :=
  proof d ℓ a false hd hm

end Schedule


end FeasibleLowerBounds.Internal.Restriction
