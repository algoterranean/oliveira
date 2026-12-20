module
public import FeasibleLowerBounds.SignedLayers

/-! PV₁ refuters for fixed-round shared signed networks with a polynomial number of wires, including the semantics of the computed output error. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Network
variable (D : Network Γ) (I : LFPNumTerm Γ) (d ℓ a : ℕ) (invert : Bool)

def answer := (D.task I d ℓ).answer a invert (a-1)

def statement (N : ℕ) : OpenFormula Γ :=
  .imp (.leNum (literal N) D.width) (.imp (.leNum D.wires (powTerm D.width ℓ))
    (.imp (.leNum (.add I .one) D.wires)
      ((D.task I d ℓ).error a invert (D.answer I d ℓ a invert))))

theorem correct (ρ : Context M Γ) (ha : 2 ≤ a) (hi : M.lt (I.eval M.toLFPInterp ρ) (D.wires.eval M.toLFPInterp ρ))
    (hr : ∀ j, j ≤ d → Schedule.Ready M (D.width.eval M.toLFPInterp ρ)
      (D.wires.eval M.toLFPInterp ρ) (iter M (D.width.eval M.toLFPInterp ρ) j) d ℓ a) :
    ((D.task I d ℓ).error a invert (D.answer I d ℓ a invert)).Realize M.toLFPInterp ρ := by
  have hv := layers M D d ℓ a ρ hr d le_rfl
  have h := room M D I d ℓ a ρ (hr d le_rfl) hv hi
  exact Flip.Task.extraction M (D.task I d ℓ) a invert ρ ha h (probes M D I d ℓ a ρ hv hi h (by omega))

theorem error_iff (ρ : Context M Γ) :
    let Z := (D.answer I d ℓ a invert).eval M.toLFPInterp ρ
    let w := D.width.eval M.toLFPInterp ρ
    let target := Flip.divisible M w (Count.total M Z w) a
    ((D.task I d ℓ).error a invert (D.answer I d ℓ a invert)).Realize M.toLFPInterp ρ ↔
      M.le (M.len Z) w ∧ ¬(D.run M ρ d (I.eval M.toLFPInterp ρ) Z ↔
        if invert then ¬target else target) := by
  simp only [Flip.Task.error,OpenFormula.Realize,LFPNumTerm.eval,Flip.eqv_iff,
    Flip.Task.eval_iff,Flip.Task.target_iff]
  simp only [task,read_iff]

open Word.Bootstrap.Jerabek
open FeasibleLowerBounds.FirstOrderProof (Proves)

theorem derive (hΓ : ∀ s ∈ Γ, s = Sort2.str) (ha : 2 ≤ a) :
    ∃ N : ℕ, Proves PV₁ (sentence (D.statement I d ℓ a invert N)) := by
  obtain ⟨N,hN⟩ := Schedule.uniform_ready.{0} d ℓ a
  refine ⟨N,(lift_proof hΓ (Ground.complete ?_)).mono fragment_subset⟩
  intro B ρ hw hs hi
  rw [OpenFormula.Realize,literal_spec] at hw
  rw [OpenFormula.Realize,powTerm_spec] at hs
  rw [OpenFormula.Realize,LFPNumTerm.eval,LFPNumTerm.eval,succ_le] at hi
  exact correct B D I d ℓ a invert ρ ha hi (hN B _ _ hw hs)

abbrev Six := [Sort2.str,.str,.str,.str,.str,.str]

def shared : Network Six :=
  ⟨.len (.svar .here),.len (.svar (.there .here)),.svar (.there (.there .here)),
    .svar (.there (.there (.there .here))),.svar (.there (.there (.there (.there .here))))⟩

def output : LFPNumTerm Six := .len (.svar (.there (.there (.there (.there (.there .here))))))

theorem parity :
    ∃ N : ℕ, Proves PV₁ (sentence (shared.statement output d ℓ 2 true N)) :=
  derive shared output d ℓ 2 true (by simp [Six]) (by decide)

theorem modular (ha : 2 ≤ a) :
    ∃ N : ℕ, Proves PV₁ (sentence (shared.statement output d ℓ a false N)) :=
  derive shared output d ℓ a false (by simp [Six]) ha

end Network


end FeasibleLowerBounds.Internal.Restriction
