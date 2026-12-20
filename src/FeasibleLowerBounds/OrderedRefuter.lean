module
public import FeasibleLowerBounds.OrderedEquations

/-! First-order PV₁ refuters for polynomial-size ordered AND/OR/NOT circuits of bounded AND/OR depth. The conclusion includes the equations for the original gates. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Ordered
open Weighted.Data (shift shift_matches)
open Link Network
variable (C : Ordered Γ)

def wirePoly (ℓ : ℕ) : Poly := .add (.add .X (.c 2)) (.power .X ℓ)
def degree (ℓ : ℕ) := (wirePoly ℓ).deg + 1

variable (I : LFPNumTerm Γ) (d ℓ a : ℕ) (invert : Bool)

def answer := C.network.answer I (2*d+1) (degree ℓ) a invert

def conclusion : OpenFormula Γ :=
  let Z := C.answer I d ℓ a invert
  let Y := C.trace d Z
  let target := (C.network.task I (2*d+1) (degree ℓ)).target a invert Z
  .and (.leNum (.len Z) C.width) (.and (C.equations Z Y) (.not (Flip.eqv (.bit Y I) target)))

def statement (N : ℕ) : OpenFormula Γ :=
  .imp (.leNum (literal N) C.width) (.imp (.leNum C.gates (powTerm C.width ℓ))
    (.imp (.and (.leNum (.add I .one) C.size) (C.check d)) (C.conclusion I d ℓ a invert)))

section
variable (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "w" => C.width.eval E ρ
local notation "g" => C.gates.eval E ρ
local notation "b" => M.add w (num M 2)
local notation "s" => M.add b g
local notation "T" => C.edges.eval E ρ
local notation "K" => C.neg.eval E ρ
local notation "A" => C.conj.eval E ρ
local notation "U" => Chain.atRow M s K T
local notation "D" => network C
local notation "i" => I.eval E ρ
local notation "Z" => answer C I d ℓ a invert
local notation "Y" => trace C d Z

theorem wires_le (hw : M.le M.one w) (hc : M.le (num M (wirePoly ℓ).coeff) w) (hg : M.le g (pow M w ℓ)) :
    M.le s (pow M w (degree ℓ)) := by
  have he : M.le s ((wirePoly ℓ).val M w) := addMono M (reflN M b) hg
  apply M.le_trans (M.le_trans he (Poly.bound M hw _))
  rw [degree,pow,mulComm M (pow M w _)]
  exact mulMonoR M hc _

theorem conclusion_iff :
    let x := LFPStrTerm.eval E Z ρ
    let y := LFPStrTerm.eval E Y ρ
    let mod := Flip.divisible M w (Count.total M x w) a
    (C.conclusion I d ℓ a invert).Realize E ρ ↔
      M.le (M.len x) w ∧ C.evaluates M ρ x y ∧ ¬(M.bit y i ↔ if invert then ¬mod else mod) := by
  simp only [conclusion,OpenFormula.Realize,LFPNumTerm.eval,equations_iff,
    Flip.eqv_iff,Flip.Task.target_iff]
  rfl

theorem correct (ha : 2 ≤ a) (hi : M.lt i s) (h : C.ac M ρ d)
    (hr : ∀ j, j ≤ 2*d+1 → Schedule.Ready M w s (iter M w j) (2*d+1) (degree ℓ) a) :
    (C.conclusion I d ℓ a invert).Realize E ρ := by
  have hs : (Network.wires D).eval E ρ = s := size_spec M C ρ
  have e := Network.correct M D I (2*d+1) (degree ℓ) a invert ρ ha (by rw [hs]; exact hi)
    (by rw [hs]; exact hr)
  obtain ⟨hl,he⟩ := (Network.error_iff M D I _ _ _ _ ρ).mp e
  apply (conclusion_iff M C I d ℓ a invert ρ).mpr
  refine ⟨hl,faithful M C ρ d h Z,?_⟩
  rw [trace_iff M C ρ d Z hi]
  exact he

end

open Word.Bootstrap.Jerabek
open FeasibleLowerBounds.FirstOrderProof (Proves)

theorem certify (ha : 2 ≤ a) :
    ∃ N : ℕ, Ground.Provable (C.statement I d ℓ a invert N) := by
  obtain ⟨m,hm⟩ := Schedule.uniform_ready.{0} (2*d+1) (degree ℓ) a
  let N := max m (max 1 (wirePoly ℓ).coeff)
  refine ⟨N,Ground.complete ?_⟩
  intro B ρ hw hg h
  rw [OpenFormula.Realize,literal_spec] at hw
  rw [OpenFormula.Realize,powTerm_spec] at hg
  rw [OpenFormula.Realize,OpenFormula.Realize,LFPNumTerm.eval,LFPNumTerm.eval,succ_le,
    size_spec,check_iff] at h
  have below (j : ℕ) (hj : j ≤ N) := B.le_trans ((Small.le_iff B).mpr hj) hw
  have hp := B.le_trans (numPos B (a := 1) le_rfl) (below 1 (by unfold N; omega))
  have hs := wires_le B C ℓ ρ hp (below _ (by unfold N; omega)) hg
  exact correct B C I d ℓ a invert ρ ha h.1 h.2 (hm B _ _ (below m (by unfold N; omega)) hs)

theorem derive (hΓ : ∀ s ∈ Γ, s = Sort2.str) (ha : 2 ≤ a) :
    ∃ N : ℕ, Proves PV₁ (sentence (C.statement I d ℓ a invert N)) := by
  obtain ⟨N,hN⟩ := certify C I d ℓ a invert ha
  exact ⟨N,(lift_proof hΓ hN).mono fragment_subset⟩

abbrev Six := [Sort2.str,.str,.str,.str,.str,.str]

def matrix : Ordered Six :=
  ⟨.len (.svar .here),.len (.svar (.there .here)),.svar (.there (.there .here)),
    .svar (.there (.there (.there .here))),.svar (.there (.there (.there (.there .here))))⟩

def output : LFPNumTerm Six := .len (.svar (.there (.there (.there (.there (.there .here))))))

theorem parity :
    ∃ N : ℕ, Proves PV₁ (sentence (matrix.statement output d ℓ 2 true N)) :=
  derive matrix output d ℓ 2 true (by simp [Six]) (by decide)

theorem modular (ha : 2 ≤ a) :
    ∃ N : ℕ, Proves PV₁ (sentence (matrix.statement output d ℓ a false N)) :=
  derive matrix output d ℓ a false (by simp [Six]) ha

end Ordered


end FeasibleLowerBounds.Internal.Restriction
