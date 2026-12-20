module
public import FeasibleLowerBounds.SimpleTest

/-! The stronger ground claim includes simplicity and disagreement for the very same output graph, under the same hypotheses. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Inputs
open Estimate Descent

def refutation (q N : ℕ) (limit : OpenFormula Args) : OpenFormula Args :=
  .imp (.and (.leNum (literal N) width) (.and (desc.valid width) limit))
    (.and (Graph.simpleTest width (graph q)) (desc.mismatch width q (graph q)))

def full (q : ℕ) := refutation q (threshold q) (smallTest width q desc.H)

def fullPower (ℓ N : ℕ) :=
  refutation (max 2 ℓ) N (.leNum desc.H (powTerm width ℓ))

variable (M : VPVModel.{u}) (ρ : Context M Args)
local notation "E" => M.toLFPInterp
local notation "w" => width.eval E ρ
local notation "J" => desc.read M ρ

theorem refutation_iff (q N : ℕ) (limit : OpenFormula Args) :
    (refutation q N limit).Realize E ρ ↔
      (M.le (Small.num M N) w → (J).valid w → limit.Realize E ρ →
        (J).error w (q+1) ((graph q).eval E ρ)) := by
  rw [refutation,OpenFormula.Realize,OpenFormula.Realize,OpenFormula.Realize,literal_spec,
    OpenFormula.Realize,Description.valid_spec,OpenFormula.Realize,Graph.simpleTest_iff,
    Description.mismatch_iff,Description.yes_spec,Graph.test_spec]
  exact ⟨fun h a b c => h ⟨a,b,c⟩,fun h a => h a.1 a.2.1 a.2.2⟩

theorem full_iff (q : ℕ) :
    (full q).Realize E ρ ↔
      (M.le (Small.num M (threshold q)) w → (J).valid w → small M w (J).D.H q →
        (J).error w (q+1) ((graph q).eval E ρ)) := by
  rw [full,refutation_iff,small_iff]
  rfl

theorem fullPower_iff (ℓ N : ℕ) :
    (fullPower ℓ N).Realize E ρ ↔
      (M.le (Small.num M N) w → (J).valid w → M.le (J).D.H (Descent.pow M w ℓ) →
        (J).error w (max 2 ℓ+1) ((graph (max 2 ℓ)).eval E ρ)) := by
  rw [fullPower,refutation_iff,OpenFormula.Realize,powTerm_spec]
  rfl

theorem full_error {q : ℕ} (hq : 2 ≤ q)
    (hw : M.le (Small.num M (threshold q)) w)
    (hv : (J).valid w) (hs : small M w (J).D.H q) :
    (J).error w (q+1) ((graph q).eval E ρ) := by
  have h := desc.lower_bound width q M ρ hq hw ((desc.valid_spec width M ρ).mpr hv) hs
  simp only [Description.yes_spec,Graph.test_spec] at h
  exact h

theorem full_proof {q : ℕ} (hq : 2 ≤ q) : Ground.Provable (full q) :=
  Ground.complete fun A v => (full_iff A v q).mpr (full_error A v hq)

theorem fullPower_proof (ℓ : ℕ) : ∃ N : ℕ, Ground.Provable (fullPower ℓ N) := by
  obtain ⟨N,h⟩ := Estimate.uniform.{0} ℓ
  refine ⟨N,Ground.complete fun A v => (fullPower_iff A v ℓ N).mpr ?_⟩
  intro hw hv hs
  obtain ⟨ht,hc⟩ := h A _ _ hw hs
  exact full_error A v (Nat.le_max_left 2 ℓ) ht hv hc

end Inputs

end Internal
end FeasibleLowerBounds
