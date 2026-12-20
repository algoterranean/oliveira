module
public import FeasibleLowerBounds.Saving

/-! The fixed-power corollary for arbitrary VPV models. The threshold is chosen before the model, the circuit and the marker. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


open Small Descent
namespace Estimate

theorem uniform (ℓ : ℕ) :
    let q := max 2 ℓ
    ∃ N : ℕ, ∀ (M : VPVModel.{u}) (w s : M.Num),
      M.le (num M N) w → M.le s (pow M w ℓ) →
      M.le (num M (threshold q)) w ∧ small M w s q := by
  let q := max 2 ℓ
  obtain ⟨t,ht,hc⟩ := start_exponent (constant q) (q+1)
  refine ⟨max (threshold q) (2^t),fun M w s hw hs => ?_⟩
  have h₁ := M.le_trans ((Small.le_iff M).mpr (Nat.le_max_left _ _)) hw
  have h₂ := M.le_trans ((Small.le_iff M).mpr (Nat.le_max_right _ _)) hw
  have hp := M.le_trans (numPos M (show 1 ≤ 2^t from Nat.pow_pos (by omega))) h₂
  have hx := Binary.saving M w ht hc h₂
  have hy := M.le_trans hs (pow_mono M hp (Nat.le_max_right 2 ℓ))
  refine ⟨h₁,?_⟩
  change M.lt (M.mul (M.mul (num M (constant q)) s) (pow M (Binary.digits M w) (q+1)))
    (pow M w (q+1))
  rw [pow.eq_2 M w q,mulComm M (pow M w q)]
  rw [mulAssoc,mulComm M s,← mulAssoc]
  exact leLt M (mulMonoL M _ hy) (mulStrictR M (powPos M hp q) hx)

end Estimate

namespace Description
open Estimate

def fixedClaim (J : Description Γ) (W : LFPNumTerm Γ) (ℓ N : ℕ) : OpenFormula Γ :=
  let q := max 2 ℓ
  .imp (.and (.leNum (literal N) W) (.and (J.valid W) (.leNum J.H (powTerm W ℓ))))
    (J.mismatch W q (J.selector W q))

/-- The quantifier over the threshold is external, before all structures and inputs. -/
theorem fixed_power (ℓ : ℕ) :
    ∃ N : ℕ, ∀ {Δ : List Sort2} (J : Description Δ) (W : LFPNumTerm Δ)
      (M : VPVModel.{u}) (ρ : Context M Δ), (J.fixedClaim W ℓ N).Realize M.toLFPInterp ρ := by
  obtain ⟨N,hN⟩ := Estimate.uniform.{u} ℓ
  refine ⟨N,fun {Δ} J W M ρ => ?_⟩
  rw [fixedClaim,OpenFormula.Realize]
  intro h
  rw [OpenFormula.Realize,OpenFormula.Realize,literal_spec,OpenFormula.Realize,
    OpenFormula.Realize,powTerm_spec] at h
  obtain ⟨ht,hs⟩ := hN M _ _ h.1 h.2.2
  apply (J.mismatch_iff W _ M ρ _).mpr
  exact (J.lower_bound W (max 2 ℓ) M ρ (Nat.le_max_left _ _) ht h.2.1 hs).2

end Description

end Internal
end FeasibleLowerBounds
