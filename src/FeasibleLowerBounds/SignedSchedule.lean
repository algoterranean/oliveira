module
public import FeasibleLowerBounds.SignedOutput

/-! Fit both selector budgets and the probe count at every layer using one standard threshold. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Schedule
def capacity (w s : M.Num) (r : ℕ) :=
  M.mul (M.add (M.add w (num M 2)) s) (num M (2^r))

def height (W G : LFPNumTerm Γ) (r : ℕ) :=
  LFPNumTerm.mul (.add (.add W (literal 2)) G) (literal (2^r))

theorem height_spec (W G : LFPNumTerm Γ) (r : ℕ) (ρ : Context M Γ) :
    (height W G r).eval M.toLFPInterp ρ =
      capacity M (W.eval M.toLFPInterp ρ) (G.eval M.toLFPInterp ρ) r := by
  simp only [height,LFPNumTerm.eval,literal_spec,capacity]

theorem support_le (w : M.Num) (r ℓ : ℕ) :
    M.le (History.maxSize M w r (exponent ℓ+1)) (width M w r ℓ) := by
  have e : Batch.need M w r (exponent ℓ+1) =
      M.add (M.add (M.mul (num M (2^r)) (M.mul (num M (exponent ℓ+1)) (Binary.digits M w)))
        (num M r)) (num M 1) := by
    rw [Batch.need,Binary.count,Small.mul,mulComm M (Binary.digits M w),mulAssoc,Small.one]
  rw [History.maxSize,e,← Small.mul,mulComm]
  exact M.b8 _ _

variable (w s b : M.Num) (d ℓ a : ℕ)
local notation "r" => rank d ℓ
local notation "H" => capacity M w s r
local notation "k" => exponent ℓ+1

def Ready :=
  M.le M.one b ∧ M.le (M.add (num M r) (num M (a-1))) b ∧
  M.le (M.mul s H) (pow M w k) ∧
  M.lt (M.mul (M.add (M.mul s H) s) (pow M (History.maxSize M w r k) (r+1))) (pow M b (r+1))

theorem ready (hw : M.le M.one w) (hc : M.le (count M w s r) (pow M w (exponent ℓ)))
    (hs : Space M w s b d ℓ a) : Ready M w s b d ℓ a := by
  have hr := (cut_spec d ℓ).1
  refine ⟨M.le_trans (numPos M (show 1 ≤ r+a by omega)) hs.1,?_,?_,?_⟩
  · rw [← Small.add]
    exact M.le_trans ((Small.le_iff M).mpr (by omega : r+(a-1) ≤ r+a)) hs.1
  · exact M.le_trans (M.b8 _ s) (M.le_trans hc (pow_mono M hw (Nat.le_succ _)))
  exact leLt M (mulMonoL M _ (powMono M (support_le M w r ℓ) (r+1))) hs.2.1

theorem uniform_ready (d ℓ a : ℕ) :
    ∃ N : ℕ, ∀ (M : VPVModel.{u}) (w s : M.Num), M.le (num M N) w → M.le s (pow M w ℓ) →
      ∀ j, j ≤ d → Ready M w s (iter M w j) d ℓ a := by
  obtain ⟨n,hn⟩ := uniform.{u} d ℓ a
  let C := (volumePoly (rank d ℓ) ℓ).coeff
  let N := max n (max 1 C)
  refine ⟨N,fun M w s hw hs j hj => ?_⟩
  have below (i : ℕ) (hi : i ≤ N) := M.le_trans ((Small.le_iff M).mpr hi) hw
  have hp := M.le_trans (numPos M (a := 1) le_rfl) (below 1 (by unfold N; omega))
  exact ready M w s _ d ℓ a hp (count_le M hp hs (below C (by unfold N; omega)))
    (earlier M (hn M _ _ (below n (by unfold N; omega)) hs) hj)

end Schedule


end FeasibleLowerBounds.Internal.Restriction
