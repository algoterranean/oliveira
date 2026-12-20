module
public import FeasibleLowerBounds.SignedLayerProof

/-! Turn dependence on a small retained support into unconditional probe agreement on the restriction. The test may be any open formula. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Fill
open Flip

variable (w : M.Num) (R S Y : M.Str)
local notation "X" => bits M w R Y (Count.empty M)
local notation "V" => probe M w R S X

theorem reconstruct {j : ℕ} (hj : Good M w R S X j) : bits M w R Y (V j) = V j := by
  apply M.str_ext
  intro i
  by_cases hi : M.lt i w
  · by_cases hr : M.bit R i
    · exact retained M w R Y _ hi hr
    rw [frozen M w R Y _ hi hr,hj.same i hi (Or.inl hr),probe,minus_iff,
      frozen M w R Y _ hi hr]
    simp [hi,hr]
  exact iff_of_false (fun hx => hi ((bits_iff ..).mp hx).1)
    (fun hx => hi (ltLe M (M.l1 _ _ hx) hj.width))

def depends (f : M.Str → Prop) := ∀ Z Z',
  (∀ i, M.bit S i → (M.bit Z i ↔ M.bit Z' i)) →
  (f (bits M w R Y Z) ↔ f (bits M w R Y Z'))

theorem fixed {f : M.Str → Prop} (hf : depends M w R S Y f)
    {j : ℕ} (hj : Good M w R S X j) (hz : Good M w R S X 0) : f (V 0) ↔ f (V j) := by
  have e := hf (V 0) (V j) (by
    intro i hs
    by_cases hi : M.lt i w
    · exact (hj.same i hi (.inr hs)).symm
    exact iff_of_false (fun hx => hi (ltLe M (M.l1 _ _ hx) hz.width))
      (fun hx => hi (ltLe M (M.l1 _ _ hx) hj.width)))
  rw [reconstruct M w R S Y hj,reconstruct M w R S Y hz] at e
  exact e

end Fill

namespace Flip.Task

def freeze (W : LFPNumTerm Γ) (R S Y : LFPStrTerm Γ) (C : OpenFormula (.str :: Γ)) : Task Γ :=
  ⟨W,R,S,Fill.term W R Y (Partial.ones .zero),C⟩

variable (W : LFPNumTerm Γ) (R S Y : LFPStrTerm Γ) (C : OpenFormula (.str :: Γ))
    (q : ℕ) (invert : Bool) (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "p" => freeze W R S Y C
local notation "f" => fun X => C.Realize E (ScopedEnv.cons X ρ)

theorem same_of_local (hr : (Task.room p q).Realize E ρ)
    (h : Fill.depends M (W.eval E ρ) (R.eval E ρ) (S.eval E ρ) (Y.eval E ρ) f)
    {j : ℕ} (hj : j < q) : (Task.same p j).Realize E ρ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    refine ⟨ih (by omega),(eqv_iff M _ _ _).mpr ?_⟩
    rw [eval_iff,eval_iff,input,input,probe_eval,probe_eval]
    exact Fill.fixed M _ _ _ _ h (width M p q ρ hr hj) (width M p q ρ hr (by omega))

theorem refute (hq : 2 ≤ q) (hr : (Task.room p q).Realize E ρ)
    (h : Fill.depends M (W.eval E ρ) (R.eval E ρ) (S.eval E ρ) (Y.eval E ρ) f) :
    (Task.error p q invert (Task.answer p q invert (q-1))).Realize E ρ :=
  extraction M p q invert ρ hq hr (same_of_local M W R S Y C q ρ hr h (by omega))

end Flip.Task


end FeasibleLowerBounds.Internal.Restriction
