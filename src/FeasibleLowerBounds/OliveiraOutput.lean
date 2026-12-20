module
public import FeasibleLowerBounds.OliveiraCone

/-! A sentence testing depth only at the designated output. Its consequent uses the sequential scan, independent of the depth parameter. Computing the function is specified by the original gate equations. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Oliveira
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open Word Word.Bootstrap Word.Bootstrap.Jerabek
open FirstOrder FirstOrder.Language
open FeasibleLowerBounds.FirstOrderProof (Proves)
open Restriction
variable {Γ : List Sort2}

namespace Cone
open Link
open Weighted.Data (shift_matches)
open Ordered (wire every)
open _root_.FeasibleLowerBounds.Internal.Small (num)
variable (M : VPVModel.{0}) (η : Context M Ordered.Six)
local notation "D" => Ordered.matrix
local notation "E" => M.toLFPInterp
local notation "w" => Ordered.matrix.width.eval E η
local notation "g" => Ordered.matrix.gates.eval E η
local notation "b" => M.add w (num M 2)
local notation "s" => M.add b g
local notation "o" => Ordered.output.eval E η
local notation "T" => Ordered.matrix.edges.eval E η
local notation "K" => Ordered.matrix.neg.eval E η

def sub : Sub (.num :: Ordered.Six) Ordered.Six :=
  (Sub.lift (fun j => j)).pushN Ordered.output
def premise (d ℓ N : ℕ) : OpenFormula Ordered.Six :=
  .and (.leNum (Estimate.literal N) (D).width)
    (.and (.leNum (D).gates (Descent.powTerm (D).width ℓ))
      (.and (.leNum (.add Ordered.output .one) (D).size)
        (.and (every (D).size (D).orderedAt) (sub.propT ((D).depthTest d)))))

def mismatch (a : ℕ) (invert : Bool) : OpenFormula AC.Seven :=
  let t := (AC.C.network.task AC.output 0 0).target a invert AC.x
  .and (.leNum (.len AC.x) AC.C.width) (.not (Flip.eqv (.bit full AC.output) t))

def sentence (d ℓ a : ℕ) (invert : Bool) (N : ℕ) :=
  lower (premise d ℓ N) (mismatch a invert)

def Valid (d ℓ N : ℕ) :=
  M.le (num M N) w ∧ M.le g (Descent.pow M w ℓ) ∧
    M.lt o s ∧ (D).ordered M η ∧ (D).depth M η d o

theorem premise_iff (d ℓ N : ℕ) : (premise d ℓ N).Realize E η ↔ Valid M η d ℓ N := by
  have h : (Sub.lift (fun i => i) : Sub Ordered.Six Ordered.Six).Matches E η η :=
    ⟨fun _ => rfl,fun _ => rfl⟩
  simp only [premise,OpenFormula.Realize,Estimate.literal_spec,Descent.powTerm_spec,
    LFPNumTerm.eval,succ_le,Ordered.size_spec,Ordered.ordered_iff,sub,
    (h.pushN Ordered.output).realize,Ordered.depth_iff]
  rfl

theorem mismatch_iff (a : ℕ) (invert : Bool) (z : M.Str) :
    (mismatch a invert).Realize E (AC.env M η z) ↔ M.le (M.len z) w ∧
      ¬(M.bit (values M η z) o ↔ AC.target M η a invert z) := by
  simp only [mismatch,OpenFormula.Realize,LFPNumTerm.eval,Flip.eqv_iff,Flip.Task.target_iff]
  rfl

def Computes (a : ℕ) (invert : Bool) :=
  ∀ z, M.le (M.len z) w → ∃ Y,
    (D).evaluates M η z Y ∧ (M.bit Y o ↔ AC.target M η a invert z)

theorem computes_iff {d ℓ N : ℕ} (hv : Valid M η d ℓ N) (a : ℕ) (invert : Bool) :
    Computes M η a invert ↔ ∀ z, M.le (M.len z) w →
      (M.bit (values M η z) o ↔ AC.target M η a invert z) := by
  obtain ⟨_,_,hi,ho,_⟩ := hv
  constructor
  · intro h z hz
    obtain ⟨Y,hy,he⟩ := h z hz
    exact (Ordered.unique M D η ho (total M η ho z) hy _ hi).trans he
  exact fun h z hz => ⟨_,total M η ho z,h z hz⟩

theorem no_circuit (d ℓ a : ℕ) (invert : Bool) (N : ℕ) :
    Meaning M (premise d ℓ N) (mismatch a invert) ↔
      ∀ ρ : Context M Ordered.Six, Valid M ρ d ℓ N → ¬Computes M ρ a invert := by
  unfold Meaning
  refine forall_congr' fun ρ => ?_
  rw [premise_iff]
  apply imp_congr_right
  intro h
  rw [computes_iff M ρ h]
  simp only [not_forall,exists_prop]
  exact exists_congr fun z => mismatch_iff M ρ a invert z

end Cone

end FeasibleLowerBounds.Internal.Oliveira
