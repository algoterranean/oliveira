module
public import FeasibleLowerBounds.SignedNetwork

/-! Keep the already frozen assignment when composing restrictions. The initial wire array is local on singleton supports. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Patch
open Count

def term (W : LFPNumTerm Γ) (A X Z : LFPStrTerm Γ) :=
  Count.combine false W (Flip.minusTerm W X A) (Count.combine true W A Z)

variable (w : M.Num) (A X Z : M.Str)
def set := union M w (Flip.minus M w X A) (inter M w A Z)

theorem term_spec (W : LFPNumTerm Γ) (B P Y : LFPStrTerm Γ) (ρ : Context M Γ) :
    (term W B P Y).eval M.toLFPInterp ρ = set M (W.eval M.toLFPInterp ρ)
      (B.eval M.toLFPInterp ρ) (P.eval M.toLFPInterp ρ) (Y.eval M.toLFPInterp ρ) := rfl

theorem bit (i : M.Num) : M.bit (set M w A X Z) i ↔ M.lt i w ∧
    ((M.bit X i ∧ ¬M.bit A i) ∨ (M.bit A i ∧ M.bit Z i)) := by
  rw [set,or_iff,Flip.minus_iff,and_iff]; tauto

theorem compose (R Y : M.Str) (hr : ∀ i, M.lt i w → M.bit R i → M.bit A i) :
    set M w R (set M w A X (Fill.bits M w R Y (empty M))) Z =
      set M w A X (Fill.bits M w R Y Z) := by
  apply M.str_ext
  intro i
  simp only [bit]
  by_cases hi : M.lt i w
  · by_cases ha : M.bit R i
    · simp [ha,hr _ hi ha,Fill.retained M w R Y _ hi ha]
    simp [hi,ha,Fill.frozen M w R Y _ hi ha]
  simp [hi]

theorem restore (S : M.Str) {j : ℕ} (hj : Flip.Good M w A S X j) :
    set M w A X (Flip.probe M w A S X j) = Flip.probe M w A S X j := by
  apply M.str_ext
  intro i
  rw [bit]
  by_cases hi : M.lt i w
  · by_cases ha : M.bit A i
    · simp [ha,hi]
    rw [hj.same i hi (.inl ha),Flip.probe,Flip.minus_iff]
    simp [hi,ha]
  exact iff_of_false (fun h => hi h.1) (fun h => hi (ltLe M (M.l1 _ _ h) hj.width))

end Patch

structure Frame (Γ : List Sort2) where
  active : LFPStrTerm Γ
  preset : LFPStrTerm Γ
  support : LFPStrTerm (.num :: Γ)

namespace Frame
open Weighted.Data (shift shift_matches)
open Count

def start (W : LFPNumTerm Γ) : Frame Γ where
  active := Partial.ones W
  preset := Partial.ones .zero
  support := Flip.put (shift.natT W) (Partial.ones .zero) (.var .here)

variable (F : Frame Γ) (D : Network Γ) (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "w" => D.width.eval E ρ
local notation "s" => D.wires.eval E ρ
local notation "A" => F.active.eval E ρ
local notation "X" => F.preset.eval E ρ

def relevant (i : M.Num) := F.support.eval E (ScopedEnv.cons i ρ)

def invariant (d q : ℕ) :=
  total M A w = iter M w d ∧
  ∀ i, M.lt i s → M.le (total M (F.relevant M ρ i) w) (num M q) ∧
    ∀ Z Z', Cube.same M w (F.relevant M ρ i) Z Z' →
      (D.run M ρ d i (Patch.set M w A X Z) ↔ D.run M ρ d i (Patch.set M w A X Z'))

theorem singleton_iff (i v : M.Num) :
    M.bit ((start D.width).relevant M ρ i) v ↔ M.lt v w ∧ v = i := by
  have h : (start D.width).relevant M ρ i = Petal.extend M (empty M) w i := by
    simp only [start,relevant,Flip.put,LFPStrTerm.eval,TermEnv.eval,(shift_matches M ρ i).evalN]
    rfl
  rw [h,Petal.extend_iff]
  simp [empty_bits]

theorem base {q : ℕ} (hq : 1 ≤ q) : (start D.width).invariant M D ρ 0 q := by
  constructor
  · simp only [start,History.ones_eval,iter]; exact full M _ _ (all_bits M _)
  intro i _
  constructor
  · refine M.le_trans (singleton M _ _ ?_) (numPos M hq)
    intro a _ ha b _ hb
    exact ((singleton_iff M D ρ i a).mp ha).2.trans ((singleton_iff M D ρ i b).mp hb).2.symm
  intro Z Z' he
  rw [Network.run,Network.run]
  refine or_congr (and_congr_right fun hi => ?_) Iff.rfl
  have h := he i hi ((singleton_iff ..).mpr ⟨hi,rfl⟩)
  simp only [Patch.bit,h]

end Frame


end FeasibleLowerBounds.Internal.Restriction
