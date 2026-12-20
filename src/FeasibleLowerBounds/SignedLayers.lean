module
public import FeasibleLowerBounds.SignedAdvance

/-! Iterate the layer construction for the fixed depth. The terminal frame supplies both the probe budget and agreement at the chosen output. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Network
open Weighted.Data (same id_matches)
variable (D : Network Γ) (I : LFPNumTerm Γ) (d ℓ a : ℕ)
local notation "r" => rank d ℓ
local notation "k" => exponent ℓ+1

def frame : ℕ → Frame Γ
  | 0 => Frame.start D.width
  | j+1 => Frame.advance (frame j) D j r k

def read : OpenFormula (.str :: Γ) :=
  let σ : Sub Γ (.str :: Γ) := Sub.lift (fun v => .there v)
  D.compile d σ (σ.natT I) (.svar .here)

def task : Flip.Task Γ :=
  let F := D.frame d ℓ d
  ⟨D.width,F.active,((Sub.pushN I same).strT F.support),F.preset,D.read I d⟩

variable (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "w" => D.width.eval E ρ
local notation "s" => D.wires.eval E ρ
local notation "i" => I.eval E ρ
local notation "F" => frame D d ℓ d
local notation "p" => task D I d ℓ
local notation "A" => LFPStrTerm.eval E (Frame.active F) ρ
local notation "X" => LFPStrTerm.eval E (Frame.preset F) ρ
local notation "S" => Frame.relevant M F ρ i
local notation "V" => Flip.probe M w A S X

theorem layers (hr : ∀ j, j ≤ d → Schedule.Ready M w s (iter M w j) d ℓ a)
    (j : ℕ) (hj : j ≤ d) : Frame.invariant M (frame D d ℓ j) D ρ j r := by
  induction j with
  | zero => exact Frame.base M D ρ (cut_spec d ℓ).1
  | succ j ih =>
    let L := frame D d ℓ j
    have h := ih (by omega)
    have e := Frame.well M L D j r ρ h
    have hv := (Bundle.good_iff M (L.tables D j r) D.width D.wires
      (Schedule.height D.width D.wires r) r k ρ).mpr e
    rw [frame]
    exact Frame.step M L D j r k ρ (cut_spec d ℓ).1 (Nat.succ_pos _) h
      (Schedule.layer M (L.tables D j r) D.width D.wires d ℓ a j L.active ρ (hr _ hj) h.1 hv)

theorem read_iff (Z : M.Str) :
    (D.read I d).Realize E (ScopedEnv.cons Z ρ) ↔ D.run M ρ d i Z := by
  have h : (Sub.lift (fun v => .there v) : Sub Γ (.str :: Γ)).Matches E
      (ScopedEnv.cons Z ρ) ρ := ⟨fun _ => rfl,fun _ => rfl⟩
  rw [read,compile_iff M D ρ _ h,h.evalN]
  rfl

theorem support : (Flip.Task.support p).eval E ρ = S :=
  ((id_matches M ρ).pushN I).evalS _

theorem room (hr : Schedule.Ready M w s (iter M w d) d ℓ a)
    (hv : Frame.invariant M F D ρ d r) (hi : M.lt i s) : (Flip.Task.room p a).Realize E ρ := by
  rw [Flip.Task.room_iff,support]
  change M.le (M.add (Count.total M S w) (num M (a-1))) (Count.total M A w)
  rw [hv.1]
  exact M.le_trans (addMonoR M (hv.2 i hi).1 _) hr.2.1

theorem probe_iff (j : ℕ) :
    (Flip.Task.eval p (Flip.Task.input p j)).Realize E ρ ↔ D.run M ρ d i (V j) := by
  rw [Flip.Task.eval_iff,Flip.Task.input,Flip.probe_eval,support]
  exact read_iff M D I d ρ _

theorem probes (hv : Frame.invariant M F D ρ d r) (hi : M.lt i s)
    (hr : (Flip.Task.room p a).Realize E ρ) {j : ℕ} (hj : j < a) :
    (Flip.Task.same p j).Realize E ρ := by
  have good {u : ℕ} (hu : u < a) : Flip.Good M w A S X u := by
    have h := Flip.Task.width M p a ρ hr hu
    rw [support] at h
    exact h
  induction j with
  | zero => rfl
  | succ j ih =>
    refine ⟨ih (by omega),(Flip.eqv_iff M _ _ _).mpr ?_⟩
    rw [probe_iff,probe_iff]
    have h := (hv.2 i hi).2 (V 0) (V (j+1)) (fun v h hs => ((good hj).same v h (.inr hs)).symm)
    rw [Patch.restore M w A X S (good hj),Patch.restore M w A X S (good (show 0 < a by omega))] at h
    exact h

end Network


end FeasibleLowerBounds.Internal.Restriction
