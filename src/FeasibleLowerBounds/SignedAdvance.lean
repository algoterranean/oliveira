module
public import FeasibleLowerBounds.SignedWireTable

/-! The layer invariant. For arbitrary completion bits, each new wire has a computed small support and all older frozen positions keep their bits. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace Frame
open Weighted.Data (shift shift_matches)
variable (F : Frame Γ) (D : Network Γ) (j q : ℕ)
variable (t : ℕ)
local notation "J" => tables F D j q
local notation "H" => Schedule.height D.width D.wires q
local notation "B" => iterTerm D.width (j+1)
local notation "K" => Joint.keep J D.width D.wires H B F.active q t
local notation "P" => Joint.paint J D.width D.wires H B F.active q t

def advance : Frame Γ where
  active := K
  preset := Patch.term D.width F.active F.preset (Fill.term D.width K P (Partial.ones .zero))
  support := Joint.live (shift.natT D.width) (Bundle.Tables.height J)
    (Bundle.Tables.table J) (shift.strT K) q t

variable (ρ : Context M Γ)
local notation "E" => M.toLFPInterp
local notation "w" => D.width.eval E ρ
local notation "s" => D.wires.eval E ρ
local notation "A" => F.active.eval E ρ
local notation "X" => F.preset.eval E ρ
local notation "η" => fun i => (ScopedEnv.cons i ρ : Context M (Sort2.num :: Γ))
local notation "C" => children F D j
local notation "n" => fun i => LFPNumTerm.eval E (Bundle.Tables.height J) (η i)
local notation "T" => fun i => LFPStrTerm.eval E (Bundle.Tables.table J) (η i)
local notation "R" => LFPStrTerm.eval E K ρ
local notation "Y" => LFPStrTerm.eval E P ρ
local notation "L" => advance F D j q t

theorem relevant_next (i : M.Num) :
    Frame.relevant M L ρ i = History.localSupport M w (n i) (T i) q t R := by
  simp only [Frame.relevant,advance,Joint.live_spec,(shift_matches M ρ i).evalN,
    (shift_matches M ρ i).evalS]

theorem step (hq : 1 ≤ q) (ht : 0 < t) (hv : F.invariant M D ρ j q)
    (h : (Joint.premise J D.width D.wires H B F.active q t).Realize E ρ) :
    Frame.invariant M L D ρ (j+1) q := by
  obtain ⟨hb,ha,hn,hw,hs⟩ := (Joint.premise_iff M J D.width D.wires H B F.active q t ρ).mp h
  obtain ⟨hr,_,hl,_⟩ := Joint.restricted M J D.width D.wires H B F.active q t ρ hq ht hb ha hn hw hs
  have sub : ∀ i, M.lt i w → M.bit R i → M.bit A i :=
    fun i hi hm => ((Sparse.before_iff ..).mp (hr.2.1 i hi hm)).2.1
  refine ⟨hr.1.trans (iter_eval M _ _ _),?_⟩
  intro i hi
  rw [relevant_next]
  refine ⟨hl i hi,?_⟩
  intro Z Z' he
  have he' : ∀ v, M.bit (History.localSupport M w (n i) (T i) q t R) v →
      (M.bit Z v ↔ M.bit Z' v) := fun v h => he v ((Count.and_iff ..).mp h).1 h
  have hraw := Joint.depends M J D.width D.wires H B F.active q t ρ hq ht hb ha hn hw hs i hi Z Z' he'
  have e (U : M.Str) : Patch.set M w (Frame.active L |>.eval E ρ) (Frame.preset L |>.eval E ρ) U =
      Patch.set M w A X (Fill.bits M w R Y U) := by
    simp only [advance,Patch.term_spec,Fill.term_spec]
    exact Patch.compose M w A X U R Y sub
  rw [e Z,e Z',Network.run,Network.run]
  apply Network.toggle_congr
  exact (raw M F D j q ρ hv i _).symm.trans (hraw.trans (raw M F D j q ρ hv i _))

end Frame


end FeasibleLowerBounds.Internal.Restriction
