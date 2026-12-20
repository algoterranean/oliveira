module
public import FeasibleLowerBounds.SignedConsistency

/-! A request is a selected family with an activity bit. Inactive slots have empty support and empty alternatives. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

open Project CleanSigned
structure Slot (M : VPVModel.{u}) where
  live : Prop
  height : M.Num
  table : M.Str
  core : M.Str
  chosen : M.Str

namespace Slot
variable {M} (s : Slot M) (w r P : M.Num) (R : M.Str)
open scoped Classical

def valid := s.live → coherent M w s.height s.table ∧ ∃ t, M.le t r ∧
  SignedPetals.good M s.table s.core (lanes M w) s.height t P s.chosen

noncomputable def support :=
  if s.live then footprint M w s.height s.table s.core s.chosen else Count.empty M

noncomputable def option (b : Bool) (j : M.Num) :=
  if s.live then choice M w s.height s.table s.core s.chosen R b j else Count.empty M

def success (V : M.Str) :=
  s.live → SignedReduce.Value.hit M (lanes M w) s.height s.table s.core s.chosen V

theorem short : M.le (M.len (s.support w)) w := by
  rw [support]
  split
  · exact M.compStr_len_le _ _ _
  rw [show M.len (Count.empty M) = M.zero from Partial.length_ones M .zero ScopedEnv.empty]
  exact M.b9 _

theorem fits (b : Bool) (j : M.Num) : M.le (M.len (s.option w R b j)) w := by
  rw [option]
  split
  · exact M.compStr_len_le _ _ _
  rw [show M.len (Count.empty M) = M.zero from Partial.length_ones M .zero ScopedEnv.empty]
  exact M.b9 _

theorem bound (h : s.valid w r P) : M.le (Count.total M (s.support w) w) (M.mul r P) := by
  rw [support]
  split
  · rename_i ha
    obtain ⟨_,t,ht,hg⟩ := h ha
    exact size M w _ _ _ _ ht hg
  rw [Count.no_hits M (fun i _ => Count.empty_bits M i)]
  exact M.b9 _

theorem small {p : M.Num} (h : s.valid w r P) (hp : M.le (M.add p r) P)
    (hs : M.le (Sparse.overlap M w (s.support w) R) r) :
    Demands.small M w r p (s.option w R false) := by
  by_cases ha : s.live
  · obtain ⟨_,t,ht,hg⟩ := h ha
    rw [support,ite_eq_left ha] at hs
    simp only [Demands.small,option,ite_eq_left ha]
    exact CleanSigned.small M w _ _ _ _ R hs hg hp ht
  simp only [Demands.small,option,ite_eq_right ha]
  refine ⟨fun j _ => ?_,fun _ _ v _ _ hv => False.elim (Count.empty_bits M v hv)⟩
  rw [Count.no_hits M (fun i _ => Count.empty_bits M i)]
  exact M.b9 _

theorem force {p : M.Num} (h : s.valid w r P) (hp : M.le (M.add p r) P)
    (hs : M.le (Sparse.overlap M w (s.support w) R) r) (Y V : M.Str)
    (hy : ∃ j, M.lt j p ∧ Polarity.realizes M w (num M 2) Y (s.option w R true j) (s.option w R false j))
    (hv : extendsOn M w R Y V) : s.success w V := by
  intro ha
  obtain ⟨hc,t,_,hg⟩ := h ha
  rw [support,ite_eq_left ha] at hs
  obtain ⟨j,hj,hy⟩ := hy
  simp only [option,ite_eq_left ha] at hy
  exact CleanSigned.hit M w _ _ _ _ R hs hg hp hc hj Y V hy hv

end Slot

structure Request (Γ : List Sort2) where
  live : OpenFormula Γ
  height : LFPNumTerm Γ
  table : LFPStrTerm Γ
  core : LFPStrTerm Γ
  chosen : LFPStrTerm Γ

namespace Request
variable (s : Request Γ) (ρ : Context M Γ)
local notation "E" => M.toLFPInterp

def read : Slot M :=
  ⟨s.live.Realize E ρ,s.height.eval E ρ,s.table.eval E ρ,s.core.eval E ρ,s.chosen.eval E ρ⟩

def subst {Δ} (σ : Sub Γ Δ) : Request Δ :=
  ⟨σ.propT s.live,σ.natT s.height,σ.strT s.table,σ.strT s.core,σ.strT s.chosen⟩

theorem subst_spec {Δ} {σ : Sub Γ Δ} {η : Context M Δ} (h : σ.Matches E η ρ) :
    (s.subst σ).read M η = s.read M ρ := by
  simp only [read,subst,h.realize,h.evalN,h.evalS]

def support (W : LFPNumTerm Γ) :=
  Branch.cond s.live (footprintTerm W s.height s.table s.core s.chosen) (Partial.ones .zero)

def option (W : LFPNumTerm Γ) (R : LFPStrTerm Γ) (j : LFPNumTerm Γ) (b : Bool) :=
  Branch.cond s.live (choiceTerm W s.height s.table s.core s.chosen R j b) (Partial.ones .zero)

theorem support_spec (W : LFPNumTerm Γ) :
    (s.support W).eval E ρ = (s.read M ρ).support (W.eval E ρ) := by
  rw [support,Slot.support]
  split
  · rw [Branch.cond_yes M _ _ _ _ ‹_›,footprint_spec]; rfl
  rw [Branch.cond_no M _ _ _ _ ‹_›]; rfl

theorem option_spec (W : LFPNumTerm Γ) (R : LFPStrTerm Γ) (j : LFPNumTerm Γ) (b : Bool) :
    (s.option W R j b).eval E ρ = (s.read M ρ).option (W.eval E ρ) (R.eval E ρ) b (j.eval E ρ) := by
  rw [option,Slot.option]
  split
  · rw [Branch.cond_yes M _ _ _ _ ‹_›,choice_spec]; rfl
  rw [Branch.cond_no M _ _ _ _ ‹_›]; rfl

end Request


end FeasibleLowerBounds.Internal.Restriction
