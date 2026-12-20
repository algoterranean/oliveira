module
public import FeasibleLowerBounds.SignedBundleProof

/-! The last table depends on the intersection of its projected support with the retained variables. Bound the support before restriction from the link caps. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Restriction
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open _root_.FeasibleLowerBounds.Internal.Small Descent Estimate
open FeasibleLowerBounds.Parity.DAG (exponent cut rank cut_spec)
universe u
variable {Γ : List Sort2}
variable (M : VPVModel.{u})

namespace History
open SignedReduce CleanSigned Project Layer Link Count

def finalTerm (W N : LFPNumTerm Γ) (A : LFPStrTerm Γ) (q t : ℕ) :=
  let σ := ((input W N A q t).pushS (Partial.ones .zero)).pushN N
  let τ := (Value.atStep q).after σ
  footprintTerm W (τ.natT height) (τ.strT table) (Partial.ones .zero) (Partial.ones (τ.natT height))

variable (w N : M.Num) (T : M.Str) (q t : ℕ)
local notation "L" => lanes M w
local notation "r" => M.mul (num M 2) (num M q)
local notation "P" => Batch.need M w q t
local notation "X" => SignedReduce.state M T L N r P q N
local notation "S" => Reduce.rows M L N X
local notation "H" => Reduce.h M L N X
local notation "E" => M.toLFPInterp

def finalSupport := footprint M w H S (empty M) (allOnes M H)
def maxSize := M.mul (num M q) (M.mul (num M (q+1)) (pow M (M.mul r P) q))

theorem ones_eval (N' : LFPNumTerm Γ) (ρ : Context M Γ) :
    (Partial.ones N').eval E ρ = allOnes M (N'.eval E ρ) := rfl

theorem final_spec (W B : LFPNumTerm Γ) (A : LFPStrTerm Γ) (ρ : Context M Γ) :
    (finalTerm W B A q t).eval E ρ = finalSupport M (W.eval E ρ) (B.eval E ρ) (A.eval E ρ) q t := by
  have h := ((input_spec M q t W B A ρ).pushS (Partial.ones .zero)).pushN B
  have he := (Value.atStep_spec M (A.eval E ρ) _ (lanes M (W.eval E ρ)) (B.eval E ρ)
    r (Batch.need M (W.eval E ρ) q t) q (B.eval E ρ)).after M h
  rw [finalTerm,footprint_spec,he.evalN,he.evalS]
  simp only [ones_eval,he.evalN]
  rfl

theorem final_size (hq : 1 ≤ q) (h : valid M w N T q) :
    M.le (total M (finalSupport M w N T q t) w) (maxSize M w q t) := by
  have hp := Batch.large M w q t hq
  have ha : M.le M.one (M.mul r P) :=
    M.le_trans hp.1 (mulLower M (M.le_trans (numPos M hq) (mulLower M (numPos M (by decide)) _)) _)
  have hc := SignedReduce.complete M T L N r P q rfl hp h.1 h.2.1
  rw [output_spec] at hc
  have hb := SignedReduce.storage M S L H r P q ha hc.2.1 hc.2.2
  let D := Petal.used M S (empty M) (allOnes M H) L H
  have hu := Mask.coverCols M S (allOnes M H) D L H (num M q)
    (by
      intro i hi _
      refine M.le_trans (Count.mono M ?_) (hc.2.1.2 i hi)
      intro a ha hx
      exact (entry ..).mpr ⟨ha,((Mask.row_iff M _ _ _ _ _ hi ha).mp hx).2.2⟩)
    (by
      intro a _ hx
      obtain ⟨_,i,hi,hd,_,ht⟩ := (Petal.used_iff ..).mp hx
      exact ⟨i,hi,hd,ht⟩)
  rw [Count.full M H _ (all_bits M H)] at hu
  exact M.le_trans (Project.width M w D) (M.le_trans hu (mulMonoL M (num M q) hb))

theorem used {i a : M.Num} (hi : M.lt i H) (ha : M.lt a L) (hx : M.bit (row M S L i) a) :
    M.bit (finalSupport M w N T q t) (Incidence.varOf M L a) :=
  (support ..).mpr ⟨a,ha,(Petal.used_iff ..).mpr
    ⟨ha,i,hi,all_bits M H i hi,empty_bits M a,((entry ..).mp hx).2⟩,rfl⟩

def localSupport (R : M.Str) := inter M w (finalSupport M w N T q t) R

theorem depends (R Y Z Z' : M.Str)
    (he : ∀ i, M.bit (localSupport M w N T q t R) i → (M.bit Z i ↔ M.bit Z' i)) :
    Value.dnf M L H S (Fill.truth M w (Fill.bits M w R Y Z)) ↔
      Value.dnf M L H S (Fill.truth M w (Fill.bits M w R Y Z')) := by
  apply exists_congr
  intro i
  refine and_congr_right fun hi => forall_congr' fun a => imp_congr_right fun ha =>
    imp_congr_right fun hx => ?_
  have hv := (Project.range M w ha).1
  rw [Fill.truth_iff,Fill.truth_iff]
  by_cases hr : M.bit R (Incidence.varOf M L a)
  · rw [Fill.retained M w R Y Z hv hr,Fill.retained M w R Y Z' hv hr,
      he _ ((and_iff ..).mpr ⟨hv,used M w N T q t hi ha hx,hr⟩)]
  rw [Fill.frozen M w R Y Z hv hr,Fill.frozen M w R Y Z' hv hr]

end History


end FeasibleLowerBounds.Internal.Restriction
