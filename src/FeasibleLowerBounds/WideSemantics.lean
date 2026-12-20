module
public import FeasibleLowerBounds.WideFold

/-! Reading the last partial result of each row gives a trace of the original unbounded gates. Equality is with their direct forall / exists semantics, including for nonstandard arities. -/

@[expose] public section

namespace FeasibleLowerBounds.Internal.Oliveira
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open Word Word.Bootstrap Word.Bootstrap.Jerabek
open FirstOrder FirstOrder.Language
open FeasibleLowerBounds.FirstOrderProof (Proves)
open Restriction
variable {Γ : List Sort2}

namespace Wide
open Link
variable {M : VPVModel.{0}}
variable (D : Circuit M)
local notation "H" => Circuit.height D
local notation "J" => expand D
local notation "E" => M.toLFPInterp
local notation "η" => data D
variable (n : M.Num) (G : M.Str)
local notation "X" => Source.bits M n (Board.left (expand D)) G (M.add (Circuit.height D) M.one)
local notation "Y" => Source.bits M n (Circuit.sources D) G (Circuit.height D)
local notation "V" => Net.mk (Circuit.height D) (Net.tag (Board.D (expand D))) (Net.L (Board.D (expand D))) (Net.R (Board.D (expand D)))

variable {r : M.Num}

theorem equation (hr : M.lt r D.rows) :
    result D n G r ↔ D.gate n G (result D n G) r := by
  have wire (k : M.Num) (hk : M.lt k D.span) :=
    (bit_gate D n G (D.pos r k)).symm.trans
      (Signal.equation M V X Y (i := D.pos r k) (D.pos_lt hr hk))
  have h₀ := leLt M (M.b9 D.endSlot) (succN M _)
  have hb := wire M.zero h₀
  rw [start D n G hr,operand D n G hr h₀] at hb
  have st (k : M.Num) (hk : M.lt k D.endSlot) :
      M.bit (signals D n G) (D.pos r (M.add k M.one)) ↔
      Raw.gate ((V).op (D.pos r (M.add k M.one))) (M.bit (signals D n G) (D.pos r k))
        (D.value n G (result D n G) r (M.add k M.one)) := by
    have hl := (M.b11 _ _).mp ((succ_le M).mpr hk)
    rw [wire _ hl,step D n G hr hl,operand D n G hr hl]
  unfold Circuit.gate
  split
  · rename_i h
    have he (k) (hk : M.lt k D.span) := (V).op_and (D.pos r k) ((tag_at D hr hk).mpr h)
    rw [he _ h₀,Raw.gate,and_iff_right h] at hb
    refine row_and M (signals D n G) (M.mul r D.span) true D.endSlot
      (D.value n G (result D n G) r) hb ?_
    intro k hk
    have hx := st k hk
    rw [he _ ((M.b11 _ _).mp ((succ_le M).mpr hk))] at hx
    exact hx
  rename_i h
  have he (k) (hk : M.lt k D.span) := (V).op_or (D.pos r k) (fun e => h ((tag_at D hr hk).mp e))
  rw [he _ h₀,Raw.gate,or_iff_right h] at hb
  have e : ¬result D n G r ↔ ∀ j, M.lt j D.span → ¬D.value n G (result D n G) r j := by
    refine row_and M (signals D n G) (M.mul r D.span) false D.endSlot
      (fun j => ¬D.value n G (result D n G) r j) (not_congr hb) ?_
    intro k hk
    have hx := st k hk
    rw [he _ ((M.b11 _ _).mp ((succ_le M).mpr hk)),Raw.gate] at hx
    exact (not_congr hx).trans not_or
  apply not_iff_not.mp
  simpa only [not_exists,not_and] using e

abbrev TraceArgs := [Sort2.num,.num,.str]
def pick : OpenFormula (.num :: TraceArgs) :=
  let i := LFPNumTerm.var (Γ := .num :: TraceArgs) .here
  let a := LFPNumTerm.var (Γ := .num :: TraceArgs) (.there .here)
  let l := LFPNumTerm.var (Γ := .num :: TraceArgs) (.there (.there .here))
  .bit (.svar (.there (.there (.there .here)))) (.add (.mul i a) l)
def trace := Mark.flags M pick
  (ScopedEnv.cons D.span (ScopedEnv.cons D.endSlot (Count.on M (signals D n G)))) D.rows

theorem entry_trace (hr : M.lt r D.rows) : M.bit (trace D n G) r ↔ result D n G r :=
  (Mark.bit ..).trans (and_iff_right hr)

theorem congr {f h : M.Num → Prop}
    (he : ∀ u, M.lt u r → (f u ↔ h u)) : D.gate n G f r ↔ D.gate n G h r := by
  have e (k : M.Num) : D.value n G f r k ↔ D.value n G h r k := by
    unfold Circuit.value
    split
    · exact he _ (by assumption)
    rfl
  unfold Circuit.gate
  split
  · exact forall_congr' fun k => imp_congr Iff.rfl (e k)
  exact exists_congr fun k => and_congr Iff.rfl (e k)

theorem evaluated : D.evaluates n G (trace D n G) := by
  intro r hr
  exact (entry_trace D n G hr).trans ((equation D n G hr).trans
    (congr D n G fun _ h => (entry_trace D n G (ltLe M h hr.1)).symm))

theorem unique {S T : M.Str} (hs : D.evaluates n G S) (ht : D.evaluates n G T) :
    ∀ i, M.lt i D.rows → (M.bit S i ↔ M.bit T i) := by
  apply (Ordered.prefix_iff M S T D.rows).mp
  apply upto M Ordered.matchPrefix (ScopedEnv.cons S (Count.on M T))
  · exact (Ordered.prefix_iff M S T _).mpr (fun _ h => (ltZero M _ h).elim)
  intro k hk hp
  have ih := (Ordered.prefix_iff M S T k).mp hp
  apply (Ordered.prefix_iff M S T _).mpr
  intro u hu
  by_cases he : u = k
  · subst u; exact (hs _ hk).trans ((congr D n G ih).trans (ht _ hk).symm)
  exact ih u ⟨(M.b11 _ _).mpr hu,he⟩

def accepts := ∃ T, D.evaluates n G T ∧ M.bit T D.last

theorem correct : (J).yes n G ↔ accepts D n G := by
  have hl := succN M D.last
  rw [output,← entry_trace D n G hl]
  exact ⟨fun h => ⟨_,evaluated D n G,h⟩,
    fun ⟨_,ht,h⟩ => (unique D n G ht (evaluated D n G) _ hl).mp h⟩

end Wide

end FeasibleLowerBounds.Internal.Oliveira
