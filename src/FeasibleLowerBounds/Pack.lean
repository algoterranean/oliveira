module
public import FeasibleLowerBounds.Distinct

/-! Pack the selected occurrences by their internal ranks. The output contains every eligible value exactly once. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Candidates
open Link

def prior : Sub Γ (.num :: Matrix.Cell Γ) := Sub.lift (fun i => .there (.there (.there i)))

variable (c : Candidates Γ)

def slot : Sigma0BFormula (Matrix.Cell Γ) :=
  let i := LFPNumTerm.var (Γ := .num :: Matrix.Cell Γ) .here
  let v := LFPNumTerm.var (Γ := .num :: Matrix.Cell Γ) (.there .here)
  let j := LFPNumTerm.var (Γ := .num :: Matrix.Cell Γ) (.there (.there .here))
  let S := prior.strT c.marks
  let V := (prior.pushN i).strT c.value
  let sh : Sub Γ (Matrix.Cell Γ) := Sub.lift (fun x => .there (.there x))
  .bEx (sh.natT c.cap) (.and (.bit S i) (.and (.eqNum (Count.term S i) j) (.bit V v)))

def packed := Matrix.term c.slot c.width c.height
variable (M : VPVModel.{u}) (ρ : Context M Γ)

def table := c.packed.eval M.toLFPInterp ρ

theorem length : M.le (M.len (c.table M ρ)) (M.mul (c.h M ρ) (c.w M ρ)) := by
  rw [table,packed,Matrix.term_spec]
  exact Matrix.length _ _ _ _ _

theorem slot_iff (j v : M.Num) :
    c.slot.Realize M.toLFPInterp (ScopedEnv.cons v (ScopedEnv.cons j ρ)) ↔
      ∃ i, M.lt i (c.n M ρ) ∧ M.bit (c.selected M ρ) i ∧
        Count.total M (c.selected M ρ) i = j ∧ M.bit (c.atPos M ρ i) v := by
  let η : Context M (Matrix.Cell Γ) := ScopedEnv.cons v (ScopedEnv.cons j ρ)
  have h : (Sub.lift (fun x => .there (.there x)) : Sub Γ (Matrix.Cell Γ)).Matches
      M.toLFPInterp η ρ := ⟨fun _ => rfl,fun _ => rfl⟩
  change c.slot.Realize M.toLFPInterp η ↔ _
  simp only [slot,Sigma0BFormula.Realize,h.evalN,Count.term_spec]
  apply exists_congr
  intro i
  have hv : prior.Matches M.toLFPInterp (ScopedEnv.cons i η) ρ := ⟨fun _ => rfl,fun _ => rfl⟩
  have hs := hv.pushN (.var .here)
  rw [hv.evalS,hs.evalS]
  rfl

theorem entry_iff {j v : M.Num} (hj : M.lt j (c.h M ρ)) (hv : M.lt v (c.w M ρ)) :
    M.bit (c.table M ρ) (coord M (c.w M ρ) j v) ↔
      ∃ i, M.lt i (c.n M ρ) ∧ M.bit (c.selected M ρ) i ∧
        Count.total M (c.selected M ρ) i = j ∧ M.bit (c.atPos M ρ i) v := by
  rw [table,packed,Matrix.term_spec]
  exact (Matrix.at_cell _ _ _ _ _ hj hv).trans (c.slot_iff _ _ _ _)


def fits := ∀ i, M.lt i (c.n M ρ) → c.ok M ρ i → M.le (M.len (c.atPos M ρ i)) (c.w M ρ)
variable (hc : c.fits M ρ)
include hc

theorem row_rank {i : M.Num} (hi : M.bit (c.selected M ρ) i) :
    row M (c.table M ρ) (c.w M ρ) (Count.total M (c.selected M ρ) i) = c.atPos M ρ i := by
  obtain ⟨hl,ho,_⟩ := (c.bit M ρ i).mp hi
  have hj : M.lt (Count.total M (c.selected M ρ) i) (c.h M ρ) := Count.index_lt M hl hi
  apply Compact.row_ext _ _ (Compact.row_short _ _ _ _) (hc i hl ho)
  intro v hv
  rw [entry,and_iff_right hv,c.entry_iff M ρ hj hv]
  refine ⟨?_,fun h => ⟨i,hl,hi,rfl,h⟩⟩
  rintro ⟨j,_,hb,he,h⟩
  obtain rfl := Count.index_inj M hb hi he
  exact h

theorem source {j : M.Num} (hj : M.lt j (c.h M ρ)) :
    ∃ i, M.bit (c.selected M ρ) i ∧ Count.total M (c.selected M ρ) i = j ∧
      row M (c.table M ρ) (c.w M ρ) j = c.atPos M ρ i := by
  obtain ⟨i,_,hi,rfl⟩ := Count.index_surj M (X := c.selected M ρ) (n := c.n M ρ) hj
  exact ⟨i,hi,rfl,c.row_rank M ρ hc hi⟩

theorem exact_rows (A : M.Str → Prop) :
    Observe.sees M (c.w M ρ) A (c.table M ρ) (c.h M ρ) ↔
      ∃ i, M.lt i (c.n M ρ) ∧ c.ok M ρ i ∧ A (c.atPos M ρ i) := by
  constructor
  · rintro ⟨j,hj,ha⟩
    obtain ⟨i,hi,_,he⟩ := c.source M ρ hc hj
    obtain ⟨hl,hx,_⟩ := (c.bit M ρ i).mp hi
    exact ⟨i,hl,hx,he ▸ ha⟩
  rintro ⟨i,hi,hx,ha⟩
  obtain ⟨j,hj,he⟩ := c.representative M ρ hi hx
  refine ⟨Count.total M (c.selected M ρ) j,Count.index_lt M ((c.bit M ρ j).mp hj).1 hj,?_⟩
  rw [c.row_rank M ρ hc hj,he]
  exact ha

theorem regular (r : M.Num) (hs : ∀ i, M.lt i (c.n M ρ) → c.ok M ρ i →
    M.le (Count.total M (c.atPos M ρ i) (c.w M ρ)) r ∧
    Count.total M (c.atPos M ρ i) (c.w M ρ) ≠ M.one) :
    Family.regular M (c.table M ρ) (c.w M ρ) (c.h M ρ) r := by
  constructor
  · intro a ha b hb eq
    obtain ⟨i,hi,ei,ri⟩ := c.source M ρ hc ha
    obtain ⟨j,hj,ej,rj⟩ := c.source M ρ hc hb
    have he : c.atPos M ρ i = c.atPos M ρ j := by
      rw [← ri,← rj]
      apply Compact.row_ext M _ (Compact.row_short _ _ _ _) (Compact.row_short _ _ _ _)
      intro v hv
      rw [entry,entry,eq v hv]
    obtain rfl := c.unique M ρ hi hj he
    exact ei.symm.trans ej
  intro a ha
  obtain ⟨i,hi,_,ri⟩ := c.source M ρ hc ha
  obtain ⟨hi',hx,_⟩ := (c.bit M ρ i).mp hi
  unfold Link.width
  rw [ri]
  exact hs i hi' hx

end Candidates

end Internal
end FeasibleLowerBounds
