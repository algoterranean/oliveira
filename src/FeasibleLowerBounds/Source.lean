module
public import FeasibleLowerBounds.Compare

/-! Source registers for constants and edge variables. The mask selects zero or one family rows. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Source
open Bank Reduce Link Observe Simulation

variable (M : VPVModel.{u}) (w C r P : M.Num) (q : ℕ)

def legal (S : M.Str) := Count.total M S w = M.zero ∨ Count.total M S w = M.add M.one M.one

theorem zero_of_lt_one {i : M.Num} (h : M.lt i M.one) : i = M.zero := by
  rw [← zeroAdd M M.one] at h
  exact M.b7 _ _ ((M.b11 _ _).mpr h) (M.b9 _)

theorem not_singleton {S : M.Str} (hs : legal M w S) : Count.total M S w ≠ M.one := by
  rcases hs with h|h
  · rw [h]; exact (Signal.zero_lt M).2
  rw [h]; exact Ne.symm (succN M M.one).2

theorem row_zero {S : M.Str} (hl : M.le (M.len S) w) : row M S w M.zero = S := by
  apply Compact.row_ext M w (Compact.row_short _ _ _ _) hl
  intro v hv
  rw [entry,coord,zeroMul,zeroAdd,and_iff_right hv]

theorem regular {S : M.Str} {m : M.Num} (hr : M.le (M.add M.one M.one) r)
    (hl : M.le (M.len S) w) (hm : M.le m M.one)
    (hs : m = M.one → legal M w S) : Family.regular M S w m r := by
  constructor
  · intro i hi j hj _
    exact (zero_of_lt_one M (ltLe M hi hm)).trans (zero_of_lt_one M (ltLe M hj hm)).symm
  intro i hi
  obtain rfl := zero_of_lt_one M (ltLe M hi hm)
  have h := hs (M.b7 _ _ hm (one_le M (Ne.symm hi.2)))
  rw [width,row_zero M w hl]
  refine ⟨?_,not_singleton M w h⟩
  rcases h with h|h
  · rw [h]; exact M.b9 _
  rw [h]; exact hr

theorem links {S : M.Str} {m : M.Num} (ha : M.le M.one (M.mul r P)) (hm : M.le m M.one) :
    Layers.links M S w m r P q := by
  intro j d _ K _ _
  have hp : M.le M.one (Descent.pow M (M.mul r P) d) :=
    Small.pow_mono M ha (Nat.zero_le d)
  exact M.le_trans (Link.bound _ _ _ _ _ _) (M.le_trans hm hp)

def reg (m : M.Num) (S : M.Str) := Register.put M (M.mul C w) m S

theorem storage {S : M.Str} (hc : M.le M.one C) (hl : M.le (M.len S) w) :
    M.le (M.len S) (M.mul C w) := by
  have he := mulMonoR M hc w
  rw [mulComm M M.one,mulOne] at he
  exact M.le_trans hl he

theorem saved (hp : Params M C r P q) {S : M.Str} {m : M.Num}
    (hl : M.le (M.len S) w) (hm : M.le m M.one)
    (hs : m = M.one → legal M w S) : Saved M w C r P q (reg M w C m S) := by
  have ha := M.le_trans hm hp.enough.1
  refine ⟨Register.size M _ _ _ _ ha,?_⟩
  simp only [good,h,rows,reg,Register.read_put M _ _ _ _ ha,
    Register.get_put M _ _ _ (storage M w C hp.enough.1 hl)]
  exact ⟨regular M w r hp.rank_min hl hm hs,links M w r P q hp.positive hm⟩

theorem view_iff {m : M.Num} {S : M.Str} (hc : M.le M.one C) (hl : M.le (M.len S) w)
    (hm : M.le m M.one) (A : M.Str → Prop) :
    view M w C A (reg M w C m S) ↔ m = M.one ∧ A S := by
  have ha := M.le_trans hm hc
  simp only [view,h,rows,reg,Register.read_put M _ _ _ _ ha,
    Register.get_put M _ _ _ (storage M w C hc hl)]
  constructor
  · rintro ⟨i,hi,hv⟩
    obtain rfl := zero_of_lt_one M (ltLe M hi hm)
    rw [row_zero M w hl] at hv
    exact ⟨M.b7 _ _ hm (one_le M (Ne.symm hi.2)),hv⟩
  rintro ⟨rfl,hh⟩
  exact ⟨_,Signal.zero_lt M,by rw [row_zero M w hl]; exact hh⟩

end Source

end Internal
end FeasibleLowerBounds
