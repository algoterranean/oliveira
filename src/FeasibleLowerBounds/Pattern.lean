module
public import FeasibleLowerBounds.Clean

/-! Use the transversal decoder a second time to enumerate color words. Every coloring of a fixed number of slots has an internal index. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Pattern
open Small Descent Link Catalogue
variable (M : VPVModel.{u}) (r : M.Num)
def digit (q : ℕ) (e i : M.Num) := Palette.color M r (Catalogue.set M r q e) i

theorem prior {q : ℕ} {e i : M.Num} (he : M.lt e (pow M r (q+1))) (hi : M.lt i (num M q)) :
    digit M r (q+1) e i = digit M r q (tail M r q e) i := by
  have hr : row M (Catalogue.set M r (q+1) e) r i =
      row M (Catalogue.set M r q (tail M r q e)) r i := by
    apply Compact.row_ext M r (Compact.row_short _ _ _ _) (Compact.row_short _ _ _ _)
    intro c hc
    have hb : M.lt (coord M r i c) (span M r q) := Raw.address M hi hc
    have hx := ltLe M hb (Catalogue.split M r he).2.1
    have hw := ltLe M hx (Catalogue.split M r he).2.2.1
    rw [entry,entry,Catalogue.bits,and_iff_right hw,or_iff_left hx.2]
  unfold digit Palette.color
  rw [hr]

theorem newest {q : ℕ} {e : M.Num} (he : M.lt e (pow M r (q+1))) :
    digit M r (q+1) e (num M q) = Digit.rem M (pow M r q) r e := by
  obtain ⟨_,hd,_⟩ := Digit.split M (pow M r q) r e he
  apply Palette.exact_color M r _ hd
  intro c hc
  have hu : M.lt (coord M r (num M q) c) (span M r (q+1)) := Raw.address M (succN M _) hc
  have hn : ¬ M.bit (Catalogue.set M r q (tail M r q e)) (coord M r (num M q) c) := by
    intro hb
    have hl := ltLe M (M.l1 _ _ hb) (Catalogue.short M r q _)
    exact (ltLe M hl (M.b8 _ _)).2 rfl
  rw [entry,and_iff_right hc,Catalogue.bits,and_iff_right hu,or_iff_right hn]
  exact ⟨fun h => (coord_inj M hc hd h).2,fun h => by rw [h]; rfl⟩

theorem bounded (q : ℕ) {e i : M.Num} (he : M.lt e (pow M r q)) (hi : M.lt i (num M q)) :
    M.lt (digit M r q e i) r := by
  induction q generalizing e with
  | zero => exact (ltZero M _ hi).elim
  | succ q ih =>
    by_cases h : i = num M q
    · rw [h,newest M r he]
      exact (Digit.split M (pow M r q) r e he).2.1
    have hl : M.lt i (num M q) := ⟨(M.b11 _ _).mpr hi,h⟩
    rw [prior M r he hl]
    exact ih (Catalogue.split M r he).1 hl

theorem encode (q : ℕ) (f : M.Num → M.Num)
    (h : ∀ i, M.lt i (num M q) → M.lt (f i) r) :
    ∃ e, M.lt e (pow M r q) ∧ ∀ i, M.lt i (num M q) → digit M r q e i = f i := by
  induction q with
  | zero => exact ⟨_,Signal.zero_lt M,fun i hi => (ltZero _ _ hi).elim⟩
  | succ q ih =>
    have hq : M.lt (num M q) (num M (q+1)) := succN M _
    obtain ⟨e,he,hw⟩ := ih fun i hi => h _ (ltLe M hi hq.1)
    have hl := h _ hq
    let x := coord M r e (f (num M q))
    have hx : M.lt x (pow M r (q+1)) := Raw.address M he hl
    obtain ⟨hd,hm⟩ := Digit.decode M _ _ he hl
    refine ⟨x,hx,fun i hi => ?_⟩
    by_cases ht : i = num M q
    · rw [ht,newest M r hx]
      exact hm
    have hi' : M.lt i (num M q) := ⟨(M.b11 _ _).mpr hi,ht⟩
    have ha : tail M r q x = e := hd
    rw [prior M r hx hi',ha,hw i hi']

end Pattern

end Internal
end FeasibleLowerBounds
