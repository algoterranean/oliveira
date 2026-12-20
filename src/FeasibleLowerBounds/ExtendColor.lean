module
public import FeasibleLowerBounds.Pattern

/-! A request for each color word suffices for every final configuration of the core, including cores that intersect the reserved set. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Pattern
open Count

variable (M : VPVModel.{u}) (w r : M.Num) (q : ℕ) (Y U : M.Str)

def realizes (e : M.Num) (X : M.Str) :=
  ∀ i, M.lt i w → M.bit X i → Palette.color M r Y i = digit M r q e (total M X i)

def unused := remaining M r (Palette.used M w r Y U)

theorem available {X : M.Str} (h : M.le (M.add (total M U w) (total M X w)) r) :
    M.le (total M X w) (total M (unused M w r Y U) r) := by
  have hu := Palette.upper M w r Y U
  apply cancelLeL M (a := total M (Palette.used M w r Y U) r)
  rw [unused,complement]
  exact M.le_trans (addMono M hu (reflN _ _)) h

theorem good_word (he : r = Small.num M q) (hr : M.lt M.zero r) :
    ∃ e, M.lt e (Descent.pow M r q) ∧ ∀ j, M.lt j (total M (unused M w r Y U) r) →
      digit M r q e j = select M (unused M w r Y U) r j := by
  classical
  let D := unused M w r Y U
  let f := fun j => if M.lt j (total M D r) then select M D r j else M.zero
  obtain ⟨e,hh,h⟩ := encode M r q f (by
    intro i _
    unfold f
    split
    · next hi => exact (select_at M hi).1
    · exact hr)
  refine ⟨e,hh,fun j hj => ?_⟩
  have hlt := ltLe M hj (Count.bounded M D r)
  rw [h j (he ▸ hlt)]
  exact ite_eq_left hj

theorem reserve_realizes {S X : M.Str} {e : M.Num} (h : realizes M w r q Y e X)
    (hf : ∀ i, M.bit X i → ¬M.bit S i) :
    realizes M w r q (Palette.reserve M w r S Y) e X := by
  intro i hi hx
  rw [Palette.free M w r S Y hi (hf i hx)]
  exact h i hi hx

theorem extend {e : M.Num} {Z : M.Str}
    (h : M.le (M.add (total M U w) (total M (diff M w Z U) w)) r)
    (hr : Palette.rainbow M w r Y U)
    (he : ∀ j, M.lt j (total M (unused M w r Y U) r) →
      digit M r q e j = select M (unused M w r Y U) r j)
    (hv : realizes M w r q Y e (diff M w Z U)) : Palette.rainbow M w r Y Z := by
  let V := diff M w Z U
  let D := unused M w r Y U
  let c := Palette.color M r Y
  have hit (i : M.Num) (hi : M.lt i w) (hx : M.bit Z i) (hu : ¬ M.bit U i) :
      M.bit V i ∧ M.bit D (c i) ∧ total M D (c i) = total M V i := by
    have hb := (diff_iff M w Z U i).mpr ⟨hi,hx,hu⟩
    have hl := ltLe M (index_lt M hi hb) (available M w r Y U h)
    have hcolor := (hv i hi hb).trans (he _ hl)
    refine ⟨hb,?_⟩
    unfold c
    rw [hcolor]
    exact (select_at M hl).2
  have no (i : M.Num) (hi : M.lt i w) (hx : M.bit U i) : ¬M.bit D (c i) := by
    intro hb
    obtain ⟨hl,hn⟩ := (remaining_iff M r (Palette.used M w r Y U) _).mp hb
    exact hn ((Palette.used_iff M w r Y U _).mpr ⟨hl,i,hi,hx,rfl⟩)
  intro i hi hx j hj hy hij
  change c i = c j at hij
  by_cases ha : M.bit U i
  · by_cases hb : M.bit U j
    · exact hr i hi ha j hj hb hij
    exact (no i hi ha (hij.symm ▸ (hit j hj hy hb).2.1)).elim
  obtain ⟨hia,h₁,h₂⟩ := hit i hi hx ha
  by_cases hb : M.bit U j
  · exact (no j hj hb (hij ▸ h₁)).elim
  obtain ⟨hjb,_,h₃⟩ := hit j hj hy hb
  exact index_inj M hia hjb (h₂.symm.trans ((congrArg (total M D) hij).trans h₃))

end Pattern

namespace Clean
open Pattern Palette Link
def cliqueOn (M : VPVModel.{u}) (w r : M.Num) (S Y : M.Str) :=
  Simulation.clique M w (graph M w r (reserve M w r S Y))
variable (M : VPVModel.{u}) (w N r p : M.Num) (q : ℕ) (T U D S Y : M.Str)

/-- All padded words have a witness, with the precoloring still to be applied. -/
def covers :=
  ∀ e, M.lt e (Descent.pow M r q) → ∃ j, M.lt j p ∧
    realizes M w r q Y e (petal M w N T U D S j)

theorem extend {t : M.Num} (he : r = Small.num M q) (hr : M.lt M.zero r)
    (hs : M.le (Count.total M S w) r) (ht : M.le t r)
    (hg : Selection.good M T U w N t (M.add p r) D)
    (hc : covers M w N r p q T U D S Y)
    (hu : cliqueOn M w r S Y U) :
    ∃ i, M.lt i N ∧ M.bit D i ∧ cliqueOn M w r S Y (row M T w i) := by
  let Z := reserve M w r S Y
  obtain ⟨e,hl,hword⟩ := good_word M w r q Z U he hr
  obtain ⟨j,hj,hv⟩ := hc e hl
  obtain ⟨hi,hd,_⟩ := valid M w N T U D S hs hg hj
  have hsize := width M w N T U D S hs hg hj
  refine ⟨_,hi,hd,(clique_iff M w r Z _).mpr ?_⟩
  apply Pattern.extend M w r q Z U (e := e) (show M.le (M.add (Count.total M U w) (Count.total M (petal M w N T U D S j) w)) r by rw [hsize]; exact ht)
    ((clique_iff M w r Z _).mp hu) hword
  exact reserve_realizes M w r q Y hv (fun _ hx => free M w N T U D S hs hg hj hx)

end Clean

end Internal
end FeasibleLowerBounds
