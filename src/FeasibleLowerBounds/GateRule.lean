module
public import FeasibleLowerBounds.Raw

/-! The exact semantics of both raw gate operations and their two directed simulation rules. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Raw
open Link Observe Simulation
variable (M : VPVModel.{u}) (S T : M.Str) (w a b r P C : M.Num)
local notation "ρ" => data M S T w a b r P C

def seesRaw (d : Bool) (A : M.Str → Prop) :=
  sees M w A ((op d).table M ρ) ((op d).h M ρ)

theorem address {i j h m : M.Num} (hi : M.lt i h) (hj : M.lt j m) :
    M.lt (coord M m i j) (M.mul h m) := by
  have h := coord_lt M M.zero hi hj
  unfold coord at h
  rw [M.b3] at h
  exact h

theorem and_iff (A : M.Str → Prop) :
    seesRaw M S T w a b r P C true A ↔
    ∃ i, M.lt i a ∧ ∃ j, M.lt j b ∧ M.le (Count.total M (joint M S T w i j) w) r ∧
      A (joint M S T w i j) := by
  apply (product.exact_rows M ρ (fits M S T w a b r P C true) A).trans
  constructor
  · rintro ⟨e,he,h,ha⟩
    obtain ⟨hi,hj,_⟩ := Digit.split M a b e he
    exact ⟨_,hi,_,hj,h,ha⟩
  rintro ⟨i,hi,j,hj,h,ha⟩
  obtain ⟨hd,hm⟩ := Digit.decode M a b hi hj
  refine ⟨coord M b i j,address M hi hj,?_⟩
  rw [take_product,at_product,hd,hm]
  exact ⟨h,ha⟩

theorem or_iff (A : M.Str → Prop) (ha : M.le a C) (hb : M.le b C) :
    seesRaw M S T w a b r P C false A ↔ sees M w A S a ∨ sees M w A T b := by
  apply (merge.exact_rows M ρ (fits M S T w a b r P C false) A).trans
  have h0 := succN M M.zero
  rw [zeroAdd] at h0
  have h1 := succN M M.one
  constructor
  · rintro ⟨e,_,h,he⟩
    rcases (take_merge M S T w a b r P C e).mp h with ⟨h,hi⟩|⟨h,hi⟩
    · rw [at_left M S T w a b r P C e h] at he
      exact .inl ⟨_,hi,he⟩
    · rw [at_right M S T w a b r P C e h] at he
      exact .inr ⟨_,hi,he⟩
  rintro (⟨i,hi,h⟩|⟨i,hi,h⟩)
  · have hi' := ltLe M hi ha
    have hl := ltLe M h0 h1.1
    obtain ⟨hd,hm⟩ := Digit.decode M _ C hl hi'
    have hs : left M C (coord M C M.zero i) := hd
    have he : idx M C (coord M C M.zero i) = i := hm
    refine ⟨coord M C M.zero i,address M hl hi',?_⟩
    rw [take_merge,at_left M S T w a b r P C _ hs,he]
    exact ⟨.inl ⟨hs,hi⟩,h⟩
  · have hi' := ltLe M hi hb
    obtain ⟨hd,hm⟩ := Digit.decode M _ C h1 hi'
    have hs : ¬left M C (coord M C M.one i) := fun h => h0.2 (h.symm.trans hd)
    have he : idx M C (coord M C M.one i) = i := hm
    refine ⟨coord M C M.one i,address M h1 hi',?_⟩
    rw [take_merge,at_right M S T w a b r P C _ hs,he]
    exact ⟨.inr ⟨hs,hi⟩,h⟩


def gate : Bool → Prop → Prop → Prop
  | true => And
  | false => Or

def safe (K : M.Str) :=
  ∀ i, M.lt i a → ∀ j, M.lt j b → included M w K (joint M S T w i j) →
    M.le (Count.total M (joint M S T w i j) w) r

theorem positive (K : M.Str) (d : Bool) (ha : M.le a C) (hb : M.le b C)
    (hs : safe M S T w a b r K)
    (h : gate d (sees M w (included M w K) S a) (sees M w (included M w K) T b)) :
    seesRaw M S T w a b r P C d (included M w K) := by
  cases d
  · exact (or_iff M S T w a b r P C _ ha hb).mpr h
  obtain ⟨⟨i,hi,hx⟩,⟨j,hj,hy⟩⟩ := h
  have hu : included M w K (joint M S T w i j) :=
    fun v hv hh => ((Count.or_iff _ _ _ _ _).mp hh).2.elim (hx v hv) (hy v hv)
  exact (and_iff M S T w a b r P C _).mpr ⟨i,hi,j,hj,hs i hi j hj hu,hu⟩

theorem negative (G : M.Str) (d : Bool) (ha : M.le a C) (hb : M.le b C)
    (h : seesRaw M S T w a b r P C d (clique M w G)) :
    gate d (sees M w (clique M w G) S a) (sees M w (clique M w G) T b) := by
  cases d
  · exact (or_iff M S T w a b r P C _ ha hb).mp h
  obtain ⟨i,hi,j,hj,_,hc⟩ := (and_iff M S T w a b r P C _).mp h
  refine ⟨⟨i,hi,?_⟩,⟨j,hj,?_⟩⟩
  · intro u hu v hv hx hy
    exact hc u hu v hv ((Count.or_iff _ _ _ _ _).mpr ⟨hu,.inl hx⟩)
      ((Count.or_iff _ _ _ _ _).mpr ⟨hv,.inl hy⟩)
  · intro u hu v hv hx hy
    exact hc u hu v hv ((Count.or_iff _ _ _ _ _).mpr ⟨hu,.inr hx⟩)
      ((Count.or_iff _ _ _ _ _).mpr ⟨hv,.inr hy⟩)

end Raw

end Internal
end FeasibleLowerBounds
