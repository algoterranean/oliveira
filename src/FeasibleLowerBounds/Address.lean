module
public import FeasibleLowerBounds.Weighted

/-! Injectivity of internal row addresses, including nonstandard indices. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


variable (M : VPVModel.{u})

theorem addStrictL (a : M.Num) {b c : M.Num} (h : M.lt b c) :
    M.lt (M.add a b) (M.add a c) := by
  have he := addMono M (reflN M a) ((succ_le M).mpr h)
  rwa [M.b4,succ_le] at he

theorem addCancelL {a b c : M.Num} (h : M.add a b = M.add a c) : b = c := by
  by_contra hn
  rcases M.b10 b c with he|he
  · exact (addStrictL M a ⟨he,hn⟩).2 h
  · exact (addStrictL M a ⟨he,Ne.symm hn⟩).2 h.symm

theorem succMul (a b : M.Num) : M.mul (M.add a M.one) b = M.add (M.mul a b) b := by
  let x := LFPNumTerm.var (Γ := [.num,.num]) .here
  let y := LFPNumTerm.var (Γ := [.num,.num]) (.there .here)
  let φ := OpenFormula.eqNum (.mul (.add y .one) x) (.add (.mul y x) x)
  refine M.open_ind φ (num1 M a) ?_ ?_ b
  · change M.mul (M.add a M.one) M.zero = M.add (M.mul a M.zero) M.zero
    rw [M.b5,M.b5,M.b3]
  · intro i ih
    change M.mul (M.add a M.one) i = M.add (M.mul a i) i at ih
    change M.mul (M.add a M.one) (M.add i M.one) =
      M.add (M.mul a (M.add i M.one)) (M.add i M.one)
    rw [M.b6,ih,M.b6,M.b4,M.b4,swapAdd M (M.mul a i)]

theorem mulMonoR {a b : M.Num} (h : M.le a b) (c : M.Num) :
    M.le (M.mul a c) (M.mul b c) := by
  let x := LFPNumTerm.var (Γ := [.num,.num,.num]) (.there .here)
  let y := LFPNumTerm.var (Γ := [.num,.num,.num]) (.there (.there .here))
  let z := LFPNumTerm.var (Γ := [.num,.num,.num]) .here
  let φ := OpenFormula.leNum (.mul x z) (.mul y z)
  refine M.open_ind φ (num2 M a b) ?_ ?_ c
  · change M.le (M.mul a M.zero) _
    rw [M.b5]; exact M.b9 _
  · intro i ih
    change M.le (M.mul a (M.add i M.one)) (M.mul b (M.add i M.one))
    rw [M.b6,M.b6]
    exact addMono M ih h

theorem mulMonoL (a : M.Num) {b c : M.Num} (h : M.le b c) :
    M.le (M.mul a b) (M.mul a c) := by
  let x := LFPNumTerm.var (Γ := [.num,.num,.num]) (.there .here)
  let y := LFPNumTerm.var (Γ := [.num,.num,.num]) (.there (.there .here))
  let z := LFPNumTerm.var (Γ := [.num,.num,.num]) .here
  let φ := OpenFormula.imp (.leNum y z) (.leNum (.mul x y) (.mul x z))
  refine M.open_ind φ (num2 M a b) ?_ ?_ c h
  · intro hb
    change M.le (M.mul a b) (M.mul a M.zero)
    rw [M.b7 b M.zero hb (M.b9 _)]
    exact reflN _ _
  · intro i ih hb
    change M.le (M.mul a b) (M.mul a (M.add i M.one))
    by_cases he : b = M.add i M.one
    · rw [he]; exact reflN _ _
    rw [M.b6]
    exact M.le_trans (ih ((M.b11 _ _).mpr ⟨hb,he⟩)) (M.b8 _ _)

theorem coord_lt {i k j w : M.Num} (l : M.Num) (hi : M.lt i k) (hj : M.lt j w) :
    M.lt (Link.coord M w i j) (Link.coord M w k l) := by
  have h := mulMonoR M ((succ_le M).mpr hi) w
  rw [succMul] at h
  exact ltLe M (addStrictL M _ hj) (M.le_trans h (M.b8 _ _))

theorem coord_inj {i k j l w : M.Num} (hj : M.lt j w) (hl : M.lt l w)
    (he : Link.coord M w i j = Link.coord M w k l) : i = k ∧ j = l := by
  have h : i = k := by
    by_contra hn
    rcases M.b10 i k with h|h
    · exact (coord_lt M l ⟨h,hn⟩ hj).2 he
    · exact (coord_lt M j ⟨h,Ne.symm hn⟩ hl).2 he.symm
  subst k
  exact ⟨rfl,addCancelL M he⟩

end Internal
end FeasibleLowerBounds
