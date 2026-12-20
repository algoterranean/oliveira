module
public import FeasibleLowerBounds.Layers

/-! Internal prefix ranks index the retained rows without gaps or collisions. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Count
variable (M : VPVModel.{u})

theorem rise (X : M.Str) (i : M.Num) :
    M.le (total M X i) (total M X (M.add i M.one)) := by
  by_cases h : M.bit X i
  · rw [hit M h]; exact M.b8 _ _
  · rw [miss M h]; exact reflN _ _

theorem prefix_le (X : M.Str) {i j : M.Num} (h : M.le i j) :
    M.le (total M X i) (total M X j) := by
  let y := LFPNumTerm.var (Γ := [.num,.num,.str]) .here
  let x := LFPNumTerm.var (Γ := [.num,.num,.str]) (.there .here)
  let s := LFPStrTerm.svar (Γ := [.num,.num,.str]) (.there (.there .here))
  let φ := OpenFormula.imp (.leNum x y) (.leNum (term s x) (term s y))
  refine M.open_ind φ (ScopedEnv.cons i (on M X)) ?_ ?_ j h
  · intro hi
    change M.le (total M X i) (total M X M.zero)
    rw [M.b7 i M.zero hi (M.b9 _)]
    exact reflN _ _
  · intro k ih hk
    by_cases he : i = M.add k M.one
    · change M.le (total M X i) (total M X (M.add k M.one))
      rw [he]
      exact reflN _ _
    exact M.le_trans (ih ((M.b11 _ _).mpr ⟨hk,he⟩)) (rise M X k)

theorem index_lt {X : M.Str} {i n : M.Num} (hi : M.lt i n) (hx : M.bit X i) :
    M.lt (total M X i) (total M X n) := by
  have h := prefix_le M X ((succ_le M).mpr hi)
  rwa [hit M hx,succ_le] at h

theorem index_inj {X : M.Str} {i j : M.Num} (hi : M.bit X i) (hj : M.bit X j)
    (he : total M X i = total M X j) : i = j := by
  by_contra hn
  rcases M.b10 i j with h|h
  · exact (index_lt M ⟨h,hn⟩ hi).2 he
  · exact (index_lt M ⟨h,Ne.symm hn⟩ hj).2 he.symm

theorem index_surj {X : M.Str} {n k : M.Num} (hk : M.lt k (total M X n)) :
    ∃ i, M.lt i n ∧ M.bit X i ∧ total M X i = k := by
  by_contra! hn
  let φ : OpenFormula [.num,.num,.str] :=
    .leNum (term (.svar (.there (.there .here))) (.var .here)) (.var (.there .here))
  apply hk.2
  refine M.b7 _ _ hk.1 (upto M φ (ScopedEnv.cons k (on M X)) n ?_ ?_)
  · change M.le (total M X M.zero) k
    rw [zero]; exact M.b9 _
  · intro i hi ih
    change M.le (total M X (M.add i M.one)) k
    by_cases h : M.bit X i
    · rw [hit M h]
      exact (succ_le M).mpr ⟨ih,hn i hi h⟩
    · rw [miss M h]; exact ih

theorem disjoint {X Y : M.Str} (n : M.Num)
    (h : ∀ i, M.lt i n → M.bit X i → ¬M.bit Y i) :
    M.le (M.add (total M X n) (total M Y n)) n := by
  let i := LFPNumTerm.var (Γ := [.num,.str,.str]) .here
  let φ := OpenFormula.leNum (.add (term (.svar (.there .here)) i)
    (term (.svar (.there (.there .here))) i)) i
  refine upto M φ (ScopedEnv.cons X (on M Y)) n ?_ ?_
  · change M.le (M.add (total M X M.zero) (total M Y M.zero)) M.zero
    rw [zero,zero,M.b3]; exact reflN _ _
  · intro j hj ih
    change M.le (M.add (total M X (M.add j M.one)) (total M Y (M.add j M.one)))
      (M.add j M.one)
    by_cases hx : M.bit X j
    · rw [hit M hx,miss M (h _ hj hx),succAdd]
      exact addOneMono M ih
    rw [miss M hx]
    by_cases hy : M.bit Y j
    · rw [hit M hy,M.b4]; exact addOneMono M ih
    rw [miss M hy]
    exact M.le_trans ih (M.b8 _ _)

end Count

end Internal
end FeasibleLowerBounds
