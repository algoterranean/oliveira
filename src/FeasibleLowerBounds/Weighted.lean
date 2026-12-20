module
public import FeasibleLowerBounds.Rectangle

/-! Counting marked rows and columns without assuming a permutation or a compacted table. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Partial
variable (M : VPVModel.{u}) (f : LFPNumTerm (.num :: Γ)) (ρ : Context M Γ)
  (b : M.Num) (X : M.Str) (n : M.Num)

theorem selectedUpper (A : M.Num) (h : ∀ i, M.le (val M f ρ i) b)
    (on : ∀ i, M.lt i n → M.bit X i → M.le (val M f ρ i) A)
    (off : ∀ i, M.lt i n → ¬M.bit X i → val M f ρ i = M.zero) :
    M.le (sum M f ρ b n) (M.mul A (Count.total M X n)) := by
  let σ : Sub Γ (.num :: .num :: .num :: .str :: Γ) :=
    Sub.lift (fun v => .there (.there (.there (.there v))))
  let φ : OpenFormula (.num :: .num :: .num :: .str :: Γ) :=
    .leNum (term f (.var (.there .here)) (.var .here) σ.tuple)
      (.mul (.var (.there (.there .here)))
        (Count.term (.svar (.there (.there (.there .here)))) (.var .here)))
  let η : Context M (.num :: .num :: .str :: Γ) :=
    ScopedEnv.cons b (ScopedEnv.cons A (ScopedEnv.cons X ρ))
  have he (i : M.Num) : φ.Realize M.toLFPInterp (ScopedEnv.cons i η) ↔
      M.le (sum M f ρ b i) (M.mul A (Count.total M X i)) := by
    have hm : σ.Matches M.toLFPInterp (ScopedEnv.cons i η) ρ :=
      ⟨fun _ => rfl,fun _ => rfl⟩
    simp only [φ,OpenFormula.Realize,term_spec,hm.tuple]
    rfl
  apply (he n).mp
  apply upto M φ η
  · rw [he,zero]
    exact M.b9 _
  · intro i hi ih
    rw [he] at ih
    rw [he,succ M f ρ b i h]
    by_cases hx : M.bit X i
    · rw [Count.hit M hx,M.b6]
      exact addMono M ih (on i hi hx)
    · rw [Count.miss M hx,off i hi hx,M.b3]
      exact ih

theorem selectedLower (h : ∀ i, M.le (val M f ρ i) b)
    (on : ∀ i, M.lt i n → M.bit X i → val M f ρ i ≠ M.zero) :
    M.le (Count.total M X n) (sum M f ρ b n) := by
  let σ : Sub Γ (.num :: .num :: .str :: Γ) :=
    Sub.lift (fun v => .there (.there (.there v)))
  let φ : OpenFormula (.num :: .num :: .str :: Γ) :=
    .leNum (Count.term (.svar (.there (.there .here))) (.var .here))
      (term f (.var (.there .here)) (.var .here) σ.tuple)
  let η : Context M (.num :: .str :: Γ) := ScopedEnv.cons b (ScopedEnv.cons X ρ)
  have he (i : M.Num) : φ.Realize M.toLFPInterp (ScopedEnv.cons i η) ↔
      M.le (Count.total M X i) (sum M f ρ b i) := by
    have hm : σ.Matches M.toLFPInterp (ScopedEnv.cons i η) ρ :=
      ⟨fun _ => rfl,fun _ => rfl⟩
    simp only [φ,OpenFormula.Realize,term_spec,hm.tuple]
    rfl
  apply (he n).mp
  apply upto M φ η
  · rw [he,Count.zero]
    exact M.b9 _
  · intro i hi ih
    rw [he] at ih
    rw [he,succ M f ρ b i h]
    by_cases hx : M.bit X i
    · rw [Count.hit M hx]
      exact addMono M ih (one_le M (on i hi hx))
    · rw [Count.miss M hx]
      exact M.le_trans ih (M.b8 _ _)

end Partial

namespace Count
variable (M : VPVModel.{u})

theorem mono {X Y : M.Str} {n : M.Num} (h : ∀ i, M.lt i n → M.bit X i → M.bit Y i) :
    M.le (total M X n) (total M Y n) := by
  let φ : OpenFormula [.num,.str,.str] :=
    .leNum (term (.svar (.there .here)) (.var .here))
      (term (.svar (.there (.there .here))) (.var .here))
  refine upto M φ (ScopedEnv.cons X (on M Y)) n ?_ ?_
  · change M.le (total M X M.zero) _
    rw [zero]; exact M.b9 _
  · intro i hi ih
    change M.le (total M X i) (total M Y i) at ih
    change M.le (total M X (M.add i M.one)) (total M Y (M.add i M.one))
    by_cases hx : M.bit X i
    · rw [hit M hx,hit M (h i hi hx)]
      exact addOneMono M ih
    rw [miss M hx]
    by_cases hy : M.bit Y i
    · rw [hit M hy]
      exact M.le_trans ih (M.b8 _ _)
    rw [miss M hy]
    exact ih

end Count

end Internal
end FeasibleLowerBounds
