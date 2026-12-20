module
public import FeasibleLowerBounds.Partners

/-! Counting a row-major matrix as one bit string and decomposing arbitrary addresses. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Rectangle
open Link
variable (M : VPVModel.{u}) (T : M.Str) (w : M.Num)

theorem rowBit (i j : M.Num) :
    M.bit (line M false T w w i) j ↔ M.lt j w ∧ M.bit T (coord M w i j) :=
  M.compStr_bit _ _ _ _

theorem block (i : M.Num) :
    Count.total M T (M.add (M.mul i w) w) =
      M.add (Count.total M T (M.mul i w)) (Count.total M (line M false T w w i) w) := by
  let Γ := [Sort2.num,.num,.str,.str]
  let j := LFPNumTerm.var (Γ := Γ) .here
  let k := LFPNumTerm.var (Γ := Γ) (.there .here)
  let X := LFPStrTerm.svar (Γ := Γ) (.there (.there .here))
  let Y := LFPStrTerm.svar (Γ := Γ) (.there (.there (.there .here)))
  let φ := OpenFormula.eqNum (Count.term X (.add k j))
    (.add (Count.term X k) (Count.term Y j))
  let U := line M false T w w i
  let ρ : Context M [.num,.str,.str] :=
    ScopedEnv.cons (M.mul i w) (ScopedEnv.cons T (Count.on M U))
  have he (a : M.Num) : φ.Realize M.toLFPInterp (ScopedEnv.cons a ρ) ↔
      Count.total M T (M.add (M.mul i w) a) =
        M.add (Count.total M T (M.mul i w)) (Count.total M U a) := Iff.rfl
  apply (he w).mp
  refine upto M φ ρ w ?_ ?_
  · rw [he,M.b3,Count.zero,M.b3]
  intro a ha ih
  rw [he] at ih
  rw [he,M.b4]
  have hb : M.bit U a ↔ M.bit T (M.add (M.mul i w) a) :=
    (rowBit M T w i a).trans (and_iff_right ha)
  by_cases h : M.bit U a
  · rw [Count.hit M h,Count.hit M (hb.mp h),ih,M.b4]
  · rw [Count.miss M h,Count.miss M (hb.not.mp h),ih]

theorem flat (h : M.Num) :
    Count.total M T (M.mul h w) = mass M false T w w h w := by
  let Γ := [Sort2.num,.num,.str]
  let i := LFPNumTerm.var (Γ := Γ) .here
  let n := LFPNumTerm.var (Γ := Γ) (.there .here)
  let X := LFPStrTerm.svar (Γ := Γ) (.there (.there .here))
  let φ := OpenFormula.eqNum (Count.term X (.mul i n)) (massTerm false X n n i n)
  let ρ : Context M [.num,.str] := ScopedEnv.cons w (Count.on M T)
  have he (a : M.Num) : φ.Realize M.toLFPInterp (ScopedEnv.cons a ρ) ↔
      Count.total M T (M.mul a w) = mass M false T w w a w := Iff.rfl
  apply (he h).mp
  refine M.open_ind φ ρ ?_ ?_ h
  · rw [he,zeroMul,Count.zero,zero]
  intro a ih
  rw [he] at ih
  rw [he,succMul,block,ih,succ]

theorem unpair {h k : M.Num} (hk : M.lt k (M.mul h w)) :
    ∃ i, M.lt i h ∧ ∃ j, M.lt j w ∧ coord M w i j = k := by
  let S := Petal.extend M (Count.empty M) (M.mul h w) k
  have hb : M.bit S k := (Petal.extend_iff _ _ _ _ _).mpr ⟨hk,.inr rfl⟩
  by_contra! hn
  apply Count.positive_of_hit M hk hb
  rw [flat]
  have hz := rowBound M S w h M.zero (by
    intro i hi
    suffices he : Count.total M (line M false S w w i) w = M.zero by
      rw [he]; exact reflN _ _
    apply Count.no_hits
    intro j hj hx
    have hh := ((rowBit _ _ _ _ _).mp hx).2
    exact ((Petal.extend_iff _ _ _ _ _).mp hh).2.elim (Count.empty_bits M _) (hn i hi j hj))
  rw [zeroMul] at hz
  exact M.b7 _ _ hz (M.b9 _)

end Rectangle

end Internal
end FeasibleLowerBounds
