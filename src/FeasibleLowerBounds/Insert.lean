module
public import FeasibleLowerBounds.Petal

/-! Inserting one fresh flag increases the internal count by exactly one. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


variable (M : VPVModel.{u})

namespace Count

theorem congr {X Y : M.Str} {n : M.Num} (h : ∀ j, M.lt j n → (M.bit X j ↔ M.bit Y j)) :
    total M X n = total M Y n :=
  M.b7 _ _ (mono M fun j hj => (h j hj).mp) (mono M fun j hj => (h j hj).mpr)

theorem plusOne {X Y : M.Str} {i n : M.Num} (hi : M.lt i n)
    (h : ∀ j, M.lt j n → (M.bit Y j ↔ M.bit X j ∨ j = i))
    (hx : ¬M.bit X i) : total M Y n = M.add (total M X n) M.one := by
  let x := LFPNumTerm.var (Γ := [.num,.num,.str,.str]) .here
  let φ : OpenFormula [.num,.num,.str,.str] :=
    .imp (.leNum (.add (.var (.there .here)) .one) x)
      (.eqNum (term (.svar (.there (.there .here))) x)
        (.add (term (.svar (.there (.there (.there .here)))) x) .one))
  let ρ : Context M [.num,.str,.str] := ScopedEnv.cons i (ScopedEnv.cons Y (on M X))
  have he (j : M.Num) : φ.Realize M.toLFPInterp (ScopedEnv.cons j ρ) ↔
      (M.lt i j → total M Y j = M.add (total M X j) M.one) :=
    imp_congr (succ_le M) Iff.rfl
  refine (he n).mp (upto M φ ρ n ?_ ?_) hi
  · rw [he]; exact fun h => (ltZero _ _ h).elim
  intro j hj ih
  rw [he,← M.b11]
  intro hij
  by_cases eq : i = j
  · subst j
    rw [hit M ((h i hi).mpr (.inr rfl)),miss M hx]
    have hh : total M Y i = total M X i := by
      apply Count.congr M
      intro k hk
      rw [h k (ltLe M hk hi.1),or_iff_left hk.2]
    rw [hh]
  · have ih' := (he j).mp ih ⟨hij,eq⟩
    by_cases hb : M.bit X j
    · rw [hit M hb,hit M ((h j hj).mpr (.inl hb)),ih']
    have hy : ¬ M.bit Y j := fun g => hb (((h j hj).mp g).resolve_right (Ne.symm eq))
    rw [miss M hy,miss M hb,ih']

theorem extend {X : M.Str} {i n : M.Num} (hi : M.lt i n) (hx : ¬M.bit X i) :
    total M (Petal.extend M X n i) n = M.add (total M X n) M.one :=
  plusOne M hi (fun j hj => (Petal.extend_iff M X n i j).trans (and_iff_right hj)) hx

end Count

end Internal
end FeasibleLowerBounds
