module
public import FeasibleLowerBounds.Calc

/-! Internal binary length of a positive number as the least exponent whose power of two exceeds it. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Binary
open Product
variable (M : VPVModel.{u}) (w : M.Num)
def two := M.add M.one M.one
def cap := M.mul w (two M)

def test : OpenFormula [.num,.num] :=
  let x := LFPNumTerm.var (Γ := [.num,.num]) (.there .here)
  let d := LFPNumTerm.add (Γ := [.num,.num]) .one .one
  .leNum (.add x .one) (powerTerm (.mul x d) d (.var .here))

def limit : L2NumTerm [.num] := .add (.var .here) .one
def term (W : LFPNumTerm Γ) := LFPNumTerm.minNum limit test (.consNum W .nil)
def digits := M.minNumVal limit test (num1 M w)

theorem term_spec (W : LFPNumTerm Γ) (ρ : Context M Γ) :
    (term W).eval M.toLFPInterp ρ = digits M (W.eval M.toLFPInterp ρ) := rfl

theorem two_eq : two M = Small.num M 2 := by rw [Small.succ M 1,Small.one]; rfl
theorem two_pos : M.le M.one (two M) := M.b8 _ _
theorem twice (x : M.Num) : M.mul x (two M) = M.add x x := by
  rw [two,M.b6,mulOne]

local notation "L" => digits M w
local notation "D" => cap M w
local notation "F" => power M D (two M)

theorem prior {i : M.Num} (hi : M.lt i L) : M.le (F i) w := by
  by_contra hn
  exact M.minNum_minimal limit test (num1 M w) i hi ((succ_le M).mpr (Descent.notLe M hn))

variable (hw : M.le M.one w)
include hw

theorem exact : Fits M D (two M) L :=
  ⟨mulPos M hw (two_pos M),fun _ hi => mulMonoR M (prior M w hi) _⟩

theorem growth : ∀ i, M.le i L → M.le (M.add i M.one) (F i) := by
  have h := (Track.input.add (Track.const M.one)).le (power_track (b := D) (Q := two M))
  apply Definable.upto M h L
  · rw [zeroAdd,power_zero]; exact reflN _ _
  intro i hi ih
  rw [(exact M w hw).step hi,twice]
  exact addMono M ih (M.le_trans (by rw [addComm]; exact M.b8 M.one i) ih)

theorem above : M.lt w (F L) := by
  by_cases h : M.lt L (M.add w M.one)
  · exact (succ_le M).mp (M.minNum_sat limit test (num1 M w) h)
  have hl := Descent.notLe M (mt (M.b11 _ _).mp h)
  exact ltLe M hl (M.le_trans (M.b8 _ _) (growth M w hw L (reflN M _)))

theorem positive : M.le M.one L := by
  apply one_le
  intro h
  have he := above M w hw
  rw [h,power_zero] at he
  exact he.2 (M.b7 _ _ he.1 hw)

theorem upper (i : M.Num) : M.le (F i) D :=
  bounded M base _ _ (exact M w hw).start i

theorem length_le : M.le L w := by
  by_contra hn
  have hl := Descent.notLe M hn
  exact (ltLe M (succN M w) (M.le_trans (growth M w hw _ hl.1) (prior M w hl))).2 rfl

end Binary

end Internal
end FeasibleLowerBounds
