module
public import FeasibleLowerBounds.Discard

/-! Bounded decoding of row-major addresses by two number minimizations. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Digit
open Link
variable (M : VPVModel.{u})

theorem found (n : L2NumTerm Γ) (φ : OpenFormula (.num :: Γ)) (ρ : Context M Γ)
    {i : M.Num} (hi : M.lt i (n.eval M.toLFPInterp ρ))
    (h : φ.Realize M.toLFPInterp (ScopedEnv.cons i ρ)) :
    M.lt (M.minNumVal n φ ρ) (n.eval M.toLFPInterp ρ) ∧
      φ.Realize M.toLFPInterp (ScopedEnv.cons (M.minNumVal n φ ρ) ρ) := by
  have hl : M.lt (M.minNumVal n φ ρ) (n.eval M.toLFPInterp ρ) := by
    refine ⟨M.minNum_le _ _ _,fun he => ?_⟩
    exact M.minNum_minimal n φ ρ i (by rw [he]; exact hi) h
  exact ⟨hl,M.minNum_sat _ _ _ hl⟩

abbrev Args := [Sort2.num,.num,.num]

def test : OpenFormula (.num :: Args) :=
  let j := LFPNumTerm.var (Γ := .num :: Args) .here
  let w := LFPNumTerm.var (Γ := .num :: Args) (.there .here)
  let i := LFPNumTerm.var (Γ := .num :: Args) (.there (.there .here))
  let e := LFPNumTerm.var (Γ := .num :: Args) (.there (.there (.there .here)))
  .eqNum (.add (.mul i w) j) e

def check : OpenFormula (.num :: Args) :=
  let j := LFPNumTerm.var (Γ := .num :: .num :: Args) .here
  let i := LFPNumTerm.var (Γ := .num :: .num :: Args) (.there .here)
  let w := LFPNumTerm.var (Γ := .num :: .num :: Args) (.there (.there (.there .here)))
  let e := LFPNumTerm.var (Γ := .num :: .num :: Args) (.there (.there (.there (.there .here))))
  Matrix.someBelow (.var (.there (.there .here))) (.eqNum (.add (.mul i w) j) e)

def divTerm (n b e : LFPNumTerm Γ) :=
  LFPNumTerm.minNum (.var .here) check (.consNum n (.consNum b (.consNum e .nil)))

def remTerm (n b e : LFPNumTerm Γ) :=
  LFPNumTerm.minNum (.var .here) test (.consNum b (.consNum (divTerm n b e) (.consNum e .nil)))

variable (n b e : M.Num)

def data : Context M Args := ScopedEnv.cons n (num2 M b e)
def div := M.minNumVal (.var .here) check (data M n b e)
def rem := M.minNumVal (.var .here) test (data M b (div M n b e) e)

theorem div_spec (h w k : LFPNumTerm Γ) (ρ : Context M Γ) :
    (divTerm h w k).eval M.toLFPInterp ρ = div M (h.eval M.toLFPInterp ρ)
      (w.eval M.toLFPInterp ρ) (k.eval M.toLFPInterp ρ) := rfl

theorem rem_spec (h w k : LFPNumTerm Γ) (ρ : Context M Γ) :
    (remTerm h w k).eval M.toLFPInterp ρ = rem M (h.eval M.toLFPInterp ρ)
      (w.eval M.toLFPInterp ρ) (k.eval M.toLFPInterp ρ) := rfl

theorem split (he : M.lt e (M.mul n b)) :
    M.lt (div M n b e) n ∧ M.lt (rem M n b e) b ∧ coord M b (div M n b e) (rem M n b e) = e := by
  obtain ⟨i,hi,j,hj,heq⟩ := Rectangle.unpair M b he
  have hc (a : M.Num) : check.Realize M.toLFPInterp (ScopedEnv.cons a (data M n b e)) ↔
      ∃ c, M.lt c b ∧ coord M b a c = e := Matrix.someBelow_iff _ _ _ _
  obtain ⟨hd,hs⟩ := found M (.var .here) check (data M n b e) (i := i) hi
    ((hc i).mpr ⟨j,hj,heq⟩)
  obtain ⟨l,hl,he'⟩ := (hc _).mp hs
  exact ⟨hd,found M (.var .here) test (data M b (div M n b e) e) (i := l) hl he'⟩

theorem decode {i j : M.Num} (hi : M.lt i n) (hj : M.lt j b) :
    div M n b (coord M b i j) = i ∧ rem M n b (coord M b i j) = j := by
  have h := coord_lt M M.zero hi hj
  unfold coord at h
  rw [M.b3] at h
  obtain ⟨_,hr,he⟩ := split M n b _ h
  exact coord_inj M hr hj he

end Digit

end Internal
end FeasibleLowerBounds
