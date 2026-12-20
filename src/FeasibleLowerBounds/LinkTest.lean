module
public import FeasibleLowerBounds.Count

/-! Internal link tests on a row-major bit matrix. Every bound and row index belongs to the model. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


variable (M : VPVModel.{u})

namespace Link

def coord (n i j : M.Num) := M.add (M.mul i n) j

def rowBits : OpenFormula [.num,.num,.num,.str] :=
  .bit (.svar (.there (.there (.there .here))))
    (.add (.mul (.var (.there .here)) (.var (.there (.there .here)))) (.var .here))

def rowTerm (T : LFPStrTerm Γ) (n i : LFPNumTerm Γ) : LFPStrTerm Γ :=
  .compStr (.var (.there .here)) rowBits (.consNum i (.consNum n (.consStr T .nil)))

def row (T : M.Str) (n i : M.Num) :=
  M.compStrVal (.var (.there .here)) rowBits
    (ScopedEnv.cons i (ScopedEnv.cons n (Count.on M T)))

theorem rowTerm_spec (T : LFPStrTerm Γ) (n i : LFPNumTerm Γ) (ρ : Context M Γ) :
    (rowTerm T n i).eval M.toLFPInterp ρ =
      row M (T.eval M.toLFPInterp ρ) (n.eval M.toLFPInterp ρ) (i.eval M.toLFPInterp ρ) := rfl

theorem entry (T : M.Str) (n i j : M.Num) :
    M.bit (row M T n i) j ↔ M.lt j n ∧ M.bit T (coord M n i j) :=
  M.compStr_bit _ _ _ _

def width (T : M.Str) (n i : M.Num) := Count.total M (row M T n i) n

def contains (T : M.Str) (n i : M.Num) (K : M.Str) :=
  ∀ j, M.lt j n → M.bit K j → M.bit T (coord M n i j)

def fits (T : M.Str) (n i t : M.Num) (K : M.Str) :=
  width M T n i = t ∧ contains M T n i K

/-- The counter, row count, column count, requested cardinality, key and matrix. -/
abbrev Ctx := [Sort2.num,.num,.num,.num,.str,.str]

def matchRow : Sigma0BFormula Ctx :=
  let i := LFPNumTerm.var (Γ := Ctx) .here
  let n := LFPNumTerm.var (Γ := Ctx) (.there (.there .here))
  let t := LFPNumTerm.var (Γ := Ctx) (.there (.there (.there .here)))
  let T := LFPStrTerm.svar (Γ := Ctx) (.there (.there (.there (.there (.there .here)))))
  let K := LFPStrTerm.svar (Γ := Ctx) (.there (.there (.there (.there .here))))
  let sh : Sub Ctx (.num :: Ctx) := Sub.lift (fun v => .there v)
  .and (.eqNum (Count.term (rowTerm T n i) n) t)
    (.bAll n (.imp (.bit (sh.strT K) (.var .here))
      (.bit (sh.strT T) (.add (.mul (sh.natT i) (sh.natT n)) (.var .here)))))

def args (T : M.Str) (N n t : M.Num) (K : M.Str) : Context M [.num,.num,.num,.str,.str] :=
  ScopedEnv.cons N (ScopedEnv.cons n (ScopedEnv.cons t (ScopedEnv.cons K (Count.on M T))))

def flagTerm (T : LFPStrTerm Γ) (N n t : LFPNumTerm Γ) (K : LFPStrTerm Γ) : LFPStrTerm Γ :=
  .compStr (.var .here) matchRow.toOpen
    (.consNum N (.consNum n (.consNum t (.consStr K (.consStr T .nil)))))

def flags (T : M.Str) (N n t : M.Num) (K : M.Str) :=
  M.compStrVal (.var .here) matchRow.toOpen (args M T N n t K)

theorem flagTerm_spec (T : LFPStrTerm Γ) (N n t : LFPNumTerm Γ) (K : LFPStrTerm Γ)
    (ρ : Context M Γ) :
    (flagTerm T N n t K).eval M.toLFPInterp ρ =
      flags M (T.eval M.toLFPInterp ρ) (N.eval M.toLFPInterp ρ) (n.eval M.toLFPInterp ρ)
        (t.eval M.toLFPInterp ρ) (K.eval M.toLFPInterp ρ) := rfl

theorem matches_iff (T : M.Str) (N n t : M.Num) (K : M.Str) (i : M.Num) :
    M.bit (flags M T N n t K) i ↔ M.lt i N ∧ fits M T n i t K := by
  rw [flags,M.compStr_bit,M.realize_toOpen]
  rfl


variable (T : M.Str) (N n t : M.Num) (K : M.Str)

def count := Count.total M (flags M T N n t K) N
def first := Count.first M (flags M T N n t K) N

theorem bound : M.le (count M T N n t K) N := Count.bounded _ _ _

theorem position (h : count M T N n t K ≠ M.zero) :
    let i := first M T N n t K
    M.lt i N ∧ fits M T n i t K ∧ ∀ j, M.lt j i → ¬fits M T n j t K := by
  obtain ⟨hl,hh,hmin⟩ := Count.witness M h
  exact ⟨hl,((matches_iff M T N n t K _).mp hh).2,fun j hj hf =>
    hmin j hj ((matches_iff M T N n t K j).mpr ⟨ltLe M hj hl.1,hf⟩)⟩

theorem occurs {i : M.Num} (hi : M.lt i N) (h : fits M T n i t K) :
    count M T N n t K ≠ M.zero :=
  Count.positive_of_hit M hi ((matches_iff M T N n t K i).mpr ⟨hi,h⟩)

theorem zero_iff :
    count M T N n t K = M.zero ↔ ∀ i, M.lt i N → ¬ fits M T n i t K := by
  refine ⟨fun h _ hi hf => occurs M T N n t K hi hf h,fun h => ?_⟩
  apply (Count.zero_iff _ _ _).mpr
  intro i hi hh
  exact h i hi ((matches_iff M T N n t K i).mp hh).2

/-- A single arbitrary supplied key. If it violates a bound, it occurs on
a concrete row of the requested cardinality, even for nonstandard tables. -/
theorem violation (A : M.Num) (h : M.lt A (count M T N n t K)) :
    let i := first M T N n t K
    M.lt i N ∧ width M T n i = t ∧ contains M T n i K := by
  have hn : count M T N n t K ≠ M.zero := by
    intro he
    rw [he] at h
    exact ltZero _ _ h
  have hx := position M T N n t K hn
  exact ⟨hx.1,hx.2.1⟩

theorem from_rows (A : M.Num)
    (h : ∀ i, M.lt i N → width M T n i = t → contains M T n i K →
      M.le (count M T N n t K) A) :
    M.le (count M T N n t K) A := by
  by_cases hz : count M T N n t K = M.zero
  · rw [hz]; exact M.b9 _
  have hx := position M T N n t K hz
  exact h _ hx.1 hx.2.1.1 hx.2.1.2

end Link

end Internal
end FeasibleLowerBounds
