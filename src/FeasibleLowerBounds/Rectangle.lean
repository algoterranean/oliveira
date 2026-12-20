module
public import FeasibleLowerBounds.Partial

/-! Double counting over internal bit matrices by two nested open inductions. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Rectangle
variable (M : VPVModel.{u})

abbrev Params := [Sort2.num,.num,.num,.str]

/-- Column mode swaps the coordinates. Width is the stride, C is a
separate bound on the part of the line which can be accessed. -/
def test (col : Bool) : OpenFormula (.num :: .num :: Params) :=
  let j := LFPNumTerm.var (Γ := .num :: .num :: Params) .here
  let i := LFPNumTerm.var (Γ := .num :: .num :: Params) (.there .here)
  let w := LFPNumTerm.var (Γ := .num :: .num :: Params) (.there (.there .here))
  let T := LFPStrTerm.svar (Γ := .num :: .num :: Params)
    (.there (.there (.there (.there (.there .here)))))
  .bit T (if col then .add (.mul j w) i else .add (.mul i w) j)

def lineTerm (col : Bool) (T : LFPStrTerm Γ) (w C i : LFPNumTerm Γ) : LFPStrTerm Γ :=
  .compStr (.var (.there (.there .here))) (test col)
    (.consNum i (.consNum w (.consNum C (.consNum .zero (.consStr T .nil)))))

def data (T : M.Str) (w C a : M.Num) : Context M Params :=
  ScopedEnv.cons w (ScopedEnv.cons C (ScopedEnv.cons a (Count.on M T)))

def line (col : Bool) (T : M.Str) (w C i : M.Num) :=
  M.compStrVal (.var (.there (.there .here))) (test col)
    (ScopedEnv.cons i (data M T w C M.zero))

theorem lineTerm_spec (col : Bool) (T : LFPStrTerm Γ) (w C i : LFPNumTerm Γ)
    (ρ : Context M Γ) :
    (lineTerm col T w C i).eval M.toLFPInterp ρ =
      line M col (T.eval M.toLFPInterp ρ) (w.eval M.toLFPInterp ρ)
        (C.eval M.toLFPInterp ρ) (i.eval M.toLFPInterp ρ) := rfl

theorem cell (T : M.Str) (w C i j : M.Num) (hi : M.lt i C) (hj : M.lt j w) :
    M.bit (line M true T w C j) i ↔ M.bit (line M false T w w i) j := by
  rw [line,M.compStr_bit,line,M.compStr_bit]
  exact (and_iff_right hi).trans (and_iff_right hj).symm

def summand (col : Bool) : LFPNumTerm (.num :: Params) :=
  let i := LFPNumTerm.var (Γ := .num :: Params) .here
  let w := LFPNumTerm.var (Γ := .num :: Params) (.there .here)
  let C := LFPNumTerm.var (Γ := .num :: Params) (.there (.there .here))
  let a := LFPNumTerm.var (Γ := .num :: Params) (.there (.there (.there .here)))
  let T := LFPStrTerm.svar (Γ := .num :: Params) (.there (.there (.there (.there .here))))
  Count.term (lineTerm col T w C i) a

def mass (col : Bool) (T : M.Str) (w C h a : M.Num) :=
  Partial.sum M (summand col) (data M T w C a) a h

def massTerm (col : Bool) (T : LFPStrTerm Γ) (w C h a : LFPNumTerm Γ) :=
  Partial.term (summand col) a h
    (.consNum w (.consNum C (.consNum a (.consStr T .nil))))

theorem massTerm_spec (col : Bool) (T : LFPStrTerm Γ) (w C h a : LFPNumTerm Γ)
    (ρ : Context M Γ) :
    (massTerm col T w C h a).eval M.toLFPInterp ρ =
      mass M col (T.eval M.toLFPInterp ρ) (w.eval M.toLFPInterp ρ)
        (C.eval M.toLFPInterp ρ) (h.eval M.toLFPInterp ρ) (a.eval M.toLFPInterp ρ) := rfl

variable (col : Bool) (T : M.Str) (w C : M.Num)

theorem bound (a i : M.Num) :
    M.le (Partial.val M (summand col) (data M T w C a) i) a :=
  Count.bounded M (line M col T w C i) a

theorem zero (a : M.Num) :
    mass M col T w C M.zero a = M.zero := Partial.zero _ _ _ _

theorem succ (i a : M.Num) :
    mass M col T w C (M.add i M.one) a =
      M.add (mass M col T w C i a) (Count.total M (line M col T w C i) a) :=
  Partial.succ _ _ _ _ i (bound M col T w C a)


theorem emptyWidth (h : M.Num) : mass M col T w C h M.zero = M.zero := by
  let x := LFPNumTerm.var (Γ := .num :: Params) .here
  let W := LFPNumTerm.var (Γ := .num :: Params) (.there .here)
  let B := LFPNumTerm.var (Γ := .num :: Params) (.there (.there .here))
  let X := LFPStrTerm.svar (Γ := .num :: Params) (.there (.there (.there (.there .here))))
  let φ := OpenFormula.eqNum (massTerm col X W B x .zero) .zero
  refine M.open_ind φ (data M T w C M.zero) (zero M col T w C _) ?_ h
  intro i ih
  change mass M col T w C i M.zero = M.zero at ih
  change mass M col T w C (M.add i M.one) M.zero = M.zero
  rw [succ,ih,Count.zero,M.b3]

theorem appendRow (i : M.Num) (hi : M.lt i C) :
    mass M true T w C w (M.add i M.one) =
      M.add (mass M true T w C w i) (Count.total M (line M false T w w i) w) := by
  let x := LFPNumTerm.var (Γ := .num :: Params) .here
  let W := LFPNumTerm.var (Γ := .num :: Params) (.there .here)
  let B := LFPNumTerm.var (Γ := .num :: Params) (.there (.there .here))
  let I := LFPNumTerm.var (Γ := .num :: Params) (.there (.there (.there .here)))
  let X := LFPStrTerm.svar (Γ := .num :: Params) (.there (.there (.there (.there .here))))
  let φ := OpenFormula.eqNum (massTerm true X W B x (.add I .one))
    (.add (massTerm true X W B x I) (Count.term (lineTerm false X W W I) x))
  let R := line M false T w w i
  have h (j : M.Num) :
      φ.Realize M.toLFPInterp (ScopedEnv.cons j (data M T w C i)) ↔
      mass M true T w C j (M.add i M.one) =
        M.add (mass M true T w C j i) (Count.total M R j) := Iff.rfl
  apply (h _).mp
  apply upto M φ (data M T w C i)
  · rw [h,zero,zero,Count.zero,M.b3]
  · intro j hj ih
    rw [h] at ih
    rw [h,succ,succ,ih]
    have he : M.bit (line M true T w C j) i ↔ M.bit R j := cell M T w C i j hi hj
    by_cases hit : M.bit R j
    · rw [Count.hit M (he.mpr hit),Count.hit M hit,M.b4,M.b4,swapAdd M (mass M true T w C j i)]
    · rw [Count.miss M (mt he.mp hit),Count.miss M hit,swapAdd]


/-- Sum of row counts equals sum of column counts. Both totals are bounded
recursion terms in the model, with no external enumeration of its elements. -/
theorem interchange :
    mass M false T w w C w = mass M true T w C w C := by
  let x := LFPNumTerm.var (Γ := .num :: Params) .here
  let W := LFPNumTerm.var (Γ := .num :: Params) (.there .here)
  let B := LFPNumTerm.var (Γ := .num :: Params) (.there (.there .here))
  let X := LFPStrTerm.svar (Γ := .num :: Params) (.there (.there (.there (.there .here))))
  let φ := OpenFormula.eqNum (massTerm false X W W x W) (massTerm true X W B W x)
  have h (i : M.Num) :
      φ.Realize M.toLFPInterp (ScopedEnv.cons i (data M T w C M.zero)) ↔
      mass M false T w w i w = mass M true T w C w i := Iff.rfl
  apply (h _).mp
  apply upto M φ (data M T w C M.zero)
  · rw [h,zero,emptyWidth]
  · intro i hi ih
    rw [h] at ih
    rw [h,succ,ih,appendRow M T w C i hi]

theorem rowBound (A : M.Num)
    (h : ∀ i, M.lt i C → M.le (Count.total M (line M false T w w i) w) A) :
    M.le (mass M false T w w C w) (M.mul A C) :=
  Partial.upper M _ _ _ C A (bound M false T w w w) h

theorem covered
    (h : ∀ j, M.lt j w → ∃ i, M.lt i C ∧ M.bit T (Link.coord M w i j)) :
    M.le w (mass M true T w C w C) := by
  apply Partial.lower M _ _ _ w (bound M true T w C C)
  intro j hj
  obtain ⟨i,hi,he⟩ := h j hj
  have hm : M.bit (line M true T w C j) i := by
    rw [line,M.compStr_bit]
    exact ⟨hi,he⟩
  exact Count.positive_of_hit M hi hm

/-- Section 6. Each column has a mark and each row has at most A marks. -/
theorem cover (A : M.Num)
    (rows : ∀ i, M.lt i C → M.le (Count.total M (line M false T w w i) w) A)
    (cols : ∀ j, M.lt j w → ∃ i, M.lt i C ∧ M.bit T (Link.coord M w i j)) :
    M.le w (M.mul A C) := by
  have h := covered M T w C cols
  rw [← interchange] at h
  exact M.le_trans h (rowBound M T w C A rows)

theorem fresh (A : M.Num)
    (rows : ∀ i, M.lt i C → M.le (Count.total M (line M false T w w i) w) A)
    (large : M.lt (M.mul A C) w) :
    ∃ j, M.lt j w ∧ ∀ i, M.lt i C → ¬ M.bit T (Link.coord M w i j) := by
  by_contra! hm
  exact large.2 (M.b7 _ _ large.1 (cover M T w C A rows hm))

end Rectangle

end Internal
end FeasibleLowerBounds
