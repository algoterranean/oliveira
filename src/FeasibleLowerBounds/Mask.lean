module
public import FeasibleLowerBounds.Address

/-! A bit matrix restricted by a pair of internal row and column flags. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Mask
open Rectangle

variable (M : VPVModel.{u})

abbrev Args := [Sort2.num,.num,.str,.str,.str]
abbrev AtCell := Sort2.num :: .num :: .num :: Args

def cells : Sigma0BFormula AtCell :=
  let j := LFPNumTerm.var (Γ := AtCell) .here
  let i := LFPNumTerm.var (Γ := AtCell) (.there .here)
  let pos := LFPNumTerm.var (Γ := AtCell) (.there (.there .here))
  let w := LFPNumTerm.var (Γ := AtCell) (.there (.there (.there .here)))
  let R := LFPStrTerm.svar (Γ := AtCell)
    (.there (.there (.there (.there (.there .here)))))
  let D := LFPStrTerm.svar (Γ := AtCell)
    (.there (.there (.there (.there (.there (.there .here))))))
  let T := LFPStrTerm.svar (Γ := AtCell)
    (.there (.there (.there (.there (.there (.there (.there .here)))))))
  .and (.eqNum (.add (.mul i w) j) pos)
    (.and (.bit R i) (.and (.bit D j) (.bit T pos)))

def test : Sigma0BFormula (.num :: Args) :=
  .bEx (.var (.there (.there .here))) (.bEx (.var (.there (.there .here))) cells)

def cap : L2NumTerm Args := .mul (.var (.there .here)) (.var .here)

def term (T R D : LFPStrTerm Γ) (w h : LFPNumTerm Γ) :=
  LFPStrTerm.compStr cap test.toOpen
    (.consNum w (.consNum h (.consStr R (.consStr D (.consStr T .nil)))))

def data (T R D : M.Str) (w h : M.Num) : Context M Args :=
  ScopedEnv.cons w (ScopedEnv.cons h (ScopedEnv.cons R (ScopedEnv.cons D (Count.on M T))))

variable (T R D : M.Str) (w h : M.Num)

def matrix := M.compStrVal cap test.toOpen (data M T R D w h)

theorem term_spec (t r d : LFPStrTerm Γ) (a b : LFPNumTerm Γ) (ρ : Context M Γ) :
    (term t r d a b).eval M.toLFPInterp ρ =
      matrix M (t.eval M.toLFPInterp ρ) (r.eval M.toLFPInterp ρ) (d.eval M.toLFPInterp ρ)
        (a.eval M.toLFPInterp ρ) (b.eval M.toLFPInterp ρ) := rfl

theorem at_key (k : M.Num) :
    M.bit (matrix M T R D w h) k ↔ M.lt k (M.mul h w) ∧
      ∃ i, M.lt i h ∧ ∃ j, M.lt j w ∧ Link.coord M w i j = k ∧
        M.bit R i ∧ M.bit D j ∧ M.bit T k := by
  rw [matrix,M.compStr_bit,M.realize_toOpen]
  rfl

theorem at_cell {i j : M.Num} (hi : M.lt i h) (hj : M.lt j w) :
    M.bit (matrix M T R D w h) (Link.coord M w i j) ↔
      M.bit R i ∧ M.bit D j ∧ M.bit T (Link.coord M w i j) := by
  rw [at_key]
  constructor
  · rintro ⟨_,a,_,b,hb,he,hh⟩
    obtain ⟨rfl,rfl⟩ := coord_inj M hb hj he
    exact hh
  · intro hx
    have hl := coord_lt M M.zero hi hj
    change M.lt _ (M.add (M.mul h w) M.zero) at hl
    rw [M.b3] at hl
    exact ⟨hl,i,hi,j,hj,rfl,hx⟩

abbrev row (i : M.Num) := line M false (matrix M T R D w h) w w i
abbrev col (j : M.Num) := line M true (matrix M T R D w h) w h j

theorem row_iff {i j : M.Num} (hi : M.lt i h) (hj : M.lt j w) :
    M.bit (row M T R D w h i) j ↔
      M.bit R i ∧ M.bit D j ∧ M.bit T (Link.coord M w i j) := by
  rw [row,line,M.compStr_bit]
  exact (and_iff_right hj).trans (at_cell M T R D w h hi hj)

theorem col_iff {i j : M.Num} (hi : M.lt i h) (hj : M.lt j w) :
    M.bit (col M T R D w h j) i ↔
      M.bit R i ∧ M.bit D j ∧ M.bit T (Link.coord M w i j) :=
  (cell M _ w h i j hi hj).trans (row_iff M T R D w h hi hj)


theorem coverRows (A : M.Num)
    (lim : ∀ j, M.lt j w → M.bit D j → M.le (Count.total M (col M T R D w h j) h) A)
    (cover : ∀ i, M.lt i h → M.bit R i →
      ∃ j, M.lt j w ∧ M.bit D j ∧ M.bit T (Link.coord M w i j)) :
    M.le (Count.total M R h) (M.mul A (Count.total M D w)) := by
  let X := matrix M T R D w h
  have hl : M.le (Count.total M R h) (mass M false X w w h w) := by
    apply Partial.selectedLower M _ _ _ R h (bound M false X w w w)
    intro i hi hr
    obtain ⟨j,hj,he⟩ := cover i hi hr
    exact Count.positive_of_hit M hj ((row_iff M T R D w h hi hj).mpr ⟨hr,he⟩)
  rw [interchange] at hl
  apply M.le_trans hl
  apply Partial.selectedUpper M _ _ _ D w A (bound M true X w h h) lim
  intro j hj hd
  apply Count.no_hits M (X := col M T R D w h j)
  intro i hi he
  exact hd ((col_iff M T R D w h hi hj).mp he).2.1

theorem coverCols (A : M.Num)
    (lim : ∀ i, M.lt i h → M.bit R i → M.le (Count.total M (row M T R D w h i) w) A)
    (cover : ∀ j, M.lt j w → M.bit D j →
      ∃ i, M.lt i h ∧ M.bit R i ∧ M.bit T (Link.coord M w i j)) :
    M.le (Count.total M D w) (M.mul A (Count.total M R h)) := by
  let X := matrix M T R D w h
  have hl : M.le (Count.total M D w) (mass M true X w h w h) := by
    apply Partial.selectedLower M _ _ _ D w (bound M true X w h h)
    intro j hj hd
    obtain ⟨i,hi,hr,he⟩ := cover j hj hd
    exact Count.positive_of_hit M hi ((col_iff M T R D w h hi hj).mpr ⟨hr,hd,he⟩)
  rw [← interchange] at hl
  apply M.le_trans hl
  apply Partial.selectedUpper M _ _ _ R h A (bound M false X w w w) lim
  intro i hi hr
  apply Count.no_hits M (X := row M T R D w h i)
  intro j hj he
  exact hr ((row_iff M T R D w h hi hj).mp he).1

end Mask

end Internal
end FeasibleLowerBounds
