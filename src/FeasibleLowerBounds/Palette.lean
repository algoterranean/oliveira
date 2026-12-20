module
public import FeasibleLowerBounds.Description

/-! Decoding a palette and constructing the complete multipartite graph. The clique obstruction uses internal double counting. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Palette
open Link Simulation

def colorTerm (r : LFPNumTerm Γ) (Y : LFPStrTerm Γ) (i : LFPNumTerm Γ) :=
  Count.firstTerm (rowTerm Y r i) r

abbrev Args := [Sort2.num,.str]
def test : Sigma0BFormula (Matrix.Cell Args) :=
  let Γ := Matrix.Cell Args
  let r := LFPNumTerm.var (Γ := Γ) (.there (.there .here))
  let Y := LFPStrTerm.svar (Γ := Γ) (.there (.there (.there .here)))
  .not (.eqNum (colorTerm r Y (.var (.there .here))) (colorTerm r Y (.var .here)))

def graphTerm (w r : LFPNumTerm Γ) (Y : LFPStrTerm Γ) :=
  LFPStrTerm.compStr Matrix.cap (Matrix.code test)
    (.consNum w (.consNum w (.consNum r (.consStr Y .nil))))

variable (M : VPVModel.{u}) (w r : M.Num) (Y : M.Str)

def color (i : M.Num) := Count.first M (row M Y r i) r
def total := ∀ i, M.lt i w → M.lt (color M r Y i) r
def graph := Matrix.make M test (ScopedEnv.cons r (Count.on M Y)) w w
def rainbow (S : M.Str) := ∀ i, M.lt i w → M.bit S i → ∀ j, M.lt j w → M.bit S j →
  color M r Y i = color M r Y j → i = j

theorem color_spec (R : LFPNumTerm Γ) (X : LFPStrTerm Γ) (I : LFPNumTerm Γ) (ρ : Context M Γ) :
    (colorTerm R X I).eval M.toLFPInterp ρ = color M (R.eval M.toLFPInterp ρ)
      (X.eval M.toLFPInterp ρ) (I.eval M.toLFPInterp ρ) := rfl

theorem graph_spec (W R : LFPNumTerm Γ) (X : LFPStrTerm Γ) (ρ : Context M Γ) :
    (graphTerm W R X).eval M.toLFPInterp ρ = graph M (W.eval M.toLFPInterp ρ)
      (R.eval M.toLFPInterp ρ) (X.eval M.toLFPInterp ρ) := rfl

theorem edge {i j : M.Num} (hi : M.lt i w) (hj : M.lt j w) :
    M.bit (graph M w r Y) (coord M w i j) ↔ color M r Y i ≠ color M r Y j :=
  Matrix.at_cell M test _ _ _ hi hj

theorem simple : Graph.simple M w (graph M w r Y) := by
  refine ⟨Matrix.length _ _ _ _ _,fun i hi h => (edge M w r Y hi hi).mp h rfl,?_⟩
  intro i hi j hj
  rw [edge M w r Y hi hj,edge M w r Y hj hi,ne_comm]

theorem clique_iff (S : M.Str) : clique M w (graph M w r Y) S ↔ rainbow M w r Y S := by
  constructor
  · intro h i hi hx j hj hy he
    by_contra hn
    exact (edge M w r Y hi hj).mp (h i hi j hj hx hy hn) he
  exact fun h i hi j hj hx hy hn =>
    (edge M w r Y hi hj).mpr fun he => hn (h i hi hx j hj hy he)

def classCell : Sigma0BFormula (Matrix.Cell Args) :=
  let r := LFPNumTerm.var (Γ := Matrix.Cell Args) (.there (.there .here))
  let Y := LFPStrTerm.svar (Γ := Matrix.Cell Args) (.there (.there (.there .here)))
  .eqNum (colorTerm r Y (.var (.there .here))) (.var .here)

def incidence := Matrix.make M classCell (ScopedEnv.cons r (Count.on M Y)) r w

theorem assigned {i c : M.Num} (hi : M.lt i w) (hc : M.lt c r) :
    M.bit (incidence M w r Y) (coord M r i c) ↔ color M r Y i = c :=
  Matrix.at_cell M classCell _ _ _ hi hc


variable (S : M.Str)
abbrev Occ := [Sort2.num,.num,.str,.str]

def occupied : OpenFormula (.num :: Occ) :=
  let Γ := Sort2.num :: .num :: Occ
  let i := LFPNumTerm.var (Γ := Γ) .here
  let c := LFPNumTerm.var (Γ := Γ) (.there .here)
  let R := LFPNumTerm.var (Γ := Γ) (.there (.there (.there .here)))
  let X := LFPStrTerm.svar (Γ := Γ) (.there (.there (.there (.there .here))))
  let Z := LFPStrTerm.svar (Γ := Γ) (.there (.there (.there (.there (.there .here)))))
  Matrix.someBelow (.var (.there .here)) (.and (.bit Z i) (.eqNum (colorTerm R X i) c))

def used := Mark.flags M occupied
  (ScopedEnv.cons w (ScopedEnv.cons r (ScopedEnv.cons Y (Count.on M S)))) r

theorem used_iff (c : M.Num) :
    M.bit (used M w r Y S) c ↔ M.lt c r ∧ ∃ i, M.lt i w ∧ M.bit S i ∧ color M r Y i = c := by
  rw [used,Mark.bit,occupied,Matrix.someBelow_iff]
  rfl

theorem upper :
    M.le (Count.total M (used M w r Y S) r) (Count.total M S w) := by
  let X := incidence M w r Y
  let U := used M w r Y S
  have h := Mask.coverCols M X S U r w M.one
    (by
      intro i hi _
      apply Count.singleton M
      intro j hj h₁ c hc h₂
      have h₃ := ((Mask.row_iff M X S U r w hi hj).mp h₁).2.2
      have h₄ := ((Mask.row_iff M X S U r w hi hc).mp h₂).2.2
      exact ((assigned M w r Y hi hj).mp h₃).symm.trans ((assigned M w r Y hi hc).mp h₄))
    (by
      intro j hj h
      obtain ⟨i,hi,hs,he⟩ := ((used_iff _ _ _ _ _ _).mp h).2
      exact ⟨i,hi,hs,(assigned _ _ _ _ hi hj).mpr he⟩)
  rw [mulComm,mulOne] at h
  exact h

theorem lower (ht : total M w r Y) (hr : rainbow M w r Y S) :
    M.le (Count.total M S w) (Count.total M (used M w r Y S) r) := by
  let X := incidence M w r Y
  let U := used M w r Y S
  have h := Mask.coverRows M X S U r w M.one
    (by
      intro c hc _
      apply Count.singleton M
      intro i hi h₁ j hj h₂
      obtain ⟨hx,_,hb⟩ := (Mask.col_iff M X S U r w hi hc).mp h₁
      obtain ⟨hy,_,he⟩ := (Mask.col_iff M X S U r w hj hc).mp h₂
      exact hr i hi hx j hj hy (((assigned _ _ _ _ hi hc).mp hb).trans
        ((assigned _ _ _ _ hj hc).mp he).symm))
    (by
      intro i hi h
      have hc := ht i hi
      exact ⟨_,hc,(used_iff _ _ _ _ _ _).mpr ⟨hc,i,hi,h,rfl⟩,
        (assigned _ _ _ _ hi hc).mpr rfl⟩)
  rw [mulComm,mulOne] at h
  exact h

theorem no_clique (q : ℕ) (he : r = Small.num M q) (ht : total M w r Y) :
    ¬Graph.has M w (graph M w r Y) (q+1) := by
  rintro ⟨K,_,hk,hg⟩
  have h := M.le_trans (lower M w r Y K ht ((clique_iff M w r Y K).mp hg))
    (Count.bounded M _ _)
  rw [hk,he,Small.le_iff] at h
  exact Nat.not_succ_le_self q h

end Palette

end Internal
end FeasibleLowerBounds
